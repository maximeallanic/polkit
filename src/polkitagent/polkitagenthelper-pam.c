/*
 * Copyright (C) 2008, 2010 Red Hat, Inc.
 *
 * This library is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public
 * License as published by the Free Software Foundation; either
 * version 2 of the License, or (at your option) any later version.
 *
 * This library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General
 * Public License along with this library; if not, write to the
 * Free Software Foundation, Inc., 59 Temple Place, Suite 330,
 * Boston, MA 02111-1307, USA.
 *
 * Author: David Zeuthen <davidz@redhat.com>
 */

#include "polkitagenthelperprivate.h"

#include <locale.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <syslog.h>
#include <grp.h>
#include <pwd.h>
#include <time.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#ifdef __FreeBSD__
#include <sys/procctl.h>
#endif
#include <security/pam_appl.h>

#include <polkit/polkit.h>

#ifndef SO_PEERPIDFD
#  if defined(__parisc__)
#    define SO_PEERPIDFD 0x404B
#  elif defined(__sparc__)
#    define SO_PEERPIDFD 0x0056
#  elif defined(__linux__)
#    define SO_PEERPIDFD 77
#  endif
#endif

/* The stack that talks to the agent, as before. */
#define PAM_SERVICE_NAME "polkit-1"

/* Optional. Runs alongside PAM_SERVICE_NAME for factors that take time rather
 * than input (fingerprint, smartcard), with a conversation that answers
 * nothing. Without this file the helper behaves exactly as before.
 */
#define PAM_SERVICE_NAME_CONCURRENT "polkit-1-concurrent"

/* Optional, and only meaningful beside PAM_SERVICE_NAME_CONCURRENT. When it exists, a win of the concurrent stack
 * (the fingerprint) is not the end of the request: it is one factor, and this stack, run in the agent's own
 * conversation, asks for the second (a PIN). Without this file a win authenticates alone, as before.
 */
#define PAM_SERVICE_NAME_PIN "polkit-1-pin"

/* Wrong answers the PIN stack gets per win before the request falls back to the password prompt. */
#define PIN_TRIES 3

/* What the concurrent stack promises the PAM configuration around it, for
 * installers that write that configuration and can only read the binary
 * (strings(1) finds it). Raised whenever the promise changes:
 *
 *   1  a win returns a failed conversation to the password stack, which takes
 *      its failure path (pam_faillock's authfail counts it)
 *   2  a win ends the request in the conversation; nothing after the
 *      abandoned prompt runs
 *   3  as 2, unless PAM_SERVICE_NAME_PIN exists: then a win only opens that
 *      stack's questions (same conversation, PIN_TRIES answers). Right: the
 *      request ends as in 2. Wrong, locked out or no more tries: the password
 *      prompt is asked again and the win is spent.
 *
 * A helper without the marker that supports PAM_SERVICE_NAME_CONCURRENT is 1.
 */
static const char concurrent_contract[] __attribute__ ((used)) = "polkit-1-concurrent-contract=3";

/* Linux-PAM reads both, preferring /etc. */
static const char *pam_service_directories[] = { "/etc/pam.d", "/usr/lib/pam.d" };

/* Single byte written back by the concurrent child to report its verdict. */
#define CONCURRENT_VERDICT_SUCCESS 'y'
/* The concurrent stack could not be used at all (reader or service unavailable): not a refusal. */
#define CONCURRENT_VERDICT_UNAVAILABLE 'u'

/* How many times the concurrent stack is replayed when it reports itself unavailable. */
#define CONCURRENT_UNAVAILABLE_RETRIES 5

/* What pam_authenticate returned in authenticate_with_pam, PAM_SYSTEM_ERR if it never got that far.
 * Per process: the concurrent child reads its own copy.
 */
static int last_authenticate_rc = PAM_SYSTEM_ERR;

/* The request, as far as the conversation needs it: enough to watch the
 * concurrent stack's verdict, and to end the request itself when it wins.
 */
typedef struct
{
  int verdict_fd;             /* read end of the child's pipe, -1 once done */
  pid_t concurrent_child;     /* -1 once stopped */
  const char *cookie;
  const char *user_to_auth;
  int pidfd;
  int uid;
  int questions;              /* prompts relayed to the agent so far */
  gboolean agent_failed;      /* the agent closed or broke the connection while a prompt waited */
} ConversationData;

/* The concurrent child's process group while the race runs, else 0. */
static volatile sig_atomic_t concurrent_group;

/* Signals that end the helper mid-race. Agents cancel with SIGTERM; the signal
 * would otherwise orphan the concurrent child, still holding the reader.
 * SIGPIPE is not one of them: see note_agent_gone.
 */
static const int ending_signals[] = { SIGHUP, SIGINT, SIGQUIT, SIGTERM };

static int conversation_function (int n, const struct pam_message **msg, struct pam_response **resp, void *data);
static int null_conversation_function (int n, const struct pam_message **msg, struct pam_response **resp,
                                       void *data);

static void
send_to_helper (const gchar *str1,
                const gchar *str2)
{
  char *escaped;
  char *tmp2;
  size_t len2;

  tmp2 = g_strdup(str2);
  g_assert (tmp2 != NULL);
  len2 = strlen(tmp2);
#ifdef PAH_DEBUG
  fprintf (stderr, "polkit-agent-helper-1: writing `%s ' to stdout\n", str1);
#endif /* PAH_DEBUG */
  fprintf (stdout, "%s ", str1);

  if (len2 > 0 && tmp2[len2 - 1] == '\n')
    tmp2[len2 - 1] = '\0';
  escaped = g_strescape (tmp2, NULL);
#ifdef PAH_DEBUG
  fprintf (stderr, "polkit-agent-helper-1: writing `%s' to stdout\n", escaped);
#endif /* PAH_DEBUG */
  fprintf (stdout, "%s", escaped);
#ifdef PAH_DEBUG
  fprintf (stderr, "polkit-agent-helper-1: writing newline to stdout\n");
#endif /* PAH_DEBUG */
  fputc ('\n', stdout);
#ifdef PAH_DEBUG
  fprintf (stderr, "polkit-agent-helper-1: flushing stdout\n");
#endif /* PAH_DEBUG */
  fflush (stdout);

  g_free (escaped);
  g_free (tmp2);
}

/* Authenticates @user_to_auth, checks the account unless @authenticate_only,
 * and confirms PAM authenticated that user. Both stacks go through here.
 */
static gboolean
authenticate_with_pam (const char *service,
                       const char *user_to_auth,
                       struct pam_conv *conversation,
                       gboolean authenticate_only)
{
  pam_handle_t *pam_h = NULL;
  const void *authed_user;
  gboolean authenticated = FALSE;
  int rc;

  last_authenticate_rc = PAM_SYSTEM_ERR;
  rc = pam_start (service, user_to_auth, conversation, &pam_h);
  if (rc != PAM_SUCCESS)
    {
      fprintf (stderr, "polkit-agent-helper-1: pam_start failed: %s\n", pam_strerror (pam_h, rc));
      goto out;
    }

  rc = pam_set_item (pam_h, PAM_RUSER, user_to_auth);
  if (rc != PAM_SUCCESS)
    {
      fprintf (stderr, "polkit-agent-helper-1: pam_set_item failed: %s\n", pam_strerror (pam_h, rc));
      goto out;
    }


  /* is user really user? */
  rc = pam_authenticate (pam_h, 0);
  last_authenticate_rc = rc;
  if (rc != PAM_SUCCESS)
    {
      fprintf (stderr, "polkit-agent-helper-1: pam_authenticate failed: %s\n", pam_strerror (pam_h, rc));
      goto out;
    }

  /* permitted access? (For the concurrent stack: run_concurrent_account_check.) */
  if (!authenticate_only)
    {
      rc = pam_acct_mgmt (pam_h, 0);
      if (rc != PAM_SUCCESS)
        {
          fprintf (stderr, "polkit-agent-helper-1: pam_acct_mgmt failed: %s\n", pam_strerror (pam_h, rc));
          goto out;
        }
    }

  /* did we auth the right user? */
  rc = pam_get_item (pam_h, PAM_USER, &authed_user);
  if (rc != PAM_SUCCESS)
    {
      fprintf (stderr, "polkit-agent-helper-1: pam_get_item failed: %s\n", pam_strerror (pam_h, rc));
      goto out;
    }

  if (strcmp (authed_user, user_to_auth) != 0)
    {
      fprintf (stderr,
               "polkit-agent-helper-1: Tried to auth user '%s' but we got auth for user '%s' instead",
               user_to_auth, (const char *) authed_user);
      goto out;
    }

  authenticated = TRUE;

out:
  if (pam_h != NULL)
    pam_end (pam_h, rc);
  return authenticated;
}

/* Keeps debuggers out of this process. Returns FALSE where that is not
 * possible, and the concurrent stack then does not run.
 */
static gboolean
forbid_tracing (void)
{
#if defined(__linux__)
  return prctl (PR_SET_DUMPABLE, 0, 0, 0, 0) == 0;
#elif defined(__FreeBSD__)
  int disable = PROC_TRACE_CTL_DISABLE;

  return procctl (P_PID, getpid (), PROC_TRACE_CTL, &disable) == 0;
#else
  errno = ENOSYS;
  return FALSE;
#endif
}

/* Drops the concurrent child to @user_to_auth for good, before any module runs.
 *
 * As root, pam_fprintd asks fprintd to verify another user, which needs a
 * polkit authorization (setusername, auth_admin_keep) that only the agent
 * waiting on this very request could grant. As the user, verify is allowed.
 *
 * The drop cannot be undone and the process is non-dumpable: the child may
 * share the invoking user's uid, and must not be traceable into reporting
 * success. The account phase needs root, so it runs in the parent.
 */

static gboolean
become_user_for_good (const char *user_to_auth)
{
  struct passwd *pw = getpwnam (user_to_auth);
  uid_t ruid, euid, suid;
  gid_t rgid, egid, sgid;

  if (pw == NULL || pw->pw_uid == 0)
    {
      syslog (LOG_NOTICE, "no non-root user '%s' for %s", user_to_auth, PAM_SERVICE_NAME_CONCURRENT);
      return FALSE;
    }

  if (!forbid_tracing ())
    {
      syslog (LOG_NOTICE, "could not protect %s from tracing: %m", PAM_SERVICE_NAME_CONCURRENT);
      return FALSE;
    }

  if (initgroups (pw->pw_name, pw->pw_gid) != 0
      || setresgid (pw->pw_gid, pw->pw_gid, pw->pw_gid) != 0
      || setresuid (pw->pw_uid, pw->pw_uid, pw->pw_uid) != 0)
    {
      syslog (LOG_NOTICE, "could not enter user context for %s: %m", PAM_SERVICE_NAME_CONCURRENT);
      return FALSE;
    }

  /* On Linux, setresuid resets dumpability to fs.suid_dumpable; set it again. */
  if (!forbid_tracing ()
      || getresuid (&ruid, &euid, &suid) != 0 || getresgid (&rgid, &egid, &sgid) != 0
      || ruid != pw->pw_uid || euid != pw->pw_uid || suid != pw->pw_uid
      || rgid != pw->pw_gid || egid != pw->pw_gid || sgid != pw->pw_gid
      || setuid (0) == 0 || seteuid (0) == 0)
    {
      syslog (LOG_NOTICE, "retained capabilities in user context for %s", PAM_SERVICE_NAME_CONCURRENT);
      return FALSE;
    }

  return TRUE;
}

/* The account phase of a concurrent win, as root in the parent, with
 * PAM_SERVICE_NAME_CONCURRENT's account rules.
 */
static gboolean
run_concurrent_account_check (const char *user_to_auth)
{
  struct pam_conv conversation = { null_conversation_function, NULL };
  pam_handle_t *pam_h = NULL;
  const void *checked_user = NULL;
  gboolean permitted = FALSE;
  int rc;

  rc = pam_start (PAM_SERVICE_NAME_CONCURRENT, user_to_auth, &conversation, &pam_h);
  if (rc == PAM_SUCCESS)
    rc = pam_set_item (pam_h, PAM_RUSER, user_to_auth);
  if (rc == PAM_SUCCESS)
    rc = pam_acct_mgmt (pam_h, 0);
  if (rc == PAM_SUCCESS)
    rc = pam_get_item (pam_h, PAM_USER, &checked_user);
  if (rc == PAM_SUCCESS && checked_user != NULL && strcmp (checked_user, user_to_auth) == 0)
    permitted = TRUE;
  else
    syslog (LOG_NOTICE, "concurrent PAM account check failed for '%s': %s",
            user_to_auth, pam_strerror (pam_h, rc));

  if (pam_h != NULL)
    pam_end (pam_h, rc);
  return permitted;
}

typedef enum
{
  PIN_PASSED,      /* the second factor was given */
  PIN_REFUSED,     /* wrong, locked out or out of tries: back to the password prompt */
  PIN_AGENT_GONE   /* the agent went away: nothing more to ask */
} PinOutcome;

/* The second factor after a win of the concurrent stack, asked in the agent's own conversation: PAM_SERVICE_NAME_PIN
 * runs as root with the same conversation function, so its prompt reaches the agent like the password's and the
 * answer comes back on the same stdin. A fresh ConversationData has no verdict descriptor, so the conversation is
 * a plain relay. Each call of the stack is one try; a stack that fails without asking anything (locked out by
 * pam_faillock, or broken) ends the phase at once, whatever tries are left.
 *
 * The caller is itself inside the conversation of the password stack, blocked on that stack's first prompt: this
 * runs there, nested, so there is still a single reader of the agent's stdin and nothing to cancel. The password
 * prompt is simply asked again afterwards.
 */
static PinOutcome
run_pin_phase (const char *user_to_auth)
{
  ConversationData pin_request = { -1, -1, NULL, user_to_auth, -1, -1, 0, FALSE };
  struct pam_conv conversation = { conversation_function, &pin_request };
  int attempt;

  for (attempt = 0; attempt < PIN_TRIES; attempt++)
    {
      int asked = pin_request.questions;

      if (authenticate_with_pam (PAM_SERVICE_NAME_PIN, user_to_auth, &conversation, TRUE))
        return PIN_PASSED;

      if (pin_request.agent_failed)
        return PIN_AGENT_GONE;

      if (pin_request.questions == asked)
        return PIN_REFUSED;

      /* libpam's own, translated, "Authentication failure": the helper has no strings of its own. */
      send_to_helper ("PAM_ERROR_MSG", pam_strerror (NULL, PAM_AUTH_ERR));
    }

  return PIN_REFUSED;
}

static gboolean
pam_service_exists (const char *service)
{
  gsize i;

  for (i = 0; i < G_N_ELEMENTS (pam_service_directories); i++)
    {
      char *path;
      gboolean found;

      path = g_build_filename (pam_service_directories[i], service, NULL);
      found = g_file_test (path, G_FILE_TEST_IS_REGULAR);
      g_free (path);

      if (found)
        return TRUE;
    }

  return FALSE;
}

/* Takes the concurrent stack down with the helper, then dies of the same
 * signal. Only async-signal-safe calls.
 */
static void
end_with_concurrent_stack (int signal_number)
{
  pid_t group = (pid_t) concurrent_group;

  if (group > 0)
    kill (-group, SIGKILL);

  signal (signal_number, SIG_DFL);
  raise (signal_number);
}

/* The agent closed its end of the pipe or socket while the helper still had
 * something to write: it was cancelled or timed out. That is the end of an
 * abandoned request, not a crash of the helper, so SIGPIPE must not kill it
 * (the unit would be marked failed, and its exit status says nothing about the
 * system). Stop the race, return, and let the failed write report EPIPE: the
 * request then ends as any request that was not authenticated, with status 2.
 * Installed for every run, whether or not the concurrent stack is configured.
 * Only async-signal-safe calls.
 */
static void
note_agent_gone (int signal_number)
{
  pid_t group = (pid_t) concurrent_group;

  (void) signal_number;
  if (group > 0)
    kill (-group, SIGKILL);
}

static gboolean
catch_agent_gone (void)
{
  struct sigaction action;

  memset (&action, 0, sizeof action);
  action.sa_handler = note_agent_gone;
  sigemptyset (&action.sa_mask);
  return sigaction (SIGPIPE, &action, NULL) == 0;
}

static gboolean
catch_ending_signals (void)
{
  struct sigaction action;
  gsize i;

  memset (&action, 0, sizeof action);
  action.sa_handler = end_with_concurrent_stack;
  sigemptyset (&action.sa_mask);
  for (i = 0; i < G_N_ELEMENTS (ending_signals); i++)
    sigaddset (&action.sa_mask, ending_signals[i]);

  for (i = 0; i < G_N_ELEMENTS (ending_signals); i++)
    if (sigaction (ending_signals[i], &action, NULL) != 0)
      return FALSE;

  return TRUE;
}

/* Kills this process when @parent dies, SIGKILL included. Set after the
 * credential change, which clears it on Linux. Best effort.
 */
static void
die_with_parent (pid_t parent)
{
#if defined(__linux__)
  if (prctl (PR_SET_PDEATHSIG, SIGKILL, 0, 0, 0) != 0)
    syslog (LOG_NOTICE, "could not tie %s to the helper: %m", PAM_SERVICE_NAME_CONCURRENT);
#elif defined(__FreeBSD__)
  int signal_number = SIGKILL;

  if (procctl (P_PID, 0, PROC_PDEATHSIG_CTL, &signal_number) != 0)
    syslog (LOG_NOTICE, "could not tie %s to the helper: %m", PAM_SERVICE_NAME_CONCURRENT);
#endif

  /* The parent may have gone before the setting took. */
  if (getppid () != parent)
    _exit (1);
}

/* Forks a child running PAM_SERVICE_NAME_CONCURRENT and returns the read end of
 * its verdict pipe, or -1 if that stack is not configured.
 *
 * A process rather than a thread: PAM is not thread-safe, and a wedged module
 * must be killable. The child never touches the agent's stdin or stdout, so
 * the agent protocol is unchanged.
 */
static int
start_concurrent_authentication (const char *user_to_auth,
                                 pid_t *out_child)
{
  struct pam_conv conversation;
  int pipe_fds[2];
  pid_t parent = getpid ();
  pid_t child;
  int devnull;
  char verdict;

  *out_child = -1;

  if (!pam_service_exists (PAM_SERVICE_NAME_CONCURRENT))
    return -1;

  /* Before the fork, so no child can outlive a cancelled request. */
  if (!catch_ending_signals ())
    {
      syslog (LOG_NOTICE, "could not catch signals for %s: %m", PAM_SERVICE_NAME_CONCURRENT);
      return -1;
    }

  /* Close-on-exec: nothing either stack executes may see the verdict pipe. */
  if (pipe2 (pipe_fds, O_CLOEXEC) != 0)
    {
      syslog (LOG_NOTICE, "could not create pipe for %s: %m", PAM_SERVICE_NAME_CONCURRENT);
      return -1;
    }

  child = fork ();
  if (child < 0)
    {
      syslog (LOG_NOTICE, "could not fork for %s: %m", PAM_SERVICE_NAME_CONCURRENT);
      close (pipe_fds[0]);
      close (pipe_fds[1]);
      return -1;
    }

  if (child > 0)
    {
      close (pipe_fds[1]);
      /* Also done in the child; whichever runs first wins. */
      setpgid (child, child);
      concurrent_group = child;
      *out_child = child;
      return pipe_fds[0];
    }

  /* Child. Keep the concurrent stack off the agent's descriptors. */
  close (pipe_fds[0]);

  /* Its own process group, so losing the race also kills anything it started. */
  setpgid (0, 0);

  devnull = open ("/dev/null", O_RDWR);
  if (devnull >= 0)
    {
      dup2 (devnull, STDIN_FILENO);
      dup2 (devnull, STDOUT_FILENO);
      if (devnull > STDERR_FILENO)
        close (devnull);
    }

  conversation.conv = null_conversation_function;
  conversation.appdata_ptr = NULL;

  if (!become_user_for_good (user_to_auth))
    {
      verdict = 'n';
      if (write (pipe_fds[1], &verdict, 1) != 1)
        _exit (1);
      _exit (1);
    }

  die_with_parent (parent);

  /* The previous request's child, killed mid-verify, can hold the reader for
   * a moment longer, so this one fails with "already claimed". pam_fprintd
   * reports that, a missing reader and a fprintd that is gone alike, as
   * PAM_AUTHINFO_UNAVAIL (it never says which), while a finger that does not
   * match is PAM_AUTH_ERR or PAM_MAXTRIES and a verification that waited is
   * slow. So only a quick PAM_AUTHINFO_UNAVAIL is replayed, boundedly; every
   * attempt is logged, and a stack that stays unavailable gets its own
   * verdict instead of passing for a refusal.
   */
  {
    int attempt;

    for (attempt = 0; ; attempt++)
      {
        struct timespec begin, end;
        long took_ms;
        gboolean authenticated;

        clock_gettime (CLOCK_MONOTONIC, &begin);
        authenticated = authenticate_with_pam (PAM_SERVICE_NAME_CONCURRENT, user_to_auth,
                                               &conversation, TRUE /* authenticate only */);
        clock_gettime (CLOCK_MONOTONIC, &end);

        took_ms = (end.tv_sec - begin.tv_sec) * 1000
                + (end.tv_nsec - begin.tv_nsec) / 1000000;

        if (authenticated)
          {
            verdict = CONCURRENT_VERDICT_SUCCESS;
            break;
          }

        if (last_authenticate_rc != PAM_AUTHINFO_UNAVAIL || took_ms > 1000)
          {
            verdict = 'n';
            break;
          }

        if (attempt >= CONCURRENT_UNAVAILABLE_RETRIES)
          {
            syslog (LOG_NOTICE, "%s unavailable after %d attempts: no fingerprint for this request",
                    PAM_SERVICE_NAME_CONCURRENT, attempt + 1);
            verdict = CONCURRENT_VERDICT_UNAVAILABLE;
            break;
          }

        syslog (LOG_INFO, "%s unavailable (attempt %d of %d, %ld ms), trying again",
                PAM_SERVICE_NAME_CONCURRENT, attempt + 1, CONCURRENT_UNAVAILABLE_RETRIES + 1, took_ms);
        {
          struct timespec pause = { 0, 300 * 1000 * 1000 };
          while (nanosleep (&pause, &pause) != 0 && errno == EINTR)
            ;
        }
      }
  }

  /* A short write or a dead parent both mean nobody is listening any more. */
  if (write (pipe_fds[1], &verdict, 1) != 1)
    _exit (1);

  _exit (verdict == CONCURRENT_VERDICT_SUCCESS ? 0 : 1);
}

static void
stop_concurrent_authentication (pid_t child,
                                int verdict_fd)
{
  if (verdict_fd >= 0)
    close (verdict_fd);

  if (child <= 0)
    return;

  concurrent_group = 0;

  /* SIGKILL: a module may have installed its own SIGTERM handler. */
  if (kill (-child, SIGKILL) != 0 && errno == ESRCH)
    kill (child, SIGKILL);
  while (waitpid (child, NULL, 0) < 0 && errno == EINTR)
    ;
}

/* Ends the request: stops the race, tells polkitd about an authenticated
 * user, and tells the agent how it went. Returns the exit status.
 */
static int
complete_request (ConversationData *request,
                  gboolean authenticated)
{
  stop_concurrent_authentication (request->concurrent_child, request->verdict_fd);
  request->concurrent_child = -1;
  request->verdict_fd = -1;

  if (!authenticated)
    {
      fprintf (stdout, "FAILURE\n");
      flush_and_wait ();
      /* if run via systemd socket, failed authentication won't taint the system using SuccessExitStatus=2*/
      return 2;
    }

#ifdef PAH_DEBUG
  fprintf (stderr, "polkit-agent-helper-1: successfully authenticated user '%s'.\n", request->user_to_auth);
#endif /* PAH_DEBUG */

#ifdef PAH_DEBUG
  fprintf (stderr, "polkit-agent-helper-1: sending D-Bus message to PolicyKit daemon\n");
#endif /* PAH_DEBUG */

  /* now send a D-Bus message to the PolicyKit daemon that
   * includes a) the cookie; b) the user we authenticated;
   * c) the pidfd and uid of the caller, if socket-activated
   */
  if (!send_dbus_message (request->cookie, request->user_to_auth, request->pidfd, request->uid))
    {
#ifdef PAH_DEBUG
      fprintf (stderr, "polkit-agent-helper-1: error sending D-Bus message to PolicyKit daemon\n");
#endif /* PAH_DEBUG */
      fprintf (stdout, "FAILURE\n");
      flush_and_wait ();
      return 1;
    }

#ifdef PAH_DEBUG
  fprintf (stderr, "polkit-agent-helper-1: successfully sent D-Bus message to PolicyKit daemon\n");
#endif /* PAH_DEBUG */

  fprintf (stdout, "SUCCESS\n");
  flush_and_wait ();
  return 0;
}

static gboolean
reset_signal_state (void)
{
  struct sigaction defaults;
  sigset_t nothing;
  int signal_number;

  memset (&defaults, 0, sizeof defaults);
  defaults.sa_handler = SIG_DFL;
  sigemptyset (&defaults.sa_mask);

  for (signal_number = 1; signal_number < NSIG; signal_number++)
    {
      if (signal_number == SIGKILL || signal_number == SIGSTOP)
        continue;
      /* Reserved numbers (glibc's) refuse with EINVAL. */
      if (sigaction (signal_number, &defaults, NULL) != 0 && errno != EINVAL)
        return FALSE;
    }

  sigemptyset (&nothing);
  return sigprocmask (SIG_SETMASK, &nothing, NULL) == 0;
}

int
main (int argc, char *argv[])
{
  int rc;
  int pidfd = -1;
  int uid = -1;
  int errval = 1;
  const char *user_to_auth;
  char *user_to_auth_free = NULL;
  char *cookie = NULL;
  struct pam_conv pam_conversation;
  ConversationData conversation_data = { -1, -1, NULL, NULL, -1, -1, 0, FALSE };

  rc = 0;

  /* Dispositions and the mask are inherited from the invoker. An ignored
   * SIGCHLD would let the concurrent child reap itself, and the kill that ends
   * the race could then hit a reused pid.
   */
  if (!reset_signal_state () || !catch_agent_gone ())
    {
      fprintf (stderr, "polkit-agent-helper-1: could not install helper signal handlers\n");
      goto error;
    }

  char *lang = getenv("LANG");
  char *language = getenv("LANGUAGE");
  char *lc_messages = getenv("LC_MESSAGES");

  /* clear the entire environment to avoid attacks using with libraries honoring environment variables */
  if (_polkit_clearenv () != 0)
    goto error;

  /* set a minimal environment */
  setenv ("PATH", "/usr/sbin:/usr/bin:/sbin:/bin", 1);

  if(lang)
      setenv("LANG",lang,0);
  if(language)
      setenv("LANGUAGE",language,0);
  if(lc_messages)
      setenv("LC_MESSAGES",lc_messages,0);

  /* Without this the restored variables have no effect: PAM modules translate their prompts through gettext,
   * which stays in the C locale until the program selects one. */
  setlocale (LC_ALL, "");

  /* check that we are setuid root */
  if (geteuid () != 0)
    {
      gchar *s;

      fprintf (stderr, "polkit-agent-helper-1: needs to be setuid root\n");

      /* Special-case a very common error triggered in jhbuild setups */
      s = g_strdup_printf ("Incorrect permissions on %s (needs to be setuid root)", argv[0]);
      send_to_helper ("PAM_ERROR_MSG", s);
      g_free (s);
      goto error;
    }

  openlog ("polkit-agent-helper-1", LOG_CONS | LOG_PID, LOG_AUTHPRIV);

  /* check for correct invocation */
  if (!(argc == 2 || argc == 3))
    {
      syslog (LOG_NOTICE, "inappropriate use of helper, wrong number of arguments [uid=%d]", getuid ());
      fprintf (stderr, "polkit-agent-helper-1: wrong number of arguments. This incident has been logged.\n");
      goto error;
    }

#ifdef SO_PEERPIDFD
  /* We are socket activated and the socket has been set up as stdio/stdout, read user from it */
  if (argv[1] != NULL && strcmp (argv[1], "--socket-activated") == 0)
    {
      socklen_t socklen = sizeof(int);
#ifdef SO_PEERCRED
      struct ucred ucred;
#endif

      user_to_auth_free = read_cookie (argc, argv);
      if (!user_to_auth_free)
        goto error;
      user_to_auth = user_to_auth_free;

      rc = getsockopt(STDIN_FILENO, SOL_SOCKET, SO_PEERPIDFD, &pidfd, &socklen);
      if (rc < 0)
        {
          if (errno == ENOPROTOOPT || errno == ENODATA)
            {
              syslog (LOG_ERR, "Pidfd not supported on this platform, disable polkit-agent-helper.socket and use setuid helper");
              fprintf (stderr, "polkit-agent-helper-1: pidfd not supported on this platform, disable polkit-agent-helper.socket and use setuid helper.\n");
            }
          if (errno == EINVAL)
            {
              syslog (LOG_ERR, "Caller already exited, unable to get pidfd");
              fprintf (stderr, "polkit-agent-helper-1: caller already exited, unable to get pidfd.\n");
            }

          goto error;
        }

#ifdef SO_PEERCRED
      socklen = sizeof(ucred);
      rc = getsockopt(STDIN_FILENO, SOL_SOCKET, SO_PEERCRED, &ucred, &socklen);
#else
      rc = -1;
#endif
      if (rc < 0)
        {
          syslog (LOG_ERR, "Unable to get credentials from socket");
          fprintf (stderr, "polkit-agent-helper-1: unable to get credentials from socket.\n");
          goto error;
        }

#ifdef SO_PEERCRED
      uid = ucred.uid;
#endif
    }
  else
#endif
    user_to_auth = argv[1];

  cookie = read_cookie (argc, argv);
  if (!cookie)
    goto error;

  if (getuid () != 0)
    {
      /* check we're running with a non-tty stdin */
      if (isatty (STDIN_FILENO) != 0)
        {
          syslog (LOG_NOTICE, "inappropriate use of helper, stdin is a tty [uid=%d]", getuid ());
          fprintf (stderr, "polkit-agent-helper-1: inappropriate use of helper, stdin is a tty. This incident has been logged.\n");
          goto error;
        }
    }

#ifdef PAH_DEBUG
  fprintf (stderr, "polkit-agent-helper-1: user to auth is '%s'.\n", user_to_auth);
#endif /* PAH_DEBUG */

  pam_conversation.conv        = conversation_function;
  pam_conversation.appdata_ptr = &conversation_data;
  conversation_data.cookie = cookie;
  conversation_data.user_to_auth = user_to_auth;
  conversation_data.pidfd = pidfd;
  conversation_data.uid = uid;

  /* PAM conversations are serial, so a factor that needs no input runs as a
   * second stack beside the one that talks to the agent. If it wins, the
   * request ends inside the conversation and this call does not return.
   */
  conversation_data.verdict_fd = start_concurrent_authentication (user_to_auth, &conversation_data.concurrent_child);

  rc = complete_request (&conversation_data,
                         authenticate_with_pam (PAM_SERVICE_NAME, user_to_auth, &pam_conversation, FALSE));

  free (cookie);
  free (user_to_auth_free);
  if (pidfd >= 0)
    close (pidfd);
  return rc;

error:
  free (cookie);
  free (user_to_auth_free);
  if (pidfd >= 0)
    close (pidfd);
  stop_concurrent_authentication (conversation_data.concurrent_child, conversation_data.verdict_fd);

  fprintf (stdout, "FAILURE\n");
  flush_and_wait();
  return errval;
}

static int
conversation_function (int n, const struct pam_message **msg, struct pam_response **resp, void *data)
{
  struct pam_response *aresp;
  char buf[PAM_MAX_RESP_SIZE];
  int i;
  gboolean concurrent_won = FALSE;

  ConversationData *conversation_data = data;

  if (n <= 0 || n > PAM_MAX_NUM_MSG)
    return PAM_CONV_ERR;

  if ((aresp = calloc(n, sizeof *aresp)) == NULL)
    return PAM_BUF_ERR;

  for (i = 0; i < n; ++i)
    {
      aresp[i].resp_retcode = 0;
      aresp[i].resp = NULL;
      switch (msg[i]->msg_style)
        {

        case PAM_PROMPT_ECHO_OFF:
          send_to_helper ("PAM_PROMPT_ECHO_OFF", msg[i]->msg);
          goto conv1;

        case PAM_PROMPT_ECHO_ON:
          send_to_helper ("PAM_PROMPT_ECHO_ON", msg[i]->msg);

        conv1:
          if (conversation_data != NULL)
            conversation_data->questions++;
          /* Wait for the agent, or for the concurrent stack's verdict. */
          for (;;)
            {
              gboolean concurrent_ready = FALSE;
              int verdict_fd = conversation_data != NULL ? conversation_data->verdict_fd : -1;
              char verdict = 'n';

              int line = read_line_from_agent (buf, sizeof buf, verdict_fd, &concurrent_ready);

              if (line == 1)
                break;

              if (!concurrent_ready)
                {
                  syslog (LOG_NOTICE, "no answer from the agent: %s",
                          line == 0 || errno == 0 ? "it closed the connection" : strerror (errno));
                  if (conversation_data != NULL)
                    conversation_data->agent_failed = TRUE;
                  goto error;
                }

              /* Success ends the request, unless the PIN stack exists: then it is the first of two factors.
               * Failure leaves this prompt the only way through: stop watching and keep waiting.
               */
              if (read (verdict_fd, &verdict, 1) == 1 && verdict == CONCURRENT_VERDICT_SUCCESS)
                {
                  PinOutcome pin;

                  if (!pam_service_exists (PAM_SERVICE_NAME_PIN))
                    {
                      concurrent_won = TRUE;
                      goto error;
                    }

                  /* The win is spent whatever follows: the reader is not asked again for this request. */
                  close (verdict_fd);
                  conversation_data->verdict_fd = -1;

                  pin = run_pin_phase (conversation_data->user_to_auth);
                  if (pin == PIN_PASSED)
                    {
                      concurrent_won = TRUE;
                      goto error;
                    }
                  if (pin == PIN_AGENT_GONE)
                    goto error;

                  /* Refused: the password prompt this conversation is still answering, again. */
                  send_to_helper (msg[i]->msg_style == PAM_PROMPT_ECHO_OFF ? "PAM_PROMPT_ECHO_OFF" : "PAM_PROMPT_ECHO_ON",
                                  msg[i]->msg);
                  continue;
                }

              /* Not a refusal: say so once, the password is still the way through. */
              if (verdict == CONCURRENT_VERDICT_UNAVAILABLE)
                syslog (LOG_NOTICE, "%s is unavailable: only the password is offered", PAM_SERVICE_NAME_CONCURRENT);

              close (verdict_fd);
              conversation_data->verdict_fd = -1;
            }

          aresp[i].resp = strdup (buf);
          explicit_bzero (buf, sizeof buf);
          if (aresp[i].resp == NULL)
            {
              syslog (LOG_NOTICE, "out of memory holding the agent's answer");
              goto error;
            }
          break;

        case PAM_ERROR_MSG:
          send_to_helper ("PAM_ERROR_MSG", msg[i]->msg);
          break;

        case PAM_TEXT_INFO:
          send_to_helper ("PAM_TEXT_INFO", msg[i]->msg);
          break;

        default:
          syslog (LOG_NOTICE, "the stack asked something this helper cannot relay "
                  "(message style %d)", msg[i]->msg_style);
          goto error;
        }
    }

  *resp = aresp;
  return PAM_SUCCESS;

error:

  for (i = 0; i < n; ++i)
    {
      if (aresp[i].resp != NULL) {
        memset (aresp[i].resp, 0, strlen(aresp[i].resp));
        free (aresp[i].resp);
      }
    }
  memset (aresp, 0, n * sizeof *aresp);
  free (aresp);
  *resp = NULL;

  /* The concurrent stack won, and the request ends here rather than back in
   * the password stack. Returning would fail this prompt, and the stack would
   * take its failure path -- which, behind the shared stack most distributions
   * include, is pam_faillock's authfail: every concurrent win would count as a
   * wrong password towards a lockout. Ending here leaves the rest of the
   * password stack unrun, as a helper the agent stopped would; nothing in it
   * is left half-written, because the stack is waiting on this prompt.
   */
  if (concurrent_won)
    _exit (complete_request (conversation_data,
                             run_concurrent_account_check (conversation_data->user_to_auth)));

  return PAM_CONV_ERR;
}

/* The concurrent stack's conversation. Nothing can be answered, so a module
 * that prompts simply loses the race.
 */
static int
null_conversation_function (int n, const struct pam_message **msg, struct pam_response **resp, void *data)
{
  struct pam_response *aresp;
  int i;

  (void)data;
  if (n <= 0 || n > PAM_MAX_NUM_MSG)
    return PAM_CONV_ERR;

  if ((aresp = calloc (n, sizeof *aresp)) == NULL)
    return PAM_BUF_ERR;

  for (i = 0; i < n; ++i)
    {
      aresp[i].resp_retcode = 0;
      aresp[i].resp = NULL;

      switch (msg[i]->msg_style)
        {
        case PAM_ERROR_MSG:
        case PAM_TEXT_INFO:
          /* Dropped: they belong to no conversation the agent can see. */
          break;

        default:
          free (aresp);
          *resp = NULL;
          return PAM_CONV_ERR;
        }
    }

  *resp = aresp;
  return PAM_SUCCESS;
}
