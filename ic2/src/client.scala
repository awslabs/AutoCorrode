/* Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
   SPDX-License-Identifier: MIT */

/*  Title:      ic2/src/client.scala

Client subcommands for `isabelle ic2`: `check FILE...`, `status`, `stop`.
`check` submits work to the server and returns immediately. Live progress is
only available through `check attach`, which is intended for human TTY use.

Connects to the daemon's Unix-domain socket (discovered by name). There is no
auth handshake — the 0700 socket directory is the access boundary.

Foreground wire-protocol checks still use cancel-on-disconnect internally; the
CLI `check` path uses detached checks instead, so automation cannot accidentally
stream progress into a transcript.
*/

package isabelle.ic2

/* Isabelle2026 compiles with -Yexplicit-nulls, under which Java interop yields
   `T | Null`; restore the pre-2026 typing, as Isabelle itself does in
   Pure/General/{http,mail,graphics_file}.scala. */
import scala.language.unsafeNulls

import isabelle._

import java.io.{IOException, PrintStream}
import java.net.UnixDomainSocketAddress
import java.nio.channels.SocketChannel
import java.nio.file.Paths


object Client {

  /** How many active progress bars the ANSI UI shows at once. */
  private val MAX_ACTIVE_BARS: Int = 20

  /** Default threshold (seconds) for the long-running-command list under each
   *  bar. */
  private val DEFAULT_LONG_RUNNING_SECS: Double = 5.0

  /** True if args request help. We intercept `help`/`--help`/`-h` in the
   *  Getopts-based commands before Getopts sees them — Getopts only knows the
   *  Isabelle-wide `-?`, which we don't advertise; this makes `--help` / `help`
   *  work uniformly across every `ic2` command. */
  private def wants_help(args: List[String]): Boolean =
    args.exists(a => a == "help" || a == "--help" || a == "-h")

  private val NONINTERACTIVE_ATTACH_ENV: List[String] =
    List("NONINTERACTIVE", "CI", "CODEX_CI", "CLAUDECODE")

  private def env_marker_is_set(name: String): Boolean = {
    val value = Isabelle_System.getenv(name).trim
    value.nonEmpty && value != "0" && value.toLowerCase != "false"
  }

  private def noninteractive_attach_marker: Option[String] =
    NONINTERACTIVE_ATTACH_ENV.find(env_marker_is_set).orElse {
      val term = Isabelle_System.getenv("TERM").trim
      if (term.isEmpty || term == "dumb") Some("TERM=" + (if (term.isEmpty) "<empty>" else term))
      else None
    }


  /* ---- discovery + connection ---- */

  /** Socket path for `name`, or exit 3 with a hint if no such server exists. */
  private def resolve_socket(name: String): Path = {
    if (Endpoint.exists(name)) Endpoint.socket(name)
    else {
      val others = Endpoint.list_names()
      val hint =
        if (others.isEmpty) "  (no servers found in " + Endpoint.dir.expand.implode + ")"
        else "  available servers: " + others.mkString(", ")
      Output.error_message(
        "No server named " + quote(name) + " (socket " +
        Endpoint.socket(name).expand.implode + " not found)\n" + hint)
      sys.exit(3)
    }
  }

  /** Resolve which server a name-taking command should act on: an explicit
   *  `-n NAME` is honored as-is; without one, auto-select the sole server if
   *  exactly one exists. Errors (exit 3) when there are none, and (exit 2) when
   *  there are several and the choice is ambiguous — so `-n` is optional in the
   *  common single-server case but required when it would be guesswork. */
  private def resolve_name(explicit: Option[String]): String =
    explicit match {
      case Some(n) => n
      case None =>
        Endpoint.list_names() match {
          case Nil =>
            Output.error_message("no ic2 servers found in " + Endpoint.dir.expand.implode +
              " (start one with `isabelle ic2 server start`)")
            sys.exit(3)
          case one :: Nil => one
          case many =>
            Output.error_message("several ic2 servers are running (" + many.mkString(", ") +
              "); pick one with -n NAME")
            sys.exit(2)
        }
    }

  /** Exit code 3 = connection lost / server unreachable. */
  private def connection_lost(msg: String): Nothing = {
    Output.error_message("cannot reach server: " + msg)
    sys.exit(3)
  }

  /** The server's greeting: which logic it serves, and its pid. */
  private case class Ready(session: String, pid: Long)

  /** Connect to the socket and read the `ready` greeting, returning the live
   *  channel + greeting, or None on any failure (no exit — callers decide what
   *  a failure means). */
  private def try_open(socket_path: Path): Option[(JSON_IO, Ready)] = {
    val addr = UnixDomainSocketAddress.of(Paths.get(socket_path.expand.implode))
    val channel =
      try SocketChannel.open(addr)
      catch { case _: IOException => return None }
    val io = JSON_IO(channel)
    io.read() match {
      case Some(t) if JSON.string(t, "event").contains("ready") =>
        Some((io, Ready(
          session = JSON.string(t, "session").getOrElse("?"),
          pid = JSON.long(t, "pid").getOrElse(0L))))
      case _ => io.close(); None
    }
  }

  /** Connect + read greeting; exit 3 if the server can't be reached. */
  private def open_connection(socket_path: Path): JSON_IO =
    try_open(socket_path).map(_._1).getOrElse(connection_lost(
      socket_path.expand.implode + " (server not running, or socket stale?)"))


  /* ==================== the I/R pointer ============================
   * A check answers with a verdict; a REPL step answers with the goal state. A
   * located failure is where the caller decides what to do next, so that is where
   * `check status` offers the REPL as a ready-to-run command.
   */

  /** The `repl-create` pointer, anchored at `line` of `file`. Best-effort: the
   *  named command is normally forkable (a command that FAILED has finished
   *  evaluating), but a check aborted while an earlier command was still forked
   *  can leave it reminted and unevaluated, in which case `repl-create` says so
   *  and exits 3. The REPL is named after the line, so successive laps of the
   *  loop — and two proofs in flight at once — do not collide on one name. */
  private def repl_hint(name: String, file: String, line: Int): List[String] =
    List(
      "hint: fork an I/R REPL to iterate on the proof itself — one prover",
      "      round-trip per step, no client JVM, nothing downstream re-run:",
      "        isabelle ic2 repl-create " + file + ":" + line + " r" + line + " -n " + name,
      "      step / state / sledgehammer there, then `check` once, when it is written.")

  /** A `file:line` anchor from the retained `error` object, when it names both. */
  private def anchor_of(o: JSON.Object.T): Option[(String, Int)] =
    for {
      file <- JSON.string(o, "file")
      line <- JSON.int(o, "line") if line > 0
    } yield (file, line)


  /* ============================ check ============================== */

  private val check_usage_text: String = """
Usage: isabelle ic2 check [OPTIONS] FILE...

  Options are:
    -n NAME             server name (default: the sole running server)
    --line N            check only the prefix of the (single) FILE up to
                        and including the command that ends on or before
                        source line N (1-based). Commands after line N are
                        left UNPROCESSED. Requires exactly one FILE.
                        Use it after a STRUCTURAL edit (a changed definition,
                        a new lemma, a moved block); for tactic iteration use
                        `repl-create`.
    --command-timeout SECS
                        abort the whole check if any individual command runs
                        longer than SECS (default 5; 0 disables). Decimal
                        seconds are accepted.

  Submit a type-check of the given .thy files to the running server and return
  immediately. Track progress with `isabelle ic2 check status`; abort the
  in-flight check with `isabelle ic2 check cancel`.

  Check once per theory, then iterate on a proof in an I/R REPL, where a step is
  one prover round-trip and returns the goal state (`isabelle ic2 --help`):

    isabelle ic2 check status                        # -> fails at MyThy.thy:87
    isabelle ic2 repl-create /abs/MyThy.thy:87 r     # iterate here
    <paste the finished proof into MyThy.thy>
    isabelle ic2 check /abs/MyThy.thy                # confirm, once

  Live output is only available via `isabelle ic2 check attach`, which requires
  an interactive terminal with normal terminal capabilities and is intended for
  human users.

  Examples:
    isabelle ic2 check src/MyThy.thy               # submit full check
    isabelle ic2 check src/MyThy.thy --line 42     # submit up to line 42
    isabelle ic2 check src/MyThy.thy --command-timeout 15

  Subcommands (in place of FILE...): status | attach | cancel — see
  `isabelle ic2 --help`.
"""

  def check(args: List[String]): Unit = {
    if (wants_help(args)) { Output.writeln(check_usage_text, stdout = true); sys.exit(2) }
    var name: Option[String] = None
    reject_removed_check_options(args)
    // `--line` is a long option, which Isabelle's single-letter Getopts can't
    // express; strip it ourselves first (same trick as `ic2 server start
    // --daemon`).
    val (command_timeout_opt, without_timeout) = extract_command_timeout(args)
    val (line_opt, rest_args) = extract_line(without_timeout)
    val getopts = Getopts(check_usage_text,
      "n:" -> (a => name = Some(a)))

    val files = getopts(rest_args)
    if (files.isEmpty) {
      Output.error_message("check: at least one FILE required"); sys.exit(2)
    }
    if (line_opt.isDefined && files.length != 1) {
      Output.error_message("check --line: requires exactly one FILE, got " + files.length)
      sys.exit(2)
    }
    val server = resolve_name(name)
    do_check_detach(server, files, line_opt, command_timeout_opt)
  }

  private def reject_removed_check_options(args: List[String]): Unit =
    args.find(a => a == "-P" || a == "--detach" || a == "--long-running").foreach { opt =>
      Output.error_message("check: option " + opt + " was removed; " +
        "check always submits and returns. Use `isabelle ic2 check status` " +
        "for polling or `isabelle ic2 check attach` for human live output.")
      sys.exit(2)
    }

  /** Pull an optional `--line N` from the args: returns (parsed line-or-None,
   *  args with the flag+value removed). Exits(2) if N isn't a positive integer,
   *  so a mistyped value never falls through as a positional FILE. */
  private def extract_line(args: List[String]): (Option[Int], List[String]) = {
    val i = args.indexOf("--line")
    if (i < 0) (None, args)
    else if (i + 1 >= args.length) {
      Output.error_message("check: --line requires a positive integer N")
      sys.exit(2)
    }
    else args(i + 1).toIntOption match {
      case Some(n) if n > 0 => (Some(n), args.take(i) ::: args.drop(i + 2))
      case _ =>
        Output.error_message("check: --line N expects a positive integer, got " + args(i + 1))
        sys.exit(2)
    }
  }

  /** Pull `--command-timeout SECS` from check arguments. The daemon supplies
    * the 5s default when absent; Some(0) explicitly disables the watchdog. */
  private def extract_command_timeout(args: List[String]): (Option[Double], List[String]) = {
    val i = args.indexOf("--command-timeout")
    if (i < 0) (None, args)
    else if (i + 1 >= args.length) {
      Output.error_message(
        "check: --command-timeout requires a non-negative number of seconds")
      sys.exit(2)
    }
    else args(i + 1).toDoubleOption match {
      case Some(secs) if java.lang.Double.isFinite(secs) && secs >= 0 =>
        (Some(secs), args.take(i) ::: args.drop(i + 2))
      case _ =>
        Output.error_message(
          "check: --command-timeout SECS expects a finite non-negative number, got " +
            args(i + 1))
        sys.exit(2)
    }
  }

  /** A nested JSON object by key, if present. */
  private def sub_object(t: JSON.T, key: String): Option[JSON.Object.T] =
    JSON.value(t, key).flatMap(JSON.Object.unapply)

  /** The retained command-timeout culprit as display lines: which command tripped
   *  the watchdog, where, for how long, and its source preview. Shared by the
   *  one-shot `check status` frame and the streaming `check attach` tail, so a
   *  `command_timeout` outcome never arrives without naming the command. */
  private def format_command_timeout(timeout: JSON.T): List[String] = {
    val theory = JSON.string(timeout, "theory").getOrElse("?")
    val line = JSON.int(timeout, "line").getOrElse(0)
    val loc = JSON.string(timeout, "file").getOrElse(theory) +
      (if (line > 0) ":" + line else "")
    val keyword = JSON.string(timeout, "keyword").getOrElse("?")
    val limit = JSON.double(timeout, "limit_s").getOrElse(0.0)
    val elapsed = JSON.double(timeout, "elapsed_s").getOrElse(0.0)
    f"command timeout: $loc%s: $keyword%s exceeded $limit%.1fs ($elapsed%.1fs elapsed)" ::
      JSON.string(timeout, "preview").filter(_.nonEmpty).map("  " + _).toList
  }

  /** Read the check event stream from `io`, rendering started/progress/error to
   *  `ui` and reporting the terminal `finished` via setOk/setReason. Used by
   *  `check attach`. Returns when `finished` or EOF. */
  private def stream_check_events(
    io: JSON_IO, ui: Progress_UI, setOk: Boolean => Unit, setReason: String => Unit
  ): Unit = {
    var done = false
    while (!done) {
      io.read() match {
        case None => done = true
        case Some(t) =>
          JSON.string(t, "event") match {
            case Some("started") =>
              ui.started(JSON.strings(t, "theories").getOrElse(Nil))
            case Some("progress") =>
              ui.progress(JSON.array(t, "nodes").getOrElse(Nil).flatMap(parse_theory_status))
            case Some("error") =>
              ui.error(JSON.string(t, "theory").getOrElse("?"),
                JSON.string(t, "file").getOrElse("?"),
                JSON.int(t, "line").getOrElse(0),
                JSON.string(t, "message").getOrElse(""))
            case Some("finished") =>
              val ok = JSON.bool(t, "ok").getOrElse(false)
              val reason = JSON.string(t, "reason").getOrElse("")
              // A `command_timeout` reason on its own says nothing about WHICH
              // command tripped the watchdog; the culprit rides along with the
              // terminal event, so report it before the UI closes.
              sub_object(t, "timeout")
                .foreach(timeout => format_command_timeout(timeout).foreach(ui.note))
              setOk(ok)
              setReason(reason)
              done = true
            case Some("server_error") => ui.server_error(JSON.string(t, "message").getOrElse(""))
            case Some("shutting_down") => ui.note("server shutting down")
            case Some(other) => ui.note("(unknown event: " + other + ")")
            case None => ui.note("(event-less: " + JSON.Format(t) + ")")
          }
      }
    }
  }

  /** Submit a detached check: validate locally, send `{op:check, detach:true}`,
   *  report it started, and return (the check keeps running on the server). */
  private def do_check_detach(
    name: String,
    files: List[String],
    line: Option[Int] = None,
    commandTimeoutSecs: Option[Double] = None
  ): Unit = {
    val abs_files = files.map { f =>
      if (!f.endsWith(".thy")) { Output.error_message("not a .thy file: " + f); sys.exit(1) }
      val jfile = Path.explode(f).expand.absolute_file
      if (!jfile.isFile) { Output.error_message("file not found: " + f); sys.exit(1) }
      File.standard_path(jfile)
    }
    val reply = request(name,
      JSON.Object("op" -> "check", "files" -> abs_files, "detach" -> true) ++
      line.map(l => JSON.Object("line" -> l)).getOrElse(JSON.Object()) ++
      commandTimeoutSecs.map(s => JSON.Object("command_timeout_secs" -> s))
        .getOrElse(JSON.Object()))
    JSON.string(reply, "event") match {
      case Some("submitted") =>
        Output.writeln("submitted (" +
          JSON.strings(reply, "theories").getOrElse(Nil).mkString(", ") + ")\n" +
          "track with: isabelle ic2 check status -n " + name)
        sys.exit(0)
      case _ =>
        Output.error_message("check submit failed: " +
          JSON.string(reply, "message").getOrElse(JSON.Format(reply)))
        sys.exit(1)
    }
  }

  /** One-shot request/reply on a fresh connection (consumes the `ready`
   *  greeting, writes the op, reads one reply). For the non-streaming ops. */
  private def request(name: String, op: JSON.Object.T): JSON.T = {
    val io = open_connection(resolve_socket(name))
    try { io.write(op); io.read().getOrElse(connection_lost("no reply to " + JSON.string(op, "op").getOrElse("op"))) }
    finally { try { io.close() } catch { case _: Throwable => } }
  }

  /** Default number of per-theory progress bars shown by check status/attach. */
  private val DEFAULT_BARS: Int = MAX_ACTIVE_BARS

  /** Parse `-n NAME` for a check subcommand (there is at most one check, so no
   *  job id); auto-select the sole server when -n is omitted. `desc` is a
   *  one-line summary shown in `--help`. */
  private def name_opt(cmd: String, desc: String, args: List[String]): String = {
    val usage = s"""
Usage: isabelle ic2 $cmd [-n NAME]

  $desc

  -n NAME   server name (default: the sole running server)
"""
    if (wants_help(args)) { Output.writeln(usage, stdout = true); sys.exit(2) }
    var name: Option[String] = None
    val getopts = Getopts(usage, "n:" -> (a => name = Some(a)))
    val rest = getopts(args)
    if (rest.nonEmpty) getopts.usage()
    resolve_name(name)
  }

  /** Parse `-n NAME` and `-c N` (max progress bars; 0 = unlimited) for a check
   *  subcommand. Returns (resolved server, bar limit; a large number for
   *  "unlimited"). `desc` is a one-line summary shown in `--help`. */
  private def name_and_bars_opt(cmd: String, desc: String, args: List[String]): (String, Int) = {
    val usage = s"""
Usage: isabelle ic2 $cmd [-n NAME] [-c N]

  $desc

  -n NAME   server name (default: the sole running server)
  -c N      max per-theory progress bars to show (default $DEFAULT_BARS; 0 = all)
"""
    if (wants_help(args)) { Output.writeln(usage, stdout = true); sys.exit(2) }
    var name: Option[String] = None
    var bars: Int = DEFAULT_BARS
    val getopts = Getopts(usage,
      "n:" -> (a => name = Some(a)),
      "c:" -> (a => bars = Value.Int.parse(a)))
    val rest = getopts(args)
    if (rest.nonEmpty) getopts.usage()
    (resolve_name(name), if (bars <= 0) Int.MaxValue else bars)
  }

  /** Like `name_and_bars_opt`, with attach-only long-running-command display
   *  threshold. `--long-running 0` disables the under-bar command list. */
  private def name_bars_long_running_opt(
    cmd: String, desc: String, args: List[String]
  ): (String, Int, Double) = {
    val usage = s"""
Usage: isabelle ic2 $cmd [-n NAME] [-c N] [--long-running SECS]

  $desc

  -n NAME              server name (default: the sole running server)
  -c N                 max per-theory progress bars to show (default $DEFAULT_BARS; 0 = all)
  --long-running SECS  list commands running longer than SECS under their
                       theory's progress bar (default $DEFAULT_LONG_RUNNING_SECS; 0 disables)
"""
    if (wants_help(args)) { Output.writeln(usage, stdout = true); sys.exit(2) }
    val (long_running_secs, rest_args) = extract_long_running_for_attach(args)
    var name: Option[String] = None
    var bars: Int = DEFAULT_BARS
    val getopts = Getopts(usage,
      "n:" -> (a => name = Some(a)),
      "c:" -> (a => bars = Value.Int.parse(a)))
    val rest = getopts(rest_args)
    if (rest.nonEmpty) getopts.usage()
    (resolve_name(name), if (bars <= 0) Int.MaxValue else bars, long_running_secs)
  }

  private def extract_long_running_for_attach(args: List[String]): (Double, List[String]) = {
    val i = args.indexOf("--long-running")
    if (i < 0) (DEFAULT_LONG_RUNNING_SECS, args)
    else if (i + 1 >= args.length) {
      Output.error_message("check attach: --long-running requires a non-negative number of seconds")
      sys.exit(2)
    }
    else args(i + 1).toDoubleOption match {
      case Some(secs) if secs >= 0 =>
        (secs, args.take(i) ::: args.drop(i + 2))
      case _ =>
        Output.error_message("check attach: --long-running SECS expects a non-negative number, got " +
          args(i + 1))
        sys.exit(2)
    }
  }

  /** `ic2 check status`: print one static frame of the current/last check —
   *  the same "checking N theory/theories" + per-theory bar view that
   *  `check attach` streams, but rendered once and returned. Because it shows
   *  per-theory percentage / finished / running counts (not just elapsed ms),
   *  two successive polls reveal whether the check is advancing or stalled. */
  def check_status(args: List[String]): Unit = {
    val (name, bars) = name_and_bars_opt("check status",
      "Report the current/last check's state (running/ok/failed/idle), elapsed\n" +
      "  time, and per-theory progress. One-shot; does not stream.", args)
    val reply = request(name, JSON.Object("op" -> "check_status"))
    if (!JSON.string(reply, "event").contains("check_status")) {
      print_job_status(reply); sys.exit(3)
    }
    val state = JSON.string(reply, "state").getOrElse("?")
    val thys = JSON.strings(reply, "theories").getOrElse(Nil)
    val el = JSON.long(reply, "elapsed_ms").getOrElse(0L)
    val reason = JSON.string(reply, "reason").map(r => " reason=" + r).getOrElse("")
    val nodes = JSON.array(reply, "nodes").getOrElse(Nil).flatMap(parse_theory_status)

    // Headline: state + elapsed + theories (first line is grep-friendly).
    Output.writeln(state + " " + el + "ms" + reason +
      (if (thys.nonEmpty) "  theories=" + thys.mkString(",") else ""))
    // Per-theory frame — only while running and there is node detail to show
    // (a finished/idle check has nothing in flight to draw).
    if (state == "running" && nodes.nonEmpty)
      render_progress_frame(nodes, bars).foreach(Output.writeln(_))
    val error = sub_object(reply, "error")
    // Retained first error: WHERE (theory + file:line) and WHY (message), so a
    // detached poll sees the failure without needing to have been subscribed.
    error.foreach { err =>
      val thy = JSON.string(err, "theory").getOrElse("?")
      val loc = JSON.string(err, "file") match {
        case Some(f) => f + JSON.int(err, "line").map(":" + _).getOrElse("")
        case None => thy
      }
      val msg = JSON.string(err, "message").getOrElse("(no message)")
      Output.writeln("error: " + loc)
      msg.linesIterator.foreach(l => Output.writeln("  " + l))
    }
    sub_object(reply, "timeout")
      .foreach(t => format_command_timeout(t).foreach(l => Output.writeln(l)))
    JSON.strings(reply, "unconsolidated").filter(_.nonEmpty).foreach { thys =>
      Output.writeln("note: accepted without PIDE consolidation (all commands terminated, " +
        "theory end reached): " + thys.mkString(", "))
    }
    JSON.strings(reply, "stalled_waiting").filter(_.nonEmpty).foreach { thys =>
      Output.writeln("stalled: no progress and nothing running; still waiting on: " +
        thys.mkString(", ") + ". This is NOT a verdict for these theories.")
    }
    // The REPL alternative, anchored at the command that FAILED. Not at a
    // command-timeout culprit: the watchdog cancels that command mid-eval, and
    // `repl-create` rejects a command whose eval never finished (ir.ML:
    // "is still being evaluated").
    error.flatMap(anchor_of)
      .foreach { case (file, at) => repl_hint(name, file, at).foreach(l => Output.writeln(l)) }
    sys.exit(0)
  }

  /** `ic2 check cancel`: request cancellation of the in-flight check. */
  def check_cancel(args: List[String]): Unit = {
    val name = name_opt("check cancel",
      "Abort the in-flight check (reason \"cancelled\"). No-op if none is running.", args)
    val reply = request(name, JSON.Object("op" -> "check_cancel"))
    JSON.string(reply, "event") match {
      case Some("check_cancel") =>
        Output.writeln(
          if (JSON.bool(reply, "cancelled").getOrElse(false)) "cancellation requested"
          else "no check running")
        sys.exit(0)
      case _ =>
        Output.error_message(JSON.string(reply, "message").getOrElse("check cancel failed"))
        sys.exit(3)
    }
  }

  /** `ic2 check attach`: stream the in-flight check's progress to completion
   *  for a human using an interactive terminal. Does not cancel on disconnect. */
  def check_attach(args: List[String]): Unit = {
    val (name, bars, long_running_secs) = name_bars_long_running_opt("check attach",
      "Stream the in-flight check's progress to completion for a human user.\n" +
      "  Requires an interactive terminal with normal terminal capabilities;\n" +
      "  use check status in automation or agentic workflows.", args)
    noninteractive_attach_marker.foreach { marker =>
      Output.error_message("check attach is disabled in non-interactive/agent environments (" +
        marker + " is set); use `isabelle ic2 check status -n " + name + "` for polling")
      sys.exit(2)
    }
    if (System.console() == null) {
      Output.error_message("check attach requires an interactive terminal; use " +
        "`isabelle ic2 check status -n " + name + "` for non-interactive polling")
      sys.exit(2)
    }
    val io = open_connection(resolve_socket(name))
    io.write(JSON.Object("op" -> "check_attach"))
    val ui: Progress_UI = new ANSI_UI(bars, long_running_secs = long_running_secs)
    var ok: Option[Boolean] = None; var reason = ""
    try { stream_check_events(io, ui, b => ok = Some(b), r => reason = r) }
    finally { ui.close(); try { io.close() } catch { case _: Throwable => } }
    ok match {
      case Some(true) => sys.exit(0)
      case Some(false) => if (reason.nonEmpty) Output.error_message("check failed: " + reason); sys.exit(1)
      case None => Output.error_message("check attach: no check in flight, or connection lost"); sys.exit(3)
    }
  }

  /** Print the check's status line from a check_status reply object. */
  private def print_job_status(j: JSON.T): Unit = {
    val st = JSON.string(j, "state").getOrElse("?")
    val thys = JSON.strings(j, "theories").getOrElse(Nil)
    val el = JSON.long(j, "elapsed_ms").getOrElse(0L)
    val reason = JSON.string(j, "reason").map(r => " reason=" + r).getOrElse("")
    Output.writeln(st + " " + el + "ms" + reason +
      (if (thys.nonEmpty) "  theories=" + thys.mkString(",") else ""))
  }

  private def parse_theory_status(t: JSON.T): Option[Theory_Status] =
    JSON.string(t, "theory").map { th =>
      val long_running =
        JSON.array(t, "long_running").getOrElse(Nil).flatMap { rc =>
          for {
            kw <- JSON.string(rc, "keyword")
            ln <- JSON.int(rc, "line")
          } yield {
            val elapsed =
              JSON.double(rc, "elapsed_s")
                .orElse(JSON.int(rc, "elapsed_s").map(_.toDouble))
                .orElse(JSON.long(rc, "elapsed_s").map(_.toDouble))
                .getOrElse(0.0)
            val preview = JSON.string(rc, "preview").getOrElse("")
            Running_Command(kw, ln, elapsed, preview)
          }
        }
      Theory_Status(
        theory = th,
        percentage = JSON.int(t, "percentage").getOrElse(0),
        unprocessed = JSON.int(t, "unprocessed").getOrElse(0),
        running = JSON.int(t, "running").getOrElse(0),
        finished = JSON.int(t, "finished").getOrElse(0),
        warned = JSON.int(t, "warned").getOrElse(0),
        failed = JSON.int(t, "failed").getOrElse(0),
        consolidated = JSON.bool(t, "consolidated").getOrElse(false),
        updated = JSON.long(t, "update_seq")
          .orElse(JSON.int(t, "update_seq").map(_.toLong)).getOrElse(0L),
        long_running = long_running)
    }


  /* ============================ query ============================= */

  private val QUERY_TOOLS: List[(String, String)] = List(
    "list-files"         -> "loaded theory nodes + each node's processing status",
    "processing-status"  -> "PIDE processing-status counts for a theory (FILE)",
    "document-info"      -> "whole-theory command/error/warning totals (FILE)",
    "diagnostics"        -> "errors or warnings, file or selection scope (FILE)",
    "sorry"              -> "sorry/oops positions with enclosing proof (FILE)",
    "entities"           -> "declared entities: lemma/definition/fun/... (FILE)",
    "proof-blocks"       -> "proof blocks with text and line ranges (FILE)",
    "spans"              -> "flat list of parsed command spans (FILE)",
    "command-info"       -> "command metadata/status/result at a selection (FILE)",
    "state-at"           -> "proof state (goal + context) at a selection (FILE)")

  /** CLI subtool name -> the wire/MCP tool name it maps to. `context-info` is a
    * silent alias for `state-at`; both route to `get_context_info` on the wire. */
  private val QUERY_TOOL_WIRE: Map[String, String] = Map(
    "list-files" -> "list_files",
    "processing-status" -> "get_processing_status",
    "document-info" -> "get_document_info",
    "diagnostics" -> "get_diagnostics",
    "sorry" -> "get_sorry_positions",
    "entities" -> "get_entities",
    "proof-blocks" -> "get_proof_blocks",
    "spans" -> "list_spans",
    "command-info" -> "get_command_info",
    "state-at" -> "get_context_info",
    "context-info" -> "get_context_info")

  private def query_usage(): Nothing = {
    val tools = QUERY_TOOLS.map { case (n, d) => f"    $n%-20s $d" }.mkString("\n")
    Output.writeln(
      "Usage: isabelle ic2 query SUBTOOL [FILE] [OPTIONS]\n\n" +
      "  Read-only diagnostic queries over the resident session (the CLI form of the\n" +
      "  MCP diagnostic tools). Most take a theory FILE (a loaded/checked node;\n" +
      "  partial paths are completed). Output is human-readable; use --json for the\n" +
      "  raw tool JSON.\n\n" +
      "  ***THE key subtool is `state-at`***: reports the proof state (goal,\n" +
      "  subgoal count, in-scope frees + constants) at a source location. Use\n" +
      "  after `check` to see what a proof step left unproved.\n\n" +
      "  Examples:\n" +
      "    isabelle ic2 query state-at Foo.thy --line 42\n" +
      "    isabelle ic2 query state-at Foo.thy --pattern 'apply simp'\n" +
      "    isabelle ic2 query list-files\n" +
      "    isabelle ic2 query sorry Foo.thy\n" +
      "    isabelle ic2 query diagnostics Foo.thy --severity warning\n" +
      "    isabelle ic2 query entities Foo.thy --json\n\n" +
      "  SUBTOOL:\n" + tools + "\n" +
      "    (context-info is a deprecated alias for state-at.)\n\n" +
      "  Options:\n" +
      "    -n NAME          server name (default: the sole running server)\n" +
      "    --json           print the raw tool JSON instead of formatted text\n" +
      "    --theory         (list-files) only theory nodes\n" +
      "    --non-theory     (list-files) only non-theory nodes\n" +
      "    --severity SEV   (diagnostics) 'error' (default) or 'warning'\n" +
      "    --scope SCOPE    (diagnostics) 'file' (default) or 'selection'\n" +
      "    --offset N       (selection) character offset\n" +
      "    --line N         (selection) 1-based source line; resolves to the\n" +
      "                     command that ends on or before this line\n" +
      "    --pattern P      (selection) unique text pattern\n" +
      "    --max N          (entities) max results (default 500)\n" +
      "    --min-chars N    (proof-blocks) minimum block length\n",
      stdout = true)
    sys.exit(2)
  }

  /** `ic2 query SUBTOOL [FILE] [OPTIONS]`: one-shot read-only diagnostic over the
   *  session. Builds a `{op:query, tool, ...}` request, then renders the
   *  result as human text (default) or raw JSON (--json). */
  def query(args: List[String]): Unit = {
    // Manual parse: a mix of long flags (Getopts is single-letter only) and a
    // positional SUBTOOL + optional FILE.
    var name: Option[String] = None
    var json = false
    val req = scala.collection.mutable.LinkedHashMap.empty[String, JSON.T]
    val positional = scala.collection.mutable.ListBuffer.empty[String]

    def need(rest: List[String], flag: String): (String, List[String]) =
      rest match {
        case v :: tl => (v, tl)
        case Nil => Output.error_message("query: " + flag + " needs a value"); query_usage()
      }
    def intArg(rest: List[String], flag: String, key: String): List[String] = {
      val (v, tl) = need(rest, flag)
      v.toIntOption match {
        case Some(n) => req(key) = n.toLong; tl
        case None => Output.error_message("query: " + flag + " expects an integer, got " + v); query_usage()
      }
    }

    @annotation.tailrec
    def loop(rest: List[String]): Unit = rest match {
      case Nil => ()
      case "-n" :: tl => val (v, t2) = need(tl, "-n"); name = Some(v); loop(t2)
      case ("help" | "-h" | "--help") :: _ => query_usage()
      case "--json" :: tl => json = true; loop(tl)
      case "--theory" :: tl => req("filter_theory") = true; loop(tl)
      case "--non-theory" :: tl => req("filter_theory") = false; loop(tl)
      case "--severity" :: tl => val (v, t2) = need(tl, "--severity"); req("severity") = v; loop(t2)
      case "--scope" :: tl => val (v, t2) = need(tl, "--scope"); req("scope") = v; loop(t2)
      case "--pattern" :: tl => val (v, t2) = need(tl, "--pattern"); req("pattern") = v; loop(t2)
      case "--offset" :: tl => loop(intArg(tl, "--offset", "offset"))
      case "--line" :: tl => loop(intArg(tl, "--line", "line"))
      case "--max" :: tl => loop(intArg(tl, "--max", "max_results"))
      case "--min-chars" :: tl => loop(intArg(tl, "--min-chars", "min_chars"))
      case "--include-ignored" :: tl => req("include_ignored") = true; loop(tl)
      case other :: tl =>
        if (other.startsWith("-")) { Output.error_message("query: unknown option " + other); query_usage() }
        positional += other; loop(tl)
    }
    loop(args)

    val subtool = positional.headOption.getOrElse { query_usage() }
    val wireTool = QUERY_TOOL_WIRE.getOrElse(subtool, {
      Output.error_message("query: unknown subtool '" + subtool + "'"); query_usage()
    })
    positional.drop(1).headOption.foreach(f => req("path") = f)
    // Every subtool except list-files needs a FILE.
    if (subtool != "list-files" && !req.contains("path")) {
      Output.error_message("query " + subtool + ": a FILE argument is required"); query_usage()
    }

    val reply = request(resolve_name(name), JSON.Object(("op" -> "query") :: ("tool" -> wireTool) :: req.toList: _*))
    JSON.string(reply, "event") match {
      case Some("query") =>
        val result = JSON.value(reply, "result").getOrElse(JSON.Object())
        if (json) qout(JSON.Format(result))
        else render_query(subtool, result)
        sys.exit(0)
      case _ =>
        Output.error_message(JSON.string(reply, "message").getOrElse("query failed: " + JSON.Format(reply)))
        sys.exit(3)
    }
  }

  /** Write a query-output line to stdout (command output a user pipes / a test
   *  reads), not stderr where Output.writeln defaults. */
  private def qout(line: String): Unit = Output.writeln(line, stdout = true)

  /** Human-readable rendering of each subtool's result map. Falls back to JSON
   *  for any field shape we don't special-case. */
  private def render_query(subtool: String, r: JSON.T): Unit = {
    def i(k: String): Long = JSON.long(r, k).getOrElse(0L)
    def s(k: String): String = JSON.string(r, k).getOrElse("")
    def b(k: String): Boolean = JSON.bool(r, k).getOrElse(false)
    def arr(k: String): List[JSON.T] = JSON.array(r, k).getOrElse(Nil)

    subtool match {
      case "list-files" =>
        qout(s"""${i("count")} node(s):""")
        for (f <- arr("files")) {
          val pct = JSON.int(f, "percentage").getOrElse(0)
          val flags =
            (if (JSON.bool(f, "consolidated").getOrElse(false)) "" else " (unconsolidated)") +
            (JSON.int(f, "failed").filter(_ > 0).map(n => s" $n failed").getOrElse(""))
          qout(f"  ${pct}%3d%%  ${JSON.string(f, "node").getOrElse("?")}%s$flags%s")
        }

      case "processing-status" =>
        qout(s("path") + ": " +
          (if (b("fully_processed")) "fully processed" else "processing") +
          f"  finished=${i("finished")} running=${i("running")} unprocessed=${i("unprocessed")} failed=${i("failed")}" +
          (if (b("consolidated")) "  consolidated" else ""))

      case "document-info" =>
        qout(s("path") + ":" +
          f"  commands=${i("total_commands")} finished=${i("finished")} unprocessed=${i("unprocessed")} failed=${i("failed")}" +
          f"  errors=${i("error_count")} warnings=${i("warning_count")}" +
          (if (b("fully_processed")) "  fully processed" else ""))

      case "diagnostics" =>
        val diags = arr("diagnostics")
        qout(s("severity") + " (" + s("scope") + "): " + diags.length + " found" +
          (if (diags.isEmpty) "" else ":"))
        for (d <- diags)
          qout("  " + s_of(d, "path", s("path")) + ":" + JSON.int(d, "line").getOrElse(0) +
            ": " + one_line(JSON.string(d, "message").getOrElse("")))

      case "sorry" =>
        val ps = arr("positions")
        qout(s"""${ps.length} sorry/oops in ${s("path")}""" + (if (ps.isEmpty) "" else ":"))
        for (p <- ps)
          qout(f"  line ${JSON.int(p, "line").getOrElse(0)}%-5d ${JSON.string(p, "keyword").getOrElse("?")}%s  in ${JSON.string(p, "in_proof").getOrElse("?")}%s")

      case "entities" =>
        val es = arr("entities")
        qout(s"""${i("total_entities")} entit(ies)""" +
          (if (b("truncated")) s""" (showing ${i("returned_entities")})""" else "") +
          (if (es.isEmpty) "" else ":"))
        for (e <- es)
          qout(f"  line ${JSON.int(e, "line").getOrElse(0)}%-5d ${JSON.string(e, "keyword").getOrElse("?")}%-12s ${JSON.string(e, "name").getOrElse("?")}%s")

      case "proof-blocks" =>
        val bs = arr("blocks")
        qout(s"""${bs.length} proof block(s) in ${s("path")}""" + (if (bs.isEmpty) "" else ":"))
        for (blk <- bs)
          qout(f"  lines ${JSON.int(blk, "start_line").getOrElse(0)}-${JSON.int(blk, "end_line").getOrElse(0)}" +
            f" (${JSON.int(blk, "command_count").getOrElse(0)} cmds${if (JSON.bool(blk, "is_apply_style").getOrElse(false)) ", apply-style" else ""}): " +
            one_line(JSON.string(blk, "proof_text").getOrElse("")))

      case "spans" =>
        val ss = arr("spans")
        qout(s"""${ss.length} span(s) in ${s("path")}""" + (if (ss.isEmpty) "" else ":"))
        for (sp <- ss) {
          val kw = JSON.string(sp, "keyword").getOrElse("?")
          val kind = JSON.string(sp, "kind").getOrElse("command")
          val ln = JSON.int(sp, "line").getOrElse(0)
          val start = JSON.int(sp, "start_offset").getOrElse(0)
          val stop = JSON.int(sp, "end_offset").getOrElse(0)
          val marker = if (kind == "ignored") "  (ignored)" else ""
          qout(f"  line $ln%-5d [$start%d..$stop%d] $kw%s$marker%s  ${one_line(JSON.string(sp, "source").getOrElse(""))}%s")
        }

      case "command-info" =>
        qout(JSON.string(r, "keyword").getOrElse("?") + " [" +
          JSON.value(r, "status").flatMap(st => JSON.string(st, "summary")).getOrElse("?") + "]  " +
          one_line(s("source")))
        val txt = s("results_text")
        if (txt.nonEmpty) { qout("  ---"); txt.linesIterator.foreach(l => qout("  " + l)) }

      case "state-at" | "context-info" =>
        qout(JSON.value(r, "command").flatMap(c => JSON.string(c, "keyword")).getOrElse("?") +
          "  in_proof_context=" + b("in_proof_context") + "  has_goal=" + b("has_goal"))
        JSON.value(r, "goal").foreach { g =>
          val gt = JSON.string(g, "goal_text").getOrElse("")
          if (gt.nonEmpty) { qout("  ---"); gt.linesIterator.foreach(l => qout("  " + l)) }
        }

      case _ => qout(JSON.Format(r))
    }
  }

  private def s_of(j: JSON.T, key: String, fallback: String): String =
    JSON.string(j, key).getOrElse(fallback)
  /** Collapse a multi-line snippet to a single trimmed line for list output. */
  private def one_line(text: String): String = {
    val t = text.linesIterator.map(_.trim).filter(_.nonEmpty).mkString(" ")
    if (t.length > 100) t.take(97) + "..." else t
  }


  /* ========================= repl-create ========================== */

  /** `ic2 repl-create FILE:LINE NAME`: create an interactive I/R REPL named NAME
   *  from a source location — the command spanning LINE (1-based) of theory
   *  FILE, in the resident session. The daemon does the resolution (it has the
   *  session + the I/R client); the bare `repl.py cli` cannot, so this is the
   *  way to start a REPL at a `.thy` position. Prints the REPL's initial state
   *  AND the exact `repl.py cli` commands to drive it. FILE must be a loaded
   *  node — check it first. This is the entry point for working ON a proof:
   *  anything iterative belongs here, and only the finished proof goes back into
   *  the .thy for a single confirming `check`. */
  def repl_create(args: List[String]): Unit = {
    def usage(): Nothing = {
      Output.writeln(
        "Usage: isabelle ic2 repl-create FILE:LINE NAME [-n SERVER]\n\n" +
        "  Create an interactive I/R REPL named NAME at a source location: the\n" +
        "  command on LINE (1-based) of the theory FILE (a loaded/checked node).\n" +
        "  Prints the REPL's initial state and the `repl.py cli` commands to\n" +
        "  drive it (step/state/text/...).\n\n" +
        "  Use this to work on a proof: a step is one prover round-trip and returns\n" +
        "  the new goal state. Iterate here, then `check` the file once to confirm.\n\n" +
        "  -n SERVER   server name (default: the sole running server)\n", stdout = true)
      sys.exit(2)
    }
    // Pull `-n SERVER` from anywhere (so trailing `-n` works — Isabelle's
    // Getopts would stop at the first positional and leave it in `rest`); the
    // two remaining positionals are FILE:LINE and NAME.
    var name: Option[String] = None
    val pos = scala.collection.mutable.ListBuffer.empty[String]
    @annotation.tailrec
    def split(as: List[String]): Unit = as match {
      case Nil => ()
      case "-n" :: v :: tl => name = Some(v); split(tl)
      case ("help" | "-h" | "--help") :: _ => usage()
      case a :: tl => pos += a; split(tl)
    }
    split(args)
    val (loc, repl_name) = pos.toList match {
      case loc :: repl_name :: Nil => (loc, repl_name)
      case _ => usage()
    }
    // Split FILE:LINE on the LAST colon, so absolute Windows-ish or odd paths
    // still work; LINE must be a positive integer.
    val i = loc.lastIndexOf(':')
    if (i <= 0 || i == loc.length - 1) {
      Output.error_message("repl-create: location must be FILE:LINE, got " + quote(loc)); sys.exit(2)
    }
    val file = loc.substring(0, i)
    val line = loc.substring(i + 1).toIntOption.filter(_ > 0).getOrElse {
      Output.error_message("repl-create: LINE must be a positive integer, got " + quote(loc.substring(i + 1)))
      sys.exit(2)
    }
    val reply = request(resolve_name(name), JSON.Object(
      "op" -> "repl", "file" -> file, "line" -> line, "name" -> repl_name))
    JSON.string(reply, "event") match {
      case Some("repl") =>
        qout(JSON.string(reply, "result").getOrElse(""))
        // The driving schema: exact `repl.py cli` command lines for THIS repl,
        // so an agent can act with no further lookup.
        JSON.string(reply, "drive").foreach(d => { qout(""); qout(d) })
        sys.exit(0)
      case _ =>
        Output.error_message(JSON.string(reply, "message").getOrElse("repl-create failed: " + JSON.Format(reply)))
        sys.exit(3)
    }
  }


  /* ============================ status ============================= */

  private val status_usage_text: String = """
Usage: isabelle ic2 server status [OPTIONS]

  Options are:
    -n NAME      report only the named server (exit 3 if unreachable)
    --full       also list every loaded document node with its processing %
                 and error count, followed by the errors themselves

  Without -n, survey every server with a socket in the discovery directory,
  pinging each for its status (one line per server). With --full and no -n, the
  sole running server is used.
"""

  def status(args: List[String]): Unit = {
    if (wants_help(args)) { Output.writeln(status_usage_text, stdout = true); sys.exit(2) }
    var name: Option[String] = None
    val full = args.contains("--full")
    val getopts = Getopts(status_usage_text,
      "n:" -> (a => name = Some(a)))
    val rest = getopts(args.filterNot(_ == "--full"))
    if (rest.nonEmpty) getopts.usage()

    if (full) status_one(resolve_name(name), full = true)
    else name match {
      case Some(n) => status_one(n)
      case None => status_all()
    }
  }

  /** A single named server: print its status or exit 3 if unreachable. With
   *  `full`, also print the full document-node list (per-node % + error counts)
   *  and the errors themselves — via follow-up `query` ops (needs a ready
   *  session; on a still-building server the node list is simply skipped). */
  private def status_one(name: String, full: Boolean = false): Unit =
    Daemon.ping_status(name) match {
      case Some(st) =>
        Output.writeln(format_status(name, st))
        Output.writeln(format_options(st))
        Output.writeln(format_where(st))
        Output.writeln(format_ir(st))
        if (full) print_full_nodes(name, st)
        sys.exit(0)
      case None =>
        if (Endpoint.exists(name))
          Output.error_message(name + ": socket present but not responding (stale node?)")
        else
          Output.error_message("no server named " + quote(name) +
            " (looked in " + Endpoint.dir.expand.implode + ")")
        sys.exit(3)
    }

  /** The `--full` body: list every loaded document node with its processing %,
   *  a bar, and error/warning counts; then, for nodes that have errors, the
   *  errors themselves (file:line + message). Fetched from the daemon via the
   *  same `query` ops the diagnostic CLI uses (list_files + get_diagnostics), so
   *  it reflects the live session. Skipped with a note if the server isn't ready
   *  yet (no session to enumerate). */
  private def print_full_nodes(name: String, st: JSON.T): Unit = {
    val state = JSON.string(st, "state").getOrElse("ready")
    if (state != "ready") {
      Output.writeln("    (node list unavailable: server is " + state + ")")
      return
    }
    val lf = request(name, JSON.Object("op" -> "query", "tool" -> "list_files"))
    if (!JSON.string(lf, "event").contains("query")) {
      Output.writeln("    (could not list nodes: " +
        JSON.string(lf, "message").getOrElse("query failed") + ")")
      return
    }
    val result = JSON.value(lf, "result").getOrElse(JSON.Object())
    val files = JSON.array(result, "files").getOrElse(Nil)
    if (files.isEmpty) { Output.writeln("  no document nodes loaded"); return }

    // Column-aligned node table: name, bar, %, and finished/failed/warned
    // tallies. `unprocessed` is carried too (as tuple position 8) so the
    // heap-node filter below can distinguish active document nodes from fully
    // heap-resident nodes (nothing tracked).
    val allRows = files.map { f =>
      (JSON.string(f, "theory").orElse(JSON.string(f, "node")).getOrElse("?"),
       JSON.int(f, "percentage").getOrElse(0),
       JSON.int(f, "finished").getOrElse(0),
       JSON.int(f, "failed").getOrElse(0),
       JSON.int(f, "warned").getOrElse(0),
       JSON.bool(f, "consolidated").getOrElse(false),
       JSON.string(f, "node").getOrElse(""),
       JSON.int(f, "unprocessed").getOrElse(0))
    }
    // Omit heap/library nodes: those already resident in the prebuilt heap
    // show up in the document graph but have no PIDE commands tracked in this
    // session — every counter is zero AND `unprocessed == 0` (nothing to do).
    val rows = allRows.filterNot { case (_, pct, fin, failed, warned, cons, _, unproc) =>
      pct == 0 && fin == 0 && failed == 0 && warned == 0 && !cons && unproc == 0
    }
    val omitted = allRows.length - rows.length
    if (rows.isEmpty) {
      Output.writeln("  no active document nodes" +
        (if (omitted > 0) " (" + omitted + " heap node(s) omitted)" else ""))
      return
    }
    val total = rows.length
    val done = rows.count(_._6)
    val errNodes = rows.filter(_._4 > 0)
    Output.writeln("  " + total + " active node(s), " + done + " consolidated" +
      (if (errNodes.nonEmpty) ", " + errNodes.size + " with errors" else "") +
      (if (omitted > 0) " (" + omitted + " heap node(s) omitted)" else ""))
    val name_w = (term_width - 46).max(20).min(70)
    for ((thy, pct, fin, failed, warned, _, _, unproc) <- rows) {
      val _ = fin
      val nm = if (thy.length > name_w) "..." + thy.substring(thy.length - name_w + 3)
               else thy.padTo(name_w, ' ')
      // Parse-only nodes (0% but with commands still to process) show a
      // `parsed` flag so `--full` distinguishes them from a heap-resident
      // node (which the filter already omits) and from an in-flight check.
      val parseOnly = pct == 0 && failed == 0 && warned == 0 && unproc > 0
      val flags =
        (if (failed > 0) f"  ${failed}%d err" else "") +
        (if (warned > 0) f"  ${warned}%d warn" else "") +
        (if (parseOnly)  "  parsed"           else "")
      Output.writeln(f"  $nm ${progress_bar(pct)} $pct%3d%%$flags")
    }

    // Errors section: for each node with failures, fetch and print its errors.
    if (errNodes.nonEmpty) {
      Output.writeln("")
      Output.writeln("  errors:")
      for ((thy, _, _, _, _, _, node, _) <- errNodes) {
        val dg = request(name, JSON.Object("op" -> "query", "tool" -> "get_diagnostics",
          "path" -> node, "severity" -> "error", "scope" -> "file"))
        val res = JSON.value(dg, "result").getOrElse(JSON.Object())
        val items = JSON.array(res, "diagnostics").getOrElse(JSON.array(res, "messages").getOrElse(Nil))
        if (items.isEmpty) Output.writeln("    " + thy + ": (error reported, no message detail)")
        else for (d <- items) {
          val ln = JSON.int(d, "line").map(":" + _).getOrElse("")
          val msg = JSON.string(d, "message").getOrElse("").trim.replace("\n", "\n        ")
          Output.writeln("    " + thy + ln + "  " + msg)
        }
      }
    }
  }

  /** Every server with a socket node: ping each (summary line + where line +
   *  I/R line). Live servers are ordered by most-recent activity first (so a
   *  stale server sinks to the bottom of the list, where its `last=…` age is
   *  the reason it's there); stale-socket entries come after them, in name
   *  order. Informational — always exits 0. */
  private def status_all(): Unit = {
    val names = Endpoint.list_names()
    if (names.isEmpty) {
      Output.writeln("no ic2 servers (looked in " + Endpoint.dir.expand.implode + ")")
      sys.exit(0)
    }
    val pinged = names.map(n => n -> Daemon.ping_status(n))
    val live: List[(String, JSON.T)] =
      pinged.collect { case (n, Some(st)) => (n, st) }
    val stale: List[String] = pinged.collect { case (n, None) => n }
    // Most-recently-active first; ties (and servers that never reported the
    // field) fall back to name order so the display is stable.
    val ordered = live.sortBy { case (n, st) =>
      (-JSON.long(st, "last_activity_ms").getOrElse(0L), n)
    }
    for ((n, st) <- ordered) {
      Output.writeln(format_status(n, st))
      Output.writeln(format_where(st))
      Output.writeln(format_ir(st))
    }
    for (n <- stale) Output.writeln(n + ": stale socket (no server listening)")
    sys.exit(0)
  }

  /** One-line status summary. Shared with the daemon's --daemon readiness
   *  message, so keep it compact and self-contained. */
  def format_status(name: String, st: JSON.T): String = {
    val session = JSON.string(st, "session").getOrElse("?")
    val pid = JSON.long(st, "pid").getOrElse(0L)
    val up = JSON.long(st, "uptime_s").getOrElse(0L)
    val busy = JSON.bool(st, "busy").getOrElse(false)
    val cif = JSON.int(st, "checks_in_flight").getOrElse(0)
    val conns = JSON.long(st, "connections").getOrElse(0L)
    // A server that isn't yet "ready" is still coming up (heap build / session
    // load) or failed: report the phase + a one-line build readout instead of
    // the idle/busy activity, so a client polling during a cold build sees it.
    // The phase is emitted as `state=…` first thing after the name, so a
    // reader scanning for readiness never has to hunt for it.
    val state = JSON.string(st, "state").getOrElse("ready")
    val activity =
      if (state != "ready") "STARTING UP" + format_build(st)
      else if (busy) "busy(" + cif + " check" + (if (cif == 1) "" else "s") + ")"
      else "idle"
    name + ": state=" + state + " session=" + session + " pid=" + pid +
      " up=" + up + "s " + activity + " conns=" + conns
  }

  /** The compact build readout appended while a server is not yet ready: the
   *  session/theory currently loading and the last build line, e.g.
   *  "(MRS: Registers, last='Building MRS ...', 12s)". Empty if absent. */
  private def format_build(st: JSON.T): String =
    JSON.value(st, "build") match {
      case Some(b) =>
        val sess = JSON.string(b, "session").map("" + _).getOrElse("")
        val thy = JSON.string(b, "theory").map(": " + _).getOrElse("")
        val last = JSON.string(b, "last_message").map(m => " last='" + m + "'").getOrElse("")
        val el = JSON.long(b, "elapsed_s").map(s => " " + s + "s").getOrElse("")
        val reason = JSON.string(b, "reason").map(r => " reason=" + r).getOrElse("")
        val head = (sess + thy).trim
        "(" + (if (head.nonEmpty) head + "," else "") + last + reason + el + ")"
      case None => ""
    }

  /** Second status line: the options the server was started with. */
  private def format_options(st: JSON.T): String = {
    val o = JSON.value(st, "options").getOrElse(JSON.Object())
    val logic = JSON.string(o, "logic").getOrElse("?")
    val dirs = JSON.strings(o, "dirs").getOrElse(Nil)
    val incl = JSON.strings(o, "include_sessions").getOrElse(Nil)
    val opts = JSON.strings(o, "options").getOrElse(Nil)
    val no_build = JSON.bool(o, "no_build").getOrElse(false)
    val no_iq = !JSON.bool(o, "load_iq").getOrElse(true)
    val parts =
      List("logic=" + logic) :::
      (if (dirs.nonEmpty) List("dirs=" + dirs.mkString(",")) else Nil) :::
      (if (incl.nonEmpty) List("include=" + incl.mkString(",")) else Nil) :::
      (if (opts.nonEmpty) List("-o " + opts.mkString(" -o ")) else Nil) :::
      (if (no_build) List("no_build") else Nil) :::
      (if (no_iq) List("no_iq") else Nil)
    "    started with: " + parts.mkString("  ")
  }

  /** Third status line: where + when the server was started, and when it last
   *  saw a real (non-status/shutdown) client op. Two absolute timestamps plus
   *  a relative age on `last` so a stale server is easy to spot at a glance.
   *  Older servers may not report the three fields — each falls back to a "?"
   *  or is elided so nothing crashes on a mixed-version fleet. */
  private def format_where(st: JSON.T): String = {
    val cwd = JSON.string(st, "cwd").getOrElse("?")
    val started = JSON.long(st, "started_ms").map(format_wall).getOrElse("?")
    val last_at = JSON.long(st, "last_activity_ms").map(format_wall).getOrElse("?")
    val last_ago =
      JSON.long(st, "last_activity_ms")
        .map(t => " (" + format_age(System.currentTimeMillis() - t) + " ago)")
        .getOrElse("")
    "    cwd=" + cwd + "  started=" + started + "  last=" + last_at + last_ago
  }

  /** Render an epoch-ms as `YYYY-MM-DD HH:mm:ss` in the local timezone, so the
   *  timestamp reads at a glance without a mental math round-trip through UTC. */
  private def format_wall(ms: Long): String = {
    val zdt = java.time.Instant.ofEpochMilli(ms)
      .atZone(java.time.ZoneId.systemDefault)
    zdt.format(java.time.format.DateTimeFormatter.ofPattern("yyyy-MM-dd HH:mm:ss"))
  }

  /** A short human age for a millisecond delta: `5s` / `3m12s` / `2h05m` /
   *  `4d03h`, sized to the largest unit that keeps two significant components.
   *  Negative / zero deltas render as `0s`. */
  private def format_age(delta_ms: Long): String = {
    val s = (delta_ms.max(0L)) / 1000
    if (s < 60) s + "s"
    else if (s < 3600) f"${s / 60}%dm${s % 60}%02ds"
    else if (s < 86400) f"${s / 3600}%dh${(s % 3600) / 60}%02dm"
    else f"${s / 86400}%dd${(s % 86400) / 3600}%02dh"
  }

  /** I/R status lines, if I/R was brought up: the client-facing repl.py port/token
   *  (raw I/R wire protocol) and, when present, the MCP server port/token (the
   *  repl_* tools). The in-prover ML_Repl is intentionally not advertised —
   *  clients go through the bridge / MCP. "no I/R" when --no-iq was given or
   *  bring-up didn't succeed. */
  private def format_ir(st: JSON.T): String =
    JSON.value(st, "ir") match {
      case Some(ir) =>
        val rp = JSON.int(ir, "repl_port").getOrElse(0)
        val rt = JSON.string(ir, "repl_token").map(" token=" + _).getOrElse("")
        val replLine = "    I/R repl.py: port=" + rp + rt + "  (raw I/R protocol)"
        val mcpLine =
          JSON.int(ir, "mcp_port") match {
            case Some(mp) =>
              val mt = JSON.string(ir, "mcp_token").map(" token=" + _).getOrElse("")
              "\n    I/R MCP:     port=" + mp + mt + "  (connect MCP repl_* here)"
            case None => ""
          }
        // The ready-to-paste one-shot client command (token shown inline here,
        // since `ic2 server status` is the sanctioned place tokens surface).
        val cliLine =
          JSON.string(ir, "repl_cli").map(c => "\n    I/R cli:     " + c).getOrElse("")
        replLine + mcpLine + cliLine
      case None => "    no I/R"
    }


  /* ============================= stop ============================== */

  private val stop_usage_text: String = """
Usage: isabelle ic2 server stop [OPTIONS]

  Options are:
    -n NAME      server name (default: the sole running server)
    --all        stop every running server

  Shut a server down (sends the `shutdown` op and waits for the connection to
  close). With no -n and a single server running, that server is stopped; with
  --all, every server is stopped.
"""

  def stop(args: List[String]): Unit = {
    if (wants_help(args)) { Output.writeln(stop_usage_text, stdout = true); sys.exit(2) }
    var name: Option[String] = None
    // --all is a long option (Getopts is single-letter only): strip it first.
    val all = args.contains("--all")
    val getopts = Getopts(stop_usage_text,
      "n:" -> (a => name = Some(a)))
    val rest = getopts(args.filterNot(_ == "--all"))
    if (rest.nonEmpty) getopts.usage()

    if (all) {
      if (name.isDefined) { Output.error_message("server stop: -n and --all are mutually exclusive"); sys.exit(2) }
      stop_all()
    } else stop_one(resolve_name(name))
  }

  /** Send `shutdown` to one server and wait for the connection to close;
   *  exit 3 if it can't be reached. For the single-target `stop`. */
  private def stop_one(name: String): Unit = {
    val io = open_connection(resolve_socket(name))
    try { drain_shutdown(io); Output.writeln("server " + quote(name) + " shut down") }
    finally io.close()
  }

  /** Write `shutdown` and read until the connection closes. */
  private def drain_shutdown(io: JSON_IO): Unit = {
    io.write(JSON.Object("op" -> "shutdown"))
    var done = false
    while (!done) io.read() match { case None => done = true; case Some(_) => }
  }

  /** `server stop --all`: stop every discovered server, best-effort — a server
   *  that can't be reached (e.g. a stale socket node) is reported and its node
   *  reclaimed, without aborting the rest. Exit 0 if all handled cleanly, 1 if
   *  any genuinely failed; a plain note (exit 0) when there were none. */
  private def stop_all(): Unit = {
    val names = Endpoint.list_names()
    if (names.isEmpty) {
      Output.writeln("no ic2 servers to stop (looked in " + Endpoint.dir.expand.implode + ")")
      sys.exit(0)
    }
    var failures = 0
    for (n <- names) {
      try_open(resolve_socket_quiet(n)) match {
        case Some((io, _)) =>
          try { drain_shutdown(io); Output.writeln("server " + quote(n) + " shut down") }
          catch { case _: Throwable => failures += 1; Output.error_message(n + ": failed to stop") }
          finally io.close()
        case None =>
          // No listener: a stale node. Reclaim it so it stops showing up.
          Output.writeln(n + ": not running (reclaiming stale socket)")
          Endpoint.remove(n)
      }
    }
    sys.exit(if (failures == 0) 0 else 1)
  }

  /** Socket path for `name` without the exit-on-missing behavior of
   *  `resolve_socket` — for `stop --all`, which iterates known names. */
  private def resolve_socket_quiet(name: String): Path = Endpoint.socket(name)


  /* ---- server attach (follow the console log) ---- */

  private val server_attach_usage_text: String = """
Usage: isabelle ic2 server attach [OPTIONS]

  Options are:
    -n NAME      server name (default: the sole running server)
    -c N         print the last N lines of existing log for context before
                 streaming (default: 40); -c 0 shows only new output
    --from-start replay the whole current log first, then stream

  Follow a backgrounded server's console log — the same output you would see
  had you run `server start` in the foreground, INCLUDING heap-build progress.
  Streams until the server shuts down (its socket disappears) or Ctrl-C.

  Reads $ISABELLE_HOME_USER/ic2/<name>.log; if the server was started with
  -L FILE, that is where its output went, so pass the same path via -L here.
"""

  /** `ic2 server attach`: tail -f the daemon's console log, so a backgrounded
   *  server's output (build progress and all) can be watched as if it ran in the
   *  foreground. Purely a log follower — no socket op — so it works in every
   *  phase, including during the heap build. Stops when the server's socket
   *  disappears (shutdown) or on Ctrl-C/EOF. */
  def server_attach(args: List[String]): Unit = {
    if (wants_help(args)) { Output.writeln(server_attach_usage_text, stdout = true); sys.exit(2) }
    var name: Option[String] = None
    var context = 40
    var from_start = false
    val plain = args.filterNot(a => a == "--from-start")
    from_start = args.contains("--from-start")
    val getopts = Getopts(server_attach_usage_text,
      "n:" -> (a => name = Some(a)),
      "L:" -> (a => log_override = Some(Path.explode(a))),
      "c:" -> (a => context = Value.Int.parse(a)))
    val rest = getopts(plain)
    if (rest.nonEmpty) getopts.usage()

    val server = resolve_name(name)
    val log = log_override.getOrElse(Endpoint.log_file(server))
    val jlog = Paths.get(log.expand.implode)

    // A server must exist (running or coming up) for attach to mean anything;
    // if neither socket nor log is present, there is nothing to follow.
    if (!Endpoint.exists(server) && !java.nio.file.Files.exists(jlog)) {
      Output.error_message("no server named " + quote(server) +
        " (no socket or log in " + Endpoint.dir.expand.implode + ")")
      sys.exit(3)
    }

    Output.writeln("attaching to " + quote(server) + " — following " +
      log.expand.implode + " (Ctrl-C to detach; the server keeps running)")
    follow_log(server, jlog, context, from_start)
  }

  /** A -L override for `server attach` (the server's log path if it was started
   *  with -L). Module-level rather than threaded through, mirroring how the
   *  other subcommands keep their parse simple. */
  private var log_override: Option[Path] = None

  /** Tail `jlog`, printing appended bytes as they arrive. Prints `context`
   *  trailing lines (or the whole file if `from_start`) before streaming. Exits
   *  when the server's socket node disappears (shutdown) or the process is
   *  interrupted. Waits for the file to appear if the server just launched. */
  private def follow_log(
    name: String, jlog: java.nio.file.Path, context: Int, from_start: Boolean
  ): Unit = {
    import java.io.RandomAccessFile
    // Wait briefly for the log to exist (server may have just launched).
    var waited = 0
    while (!java.nio.file.Files.exists(jlog) && waited < 20 && Endpoint.exists(name)) {
      Time.seconds(0.25).sleep(); waited += 1
    }
    if (!java.nio.file.Files.exists(jlog)) {
      Output.error_message("log file not found: " + jlog.toString); sys.exit(3)
    }

    val raf = new RandomAccessFile(jlog.toFile, "r")
    try {
      // Starting offset: whole file (from_start), else `context` lines back from
      // the end (0 -> only new output). We scan backwards for line starts.
      val len = raf.length()
      val start =
        if (from_start) 0L
        else if (context <= 0) len
        else {
          var pos = len
          var newlines = 0
          val buf = new Array[Byte](1)
          while (pos > 0 && newlines <= context) {
            pos -= 1
            raf.seek(pos)
            if (raf.read(buf) == 1 && buf(0) == '\n') newlines += 1
          }
          if (pos > 0) pos + 1 else 0L
        }
      raf.seek(start)

      val chunk = new Array[Byte](8192)
      var running = true
      // Detach cleanly on Ctrl-C (the server is unaffected — this only follows).
      val hook = new Thread((() => { running = false }): Runnable, "ic2-attach-detach")
      Runtime.getRuntime.addShutdownHook(hook)

      var missing_socket_ticks = 0
      while (running) {
        val n = raf.read(chunk)
        if (n > 0) System.out.write(chunk, 0, n)
        else {
          System.out.flush()
          // No new data: stop once the server's socket is gone (shutdown). Give
          // it a couple of ticks so we drain the final lines written at exit.
          if (!Endpoint.exists(name)) {
            missing_socket_ticks += 1
            if (missing_socket_ticks >= 2) running = false
          } else missing_socket_ticks = 0
          if (running) Time.seconds(0.3).sleep()
        }
      }
      System.out.flush()
      try { Runtime.getRuntime.removeShutdownHook(hook) } catch { case _: Throwable => }
      if (!Endpoint.exists(name)) Output.writeln("\n[server " + quote(name) + " stopped]")
    } finally raf.close()
  }


  /* ---- progress UI ---- */

  /** A single running command reported alongside its theory in a progress
    *  event. Rendered indented under that theory's bar when its `elapsed_s`
    *  clears the live UI threshold. `preview` is a single-line
    *  trimmed excerpt of the command source (empty when the daemon couldn't
    *  produce one, e.g. batch/pro-forma theory nodes), used to disambiguate
    *  otherwise-identical entries (two `by (…)` proofs on different lines). */
  case class Running_Command(
    keyword: String, line: Int, elapsed_s: Double, preview: String = "")

  case class Theory_Status(
    theory: String,
    percentage: Int,
    unprocessed: Int,
    running: Int,
    finished: Int,
    warned: Int,
    failed: Int,
    consolidated: Boolean,
    /** Server-side monotonic "last updated" stamp (0 if the server didn't
      * report one). The display sorts shown theories by this so it tracks
      * where the check is actively working. */
    updated: Long = 0L,
    long_running: List[Running_Command] = Nil
  ) {
    /** "Done" for display purposes: every command has completed, so the
      * server-side finished-based percentage reached 100 (see
      * SessionTools.progressPercentage). A theory merely pending
      * consolidation is already 100 here, so it drops from the in-flight
      * list rather than lingering at 99%. */
    def done: Boolean = percentage >= 100
  }

  trait Progress_UI {
    def started(theories: List[String]): Unit
    def progress(nodes: List[Theory_Status]): Unit
    def error(theory: String, file: String, line: Int, msg: String): Unit
    def server_error(msg: String): Unit
    def note(msg: String): Unit
    def close(): Unit
  }

  /** Terminal width from $COLUMNS, default 100. Shared by the live UI and the
   *  one-shot `check status` frame so they lay out identically. */
  private def term_width: Int = {
    val s = Isabelle_System.getenv("COLUMNS")
    if (s.nonEmpty) try Integer.parseInt(s) catch { case _: NumberFormatException => 100 }
    else 100
  }

  /** A 20-cell progress bar for a percentage. */
  private def progress_bar(percent: Int, w: Int = 20): String = {
    val p = percent.max(0).min(100)
    val filled = (p * w + 50) / 100
    "[" + ("█" * filled) + ("░" * (w - filled)) + "]"
  }

  /** Long-running commands under a bar, one indented line each. Format:
   *      "      by (line 42)  12.3s   by (spin 30; simp)"
   *  where the trailing text is a single-line source preview (when available)
   *  so two similarly-named commands on different lines are readable at a
   *  glance. Filtered by threshold; sorted longest-elapsed first; `<= 0`
   *  disables. Empty result if no command clears the threshold. */
  private def render_long_running(
    long_running: List[Running_Command], threshold_secs: Double
  ): List[String] = {
    if (threshold_secs <= 0) Nil
    else long_running.filter(_.elapsed_s >= threshold_secs)
      .sortBy(-_.elapsed_s)
      .map { rc =>
        val head = f"      ${rc.keyword}%s (line ${rc.line}%d)  ${rc.elapsed_s}%.1fs"
        if (rc.preview.isEmpty) head else head + "   " + rc.preview
      }
  }

  /** Render a check's per-theory status as a static frame: a summary header
   *  followed by one bar line per in-flight (not-yet-consolidated) theory,
   *  each optionally followed by an indented list of commands running longer
   *  than `long_running_secs`. This is the SAME layout the live ANSI_UI
   *  repaints, so `ic2 check status` prints exactly one frame of what
   *  `ic2 check attach` shows continuously. `max_rows` bounds the bar lines
   *  (with a "+N more" tail); pass all nodes. */
  def render_progress_frame(
    nodes: List[Theory_Status], max_rows: Int,
    long_running_secs: Double = DEFAULT_LONG_RUNNING_SECS
  ): List[String] = {
    val finished = nodes.count(_.done)
    val total = nodes.length
    val total_running = nodes.map(_.running).sum
    val total_unproc = nodes.map(_.unprocessed).sum
    val total_failed = nodes.map(_.failed).sum
    val awaiting = nodes.filter(n => n.done && !n.consolidated)

    val header =
      f"  $finished%d/$total%d done   running=$total_running%d   unprocessed=$total_unproc%d" +
      (if (total_failed > 0) f"   FAILED=$total_failed%d" else "") +
      (if (awaiting.nonEmpty) f"   awaiting_consolidation=${awaiting.length}%d" else "")

    // In-flight theories, most-recently-updated first (alphabetical tiebreak
    // among same-tick updates), bounded to max_rows. This is a one-shot frame
    // with no cross-tick state, so it can't do the live UI's sticky ordering —
    // it just shows the current last-updated bucket. A theory that is done but
    // still awaiting consolidation is listed too: the check cannot finish
    // without it, so hiding it makes a waiting check look finished.
    val active =
      nodes.filter(n => !n.done || !n.consolidated).sortBy(n => (-n.updated, n.theory))
    val shown = active.take(max_rows)
    val name_w = (term_width - 50).max(20).min(60)
    val rows = shown.flatMap { n =>
      val name1 =
        if (n.theory.length > name_w) "..." + n.theory.substring(n.theory.length - name_w + 3)
        else n.theory.padTo(name_w, ' ')
      val running = if (n.running > 0) f"  ${n.running}%d running" else ""
      val waiting = if (n.done && !n.consolidated) "  awaiting consolidation" else ""
      val bar = f"  $name1 ${progress_bar(n.percentage)} ${n.percentage}%3d%%$running$waiting"
      bar :: render_long_running(n.long_running, long_running_secs)
    }
    val more = if (active.size > shown.size) List(s"  ... +${active.size - shown.size} more in flight") else Nil
    header :: rows ::: more
  }

  /** ANSI live UI: shows the N in-flight theories the check most recently
   *  worked on, repainted in place. Consolidated theories drop off the list but
   *  are still counted in the header. Under each theory's bar, commands running
   *  longer than `long_running_secs` are listed indented, longest elapsed first.
   *
   *  The shown set is kept STABLE across ticks to avoid flicker: the bucket of
   *  the N most-recently-updated in-flight theories is computed each tick, but
   *  their on-screen order is preserved — survivors keep their previous slots,
   *  theories that fell out of the bucket are removed, and freshly-entering
   *  theories are added at the top. So a run touching a steady set of <N
   *  theories does not reshuffle them every tick (see `stable_order`). */
  class ANSI_UI(
    max_active: Int,
    out: PrintStream = System.out,
    long_running_secs: Double = DEFAULT_LONG_RUNNING_SECS
  ) extends Progress_UI {
    private var lines_drawn: Int = 0
    /** ASCII ESC = 0x1B, the CSI introducer. Written as a unicode escape
     *  (not a literal control byte) so it survives source tooling. */
    private val ESC: String = "\u001b"

    /** for each theory we've ever seen: last known status. */
    private val last_state =
      scala.collection.mutable.Map.empty[String, Theory_Status]

    /** Theory names currently on screen, in display order — carried across
      * ticks so the shown set only changes at the edges (drop-outs removed,
      * newcomers prepended) rather than being re-sorted every repaint. */
    private var displayed: List[String] = Nil

    private val width: Int = term_width

    private def clear_drawn(): Unit = {
      if (lines_drawn > 0) {
        // move up to the first drawn line, then clear from cursor to end of
        // screen in one shot (ESC[0J) — leaves the cursor where we redraw.
        out.print(ESC + "[" + lines_drawn + "A")
        out.print(ESC + "[0J")
        lines_drawn = 0
        out.flush()
      }
    }

    private def bar(percent: Int): String = progress_bar(percent)

    def started(theories: List[String]): Unit = synchronized {
      out.println("checking " + theories.length + " theory/theories")
      out.flush()
    }

    def progress(nodes: List[Theory_Status]): Unit = synchronized {
      clear_drawn()

      // Update last_state for every reported node.
      for (n <- nodes) last_state(n.theory) = n

      val finished = nodes.count(_.done)
      val total = nodes.length
      val total_running = nodes.map(_.running).sum
      val total_unproc = nodes.map(_.unprocessed).sum
      val total_failed = nodes.map(_.failed).sum
      val total_awaiting = nodes.count(n => n.done && !n.consolidated)

      val header =
        f"  $finished%d/$total%d done   running=$total_running%d   " +
        f"unprocessed=$total_unproc%d" +
        (if (total_failed > 0) f"   FAILED=$total_failed%d" else "") +
        (if (total_awaiting > 0) f"   awaiting_consolidation=$total_awaiting%d" else "")
      out.println(header)
      lines_drawn = 1

      // The bucket: the N in-flight theories the check most recently touched
      // (highest update stamp; alphabetical tiebreak among same-tick updates).
      val inflight = last_state.values.iterator.filter(!_.done).toList
      val bucket =
        inflight.sortBy(n => (-n.updated, n.theory)).take(max_active).map(_.theory)
      // Keep the display STABLE: survivors stay in their old relative order,
      // drop-outs are removed, and theories new to the bucket are prepended
      // (most-recently-updated first). This is (a)+(b)+(c) from the spec.
      val bucketSet = bucket.toSet
      val survivors = displayed.filter(bucketSet.contains)
      val survivorSet = survivors.toSet
      val newcomers = bucket.filterNot(survivorSet.contains)
      displayed = newcomers ::: survivors
      val active = displayed.flatMap(last_state.get)

      val name_w = (width - 50).max(20).min(60)
      for (n <- active) {
        val name1 =
          if (n.theory.length > name_w)
            "..." + n.theory.substring(n.theory.length - name_w + 3)
          else n.theory.padTo(name_w, ' ')
        val running = if (n.running > 0) f"  ${n.running}%d running" else ""
        val line = f"  $name1 ${bar(n.percentage)} ${n.percentage}%3d%%$running"
        out.println(line)
        lines_drawn += 1
        // Under this bar: commands running longer than the threshold, indented.
        for (row <- render_long_running(n.long_running, long_running_secs)) {
          out.println(row)
          lines_drawn += 1
        }
      }

      val total_active = last_state.values.count(!_.done)
      if (total_active > active.size) {
        out.println(s"  ... +${total_active - active.size} more in flight")
        lines_drawn += 1
      }
      out.flush()
    }

    def error(theory: String, file: String, line: Int, msg: String): Unit = synchronized {
      clear_drawn()
      Output.error_message(s"ERROR in $theory at $file:$line\n$msg")
    }

    def server_error(msg: String): Unit = synchronized {
      clear_drawn()
      Output.error_message("server: " + msg)
    }

    def note(msg: String): Unit = synchronized {
      clear_drawn()
      out.println(msg)
      out.flush()
    }

    def close(): Unit = synchronized {
      clear_drawn()
    }
  }
}
