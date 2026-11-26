"""Pause a specific Bressan Astra session before five more weekly quota points are reported."""

import argparse
import os
from pathlib import Path
import shutil
import signal
import sqlite3
import subprocess
import time

from astra_usage_guard import account_reading, timeout_error


def pane_info(target):
    result = subprocess.run(
        ["tmux", "display-message", "-p", "-t", target, "#{pane_id} #{pane_pid}"],
        capture_output=True,
        text=True,
    )
    return result.stdout.strip() if result.returncode == 0 else ""


def goal_status(thread):
    database = Path.home() / ".codex" / "goals_1.sqlite"
    with sqlite3.connect(database.as_uri() + "?mode=ro", uri=True) as connection:
        row = connection.execute(
            "SELECT status FROM thread_goals WHERE thread_id = ?", (thread,)
        ).fetchone()
    return row[0] if row else None


def pause_session(args, identity, reason):
    print("Pausing the designated Astra session:", reason, flush=True)
    if pane_info(args.target) != identity:
        return
    subprocess.run(["tmux", "send-keys", "-t", args.target, "Escape"], check=True)
    time.sleep(1)
    for _ in range(2):
        if pane_info(args.target) != identity or goal_status(args.thread) in (
            "paused", "complete", "budget_limited", "usage_limited"
        ):
            return
        subprocess.run(["tmux", "send-keys", "-t", args.target, "-l", "/goal pause"], check=True)
        time.sleep(0.6)
        subprocess.run(["tmux", "send-keys", "-t", args.target, "Enter"], check=True)
        time.sleep(1)
        screen = subprocess.run(
            ["tmux", "capture-pane", "-p", "-J", "-t", args.target],
            capture_output=True,
            text=True,
        ).stdout
        if "› /goal pause" in screen:
            subprocess.run(["tmux", "send-keys", "-t", args.target, "Enter"], check=True)
        time.sleep(2)
    if pane_info(args.target) == identity and goal_status(args.thread) != "paused":
        pid = int(identity.split()[1])
        command = subprocess.run(
            ["ps", "-p", str(pid), "-o", "command="], capture_output=True, text=True
        ).stdout
        if "codex" in command and "gpt-6.2-astra" in command:
            os.kill(pid, signal.SIGTERM)
            print("Closed the same Astra TUI after the pause command went unacknowledged.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", required=True)
    parser.add_argument("--thread", required=True)
    parser.add_argument("--baseline", type=int, required=True)
    parser.add_argument("--reset", type=int, required=True)
    args = parser.parse_args()
    identity = pane_info(args.target)
    if not identity or goal_status(args.thread) != "active":
        raise SystemExit("The specified pane and active goal are required.")
    executable = shutil.which("codex") or str(Path.home() / ".local/bin/codex")
    signal.signal(signal.SIGALRM, timeout_error)
    while pane_info(args.target) == identity and goal_status(args.thread) == "active":
        try:
            reading = account_reading(executable)
            used = reading["usedPercent"]
            if abs(reading["resetsAt"] - args.reset) > 120 or used < args.baseline:
                reason = "the weekly meter changed its reporting window"
            elif used >= args.baseline + 4:
                reason = f"shared weekly usage is {used}% from a {args.baseline}% baseline"
            else:
                print(f"Shared weekly usage {used}% (baseline {args.baseline}%).", flush=True)
                time.sleep(15)
                continue
        except (OSError, KeyError, RuntimeError, StopIteration, TimeoutError) as error:
            reason = "the shared meter is unavailable (" + type(error).__name__ + ")"
        pause_session(args, identity, reason)
        break


if __name__ == "__main__":
    main()
