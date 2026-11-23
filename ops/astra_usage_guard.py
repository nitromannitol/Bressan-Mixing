"""Pause only the Bressan Astra tmux worker near its agreed weekly usage ceiling."""
import argparse
import json
import os
from pathlib import Path
import signal
import sqlite3
import subprocess
import time

PANE = "=bressan-mixing-astra:1.1"
TMUX = str(Path.home() / ".local/bin/tmux")
PROJECT = Path(__file__).resolve().parents[1]
GOALS = Path.home() / ".codex/goals_1.sqlite"


def timeout_error(signum, frame):
    raise TimeoutError("Codex did not return an account reading in time")


def target(thread_id):
    result = subprocess.run([TMUX, "display-message", "-p", "-t", PANE,
                             "#{pane_pid}"], capture_output=True, text=True)
    if not result.stdout.strip().isdigit():
        return None
    proc = Path("/proc") / result.stdout.strip()
    try:
        if (proc / "comm").read_text().strip() != "codex" or (proc / "cwd").resolve() != PROJECT:
            return None
        for fd in (proc / "fd").iterdir():
            try:
                if os.readlink(fd).endswith(("-" + thread_id + ".jsonl", "/" + thread_id + ".lock")):
                    return proc
            except FileNotFoundError:
                continue
    except FileNotFoundError:
        return None
    return None


def account_reading(executable):
    child = subprocess.Popen([executable, "app-server", "--listen", "stdio://"], cwd="/tmp",
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL, text=True)
    def send(message):
        child.stdin.write(json.dumps(message) + "\n")
        child.stdin.flush()

    def request(number, method, params):
        send({"id": number, "method": method, "params": params})
        for line in child.stdout:
            answer = json.loads(line)
            if answer.get("id") == number:
                if "error" in answer:
                    raise RuntimeError("Codex declined " + method)
                return answer["result"]
        raise RuntimeError("Codex closed the meter connection")

    signal.alarm(12)
    try:
        request(1, "initialize", {"clientInfo": {"name": "bressan_usage_guard", "version": "1"},
                                  "capabilities": {"experimentalApi": True}})
        send({"method": "initialized"})
        result = request(2, "account/rateLimits/read", {})
        limit = result["rateLimitsByLimitId"]["codex"]
        windows = [limit.get(k) for k in ("primary", "secondary")]
        return next(w for w in windows if w and w["windowDurationMins"] == 10080)
    finally:
        signal.alarm(0)
        child.kill()
        child.wait()
        child.stdin.close()
        child.stdout.close()


def stop_reason(reading, baseline, reset, now):
    used = reading["usedPercent"]
    if not 0 <= used <= 100:
        return "invalid usage reading"
    if abs(reading["resetsAt"] - reset) > 120 or now >= reset - 60 or used < baseline:
        return "weekly meter reset or changed"
    if used >= baseline + 4:
        return "shared usage reached the one-point reserve before the five-point ceiling"
    return None


def pause(thread_id, reason):
    print("Pausing Bressan Astra:", reason, flush=True)
    for _ in range(3):
        proc = target(thread_id)
        if proc is None:
            return
        subprocess.run([TMUX, "send-keys", "-t", PANE, "Escape"], check=True)
        time.sleep(2)
        with sqlite3.connect(GOALS.as_uri() + "?mode=ro", uri=True) as db:
            row = db.execute("SELECT status FROM thread_goals WHERE thread_id=?", (thread_id,)).fetchone()
        if row and row[0] in ("paused", "complete", "completed"):
            print("Goal", row[0], "and tmux session retained", flush=True)
            return
    proc = target(thread_id)
    if proc is not None:
        os.kill(int(proc.name), signal.SIGSTOP)
        print("Suspended the matching worker PID in its existing tmux session", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("thread_id")
    parser.add_argument("baseline", type=int)
    parser.add_argument("reset_at", type=int)
    args = parser.parse_args()
    signal.signal(signal.SIGALRM, timeout_error)
    previous = None
    failures = 0
    while (proc := target(args.thread_id)) is not None:
        try:
            reading = account_reading(str((proc / "exe").resolve()))
            reason = stop_reason(reading, args.baseline, args.reset_at, time.time())
            failures = 0
            if reading["usedPercent"] != previous:
                previous = reading["usedPercent"]
                print(f"Weekly meter {previous}% · pause at {args.baseline + 4}% · ceiling {args.baseline + 5}%", flush=True)
        except (OSError, ValueError, TypeError, KeyError, RuntimeError, StopIteration) as error:
            failures += 1
            print("Meter unavailable:", type(error).__name__, flush=True)
            if failures == 1:
                time.sleep(3)
                continue
            reason = "two consecutive unavailable or invalid meter readings"
        if reason:
            pause(args.thread_id, reason)
            return
        time.sleep(30)


if __name__ == "__main__":
    main()
