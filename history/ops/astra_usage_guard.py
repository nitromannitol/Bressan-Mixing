"""Hand the Bressan thread from Astra Max to Sol XHigh at its weekly quota threshold."""
import argparse
import json
import os
import shlex
from pathlib import Path
import signal
import sqlite3
import subprocess
import time

PANE = "=bressan-mixing-astra:1.1"
SOL_SESSION = "bressan-mixing-sol"
SOL_PANE = "=" + SOL_SESSION + ":1.1"
SOL_MODEL = "gpt-6.2-sol"
TMUX = str(Path.home() / ".local/bin/tmux")
PROJECT = Path(__file__).resolve().parents[1]
GOALS = Path.home() / ".codex/goals_1.sqlite"


def timeout_error(signum, frame):
    raise TimeoutError("Codex did not return an account reading in time")


def target(thread_id, pane=PANE):
    result = subprocess.run([TMUX, "display-message", "-p", "-t", pane,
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
    return None


def pause(thread_id, reason):
    print("Pausing Bressan Astra:", reason, flush=True)
    for _ in range(3):
        proc = target(thread_id)
        if proc is None:
            return
        subprocess.run([TMUX, "send-keys", "-t", PANE, "Escape"], check=True)
        time.sleep(2)
        status = goal_status(thread_id)
        if status in ("paused", "complete", "completed"):
            print("Goal", status, "and tmux session retained", flush=True)
            return
    proc = target(thread_id)
    if proc is not None:
        os.kill(int(proc.name), signal.SIGSTOP)
        print("Suspended the matching worker PID in its existing tmux session", flush=True)


def goal_status(thread_id):
    with sqlite3.connect(GOALS.as_uri() + "?mode=ro", uri=True) as db:
        row = db.execute("SELECT status FROM thread_goals WHERE thread_id=?", (thread_id,)).fetchone()
    return row[0] if row else None


def pane_text(pane):
    result = subprocess.run([TMUX, "capture-pane", "-p", "-t", pane], text=True, capture_output=True)
    return "\n".join(line.strip() for line in result.stdout.splitlines() if line.strip())


def send_command(pane, command):
    subprocess.run([TMUX, "send-keys", "-t", pane, "-l", command], check=True)
    time.sleep(0.5)
    subprocess.run([TMUX, "send-keys", "-t", pane, "Enter"], check=True)


def save_state(path, state):
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(state) + "\n")
    temporary.replace(path)


def switch_to_sol(thread_id, state):
    old = target(thread_id)
    if old is not None:
        if goal_status(thread_id) != "paused":
            pause(thread_id, "the weekly meter reached the Astra-to-Sol threshold")
        if (old / "status").exists():
            if any(line.startswith("State:\tT") for line in (old / "status").read_text().splitlines()):
                os.kill(int(old.name), signal.SIGCONT)
            send_command(PANE, "/quit")
        for attempt in range(25):
            if not old.exists():
                break
            if attempt == 4 and target(thread_id) == old and any("/quit" in line for line in pane_text(PANE).splitlines()[-5:]):
                subprocess.run([TMUX, "send-keys", "-t", PANE, "Enter"], check=True)
            time.sleep(1)
        else:
            raise RuntimeError("Astra did not exit cleanly; preserving the existing thread")

    existing = subprocess.run([TMUX, "has-session", "-t", "=" + SOL_SESSION], capture_output=True)
    if existing.returncode:
        command = ["/usr/bin/env", "OMP_NUM_THREADS=1", "OPENBLAS_NUM_THREADS=1",
                   "/usr/bin/nice", "-n", "10", state["executable"], "resume",
                   "-C", str(PROJECT), "-m", SOL_MODEL, "-c", 'model_reasoning_effort="xhigh"',
                   "-c", "features.multi_agent=false", "-c", "sandbox_workspace_write.network_access=true",
                   "-c", "check_for_update_on_startup=false", "-s", "workspace-write",
                   "-a", "never", "--no-alt-screen", thread_id]
        subprocess.run([TMUX, "new-session", "-d", "-s", SOL_SESSION, "-n", "research", "-x", "160",
                        "-y", "44", "-c", str(PROJECT), "exec " + shlex.join(command)], check=True)
        print("Resuming the same Codex history in", SOL_SESSION, flush=True)

    sent_resume = None
    confirmed_resume = False
    for _ in range(100):
        screen = pane_text(SOL_PANE)
        footer = "\n".join(screen.splitlines()[-8:]).lower()
        proc = target(thread_id, SOL_PANE)
        resume_dialog = ("Resume paused goal?" in screen and "› 1. Resume goal" in screen
                         and "enter select" in footer)
        model_visible = ("gpt-6.2-sol xhigh" in footer
                         or (resume_dialog and "gpt-6.2-sol xhigh" in screen.lower()))
        if proc is not None and model_visible:
            status = goal_status(thread_id)
            if status == "active":
                print("Verified GPT-6.2-Sol xhigh owns the original active goal", thread_id, flush=True)
                return "active"
            if status in ("complete", "completed"):
                return status
            if status == "paused" and resume_dialog:
                if not confirmed_resume:
                    subprocess.run([TMUX, "send-keys", "-t", SOL_PANE, "Enter"], check=True)
                    confirmed_resume = True
            elif status == "paused" and sent_resume is None:
                send_command(SOL_PANE, "/goal resume")
                sent_resume = time.monotonic()
            elif sent_resume is not None and time.monotonic() - sent_resume > 4 and "› /goal resume" in footer:
                subprocess.run([TMUX, "send-keys", "-t", SOL_PANE, "Enter"], check=True)
        elif "enter continue · esc skip" in footer and "update now" in screen.lower():
            subprocess.run([TMUX, "send-keys", "-t", SOL_PANE, "Escape"], check=True)
        elif str(PROJECT) in screen and "› 1. Trust and continue" in screen and "esc back" in footer:
            subprocess.run([TMUX, "send-keys", "-t", SOL_PANE, "Enter"], check=True)
        time.sleep(1)
    raise RuntimeError("Sol startup or goal confirmation is pending; see the Sol tmux pane")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("thread_id")
    parser.add_argument("baseline", type=int)
    parser.add_argument("reset_at", type=int)
    args = parser.parse_args()
    signal.signal(signal.SIGALRM, timeout_error)
    state_path = Path.home() / ".local/state/bressan-mixing" / (args.thread_id + "-sol.json")
    meter_hold = state_path.with_suffix(".meter-hold")
    if state_path.exists():
        state = json.loads(state_path.read_text())
        if state.get("finished"):
            return
    else:
        previous = None
        failures = 0
        while (proc := target(args.thread_id)) is not None:
            try:
                executable = str((proc / "exe").resolve())
                reading = account_reading(executable)
                reason = stop_reason(reading, args.baseline, args.reset_at, time.time())
                failures = 0
                used = reading["usedPercent"]
                if used != previous:
                    print(f"Weekly meter {used}% · switch Astra to Sol XHigh at {args.baseline + 5}%", flush=True)
                    previous = used
            except (OSError, ValueError, TypeError, KeyError, RuntimeError, StopIteration) as error:
                failures += 1
                print("Meter unavailable:", type(error).__name__, flush=True)
                if failures == 1:
                    time.sleep(3)
                    continue
                if not meter_hold.exists() and goal_status(args.thread_id) == "active":
                    meter_hold.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                    meter_hold.touch()
                    pause(args.thread_id, "two consecutive unavailable meter readings; continuing to poll")
                time.sleep(15)
                continue
            if reason:
                pause(args.thread_id, reason)
                return
            if used >= args.baseline + 5:
                if goal_status(args.thread_id) in ("complete", "completed"):
                    return
                state = {"threshold": args.baseline + 5, "observed": used, "executable": executable}
                save_state(state_path, state)
                break
            if meter_hold.exists():
                if any(line.startswith("State:\tT") for line in (proc / "status").read_text().splitlines()):
                    os.kill(int(proc.name), signal.SIGCONT)
                status = goal_status(args.thread_id)
                if status == "paused":
                    send_command(PANE, "/goal resume")
                else:
                    meter_hold.unlink()
            time.sleep(15)
        else:
            return
    state["goal"] = switch_to_sol(args.thread_id, state)
    state["finished"] = True
    save_state(state_path, state)
    meter_hold.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
