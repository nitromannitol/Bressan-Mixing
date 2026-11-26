"""Publish explicitly marked reports from the work-comp Bressan research session."""

import argparse
import fcntl
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import time


THREAD = "01a209d6-3543-7220-8f4a-971c8c0b0d37"
PROJECT = Path(__file__).resolve().parents[1]
OUTBOX = PROJECT / "advisor/work-comp-astra/progress.md"
REPORT = re.compile(
    r"^BRESSAN_OUTBOX_BEGIN[ \t]*\n(?:[ \t]*\n)*(## [^\n]+\n.*?)^BRESSAN_OUTBOX_END[ \t]*$",
    re.MULTILINE | re.DOTALL,
)


def transcript():
    for database in sorted((Path.home() / ".codex").glob("state_*.sqlite"), reverse=True):
        try:
            with sqlite3.connect(database.as_uri() + "?mode=ro", uri=True) as db:
                row = db.execute(
                    "SELECT rollout_path, cwd FROM threads WHERE id = ?", (THREAD,)
                ).fetchone()
        except sqlite3.OperationalError:
            continue
        if row and Path(row[1]).resolve() == PROJECT:
            return Path(row[0])
    raise SystemExit("The designated work-comp thread is unavailable in this checkout.")


def relay(record):
    message = record.get("payload", {})
    if (record.get("type") != "response_item" or message.get("type") != "message"
            or message.get("role") != "assistant"
            or message.get("phase") not in ("commentary", "final_answer")):
        return
    content = "\n".join(
        part["text"] for part in message.get("content", []) if part.get("type") == "output_text"
    ).replace("\r\n", "\n")
    for match in REPORT.finditer(content):
        body = match.group(1).strip()
        if len(body.encode()) > 65536:
            continue
        digest = hashlib.sha256(body.encode()).hexdigest()
        marker = f"<!-- work-comp relay {digest} -->"
        with OUTBOX.open("a+", encoding="utf-8") as out:
            fcntl.flock(out, fcntl.LOCK_EX)
            out.seek(0)
            previous = out.read()
            if marker in previous:
                continue
            if not previous:
                out.write("# Work-comp Astra research log\n")
            out.write(f"\n{body}\n\n{marker}\n")
            out.flush()
        print(f"Published report {digest}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--once", action="store_true", help="Read existing messages and exit.")
    args = parser.parse_args()
    with transcript().open(encoding="utf-8") as source:
        while True:
            position = source.tell()
            line = source.readline()
            if line.endswith("\n"):
                relay(json.loads(line))
            elif args.once:
                return
            else:
                source.seek(position)
                time.sleep(2)


if __name__ == "__main__":
    main()
