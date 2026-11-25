"""Mirror the two independent workers' written submissions into the research branch."""
import argparse
import json
from pathlib import Path
import re


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def journal(source, target):
    data = source.read_bytes()
    headings = list(re.finditer(rb"^#{2,3} (\d+)\. ([^\r\n]+)", data, re.M))
    if not headings:
        raise ValueError(f"No numbered sections in {source}")
    sections = []
    catalog = ["# Research journal", "", "Sections appear in submission order. Later entries include corrections to earlier claims. Each link opens the worker’s full text.", ""]
    for i, heading in enumerate(headings):
        start = heading.start() if i else 0
        end = headings[i + 1].start() if i + 1 < len(headings) else len(data)
        section = data[start:end]
        filename = f"section-{int(heading[1]):03d}.md"
        title = heading[2].decode().strip().replace("[", r"\[").replace("]", r"\]")
        catalog.append(f"- [Section {int(heading[1])}](sections/{filename}) — {title}")
        path = target / "sections" / filename
        save(path, section)
        sections.append(path)
    if len(set(sections)) != len(sections) or b"".join(s.read_bytes() for s in sections) != data:
        raise ValueError(f"Section archive differs from {source}")
    save(target / "journal.md", ("\n".join(catalog) + "\n").encode())


def correspondence(root, sessions):
    labels = {folder.parent.name: group.as_posix() for group, folder in sessions}
    catalog = ["# Agent reports and correspondence", "",
               "Dated replies and messages exchanged by the research agents. The entries preserve submitted claims, including claims corrected later. See the [referee log](../audits.md) for independent checks.", ""]
    for group, folder in sessions:
        source = folder.parent / ".system_generated/logs/transcript_full.jsonl"
        if not source.is_file():
            continue
        catalog.extend([f"## {group}", ""])
        with source.open("rb") as records:
            for line in records:
                try:
                    record = json.loads(line)
                except json.JSONDecodeError:
                    if line.endswith(b"\n"):
                        raise
                    break  # The agent is still appending this record.
                if record.get("type") != "PLANNER_RESPONSE" or record.get("status") != "DONE":
                    continue
                entries = []
                if record.get("content"):
                    entries.append(("reply", record["content"]))
                for call in record.get("tool_calls", []):
                    if call["name"] == "send_message":
                        args = call["args"]
                        recipient = labels.get(args.get("Recipient"))
                        if recipient and args.get("Message"):
                            entries.append((f"to-{recipient}", args["Message"]))
                for index, (kind, body) in enumerate(entries, 1):
                    relative = group / f"{record['step_index']:05d}-{index}-{kind}.md"
                    save(root / relative, body.encode())
                    stamp = record["created_at"].replace("T", " ").rstrip("Z")
                    catalog.append(f"- [{stamp} UTC · {kind}]({relative.as_posix()})")
        catalog.append("")
    save(root / "README.md", ("\n".join(catalog).rstrip() + "\n").encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--workers", type=Path, required=True)
    parser.add_argument("--experiments", type=Path, action="append", nargs=2, metavar=("GROUP", "DIR"), default=[])
    args = parser.parse_args()
    root = args.repo / "advisor/orchestrator/attempts"
    for agent in ("neon", "carbon"):
        workspace = args.workers / f"bressan-independent-{agent}"
        target = root / agent
        journal(workspace / "research.md", target)
        for name in ("PROBLEM.md", "assessment-current.md", "assessment-latest.md", "candidate-proof.md"):
            source = workspace / name
            if source.is_file() and not source.is_symlink():
                save(target / name, source.read_bytes())
    candidates = [
        "# Standalone candidates for the full conjecture", "",
        "The [guarded parking manuscript](../../../proofs/guarded-parking-and-every-disk-mixing.pdf) gives a complete candidate counterexample for the prescribed half-band in every terminal disk. "
        "It develops Carbon’s proposed mechanism with a revised schedule. [Internal referee notes](../guarded-parking-referee-notes.md)", "",
        "The two independent workers’ submissions toward the proposed lower bound are archived below.", "",
    ]
    for agent, label in (("neon", "Neon XHigh"), ("carbon", "Carbon High")):
        relative = f"{agent}/candidate-proof.md"
        if (root / relative).is_file():
            candidates.append(f"- [{label}’s submitted draft]({relative}). See the draft for its stated gaps and the dated audits for independent checks.")
        else:
            candidates.append(f"- {label} has received the proof request. Awaiting its first standalone draft.")
    save(root / "candidates.md", ("\n".join(candidates) + "\n").encode())
    log = (root.parent / "progress.md").read_text().splitlines()
    audits = [(number, line[3:]) for number, line in enumerate(log, 1) if line.startswith("## ")]
    contents = ["# Dated audits and research milestones", "", "Newest first. Each link goes to the exact entry in the orchestrator’s log, including earlier conclusions that were subsequently corrected.", ""]
    for number, title in reversed(audits):
        contents.append(f"- [{title}](../progress.md?plain=1#L{number})")
    save(root / "audits.md", ("\n".join(contents) + "\n").encode())
    for group, folder in args.experiments:
        if group.as_posix() not in ("neon", "carbon", "carbon-geometric", "carbon-multiscale"):
            raise ValueError(f"Unknown experiment group {group}")
        for artifact in sorted(folder.glob("*")):
            if artifact.suffix in {".py", ".md", ".tex"} and artifact.is_file() and not artifact.is_symlink():
                save(root / "experiments" / group / artifact.name, artifact.read_bytes())
    if args.experiments:
        correspondence(root / "reports", args.experiments)


if __name__ == "__main__":
    main()
