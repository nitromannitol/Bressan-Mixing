"""Verify the Bressan project files against the Git tree published on GitHub."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path


REPO = "nitromannitol/Bressan-Mixing"
RESEARCH_DIRS = ("advisor", "astra", "carbon", "proofs")
TEX_BUILD_SUFFIXES = {".aux", ".fdb_latexmk", ".fls", ".out", ".toc", ".synctex.gz", ".log"}


def is_research_file(path, root):
    parts = path.relative_to(root).parts
    if any(part.startswith(".") or part == "__pycache__" for part in parts):
        return False
    if path.is_symlink() or not path.is_file() or path.suffix == ".pyc":
        return False
    for suffix in TEX_BUILD_SUFFIXES:
        if path.name.endswith(suffix) and path.with_name(path.name[:-len(suffix)] + ".tex").is_file():
            return False
    return True


def project_files(root, include_status=True):
    paths = [Path("README.md"), Path("references/README.md")]
    if include_status:
        paths.append(Path("STATUS.md"))
    paths.extend(path.relative_to(root) for path in (root / "ops").glob("*.py") if not path.is_symlink())
    for dirname in RESEARCH_DIRS:
        paths.extend(
            path.relative_to(root)
            for path in (root / dirname).rglob("*")
            if is_research_file(path, root)
        )
    return sorted(paths)


def github(endpoint):
    data = subprocess.check_output(["gh", "api", "repos/" + REPO + "/" + endpoint])
    return json.loads(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--commit", help="check this exact commit (default: current main)")
    args = parser.parse_args()
    root = args.root.resolve()
    commit = args.commit or github("git/ref/heads/main")["object"]["sha"]
    tree = github("git/trees/" + commit + "?recursive=1")
    if tree["truncated"]:
        raise SystemExit("GitHub returned only part of the repository tree")
    blobs = {entry["path"]: entry["sha"] for entry in tree["tree"] if entry["type"] == "blob"}
    paths = project_files(root)
    failures = []
    for path in paths:
        data = (root / path).read_bytes()
        header = b"blob " + str(len(data)).encode("ascii") + b"\0"
        digest = hashlib.sha1(header + data).hexdigest()
        name = path.as_posix()
        if blobs.get(name) != digest:
            failures.append(name)
    if failures:
        raise SystemExit("Missing or different GitHub files:\n" + "\n".join(failures))
    print(f"Verified {len(paths)} project files on GitHub at {commit}.")


if __name__ == "__main__":
    main()
