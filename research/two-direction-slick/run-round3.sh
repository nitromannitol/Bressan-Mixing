#!/usr/bin/env bash
# Round 3 of the Astra session (gpt-6.2-astra, max effort), resumed on suna-home.
set -u
DIR="$HOME/Dropbox/Curr_Projects/Bressan-Mixing/research/two-direction-slick"
export PATH="$HOME/.local/bin:$PATH"
cd "$DIR"
date "+round 3 started %F %T %Z" >> status.txt
codex exec resume 01a22d2b-a52b-79e0-8974-89c9cf70a957 --skip-git-repo-check -m gpt-6.2-astra \
  -c model_reasoning_effort=max -c sandbox_mode=workspace-write \
  "Read round3.md in this folder and carry it out. Write only in this folder." > "$DIR/exec3.log" 2>&1
echo "round 3 exit=$? $(date '+%F %T %Z')" >> status.txt
exec bash
