#!/usr/bin/env bash
# Astra (gpt-6.2-astra, max effort) on the one-page proof for vertical and horizontal shifts, run on suna-home.
set -u
DIR="$HOME/Dropbox/Curr_Projects/Bressan-Mixing/research/two-direction-slick"
export PATH="$HOME/.local/bin:$PATH"
cd "$DIR"
date "+started %F %T %Z" > status.txt
codex exec -m gpt-6.2-astra -c model_reasoning_effort=max \
  -s workspace-write --skip-git-repo-check -C "$DIR" \
  -o "$DIR/final-message.md" "$(cat "$DIR/prompt.md")" > "$DIR/exec.log" 2>&1
echo "exit=$? $(date '+%F %T %Z')" >> status.txt
exec bash
