#!/usr/bin/env bash
# Fresh Astra (gpt-6.2-astra, xhigh): Section 2 as a bottom-up recursion, from the paper alone; run on suna-home.
set -u
DIR="$HOME/Dropbox/Curr_Projects/Bressan-Mixing/research/recursive-section2-fresh"
export PATH="$HOME/.local/bin:$PATH"
cd "$DIR"
date "+started %F %T %Z" > status.txt
codex exec -m gpt-6.2-astra -c model_reasoning_effort=xhigh \
  -s workspace-write --skip-git-repo-check -C "$DIR" \
  -o "$DIR/final-message.md" "$(cat "$DIR/prompt.md")" > "$DIR/exec.log" 2>&1
echo "exit=$? $(date '+%F %T %Z')" >> status.txt
exec bash
