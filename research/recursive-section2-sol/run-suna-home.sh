#!/usr/bin/env bash
# Sol (gpt-6.2-sol, xhigh): Section 2 as a direct bottom-up recursion, run on suna-home.
set -u
DIR="$HOME/Dropbox/Curr_Projects/Bressan-Mixing/research/recursive-section2-sol"
export PATH="$HOME/.local/bin:$PATH"
cd "$DIR"
date "+started %F %T %Z" > status.txt
codex exec -m gpt-6.2-sol -c model_reasoning_effort=xhigh \
  -s workspace-write --skip-git-repo-check -C "$DIR" \
  -o "$DIR/final-message.md" "$(cat "$DIR/prompt.md")" > "$DIR/exec.log" 2>&1
echo "exit=$? $(date '+%F %T %Z')" >> status.txt
exec bash
