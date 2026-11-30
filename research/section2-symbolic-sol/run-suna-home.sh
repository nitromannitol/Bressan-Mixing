#!/usr/bin/env bash
# Sol (gpt-6.2-sol, xhigh): a symbolic Section 2 in Bill Cooperman's vision, run on suna-home.
set -u
DIR="$HOME/Dropbox/Curr_Projects/Bressan-Mixing/research/section2-symbolic-sol"
export PATH="$HOME/.local/bin:$PATH"
cd "$DIR"
date "+started %F %T %Z" > status.txt
codex exec -m gpt-6.2-sol -c model_reasoning_effort=xhigh \
  -s workspace-write --skip-git-repo-check -C "$DIR" \
  -o "$DIR/final-message.md" "$(cat "$DIR/prompt.md")" > "$DIR/exec.log" 2>&1
echo "exit=$? $(date '+%F %T %Z')" >> status.txt
exec bash
