#!/usr/bin/env bash
# Sol reviews the authors' merged Section 2, resuming its own session.
set -u
DIR="$HOME/Dropbox/Curr_Projects/Bressan-Mixing/research/section2-symbolic-sol"
export PATH="$HOME/.local/bin:$PATH"
cd "$DIR"
date "+review started %F %T %Z" >> status.txt
codex exec resume 01a22e4f-33f1-7982-8784-e110d9d43bae --skip-git-repo-check -m gpt-6.2-sol \
  -c model_reasoning_effort=xhigh -c sandbox_mode=workspace-write \
  "$(cat "$DIR/review-prompt.md")" > "$DIR/exec-review.log" 2>&1
echo "review exit=$? $(date '+%F %T %Z')" >> status.txt
exec bash
