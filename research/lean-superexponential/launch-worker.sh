#!/usr/bin/env bash
# Launch a Sonnet worker (latest model, high effort) in its own tmux session.
# Usage: launch-worker.sh NAME TASK_FILE WORKDIR
# The worker starts in WORKDIR with the contents of TASK_FILE as its first prompt.
# Talk to it later with: tmux send-keys -t NAME "message" Enter
# Read its screen with:  tmux capture-pane -p -t NAME -S -200
set -eu
NAME="$1"; TASK="$2"; WORK="$3"
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
tmux new-session -d -s "$NAME" -c "$WORK" \
  "claude --dangerously-skip-permissions --model sonnet --effort high -n '$NAME' \"\$(cat '$TASK')\"; exec bash"
echo "launched $NAME in $WORK with $TASK"
