#!/bin/bash
# One Astra max agent on turns and shears in every rational direction.
export PATH=/Users/ahmedbou-rabee/.nvm/versions/node/v24.15.0/bin:$PATH
DIR=/Users/ahmedbou-rabee/Dropbox/Curr_Projects/Bressan-Mixing/research/all-shears
cd "$DIR"
date "+started %F %T %Z" > status.txt
caffeinate -i codex exec -m gpt-6.2-astra -c model_reasoning_effort=max -s workspace-write --skip-git-repo-check -C "$DIR" -o "$DIR/final-message.md" "Read brief.md in this folder and carry it out. You may read anything in the repository at /Users/ahmedbou-rabee/Dropbox/Curr_Projects/Bressan-Mixing, but write only in this folder." > exec.log 2>&1
echo "exit=$? $(date '+%F %T %Z')" >> status.txt
