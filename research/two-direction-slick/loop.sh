#!/usr/bin/env bash
# Astra (author) and Sol (referee) alternate until Sol writes "AGREE: yes" on the first line of its
# report, for at most three revisions after round 3. Run on suna-home in tmux.
set -u
BASE="$HOME/Dropbox/Curr_Projects/Bressan-Mixing/research"
A="$BASE/two-direction-slick"; S="$BASE/two-direction-referee"
ASTRA=01a22d2b-a52b-79e0-8974-89c9cf70a957
SOL=01a22d9a-21d7-78b2-9509-e757f1bcb829
export PATH="$HOME/.local/bin:$PATH"
log() { echo "$(date '+%F %T %Z') $*" | tee -a "$A/loop.log"; }

until grep -q '^round 3 exit=' "$A/status.txt" 2>/dev/null; do sleep 60; done
log "round 3 finished; starting the loop"

k=3
for i in 1 2 3 4; do
  [ -s "$A/RESULT$k.md" ] || { log "RESULT$k.md is missing; stopping"; break; }
  log "Sol reviews RESULT$k.md"
  cd "$S"
  codex exec resume "$SOL" --skip-git-repo-check -m gpt-6.2-sol -c model_reasoning_effort=xhigh \
    -c sandbox_mode=workspace-write \
    "Round $k review. Read ../two-direction-slick/RESULT$k.md, the author's revised proof of the same theorem; it replaces proof.md. Referee it as before, and also judge whether it is conceptually simple: a reader can hold the idea after one paragraph, the complete proof fits in about one and a half pages in the style of Section 3 of ../../paper/bressan.tex, and a careful advanced undergraduate can check every step line by line. Write REFEREE-$k.md in this folder. Its first line must be exactly 'AGREE: yes' if the proof is correct, with no gaps beyond routine conventions, and conceptually simple in this sense, and exactly 'AGREE: no' otherwise. Then give the verdict, every issue with its location, and concrete suggestions that would make the proof correct or simpler. Write only in this folder." \
    > "$S/exec-review-$k.log" 2>&1
  first=$(head -1 "$S/REFEREE-$k.md" 2>/dev/null)
  log "Sol: $first"
  if [ "$first" = "AGREE: yes" ]; then log "agreement on RESULT$k.md"; break; fi
  [ "$i" -eq 4 ] && { log "no agreement after three revisions"; break; }
  next=$((k + 1))
  log "Astra writes RESULT$next.md"
  cd "$A"
  codex exec resume "$ASTRA" --skip-git-repo-check -m gpt-6.2-astra -c model_reasoning_effort=max \
    -c sandbox_mode=workspace-write \
    "Round $next. The referee's report on RESULT$k.md is ../two-direction-referee/REFEREE-$k.md. Read it, and write RESULT$next.md in this folder: a proof of the same theorem that fixes every issue the referee raises and is as conceptually simple as you can make it, with the idea in one paragraph and one picture, at most about one and a half pages in the style of Section 3 of ../../paper/bressan.tex, and every step checkable line by line. Where you are sure the referee is wrong, say so and explain why in a final section. Same standards as before: do not claim more than you have proved. Write only in this folder." \
    > "$A/exec$next.log" 2>&1
  k=$next
done
log "loop finished"
exec bash
