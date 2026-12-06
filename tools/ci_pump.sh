#!/bin/bash
# ci_pump.sh —— 让 GitHub Actions 一直有活干（Gary 2026-12-06 23:55：「github也要自动一直跑，就像子对话一样」）
#
# 逻辑：
#   1. 若 GitHub 上有 queued / in_progress 的 run → 本轮什么都不做（不叠跑，省得互相挤）。
#   2. 否则从 ci/CI_QUEUE.txt 按指针取下一个 target，workflow_dispatch 派出去。
#   3. 指针滚动，跑完一轮回到开头。
#
# 由 OpenClaw cron 定时调用（每 20 分钟）。只输出一行结论；出错才多打几行。

set -uo pipefail
REPO_DIR="$HOME/.openclaw/workspace-main/projects/frontier/p-vs-np-lean"
REPO="GaryCheungclaw/p-vs-np-lean"
WF_ID="441895673"          # lean-build
QUEUE="$REPO_DIR/ci/CI_QUEUE.txt"
PTR="$REPO_DIR/ci/.ci_pointer"
LOG="$HOME/.openclaw/workspace-main/memory/ci_pump.log"

cd "$REPO_DIR" || { echo "FATAL: repo dir missing"; exit 1; }
mkdir -p "$(dirname "$LOG")"

ts() { date '+%m-%d %H:%M'; }
say() { echo "$(ts) $*" | tee -a "$LOG"; }

# --- 1. 有人在跑吗？ ---
BUSY=$(gh run list -R "$REPO" --limit 8 --json status,conclusion,workflowName \
        --jq '[.[] | select(.status=="in_progress" or .status=="queued")] | length' 2>/dev/null)
if [ -z "${BUSY:-}" ]; then
  say "WARN gh 查不到状态（网络或 token），本轮跳过"
  exit 0
fi
if [ "$BUSY" -gt 0 ]; then
  say "busy=$BUSY 有 run 在跑，本轮不派"
  exit 0
fi

# --- 2. 取下一个 target ---
mapfile -t TARGETS < <(grep -vE '^\s*(#|$)' "$QUEUE" 2>/dev/null)
N=${#TARGETS[@]}
if [ "$N" -eq 0 ]; then
  say "WARN 队列为空（$QUEUE）"
  exit 0
fi
IDX=$(cat "$PTR" 2>/dev/null || echo 0)
case "$IDX" in ''|*[!0-9]*) IDX=0 ;; esac
IDX=$(( IDX % N ))
T="${TARGETS[$IDX]}"

# --- 3. 派 ---
OUT=$(gh workflow run "$WF_ID" -R "$REPO" -f target="$T" 2>&1)
if [ $? -ne 0 ]; then
  say "ERROR 派 $T 失败：$(echo "$OUT" | head -2 | tr '\n' ' ')"
  exit 1
fi
echo $(( (IDX + 1) % N )) > "$PTR"

# 拿 run 号（最多等 15 秒）
RUN=""
for _ in 1 2 3 4 5; do
  sleep 3
  RUN=$(gh run list -R "$REPO" --limit 1 --json databaseId,status \
         --jq '.[0] | select(.status=="queued" or .status=="in_progress") | .databaseId' 2>/dev/null)
  [ -n "$RUN" ] && break
done
say "派 $T (第 $((IDX+1))/$N 个) run=${RUN:-?}  https://github.com/$REPO/actions/runs/${RUN:-}"
