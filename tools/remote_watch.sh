#!/bin/bash
# 远端 R1/R2/R3 完工 → 主动把总结推回主会话（像子对话 announce 一样）
# 用法：nohup bash remote_watch.sh > /tmp/remote_watch.log 2>&1 &
set -u
HOST="qwer3@100.115.194.69"
KEY="$HOME/.ssh/harry_claw_ed25519"
LOCAL="$HOME/pnp-out-local"
SEEN="$LOCAL/seen.txt"
mkdir -p "$LOCAL"; touch "$SEEN"

while true; do
  # 远端已完成的标记
  DONE=$(ssh -o ConnectTimeout=8 -o BatchMode=yes -i "$KEY" "$HOST" 'ls ~/pnp-out/*.DONE 2>/dev/null' 2>/dev/null)
  for f in $DONE; do
    tag=$(basename "$f" .DONE)
    if grep -qx "$tag" "$SEEN" 2>/dev/null; then continue; fi
    # 拉回该线的 md + 摘要
    rsync -az -e "ssh -i $KEY" "$HOST:~/pnp-out/${tag}*" "$LOCAL/" 2>/dev/null
    if [ -f "$LOCAL/${tag}_SUMMARY.txt" ]; then
      SUM=$(head -20 "$LOCAL/${tag}_SUMMARY.txt")
    else
      SUM=$(head -20 "$LOCAL/${tag}"*.md 2>/dev/null)
    fi
    echo "$tag" >> "$SEEN"
    # 主动推回主会话
    openclaw agent --agent main --deliver \
      --message "【远端 $tag 回来了】摘要如下，原文在 $LOCAL/。请读原文核实后再决定是否采信（远端无 Lean，未经编译的一律标未验证）。
$SUM" >> "$LOCAL/push.log" 2>&1
  done
  sleep 60
done
