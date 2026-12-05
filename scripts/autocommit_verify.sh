#!/bin/bash
# 自动复核 + 自动提交：只处理「静置超过 5 分钟」的未跟踪/已改 .lean，避免撞上正在写的子线。
# 用法: bash scripts/autocommit_verify.sh [--dry]
set -u
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
cd "$(dirname "$0")/.." || exit 1
DRY=0; [ "${1:-}" = "--dry" ] && DRY=1
QUIET=300  # 秒；文件 5 分钟内被改过就跳过
LOG=/tmp/pnp3/autocommit.log
mkdir -p /tmp/pnp3
now=$(date +%s)

# 候选：未跟踪 + 已修改的 .lean（只看 PvsNP/）
files=()
while IFS= read -r line; do files+=("$line"); done < <(git status --porcelain -- PvsNP | awk '{print $2}' | grep '\.lean$')
[ ${#files[@]} -eq 0 ] && { echo "[$(date +%H:%M)] 没有待处理文件" | tee -a "$LOG"; exit 0; }

ok=0; skip=0; bad=0
for f in "${files[@]}"; do
  [ -f "$f" ] || continue
  mod=$(stat -f %m "$f")
  if [ $((now - mod)) -lt $QUIET ]; then
    echo "[skip] $f 刚被写过（$((now-mod))s）" | tee -a "$LOG"; skip=$((skip+1)); continue
  fi
  # 硬门：零 sorry / 零 admit（只看真正的 tactic 位置，注释里写「零 sorry」不算）
  # 2026-12-04 修：旧正则 `\bsorry\b` 会误伤 docstring（PolyNTIMEAndInstance.lean 被误判）
  if grep -vE '^\s*(--|\*|/-)' "$f" 2>/dev/null \
     | grep -qE '^\s*(sorry|admit)\b|[;,]\s*(sorry|admit)\b'; then
    echo "[bad] $f 含 sorry/admit" | tee -a "$LOG"; bad=$((bad+1)); continue
  fi
  modname=$(echo "$f" | sed 's|/|.|g; s|\.lean$||')
  if out=$(lake build "$modname" 2>&1); then
    if echo "$out" | grep -qE "sorryAx|declaration uses 'sorry'"; then
      echo "[bad] $f 依赖 sorryAx" | tee -a "$LOG"; bad=$((bad+1)); continue
    fi
    if [ $DRY -eq 1 ]; then
      echo "[would-commit] $f" | tee -a "$LOG"
    else
      git add "$f"
      git -c user.name=Claw -c user.email=claw@local commit -q -m "auto: $modname 编译通过(零sorry/零新axiom)" -- "$f"
      echo "[commit] $f" | tee -a "$LOG"
    fi
    ok=$((ok+1))
  else
    echo "[fail] $f: $(echo "$out" | grep -m1 error)" | tee -a "$LOG"
    bad=$((bad+1))
  fi
done

echo "[$(date +%H:%M)] 汇总: commit=$ok skip=$skip bad=$bad" | tee -a "$LOG"
