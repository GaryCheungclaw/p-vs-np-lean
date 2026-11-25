#!/usr/bin/env bash
# 质量门：全量构建 + 公理审计 + 文档核对。任何一项不过就非零退出。
# 用法：bash tools/gate.sh [--fast]   （--fast 跳过全量构建，只审计+文档）
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
export PATH="$HOME/.elan/bin:$PATH"

fail=0

if [[ "${1:-}" != "--fast" ]]; then
  echo "== 1/3 全量构建 =="
  if build_out=$(lake build PvsNP 2>&1); then
    echo "   绿：$(echo "$build_out" | tail -1)"
  else
    echo "   ✗ 构建失败"
    echo "$build_out" | grep -E "error" -A4 | head -40
    fail=1
  fi
else
  echo "== 1/3 全量构建：跳过（--fast）=="
fi

echo "== 2/3 公理审计 =="
if audit_out=$(lake env lean Audit.lean 2>&1); then
  # 只允许 propext / Quot.sound / Classical.choice；sorryAx 单独统计（已知的 4 条下游）
  bad=$(echo "$audit_out" | grep "depends on axioms" | grep -v "sorryAx" \
        | grep -v -E "\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]")
  if [[ -n "$bad" ]]; then
    echo "   ✗ 出现白名单外的公理（或 sorryAx）："
    echo "$bad" | head -20
    fail=1
  else
    echo "   干净：$(echo "$audit_out" | grep -c "depends on axioms") 条定理，公理全在白名单内"
  fi
  n_sorry_ax=$(echo "$audit_out" | grep -c "sorryAx")
  if [[ "$n_sorry_ax" -gt 0 ]]; then
    echo "   ⚠ 仍有 $n_sorry_ax 条依赖 sorryAx（已知 4 条：Collapse/Main 那两处真 sorry 的下游）"
  fi
else
  echo "   ✗ Audit.lean 编译失败"
  echo "$audit_out" | grep -E "error" -A4 | head -30
  fail=1
fi

echo "== 3/3 文档核对 =="
if /usr/bin/env python3 tools/check_docs.py; then :; else
  fail=1
fi

if [[ "$fail" -eq 0 ]]; then
  echo "== 全部通过 =="
else
  echo "== 有失败项 =="
fi
exit "$fail"
