#!/usr/bin/env bash
# verify_core_width3.sh — 6-cube 25 点链（Width3Capacity7*）的核心快速门
#
# 与 verify_all.sh 行为一致（逐条串行 `timeout $LIMIT lake env lean`、
# PASS/FAIL、失败打印前 3 条错误并退出非 0、末尾汇总），但清单只有这条链的 7 条。
# 这是 verify_all.sh 的【子集】，不是替代；全库校验仍用 verify_all.sh。
#
# 用法：bash verify_core_width3.sh   （或 ./verify_core_width3.sh）

set -u

cd "$(dirname "$0")" || exit 1

export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"

if command -v timeout >/dev/null 2>&1; then
  TO="timeout"
elif command -v gtimeout >/dev/null 2>&1; then
  TO="gtimeout"
else
  echo "FATAL: 找不到 timeout / gtimeout" >&2
  exit 2
fi

# 默认 400s。Width3Capacity7Tables 单独放宽到 600s：
# 实测单文件 216s（空载）/ 362s（有并发编译），400s 在多线并跑时余量不足。
LIMIT=400
LIMIT_Tables=600

# 清单（7 条，按 import 依赖排序）：
#   Tables ← Extremal / Assembly / Witness310 ← Exact ← Cor158 ← Summary
FILES=(
  Width3Capacity7Tables
  Width3Capacity7Extremal
  Width3Capacity7Assembly
  Width3Capacity7Witness310
  Width3Capacity7Exact
  Width3Capacity7Cor158
  Width3Capacity7Summary
)

passed=0
failed=0
declare -a failed_names=()
start_all=$(date +%s)

log_dir="$(mktemp -d /tmp/pnp_verify_core_width3.XXXXXX)"

for name in "${FILES[@]}"; do
  src="PvsNP/${name}.lean"
  if [ ! -f "$src" ]; then
    echo "FAIL  ${name}  (源文件不存在: $src)"
    failed=$((failed + 1)); failed_names+=("$name")
    break
  fi
  # 单条限时：Tables 用 600，其余用 400
  lim=$LIMIT
  if [ "$name" = "Width3Capacity7Tables" ]; then
    lim=$LIMIT_Tables
  fi
  log="$log_dir/${name}.log"
  t0=$(date +%s)
  "$TO" "$lim" lake env lean "$src" >"$log" 2>&1
  rc=$?
  t1=$(date +%s)
  dt=$((t1 - t0))

  if [ $rc -eq 0 ]; then
    echo "PASS  ${name}  (${dt}s)"
    passed=$((passed + 1))
  else
    if [ $rc -eq 124 ]; then
      echo "FAIL  ${name}  (超时 ${lim}s)"
    else
      echo "FAIL  ${name}  (rc=${rc}, ${dt}s)"
    fi
    errs=$(grep -n -i -m 3 -E 'error|错误' "$log" || true)
    if [ -z "$errs" ]; then
      errs=$(head -n 3 "$log")
    fi
    echo "----- 前 3 行错误 -----"
    printf '%s\n' "$errs"
    echo "----- 完整日志: $log -----"
    failed=$((failed + 1)); failed_names+=("$name")
    break
  fi
done

end_all=$(date +%s)
total=$((end_all - start_all))

echo
echo "================================"
echo "${passed} passed, ${failed} failed"
echo "总耗时 ${total}s（清单 ${#FILES[@]} 条）"
if [ $failed -ne 0 ]; then
  echo "失败项: ${failed_names[*]}"
fi
echo "日志目录: $log_dir"
echo "================================"

[ $failed -eq 0 ] || exit 1
