#!/usr/bin/env bash
# verify_all.sh — 一键复现 paper/ARTIFACT.md 列出的 Lean 文件清单
#
# 规则：
#   * 只逐条串行执行 `lake env lean PvsNP/<文件>.lean`，绝不跑 `lake build` 全库
#   * 每条都套 `timeout $LIMIT`（默认 600s；单文件最重的是 Width3Capacity7Tables，实测 216s（空载）~362s（有并发编译））
#   * 通过打 PASS，失败打 FAIL 并立刻打印前 3 条错误行后退出
#   * 末尾汇总 "N passed, M failed"
#   * 可重复跑；除固定清单顺序外不依赖任何状态
#
# 清单：162 条（2026-12-07 01:06 awk 实测；各段来源见下方注释，逐段计数以 awk 实测为准）
#
# 排除项：PvsNP/ReadsWithinTheorem.lean
#   该文件单文件编译内存峰值约 9.9GB（交换区打满 8GB），在普通机器上无法完成，
#   是全库 4654/4655 中唯一失败的构建目标。见 paper/ARTIFACT.md §7.1。
#
# 用法：bash verify_all.sh   （或 ./verify_all.sh）

set -u

cd "$(dirname "$0")" || exit 1

export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"

# 选一个可用的 timeout 实现
if command -v timeout >/dev/null 2>&1; then
  TO="timeout"
elif command -v gtimeout >/dev/null 2>&1; then
  TO="gtimeout"
else
  echo "FATAL: 找不到 timeout / gtimeout" >&2
  exit 2
fi
LIMIT=600
# 单文件放宽（并发编译时 Width3Capacity7Tables 实测 405s，见 2026-12-06 核心门实跑）
LIMIT_Tables=900

# ---- 文件清单（顺序固定，来源：paper/ARTIFACT.md §3.1 §4.1 §5.1 §5b §6）----
FILES=(
  # p1 头条（BGS 塌缩 / oracle 分离 / PSPACE ⊆ OracleP）——2026-12-07 01:05 补入：
  # 此前 5 条全不在清单里，审稿人跑一键复现一条主结论都复现不出来（CLAIMS_MIN 发现）
  # 依赖顺序：Verifier → BGSStage → Collapse → AlgCollapseUncond → CollapseExactD0Final
  Verifier
  BGSStage
  Collapse
  AlgCollapseUncond
  CollapseExactD0Final
  # p6（§3.1，10 个）
  ParityDnf
  Target
  CnfParity
  DnfSharp3
  Duality
  DecisionTree
  DegreeVsSize
  Gf3Parity
  AndDegree
  CoverTradeoff
  # p7（§4.1，7 个）
  Parity3Construct
  Depth3Normalize
  Cnf3Parity
  TermCapacity
  Depth3LowerGeneral
  MajorityParity
  MajorityParityExample
  # p8（§5.1，6 个）
  NaturalProofsMechanism
  AdvantageBarrier
  AdvantageBarrierCircuit
  AdvantageBarrierEscapes
  PRFStrength
  PRFSparse
  # p9（§5b，5 个）
  Boundary
  Depth3LowerCNF
  Depth3AllGates
  NatWidth2Bridge
  CoverageWitness
  # p9 支撑模块（§5b.2，3 个；2026-12-04 补入，清单 30→33）
  NatWidth2Structural
  SubcubeHalf
  Width3Capacity
  # n=5 宽 3 容量收口 + MOD₃ 复合次数（4 个；2026-12-04 深夜补入，清单 33→37）
  Width3Capacity5Upper
  Width3Capacity5Moments
  Width3Capacity5Eq
  ModThreeDegreeComp
  # 深度 d 的次数界（1 个；2026-12-05 补入，清单 56→57；import ModThreeDegreeClose/Comp，故排在 MOD₃ 之后）
  CircDegreeDepth
  # n=6 宽 3 容量收口（2 个；2026-12-04 深夜补入，清单 37→39；Witness import 6，必须排在后）
  Width3Capacity6
  Width3Capacity6Witness
  # n=7 宽 3 容量（2 个；2026-12-05 补入，清单 39→41；Witness import 前者，必须排在后）
  Width3Capacity7
  Width3Capacity7Witness
  # n=7 宽 3 容量面拆分收窄 27→26（1 个；2026-12-05 补入，清单 43→44；import 上面两个模块，必须排在其后）
  Width3Capacity7Face
  # 偶点覆盖单向引理（1 个；2026-12-05 补入，清单 41→42）
  EvenCovered
  # 一般 n 鸽笼上界（1 个；2026-12-05 补入，清单 42→43；import EvenCovered，必须排在其后）
  PigeonholeN
  # 对称约束代数界（1 个；2026-12-05 补入，清单 61→62；(n-1)a+b≤c ∧ a+(n-1)b≤c ⇒ n(a+b)≤2c）
  SymmetricBound
  # 对称约束实例（1 个；2026-12-05 补入，清单 62→63；n=4/5/6/7 与 n=5 gap 对照）
  SymmetricBoundCapacity
  # AC⁰ 地基（2026-12-05 补入，清单 44→48；第 3 级起步，不是 switching lemma 本体）
  # 依赖顺序：SwitchingStatement 用到 RestrictionBase；TreeToDnfCnf import SwitchingStatement，必须排在其后
  # Dnf：被 RestrictionBase / SwitchingStatement / CircuitDnfBridge 三处 import，2026-12-06 依赖图审计补入
  Dnf
  RestrictionBase
  SwitchingStatement
  TreeToDnfCnf
  BarrierEscape
  # BruteForceNonConstructive：屏障地图链唯一未覆盖的一环（吃 BarrierEscape，含 8 条定理），
  # 2026-12-07 孤岛审计补入（清单 151→152）
  BruteForceNonConstructive
  # ACC⁰ / ACC⁰∘THR 三步计划的装配与负结果（本段 6 个；2026-12-05 起分批补入，最初 2 个使清单 57→59）
  # ACC0NoParity：S1 装配（有界扇入/深度 d/ModTrivial ⇒ PARITY 需 n ≤ 2^d）；
  #   import ACC0ModThreeConditional + ModTwoDegreeLowerBound，排在其后。
  # THRDegreeFail：S3 负结果（次数法对 THR 必然失效）；import ACC0Algebraize + ModTwoDegreeLowerBound。
  # ModTwoDegreeLowerBound：被 5 个条目 import（Gf3Parity/AndDegree/ACC0NoParity/THRDegreeFail/ACC0ModThreeConditional），2026-12-06 补入
  ModTwoDegreeLowerBound
  ACC0NoParity
  # ACC0ModBinary：S2-lite 接口（ModBinary 谓词 + polyOfGateB + 门级次数 ≤ 2D；偶校验 1-(x+y-2xy)）。
  ACC0ModBinary
  # ACC0ModBinaryCircuit：S2-full 电路级（polyValsB + degree_le_of_depth_binMod + 偶校验装配）。
  ACC0ModBinaryCircuit
  ACC0BinaryXor
  ACC0UnboundedGuard
  THRDegreeFail
  # FSS / AR1（2026-12-05 夜补入，清单 80→97）：FssAssembly 依赖 PHP 链 + FSS 机器；
  # CircuitDnfBridge 把电路转 DNF（toDNF_correct / circuit_parity_implies_wide）。
  FssAssembly
  CircuitDnfBridge
  # ShortClause：被 Parity3Construct / TermCapacity / Parity6Search import，2026-12-06 补入
  ShortClause
  ParityDnfLower
  ParityDnfTight
  ParityCircuitGap
  ParityCnfLower
  # PHP Resolution 宽度/Haken 链（63 个；2026-12-05 起分批补入，最初 32 个使清单 63→95）
  # 依赖顺序：PHPLower → ResolutionWidth → ResolutionRestriction → PHPRestriction →
  # RestrictRefutation → WStepElim；HakenSurvival → HakenMeasure → PHPRestrictEmbed →
  # HakenIterate → PHPRestrictBridge → HakenStep → HakenEncode → RestrictDiff →
  # HakenVacuity → HakenTrans；后半为 12-05 下午新增，按 import 排序。零 sorry、零新 axiom。
  # PHP：被 PHPLower / ResolutionWidth / PHPRestriction 三处 import，2026-12-06 依赖图审计补入（本段 63→64 个）
  PHP
  PHPLower
  ResolutionWidth
  ResolutionRestriction
  PHPRestriction
  RestrictRefutation
  WStepElim
  SizeWidthConditional
  HakenSurvival
  HakenMeasure
  PHPRestrictEmbed
  HakenIterate
  PHPRestrictBridge
  HakenStep
  HakenEncode
  RestrictDiff
  HakenVacuity
  HakenTrans
  HakenWidthWFix
  HakenNoDropCount
  HakenEncodeProof
  HakenSpaceFix
  HakenWideSetCount
  HakenOldWrapperFalse
  HakenWidthInjective
  HakenAssembly
  HakenSpaceV3
  HakenOneShotCount
  HakenSpaceV4
  HakenOneShotJoint
  HakenTailBound
  HakenStandardize
  HakenBipolar
  HakenBipolarWidth
  HakenBipolarCount
  HakenWidthUpgrade
  HakenNoGo
  HakenBiasedWeight
  HakenBiasedWeightGen
  HakenBiasedSanity
  HakenStructRestrict
  HakenStructWidth
  HakenStructCount
  HakenGoodRestrict
  HakenGoodCount
  HakenTwoXBarrier
  HakenBadBoundCore
  HakenResidualInv
  HakenInductionNew
  ResolutionSizeWidth
  ResolutionRestrictionLemma
  HakenSurvivalProof
  HakenSurvivalImpact
  HakenStructureProof
  HakenWideTail
  HakenBWAssembly
  HakenBadCountGap
  HakenTailClean
  HakenMonotone
  HakenUnitStepFam
  SliceGapDecide
  SliceGapSuffices
  NaturalBarrierToy
  NaturalBarrierFamilies
  SliceQMachine
  OracleSimSpace
  FinalStateDock
  DockSingleQuery
  QueryCacheSemantics
  NaturalBarrierUniverse
  Pc16ClosedForm
  HakenLayerBridge
  HakenWidthTransfer
  # n=8 宽 3 容量两端（2 个；2026-12-05 n=8 两端机检，清单 48→50）
  # Face 依赖 PigeonholeN（上面的清单里已先跑过），Witness 只依赖 Mathlib
  Width3Capacity8Face
  Width3Capacity8Witness
  # n=9/10/11 宽 3 容量两端（6 个；2026-12-05 补入，清单 50→56）
  # Face 复用 PigeonholeN/EvenCovered（上面已跑过），Witness import EvenCovered；Face 在前、Witness 在后
  # 注意：n=10 的 1024 点 decide 约 10s，n=11 的 2048 点 decide 约 22s，均为单文件重活
  Width3Capacity9Face
  Width3Capacity9Witness
  Width3Capacity10Face
  Width3Capacity10Witness
  Width3Capacity11Face
  Width3Capacity11Witness
  # LADDER（§6，2 个）
  Parity6Search
  ApproxTable
  # 6-cube 25 点极值核（本段 2 个；§5d 共 3 件，第 3 件 Assembly 列在下一段；2026-12-06 补入，清单 117→120）
  # 注意：Width3Capacity7Tables 是全清单最重的一条，单文件约 216s（两张 16 点表穷举），
  # 故本脚本的 LIMIT 从 300 放宽到 400s；Extremal 依赖它，必须排在后面。
  Width3Capacity7Tables
  Width3Capacity7Extremal
  # 6-cube 25 点装配（§5d 第 3 件；2026-12-06 补入，清单 119→120）
  # 主定理 assembly_25_le_310：T ⊆ {0..63}、#T = 25 ⇒ 距离 1/2 的有序点数 ≤ 310
  Width3Capacity7Assembly
  # 310 见证（§5d 第 3 件；2026-12-06 23:40 补入——此前一直漏列，被 Exact import 所以从没红过）
  Width3Capacity7Witness310
  # 25 点精确上界（§5d 第 4 件；2026-12-06 补入，清单 120→121）
  # assembly_25_le_306 + exact_max_306：精确最大值 306；单文件约 75s（本行补入后清单 129）
  Width3Capacity7Exact
  # 无序对 ≤153 <158 推论（2026-12-06 22:30 补入，清单 129→130；2.6s）
  Width3Capacity7Cor158
  # 单点入口定理 width3_25_exact（2026-12-06 22:40 补入，清单 130→131；3s）
  Width3Capacity7Summary
  # 否命题（2026-12-06 22:46 补入，清单 131→132）：no_307 / no_308 / no_309 / not_310
  Width3Capacity7No307
  # 划分完备（2026-12-06 22:45 补入，清单 132→133）：partition_complete，无漏组
  Width3Capacity7Coverage
  # 不在此列：ReadsWithinTheorem（9.9GB 内存，见文件头注释）
)

passed=0
failed=0
declare -a failed_names=()
start_all=$(date +%s)

log_dir="$(mktemp -d /tmp/pnp_verify_all.XXXXXX)"

for name in "${FILES[@]}"; do
  src="PvsNP/${name}.lean"
  if [ ! -f "$src" ]; then
    echo "FAIL  ${name}  (源文件不存在: $src)"
    failed=$((failed + 1)); failed_names+=("$name")
    break
  fi
  log="$log_dir/${name}.log"
  t0=$(date +%s)
  lim=$LIMIT
  if [ "$name" = "Width3Capacity7Tables" ]; then lim=$LIMIT_Tables; fi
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
    # 打印前 3 条错误行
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
