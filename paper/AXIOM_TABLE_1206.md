# AXIOM_TABLE_1206 — 主定理 × 信任基 总表

- 日期：2026-12-07 01:05（Asia/Shanghai）；只读作业，未编译、未改任何 `.lean`、未改 `verify_all.sh`、未碰 `Haken*` / `Resolution*` 源码。
- 对象：`verify_all.sh` 的 `FILES=(...)` 清单，**157 条**（`awk` 实测，无重复项；HEAD `d93d353` 已把清单头同步为 157）。
- 数字来源：全部为 grep / 字符级剥注释脚本实测，见 §1、§7；不取任何“估计值”。
- 已有的公理账底稿：`paper/AXIOM_SWEEP_1206.md`（2026-12-07 00:50 复测版，157 条）、`paper/AUDIT_W3_1206.md`（§5d 链）、`paper/AUDIT_AXIOMS_1206.md`（Haken 链 + FSS）、`paper/ARTIFACT.md` §2.2 / §7 / §8。

---

## 0. 一行结论

**这套 artifact 的信任基 = 3 条 Lean 内核公理（`propext`、`Classical.choice`、`Quot.sound`）+ 27 条 `native_decide` 生成的私有公理（`*._native.native_decide.ax_1_1`，全部集中在 `Width3Capacity7*` 家族）；显式 `axiom` 声明 0 条、`sorry` 0 条、`admit` 0 条。**

清单 157 个模块中：**148 个** 只依赖内核三件套（4096 条常量），**9 个** 额外依赖上述 27 条 native 公理（62 条常量）；`sorryAx` 与自定义 `axiom` 均为 **0 文件 / 0 常量**。

---

## 1. 口径与实测方法

1. **清单**：`awk` 从 `verify_all.sh` 的 `FILES=(...)` 抽出，得 157 个名字，`sort | uniq -d` 为空。
2. **源码计数**：用 `/tmp/strip_lean.py`（字符级状态机，剥嵌套 `/- … -/` 块注释、`--` 行注释，保留字符串字面量）得到“代码区”，再对代码区统计
   - `native_decide` 出现次数：`grep -o 'native_decide'`
   - 显式公理：行首 `axiom <name>`（`grep -rn '^\s*axiom ' PvsNP/*.lean` 全库 0 命中）
   - `sorry` / `admit`：`grep -o '\bsorry\b'` / `'\badmit\b'`
3. **为什么必须剥注释**：本仓库文档头大量出现“零 `sorry`”“`native_decide` 机检”等字样。裸 grep 在 157 个文件上得 `sorry` **123 行**、`native_decide` **95 次**；剥注释后分别为 **0** 和 **27**。裸数字不可引用。
4. **公理闭包**：直接读 12-07 00:50 的 `#print axioms` 全量产物 `out/axiom_sweep_20261207_005217/dirty.tsv`（157 模块 / 4158 条声明，逐条打印），按 `native_decide\.ax_` 计名，`sort -u` 去重。
5. **`known ax` 列**：该模块（含传递继承）在 `dirty.tsv` 中出现过的不同 `ax_*` 条数；「模块自身源码 `native_decide`」与「闭包里的 ax 条数」是两个量，分列，不混。

---

## 2. 汇总数字（三个必答数）

| 项 | 实测值 | 命令/来源 |
|---|---:|---|
| 清单模块数 | **157** | `awk` on `FILES=(...)` |
| **`native_decide` 总次数（代码区）** | **27** | 剥注释后 `grep -o` 求和 |
| `native_decide` 裸 grep（含注释） | 95 | `grep -o` 求和 |
| **显式 `axiom` 声明总数** | **0** | 剥注释后行首匹配；全库 `^\s*axiom ` 亦 0 |
| **`sorry` 总数（代码区）** | **0** | 剥注释后 `\bsorry\b` |
| `sorry` 裸 grep（含注释） | 123 行 | 全部在 `/-! … -/` 文档头 |
| `admit` 总数 | **0** | 剥注释后 |
| 依赖 native 公理的模块 | **9** | `dirty.tsv` 按 module 去重 |
| 不同 native 私有公理 `ax_*` | **27** | `grep -o …native_decide\.ax_… \| sort -u \| wc -l` |
| 完全干净的模块 | **148** | 4158 − 62 条 native 常量所在 9 个模块之外 |
| 源码里直接写 `native_decide` 的模块 | **5** | Tables / Extremal / Assembly / Exact / Witness310 |
| 自带 `#print axioms` 自检记录的模块 | **37**（共 257 处） | `grep -c "#print axioms"` |

> 与首测（12-06 23:30，141 条）的差：当时 15 文件 / 87 常量 / 168 条 ax；12-07 00:50 复测已把 `HakenTailBound`、`HakenBadCountGap`、`HakenSurvivalProof`、`TermCapacity` 等处的 `native_decide` 换成内核 `decide`/`interval_cases`，27 条 ax 只剩 `Width3Capacity7*` 家族。**引用旧数字（168 条）会过时。**

---

## 3. 主定理 → 信任基（论文可直接引）

| 论文位置 | 代表定理（模块.定理） | 信任基 | 说明 |
|---|---|---|---|
| 结论 §1（oracle 分离） | `Verifier.bgs_separation` | 三件套 | **不在 157 清单内**（`PvsNP/Verifier.lean`），`BGSStage.bgs_separation_unconditional` 为同命题重证接口 |
| §2 支撑一（PARITY DNF） | `ParityDnfTight.parity_dnf_exact` | 三件套 | 无条件，无前件 |
| §2 支撑一（PARITY CNF） | `ParityCnfLower.parity_cnf_sharp` | 三件套 | 无条件 |
| §2 支撑二（AC⁰ 算不出 PARITY） | `ACC0NoParity.acc0_no_parity_of_depth` | 三件套 | 域 F、`(2:F)≠0`、深度受限为前件 |
| §2 支撑二（扩到二元 XOR） | `ACC0BinaryXor.binXor_no_parity_at_1025` | 三件套 | 封闭读数 n=1025、深度 10 |
| §2 支撑三（Resolution 宽度） | `ResolutionWidth.php_width_ge` | 三件套 | 宽度下界 n，无规模后果 |
| §2 支撑三（结构宽下界） | `HakenStructWidth.struct_width_ge_k` | 三件套 | 首测与复测均 clean |
| p6 | `CnfParity.no_small_depth2_full` | 三件套 | ARTIFACT §2.2 实测 |
| p7 | `MajorityParity.depth3_lower_sharp` | 三件套 | 同上 |
| p8 | `PRFSparse.sparse_nonvacuous`（ns `Advantage`） | 三件套 | 屏障骨架，非定理机检 |
| p9 / §5b | `NatWidth2Bridge.*`、`CoverageWitness.*` | 三件套 | 见 ARTIFACT §5b |
| **§5d 主链（25 点 ≤ 310）** | `Width3Capacity7Assembly.assembly_25_le_310` | 三件套 + **11 条 ax** | 9 条 Asm + 2 条 Tab |
| **§5d（≤ 306）** | `Width3Capacity7Exact.assembly_25_le_306` | 三件套 + **18 条 ax** | Asm 11 + Exact 7 |
| **§5d（精确最大值 306）** | `Width3Capacity7Exact.exact_max_306` | 三件套 + **20 条 ax** | Asm 11 + Exact 8 + Witness310 1 |
| **§5d（单点入口）** | `Width3Capacity7Summary.width3_25_exact` | 三件套 + **20 条 ax** | 继承自 Exact |
| **§5d（否命题）** | `Width3Capacity7No307.no_307` | 三件套 + **20 条 ax** | 继承自 Exact |
| §5d（无序对 ≤153） | `Width3Capacity7Cor158.unordered_le_153` | 三件套 + **20 条 ax** | 继承自 Exact |
| FSS / AR1 | `FssAssembly.fss_step`、`CircuitDnfBridge.*` | 三件套 | AUDIT_AXIOMS_1206 全 clean |
| LADDER | `Parity6Search.parity6four_computes` | 三件套 | 6-cube 小表 |
| SliceGap（条件式） | `SliceGapSuffices.*` | 三件套 | 前件可满足性未证，只算条件式 |
| Dock | `DockSingleQuery.dock_singleQuery` | 三件套 | 仅 propext/Quot.sound/Choice（commit 6a94a8d 记录） |

> 一句话读法：**除 §5d 的 6-cube 25 点链之外，论文里所有主定理的公理闭包都只有内核三件套。**

---

## 4. 依赖 native 公理的 9 个模块（逐条可核对）

| 模块 | 源码 `native_decide` 次数 | 闭包内不同 `ax_*` | 自身/继承 | 涉及声明 |
|---|---:|---:|---|---|
| `Width3Capacity7Tables` | 2 | 2 | 自身（`f4_fact`、`u4_vec`） | 3 条声明脏（`u4_fact` 传递） |
| `Width3Capacity7Extremal` | 4 | 6 | 自身 4 + Tab 2 | 6 条声明 |
| `Width3Capacity7Assembly` | 11 | 13 | 自身 11 + Tab 2 | 22 条声明 |
| `Width3Capacity7Exact` | 9 | 20 | 自身 9 + Asm 11 | 16 条声明 |
| `Width3Capacity7Witness310` | 1 | 1 | 自身（`T306_count`） | 1 条 |
| `Width3Capacity7No307` | 0 | 20 | 继承 Exact | 6 条（全部 no_* 否命题） |
| `Width3Capacity7Cor158` | 0 | 20 | 继承 Exact | 5 条 |
| `Width3Capacity7Summary` | 0 | 20 | 继承 Exact | 1 条（单点入口） |
| `Width3Capacity7Coverage` | 0 | 2 | 继承 Asm（`arith_tight`、`range25_count`） | 2 条 |

**27 条 `ax_*` 的全名（`sort -u` 后，可逐条 grep 核对）**：

```
Asm (11):    arith_adj, arith_adj5, arith_bound, arith_opp, arith_same,
             arith_tight, lo_inj, lo_mem, pc16_zero, range25_count, step_pt
Exact (9):   arith_dichotomy, boundF_le_306, cls_allowed, cls_bound, d6_eq,
             size_mem, u4_DE, u4_ED, u4_EE
Ext (4):     arith_adj, arith_opp, arith_same, step_pt
Tab (2):     f4_fact, u4_vec
Witness (1): T306_count
```

计数：11 + 9 + 4 + 2 + 1 = **27**。全部形如 `PvsNP.Width3Capacity7*.‹名›._native.native_decide.ax_1_1`；**无一条**是 `Lean.ofReduceBool`、`Lean.trustCompiler` 或手写 `axiom`（全库 grep 0 命中）。

它们对应的数据：`Tab.f4_fact` ← 17 项 `f4tab`（`(range 16).powerset` 全枚举）；`Tab.u4_vec` ← 17×17 `U4tab`；`Asm.arith_bound` ← 2616 组块大小算术极值；`Exact.boundF_le_306` ← `{1,2,4,5,7,8}` 上的 306 穷举；`Exact.cls_*` ← 显式极值集枚举 + 六张查找表。

---

## 5. 这条信任基到底假设了什么

- **3 条内核公理**：`propext`（命题外延）、`Classical.choice`（选择公理）、`Quot.sound`（商类型可靠性）——Lean/Mathlib 的标准三件套，任何主流形式化都接受。
- **27 条 native 公理**：`native_decide` 把命题交给编译器生成的 VM 求值，求值成功即登记一条私有公理。**信任假设是“Lean 编译器 + VM 正确”，不是任何数学假设。** 每条都能点名到「文件 / 定理 / 枚举表规模」。
- 零 `sorry`、零 `admit`、零手写 `axiom` → 没有“假证明”入口；剩下的唯一口子就是上面 27 条有限穷举，规模都是 16 点表 / 25 点分类 / 306 组合这类可人工复核的小表。
- 若要“纯内核可查”（零信任扩展），唯一要改的就是这 5 个源文件里的 27 处 `native_decide`（换成 `decide`/`norm_num`/显式 `Fin` 枚举证明）。

---

## 6. 与旧审计的差异（引用前必看）

| 报告 | 清单 | native 文件 / 常量 / ax | 备注 |
|---|---:|---|---|
| `AXIOM_SWEEP_1206` 首测（12-06 23:30） | 141 | 15 / 87 / **168** | 清理前，含 Haken 链 |
| `AXIOM_SWEEP_1206` 复测（12-07 00:50） | **157** | **9 / 62 / 27** | 清理后，只剩 `Width3Capacity7*` |
| `AUDIT_W3_1206`（12-06 22:30） | 5（§5d 链） | — / — / 26 | 当时 Tab 有 3 条（含 `dg_le_four`），清理后 Tab 2 条、全库 27 条 |
| `AUDIT_AXIOMS_1206`（12-06） | 29（Haken+FSS） | 2 / 13 / 135 | **已过时**：`HakenTailBound` 12-07 已改内核 `decide`，135 条归零 |
| **本表（12-07）** | **157** | **9 / 62 / 27** | 与复测一致；主定理级计数为逐定理实测 |

---

## 7. 复现命令

```bash
cd projects/frontier/p-vs-np-lean
# 1) 清单（157 条）
awk '/^FILES=\(/{f=1;next} f&&/^\)/{f=0} f&&/^[[:space:]]*[A-Za-z0-9_]+[[:space:]]*$/{gsub(/[[:space:]]/,"");print}' verify_all.sh | wc -l   # → 157

# 2) 代码区计数（需 /tmp/strip_lean.py，见 §1；不改仓库）
python3 /tmp/count_axioms.py     # → 27 / 0 / 0

# 3) 公理闭包（不编译，读已有产物；重跑用 tools/axiom_sweep.sh）
grep -o 'PvsNP\.[A-Za-z0-9_.]*_native\.native_decide\.ax_[0-9_]*' \
  out/axiom_sweep_20261207_005217/dirty.tsv | sort -u | wc -l   # → 27

# 4) 逐定理抽查（需编译，本次未跑）
printf 'import PvsNP.Width3Capacity7Exact\n#print axioms PvsNP.Width3Capacity7Exact.exact_max_306\n' >/tmp/t.lean
lake env lean /tmp/t.lean | head -3
```

---

## 8. 边界（不声称的东西）

- 本表只覆盖 `verify_all.sh` 的 **157** 条清单；`PvsNP/` 下另有约 1400 个模块与 `ReadsWithinTheorem` 不在本表（后者仅 CI 构建，见 ARTIFACT §7.1）。清单外模块（如 `Verifier`）的定理按其自身文件头 `#print axioms` 记录引用，本表只标注「清单外」。
- 「公理闭包干净」≠「定理非平凡」≠「前件可满足」。前件空真问题属各自 `paper/AUDIT_*` 的范围（例如 `SliceGapFor` 至今无实例，只能算条件式）。
- `native_decide` 的语义信任无法用 `#print axioms` 消除——它正是 `#print axioms` 会打印出来的那 27 条。

---

## 附录 A：157 个清单模块逐条计数

（`源码 native_decide` = 代码区出现次数；`已知 ax 条数` = 该模块闭包内不同 `ax_*` 条数，含继承；「clean」= 只依赖 `propext / Classical.choice / Quot.sound`。）

| 模块 | 源码 `native_decide` | 已知 ax 条数（含继承） | 备注 |
|---|---:|---:|---|
| `ParityDnf` | 0 | 0 | clean（仅三件套） |
| `Target` | 0 | 0 | clean（仅三件套） |
| `CnfParity` | 0 | 0 | clean（仅三件套） |
| `DnfSharp3` | 0 | 0 | clean（仅三件套） |
| `Duality` | 0 | 0 | clean（仅三件套） |
| `DecisionTree` | 0 | 0 | clean（仅三件套） |
| `DegreeVsSize` | 0 | 0 | clean（仅三件套） |
| `Gf3Parity` | 0 | 0 | clean（仅三件套） |
| `AndDegree` | 0 | 0 | clean（仅三件套） |
| `CoverTradeoff` | 0 | 0 | clean（仅三件套） |
| `Parity3Construct` | 0 | 0 | clean（仅三件套） |
| `Depth3Normalize` | 0 | 0 | clean（仅三件套） |
| `Cnf3Parity` | 0 | 0 | clean（仅三件套） |
| `TermCapacity` | 0 | 0 | clean（仅三件套） |
| `Depth3LowerGeneral` | 0 | 0 | clean（仅三件套） |
| `MajorityParity` | 0 | 0 | clean（仅三件套） |
| `MajorityParityExample` | 0 | 0 | clean（仅三件套） |
| `NaturalProofsMechanism` | 0 | 0 | clean（仅三件套） |
| `AdvantageBarrier` | 0 | 0 | clean（仅三件套） |
| `AdvantageBarrierCircuit` | 0 | 0 | clean（仅三件套） |
| `AdvantageBarrierEscapes` | 0 | 0 | clean（仅三件套） |
| `PRFStrength` | 0 | 0 | clean（仅三件套） |
| `PRFSparse` | 0 | 0 | clean（仅三件套） |
| `Boundary` | 0 | 0 | clean（仅三件套） |
| `Depth3LowerCNF` | 0 | 0 | clean（仅三件套） |
| `Depth3AllGates` | 0 | 0 | clean（仅三件套） |
| `NatWidth2Bridge` | 0 | 0 | clean（仅三件套） |
| `CoverageWitness` | 0 | 0 | clean（仅三件套） |
| `NatWidth2Structural` | 0 | 0 | clean（仅三件套） |
| `SubcubeHalf` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity5Upper` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity5Moments` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity5Eq` | 0 | 0 | clean（仅三件套） |
| `ModThreeDegreeComp` | 0 | 0 | clean（仅三件套） |
| `CircDegreeDepth` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity6` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity6Witness` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity7` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity7Witness` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity7Face` | 0 | 0 | clean（仅三件套） |
| `EvenCovered` | 0 | 0 | clean（仅三件套） |
| `PigeonholeN` | 0 | 0 | clean（仅三件套） |
| `SymmetricBound` | 0 | 0 | clean（仅三件套） |
| `SymmetricBoundCapacity` | 0 | 0 | clean（仅三件套） |
| `Dnf` | 0 | 0 | clean（仅三件套） |
| `RestrictionBase` | 0 | 0 | clean（仅三件套） |
| `SwitchingStatement` | 0 | 0 | clean（仅三件套） |
| `TreeToDnfCnf` | 0 | 0 | clean（仅三件套） |
| `BarrierEscape` | 0 | 0 | clean（仅三件套） |
| `BruteForceNonConstructive` | 0 | 0 | clean（仅三件套） |
| `ModTwoDegreeLowerBound` | 0 | 0 | clean（仅三件套） |
| `ACC0NoParity` | 0 | 0 | clean（仅三件套） |
| `ACC0ModBinary` | 0 | 0 | clean（仅三件套） |
| `ACC0ModBinaryCircuit` | 0 | 0 | clean（仅三件套） |
| `ACC0BinaryXor` | 0 | 0 | clean（仅三件套） |
| `ACC0UnboundedGuard` | 0 | 0 | clean（仅三件套） |
| `THRDegreeFail` | 0 | 0 | clean（仅三件套） |
| `FssAssembly` | 0 | 0 | clean（仅三件套） |
| `CircuitDnfBridge` | 0 | 0 | clean（仅三件套） |
| `ShortClause` | 0 | 0 | clean（仅三件套） |
| `ParityDnfLower` | 0 | 0 | clean（仅三件套） |
| `ParityDnfTight` | 0 | 0 | clean（仅三件套） |
| `ParityCircuitGap` | 0 | 0 | clean（仅三件套） |
| `ParityCnfLower` | 0 | 0 | clean（仅三件套） |
| `PHP` | 0 | 0 | clean（仅三件套） |
| `PHPLower` | 0 | 0 | clean（仅三件套） |
| `ResolutionWidth` | 0 | 0 | clean（仅三件套） |
| `ResolutionRestriction` | 0 | 0 | clean（仅三件套） |
| `PHPRestriction` | 0 | 0 | clean（仅三件套） |
| `RestrictRefutation` | 0 | 0 | clean（仅三件套） |
| `WStepElim` | 0 | 0 | clean（仅三件套） |
| `SizeWidthConditional` | 0 | 0 | clean（仅三件套） |
| `HakenSurvival` | 0 | 0 | clean（仅三件套） |
| `HakenMeasure` | 0 | 0 | clean（仅三件套） |
| `PHPRestrictEmbed` | 0 | 0 | clean（仅三件套） |
| `HakenIterate` | 0 | 0 | clean（仅三件套） |
| `PHPRestrictBridge` | 0 | 0 | clean（仅三件套） |
| `HakenStep` | 0 | 0 | clean（仅三件套） |
| `HakenEncode` | 0 | 0 | clean（仅三件套） |
| `RestrictDiff` | 0 | 0 | clean（仅三件套） |
| `HakenVacuity` | 0 | 0 | clean（仅三件套） |
| `HakenTrans` | 0 | 0 | clean（仅三件套） |
| `HakenWidthWFix` | 0 | 0 | clean（仅三件套） |
| `HakenNoDropCount` | 0 | 0 | clean（仅三件套） |
| `HakenEncodeProof` | 0 | 0 | clean（仅三件套） |
| `HakenSpaceFix` | 0 | 0 | clean（仅三件套） |
| `HakenWideSetCount` | 0 | 0 | clean（仅三件套） |
| `HakenOldWrapperFalse` | 0 | 0 | clean（仅三件套） |
| `HakenWidthInjective` | 0 | 0 | clean（仅三件套） |
| `HakenAssembly` | 0 | 0 | clean（仅三件套） |
| `HakenSpaceV3` | 0 | 0 | clean（仅三件套） |
| `HakenOneShotCount` | 0 | 0 | clean（仅三件套） |
| `HakenSpaceV4` | 0 | 0 | clean（仅三件套） |
| `HakenOneShotJoint` | 0 | 0 | clean（仅三件套） |
| `HakenTailBound` | 0 | 0 | clean（仅三件套） |
| `HakenStandardize` | 0 | 0 | clean（仅三件套） |
| `HakenBipolar` | 0 | 0 | clean（仅三件套） |
| `HakenBipolarWidth` | 0 | 0 | clean（仅三件套） |
| `HakenBipolarCount` | 0 | 0 | clean（仅三件套） |
| `HakenWidthUpgrade` | 0 | 0 | clean（仅三件套） |
| `HakenNoGo` | 0 | 0 | clean（仅三件套） |
| `HakenBiasedWeight` | 0 | 0 | clean（仅三件套） |
| `HakenBiasedWeightGen` | 0 | 0 | clean（仅三件套） |
| `HakenBiasedSanity` | 0 | 0 | clean（仅三件套） |
| `HakenStructRestrict` | 0 | 0 | clean（仅三件套） |
| `HakenStructWidth` | 0 | 0 | clean（仅三件套） |
| `HakenStructCount` | 0 | 0 | clean（仅三件套） |
| `HakenGoodRestrict` | 0 | 0 | clean（仅三件套） |
| `HakenGoodCount` | 0 | 0 | clean（仅三件套） |
| `HakenTwoXBarrier` | 0 | 0 | clean（仅三件套） |
| `HakenBadBoundCore` | 0 | 0 | clean（仅三件套） |
| `HakenResidualInv` | 0 | 0 | clean（仅三件套） |
| `HakenInductionNew` | 0 | 0 | clean（仅三件套） |
| `ResolutionSizeWidth` | 0 | 0 | clean（仅三件套） |
| `ResolutionRestrictionLemma` | 0 | 0 | clean（仅三件套） |
| `HakenSurvivalProof` | 0 | 0 | clean（仅三件套） |
| `HakenSurvivalImpact` | 0 | 0 | clean（仅三件套） |
| `HakenStructureProof` | 0 | 0 | clean（仅三件套） |
| `HakenWideTail` | 0 | 0 | clean（仅三件套） |
| `HakenBWAssembly` | 0 | 0 | clean（仅三件套） |
| `HakenBadCountGap` | 0 | 0 | clean（仅三件套） |
| `HakenTailClean` | 0 | 0 | clean（仅三件套） |
| `HakenMonotone` | 0 | 0 | clean（仅三件套） |
| `HakenUnitStepFam` | 0 | 0 | clean（仅三件套） |
| `SliceGapDecide` | 0 | 0 | clean（仅三件套） |
| `SliceGapSuffices` | 0 | 0 | clean（仅三件套） |
| `NaturalBarrierToy` | 0 | 0 | clean（仅三件套） |
| `NaturalBarrierFamilies` | 0 | 0 | clean（仅三件套） |
| `SliceQMachine` | 0 | 0 | clean（仅三件套） |
| `OracleSimSpace` | 0 | 0 | clean（仅三件套） |
| `FinalStateDock` | 0 | 0 | clean（仅三件套） |
| `DockSingleQuery` | 0 | 0 | clean（仅三件套） |
| `QueryCacheSemantics` | 0 | 0 | clean（仅三件套） |
| `NaturalBarrierUniverse` | 0 | 0 | clean（仅三件套） |
| `Pc16ClosedForm` | 0 | 0 | clean（仅三件套） |
| `HakenLayerBridge` | 0 | 0 | clean（仅三件套） |
| `HakenWidthTransfer` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity8Face` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity8Witness` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity9Face` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity9Witness` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity10Face` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity10Witness` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity11Face` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity11Witness` | 0 | 0 | clean（仅三件套） |
| `Parity6Search` | 0 | 0 | clean（仅三件套） |
| `ApproxTable` | 0 | 0 | clean（仅三件套） |
| `Width3Capacity7Tables` | 2 | 3 | 自身 2 处 native → 2 条 ax；3 条声明脏 |
| `Width3Capacity7Extremal` | 4 | 6 | 自身 4 处 native → 4 条；继承 Tab 2 → 6 条 |
| `Width3Capacity7Assembly` | 11 | 13 | 自身 11 处 native → 11 条；+Tab 2 → 13 条；主定理 assembly_25_le_310 带 11 条 |
| `Width3Capacity7Witness310` | 1 | 1 | 自身 1 处 → T306_count 1 条 |
| `Width3Capacity7Exact` | 9 | 20 | 自身 9 处 native → 9 条；+Asm 11 → 20 条；exact_max_306 带 20 条 |
| `Width3Capacity7Cor158` | 0 | 20 | 无源码 native；继承 Exact 20 条（unordered_le_153 等） |
| `Width3Capacity7Summary` | 0 | 20 | 无源码 native；继承 Exact 20 条（width3_25_exact 单点入口） |
| `Width3Capacity7No307` | 0 | 20 | 无源码 native；继承 Exact 20 条（no_307/308/309/not_310） |
| `Width3Capacity7Coverage` | 0 | 2 | 无源码 native；继承 Asm arith_{tight,range25_count} 2 条 |

