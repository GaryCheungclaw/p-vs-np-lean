# AUDIT.md — 主定理定义链人工审计（夜战 A 车道）

- 目标：`PvsNP.pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`
- 仓库 HEAD：`e84fcd9`（2026-12-04）
- 工具链：`leanprover/lean4:v4.35.0`（`lean-toolchain` 与 `lakefile.toml` 均 pin 死；mathlib rev `v4.35.0`）
- 方法：从 `PvsNP/CollapseExactD0Final.lean` 出发做 import 闭包（**176 个 .lean**），在闭包内 grep `def/opaque/axiom/structure/abbrev/inductive/class`，再人工读关键定义；未通读仓库，未改任何 `.lean`。
- 结论先行：**主链上零 `axiom` / 零 `opaque` / 零 `sorry`**；主定理只依赖 Lean 三条标准公理；但"定义是否符合教科书口径"目前只有人工抽查，没有体系化审计（见 §4）。

---

## §1 定义阅读清单（40 条，按依赖从底到顶）

说明：
- "角色"列区分 **定义**（纯定义）、**假设**（`def … : Prop`，作为义务/前提出现）、**义务**（同上但已被证明无条件成立）。
- `OTM` 的六个小辅助（`answer/plain/ostep/orun/oinit/unfold`）合并为一行，其余逐个列。
- 表外基础骨架未单列：`TM.halted`（TuringMachine.lean:53）、`TM.init`（:62）、`TM.step`、`TM.run`（同文件），均为常规单带 TM 语义。
- 引用格式 `文件:行号`，路径相对 `PvsNP/`。

| # | 名字 | 位置 | 一句话 | 角色 |
|---|---|---|---|---|
| 1 | `Language` | TuringMachine.lean:25 | 语言 = `Set (List Bool)`，二进制串集合 | 定义(abbrev) |
| 2 | `TM` | TuringMachine.lean:33 | 单带确定性图灵机：`start/accept/reject/blank/inp/δ` | 定义(structure) |
| 3 | `Cfg` | TuringMachine.lean:42 | 格局：状态 + 左带 + 头格 + 右带（左带最近格在前） | 定义(structure) |
| 4 | `Cfg.space` | SpaceSim.lean:24 | 占用空间 = `left.length + 1 + right.length`（整条带，含头格） | 定义 |
| 5 | `configCount` | SpaceSim.lean:27 | 空间 `S` 下格局数上界 `k*(S+1)*(m+1)^S + 1` | 定义 |
| 6 | `TM.runInSpace` | SpaceSim.lean:30 | 带空间闸的运行：任一步超 `S` 即返回 `none` | 定义 |
| 7 | `acceptsInSpace` | SpaceSim.lean:64 | 在空间 `S` 内跑 `configCount` 步，接受则 `true`（`acceptsInSpaceBound` :58 为其限步版） | 定义 |
| 8 | `SpaceDecider` | SpaceSim.lean:77 | 四元组 `(k, m, M, d)`：机器 + 空间指数 `d`；PSPACE 的枚举单元 | 定义(structure) |
| 9 | `spaceLang` | SpaceSim.lean:134 | 单台 `SpaceDecider` 判定的语言（预算 `|x|^d+d`） | 定义 |
| 10 | `enumSpaceDecider` | SpaceSim.lean:112 | `ℕ → SpaceDecider` 的满射枚举（`Classical.choose`，另有 `_surjective` 定理） | 定义 |
| 11 | `PSPACE` | SpaceSim.lean:130 | `∃ s, ∀ x, x∈L ↔ acceptsInSpace s.M x (|x|^s.d + s.d)` | 定义 |
| 12 | `OTM` | Relativization.lean:24 | 单带 oracle 机：在 `TM` 上加 `ask/yes/no/wr` | 定义(structure) |
| 13 | `OCfg` | Relativization.lean:31 | oracle 格局 = 格局 + 查询缓冲 `buf` | 定义(structure) |
| 14 | `OTM.answer/plain/ostep/orun/oinit/unfold` | Relativization.lean:36/40/43/48/53/56 | 回答跳转并清缓冲；普通一步并写缓冲；一步分派；n 步运行；初始格局；询问树语义 | 定义×6 |
| 15 | `ODecidesInTime` | Relativization.lean:106 | 在 `T` 步内停机且接受 iff `x∈L`（`T` 为多项式 evaluate） | 定义 |
| 16 | `OracleP` | Relativization.lean:115 | `P^A` = 存在 OTM 与多项式 `p`，`ODecidesInTime M A L (p.eval ·)` | 定义 |
| 17 | `OracleNPSlice` | Relativization.lean:127 | `NP^A` 的 slice 形式：证书由 `W ∈ P^A` 校验 | 定义 |
| 18 | `OracleNP` | Relativization.lean:141 | `P^A ∪ NP^A`（项目全局口径；主定理不用） | 定义 |
| 19 | `CodeBits.unary` | CodeOracle.lean:48 | 一元段 `n ↦ 1^{n+1}0`，尾部 `0` 作终止符 | 定义 |
| 20 | `CodeBits.encNats` | CodeOracle.lean:79 | 自然数表逐项一元编码 | 定义 |
| 21 | `tableFlat` | CodeCodec.lean:52 | 把转移表拍平成 `List ℕ`（再一元编码进代码尾） | 定义 |
| 22 | `codeBits` | CodeCodec.lean:100 | 机器+输入+预算 → 位串（v1 字段顺序） | 定义 |
| 23 | `codeTail` | CodeOracleRoute.lean:48 | 机器代码中与输入/预算无关的常数尾（`k m d` + 六字段 + 转移表） | 定义 |
| 24 | `codeQuery` | CodeOracleRoute.lean:63 | 查询串：长度前缀 + 输入 + 一元预算 + 代码尾（v2 顺序） | 定义 |
| 25 | `codeOracle2` | CodeOracleRoute.lean:99 | oracle 本体：`w` 能解成 `(s,z,S)` 且 `s` 在预算 `S` 内接受 `z` 则 `true`；可解码性由 `codeQuery_inj`(:81) 保证 | 定义 |
| 26 | `QueryKind` | SpaceSim.lean:140 | 三种查询：`fin`（空间机）/`relative`（相对机）/`slice`（证书切片） | 定义(inductive) |
| 27 | `QueryKind.eval` | SpaceSim.lean:168 | 三种查询对 oracle `O` 的求值语义 | 定义 |
| 28 | `upspaceOracle` | SpaceSim.lean:182 | 只认 `tagEncode i x` 形式、答"第 i 台空间机在 `|x|^d+d` 内接受"的 oracle | 定义 |
| 29 | `collapseA` | Collapse.lean:41 | `collapseA := upspaceOracle`（BGS 坍缩路线的 oracle） | 定义 |
| 30 | `sliceLang` | Collapse.lean:46 | slice 语言：`∃` 多项式长证书被 `enumDecider j` 在 `upspaceOracle` 下接受 | 定义 |
| 31 | `UpspaceSliceGap` | Collapse.lean:109 | 每个 `sliceLang j q` 都有某台 `SpaceDecider` 精确判定 | **假设**(`def:Prop`) — 主定理**不用** |
| 32 | `PolyBoundedSteps` | ExactPrinter.lean:63 | 步数有 `C·(n+1)^D` 上界（与仓库 `PolyStep` 同形，单独定义避免重名） | 定义 |
| 33 | `ExactQueryPrinter` | PspaceOracle.lean:212 | 存在 OTM+多项式 `p`，在 `codeOracle2` 下判定 `{x | acc(s,x,|x|^s.d+s.d)}` | 定义/义务 |
| 34 | `PrintsExactQueryAt` | ExactPrinter.lean:84 | 存在多项式步 OTM，停在 `ask` 态且缓冲**逐字**等于 `codeQuery s x (g|x|)`，另加 4 条 ask/accept/reject 接口条件 | 定义 |
| 35 | `PrintsExactQuery` | ExactPrinter.lean:94 | 上者取 `g n = n^s.d + s.d`（与 `PSPACE` 定义同一预算） | 定义 |
| 36 | `PrintedLang` | ExactPrinter.lean:98 | 打印机对应的语言 `{x | acc(s.M,x,g|x|)}` | 定义(abbrev) |
| 37 | `ExactGapSmallD` | CollapsePrinterExact.lean:83 | **义务 A**：`s.d∈{0,2}` 时存在精确预算打印机 | **义务**(已证) |
| 38 | `ExactGapBigD` | CollapsePrinterExact.lean:87 | **义务 B**：`3≤s.d` 时存在精确预算打印机 | **义务**(已无条件证明) |
| 39 | `ExactPrinterGap` | ExactPrinter.lean:185 | `∀ s, PrintsExactQuery s` 的别名（交接卡引用用） | 定义/义务 |
| 40 | `padLen` | CountedChain.lean:187 | 旧链上预算 `2·blk(...)`；`padLen_printer_offByOne` 证明它**不能**替代精确预算（旁支，不在主链） | 定义(旁支) |

接线定理（非定义，不计入 40 条，供对照）：
`pspace_subset_oracleP_codeOracle2_of_exactPrinter`（PspaceOracle.lean:219）→ `pspace_subset_oracleP_codeOracle2_of_prints`（ExactPrinter.lean:179）→ `pspace_subset_OracleP_unconditional`（CollapsePrinterExact.lean:96）→ `ExactGapBigD_uncond`（CollapseExactBigDSmall.lean:752）→ `pspace_subset_OracleP_of_smallD`（:760）→ `ExactGapSmallD_d0`（CollapseExactD0Final.lean:373）/`ExactGapD2`（CollapseExactD2.lean:1288）→ `ExactGapSmallD_final`（:384）→ 主定理（:388）。

**依赖真实性核对**：主定理的证明项只经过上表 #33–#38 与 #1–#18、#22–#25；`UpspaceSliceGap`（#31）与 `padLen`（#40）虽因 import 在同一闭包里，但**不在证明项中**（详见 §2 公理输出：无额外公理，且 `of_smallD` 的签名只收 `ExactGapSmallD`）。

---

## §2 公理表

### 2.1 仓库里的 `#print axioms`

- 全库共 **11,198 条** `#print axioms`，分布在 **1,019 个 .lean** 文件（1305 个 .lean 的 78%）。
- 目标定理的 `#print axioms` 出现在两处：
  - `PvsNP/CollapseExactD0Final.lean:402`
  - `PvsNP/RelativizationBarrier.lean:246`（同一定理，另一个模块末尾复述）

### 2.2 实际输出（本次实跑，`lake env lean PvsNP/CollapseExactD0Final.lean`）

oleans 已在 `.lake/build/lib/lean/PvsNP/`，单文件检查 **10.0s**（user 1.94s / sys 2.21s），未触发重编译：

```
'PvsNP.D0Proof.OTM.orun_inp_irrel' does not depend on any axioms
'PvsNP.D0Proof.chain_gen_exact_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.D0Proof.chain_gen_exact_cons' depends on axioms: [propext, Quot.sound]
'PvsNP.D0Proof.chain_gen_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.D0Proof.d0_accept_ne_reject' depends on axioms: [propext, Quot.sound]
'PvsNP.D0Proof.d0OTM_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.printsExactQueryAt_const1' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.ExactGapSmallD_d0' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.ExactGapSmallD_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.pspace_subset_OracleP_unconditional_final' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**主定理 = `[propext, Classical.choice, Quot.sound]`，即 Lean 三条标准公理，无 `sorryAx`、无自定义公理。**

注意：这只覆盖本文件列出的 10 个名字；上游 `ExactGapD2`、`pspace_subset_OracleP_of_smallD`、`pspace_subset_oracleP_codeOracle2_of_prints` 的 `#print axioms` 在各自文件末尾（`CollapseExactD2.lean:1310`、`CollapseExactBigDSmall.lean:777`、`ExactPrinter.lean:238`），本次未逐个实跑；由主定理输出传递可知其闭包同属这三条公理。

---

## §3 `sorry` / `admit` / `axiom` 扫描（1305 个 .lean）

方法：`grep -rn` 先粗扫，再用脚本剥离行注释 `--`、块注释 `/- … -/` 与字符串后按标识符精确计数（避免把注释里"零 sorry / 零 admit"的自我描述算进去）。

| 关键词 | 真实出现次数 | 涉及文件 | 说明 |
|---|---|---|---|
| `sorry` | **1** | **1**（`PvsNP/Main.lean:12`） | 唯一一处：`theorem P_ne_NP : P ≠ NP := sorry`，**故意留空**（P≠NP 是开放问题），且 `Main.lean` **不在主定理 import 闭包内** |
| `admit` | **0** | 0 | — |
| `axiom`（声明） | **0** | 0 | 全库无自定义公理声明 |
| `opaque`（声明） | **0** | 0 | — |

粗扫 vs 精确的差异（解释为什么不能用裸 grep 报数）：
- 裸 `grep -rn '\bsorry\b'` = **1,140 次 / 1,074 个文件**，其中 1,139 次是文件头注释里的"零 `sorry` / 零 `admit`"判据自述；
- 裸 `grep -rn '\badmit\b'` = **905 次 / 903 个文件**，同样几乎全是注释自述；代码中为 0。

即：**主链与全库代码层均无 `sorry`/`admit`/`axiom`**；唯一 `sorry` 是显式声明的开放问题占位。

---

## §4 未审计风险（与 make.fun 标准的差距）

make.fun 的验收标准（按本次任务口径）：**六种独立内核各自复核同一份证明 + 对定义本身做人工语义审计**（防止"定义偷换 / 空洞定义 / 口径漂移"）。我们现在的状态：

1. **内核维度**：只有 Lean 4 官方内核（v4.35.0）一枚；第三方内核（nanoda / con-leche / con-ron / lean4lean）的 ndjson 复核在本夜 B 车道，尚未闭环。
2. **定义维度**：只做了本次这种"主链关键定义人工读"（40 条），覆盖的是**一条链**，不是全库 1305 文件的定义层。

三条最该先补（按优先级）：

1. **口径等价性证明/说明（最高优先）**：为 `PSPACE`、`OracleP`、`codeOracle2`、`acceptsInSpace` 四个"对外口径"写独立审计：单带 + 二进制输入 + 预算 `|x|^d+d` + 空间计数含头格（`Cfg.space = left+1+right`），逐条论证与教科书写法等价（线性加速/带压缩/多项式封闭），并给出边界反例（如 `d=0` 时预算恒为 1）。现在这些只靠注释自述，没有可检查的论证文件。
2. **定义指纹与同名冲突扫描**：对全库 `def/abbrev/structure/inductive` 生成"名字 → 文件:行 → 语句哈希"清单，并检测重名/遮蔽。已发现两处需登记：`PolyStep` 在 `PolyAssemble.lean:20` 与 `:52`（后者在 `namespace PolyStep` 内，形成 `PvsNP.PolyStep.PolyStep` 同名嵌套）；`Cfg.space` 在 `SpaceSim.lean:24` 与 `SavitchSpaceBridge.lean:12` 各定义一次（后者单独文件、不在主闭包，属复述）。这类结构不报错但会让"口径漂移"无声发生。
3. **多内核结果与 Lean 结果的对表固化**：把 B 车道的 `leanexport` + `nanoda/con-leche/con-ron` 命令、耗时、内存峰值、退出码，与本文 §2 的 `#print axioms` 输出合成一份可重跑脚本（pin v4.35.0、记录 olean 哈希），作为"六内核"验收的最小可复现证据；否则"第三方内核通过"只是口头结论。

补充说明（不算风险，但应写进验收）：主定理链路**没有**把 `UpspaceSliceGap`（BGS 坍缩路线假设）或停机口径当参数——`pspace_subset_OracleP_of_smallD` 的签名只有 `ExactGapSmallD`，而后者已由 `d=0`（本文件）与 `d=2`（`ExactGapD2`）两支构造性证明闭合。这一点是本条链最强的部分。

---

_本文件由夜战 A 车道生成；只新增/覆写 `AUDIT.md`，未改动任何 `.lean` 源码与其它文档。_
