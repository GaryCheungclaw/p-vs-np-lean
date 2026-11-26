# NOTES · 改道评估：`collapseA` 换 TQBF 版

> 本批只干三件：把 TQBF 口径的要求钉死（§1）、造一台最小 QBF 判定机骨架量硬度（§2）、
> 如实报告改道后 `Collapse.lean:109` 还差什么、总成本多少（§3–§5）。
> 代码全在 `PvsNP/TqbfRoute.lean`（**不改 `Collapse.lean`**；零 sorry、零 admit；公理只
> `propext / Classical.choice / Quot.sound`，`Audit.lean` 已登记 9 条）。

## 0. 四问四答（先看这个）

| 问题 | 答案 |
|---|---|
| **① TQBF 版要不要改 `SpaceDecider` 接口？** | **不要。** 一个字不用改。原因见 §2.1 |
| **② 完整 QBF 判定机估多少行？** | **通用 QBF（带交替）：1,000–1,800 行**；骨架（无交替）实测 **~250 行** |
| **③ 改道后 109 还差什么？** | 两条 `Prop`：`PSPACE ⊆ P^TQBF`（= TQBF 完全性）+ 切片义务。**装配已证**（§2） |
| **④ 总成本 / 比原路省在哪贵在哪** | **~3,000–5,000 行**；省在「没有 `d_i` 无界、没有不可计算枚举」；**贵在 TQBF 完全性**（原路这一条是白送的） |

**一句话**：**TQBF 这条路能走通，不险，但比仓库里已有的 `codeOracle` 那条贵一倍以上。**
如果目标是「把 109 的 sorry 干掉」，我建议先做 `codeOracle`（§4），TQBF 不是最优解。

## 1. 钉住的东西（`TqbfRoute.lean` §1–§4）

### 1.1 QBF 本体（`Qbf`）

`Qbf` 8 个构造子（`var / tr / fa / neg / conj / disj / exq / allq`），Tarski 语义
`Qbf.eval : (ℕ → Bool) → Qbf → Bool`（`exq` 取两支 `||`、`allq` 取 `&&`），
真值 `Qbf.isTrue := eval (fun _ => false)`（闭式即真值）。三条内核抽查：
`∃x.x = true`、`∀x.x = false`、`∀x∃y.(x∧y) = false` 都过。

编码用**一元 Gödel 码**：`Qbf.encode φ := CodeBits.unary (Encodable.encode φ)`，注入性
`Qbf.encode_inj` 三行证完（`CodeBits.unary_inj_cons` + `Encodable.encode_injective`）。
> 这是**故意的**：§1 只要接口形状，不想在编码器上花三小时。真做判定机时要换**可解析前缀码**
> （`CodeCodec.codeBits` 那套一元自定界就是模板）——这条单独列在 §5 的待办里，~150 行。

### 1.2 oracle 与点值规格

* `tqbfOracle : List Bool → Bool`（`∃ φ, w = encode φ ∧ isTrue φ`）；
* `tqbfOracle_encode : tqbfOracle (encode φ) = true ↔ Qbf.isTrue φ = true` —— **点值等式**，
  没有「只在可达缓冲上对」的折扣（这是 `NOTES_ORACLE.md` 里对 `upspaceOracle` 的同一条口径）。

### 1.3 `109` 的机器无关形状

```lean
def oracleSliceLang (A) (j) (q) : Language := {x | QueryKind.eval A (.slice j q) x = true}
def SliceGapFor (A) : Prop :=
  ∀ j q, ∃ s : SpaceDecider, ∀ x,
    acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ oracleSliceLang A j q
```

`oracleSliceLang_upspace : oracleSliceLang upspaceOracle j q = sliceLang j q`（`rfl`）
—— 所以这不是「另起一套」，是把 `Collapse.lean` 的那一格**原样参数化**。

### 1.4 装配定理（**已证**，这是本批最有用的一块）

```lean
theorem bgs_collapse_of_pspace_and_slice (A) (hPS : PSPACE ⊆ OracleP A)
    (hSlice : SliceGapFor A) : ∃ A', OracleP A' = OracleNP A'
```

**证明是 `Collapse.bgs_collapse` 逐字搬过来的**（只换 oracle）。这条定理说明：

> **改道的全部内容 = 两条 `Prop`。** `TqbfObligations := PSPACE ⊆ OracleP tqbfOracle ∧ SliceGapFor tqbfOracle`，
> 而 `tqbf_route_of_obligations : TqbfObligations → ∃ A, OracleP A = OracleNP A`（已证，无 sorry）。

顺带确认了一件对**所有** oracle 都成立的事：`PSPACE ⊆ P^A` 这一条**必须**在，因为
`sliceLang` 那台 `SpaceDecider` 判定的语言要落进 `P^A`，靠的就是 `PSPACE ⊆ P^A`。
对 `upspaceOracle` 它是白送的（`PSPACE_subset_OracleP_tqbf`，靠 `tagQueryOTM` 直接问）；
**对 TQBF 它就是 TQBF 完全性本身** —— 这是改道的主要代价（§3）。

## 2. 四问的展开

### 2.1 ① 接口：不要改，但代价转移了

`SpaceDecider` 长这样（`SpaceSim.lean:77`）：

```lean
structure SpaceDecider where
  k m : ℕ;  M : TM (Fin k) (Fin m);  d : ℕ
```

**没有 oracle 字段**。所以 `SliceGapFor` 里那台机器必须把 oracle **内联**。这正是关键：

* `upspaceOracle` 的内联 = 「跑第 `i` 台机器」（自指 + `d_i` 无界 ⇒ 不可能，`NOTES_ORACLE` §3）；
* `tqbfOracle` 的内联 = 「跑**一台固定的** QBF 判定器」（`FixedExponentOracle`，定义见代码 §3）。

差别**只在 `s.d` 这一个数上**：
`upspaceOracle` 需要 `s.d ≥ d_i` 对**所有** `i` 成立 ⇒ 不存在（`query_space_unbounded`）；
TQBF 只需要 `s.d ≥ c`（QBF 判定器的固定指数）⇒ 存在，且与 `x` 无关。
**这就是「没有自指」的精确落点**：不是哲学，是 `s.d` 从「无界的 sup」变成「一个常数」。

结论：**接口不改，改的是「内联什么」**。`SliceGapFor tqbfOracle` 与
`Collapse.exists_slice_space_decider` 形状逐字相同（`sliceGapFor_upspace_iff` 已核对）。

### 2.2 ② QBF 判定机：骨架实测 ~250 行，通用再加 3–5 倍

骨架（本批交付，`PvsNP/TqbfRoute.lean` §5）：**无交替**的一档 ——
输入读成 `¬^k 1`，真值 = `k` 的奇偶（`outG false (w.map gInp) = qAcc`）。

| 块 | 内容 | 行数（实测） |
|---|---|---|
| 机器 | `negChainTM`：`Fin 6` 状态 / `Fin 6` 字母表，只向右走 | 20 |
| 单步 | 8 条显式 `step` 引理（含 `ok_other` 的 5 分类） | 55 |
| 停机 | `negChain_run_rej/acc`（`run_of_halted`） | 12 |
| 规格 | `outG`（**在字母表 `List G6` 上递归**，避开 `List.map` 摩擦）+ `outG_acc_or_rej` | 25 |
| 轨迹 | `negChain_run_stateG`：`|l|+1` 步后状态 = `outG p l` | 90 |
| 主定理 | `negChain_decides`：`acceptsInSpace negChainTM w (2*|w|+2) = true ↔ outG false (w.map gInp) = qAcc` | 40 |
| 合计 | 零 sorry | **~250** |

**摸到的硬点（写给下一个人）**

1. **`List.map` 摩擦是主要成本**：直接对 `List Bool` 证轨迹，每步都要
   `((c::cs).map f).headD / .tail = ...` 的改写，`rw` 的 keyed matching 认不出
   （`headD`/`tail`/`Option.map` 各种规范形打架）。**改成在 `List G6` 上递归**（trail 里
   只留 `l.headD gBlank`、`l.tail`）后一次就过 —— 这是本批最值钱的一条工程经验。
2. **`def` 常数 vs 数字字面量不匹配**：`step ⟨qStart, ...⟩` 的引理**不能**用来重写
   `step ⟨0, ...⟩`（`rw`/`simp` 的 DT 按头符号 key，`Fin` 的 `OfNat` 是
   `Fin.ofNat`/`Fin.mk` 的另一套）。对策：常数写成 `def`，并在 `cases p` 之后用
   `rw [show vp false = qStart from rfl]` 显式对齐，**不要**指望 `simp [vp]`。
3. **奇偶与字母双重 `cases` 会产生 4×6 个 goal**：`negChain_step_ok_other` 用
   `obtain ⟨v,hv⟩ := g; omega` 把 6 个 case 压成 5 行，比 `fin_cases` 干净。

**推广到通用 QBF 的增量（估算，不是实测）**

| 加什么 | 增量 |
|---|---|
| 前缀码解析 + 语法树（栈） | 300–500 行（`LookupTM` 级机器 + 栈证明） |
| `∀/∃` 交替：每层一个栈位 + 赋值计数器 | 400–700 行 |
| 子公式求值的递归（栈机主循环） | 300–600 行 |
| **合计** | **1,000–1,800 行** |

结论：**QBF 判定器本身不是这轮的墙**。它长、但不险；一个熟练的（本仓库语境的）证明工
大概 2–4 个工作日。

### 2.3 ③ 改道后 `Collapse.lean:109` 还差什么（逐条）

改道后 `collapseA := tqbfOracle`，`109` 变成 `SliceGapFor tqbfOracle`。逐条：

| # | 缺什么 | 现状 | 成本 |
|---|---|---|---|
| G1 | **`PSPACE ⊆ OracleP tqbfOracle`**（TQBF 完全性） | 零基础 | **2,000–4,000 行** |
| G2 | **QBF 判定器**（指数固定 `c`） | 骨架有（无交替） | 1,000–1,800 行 |
| G3 | **OTM 解释器**（在 `s.M` 里跑 `enumDecider j`，答 query 时调 G2） | 零基础（`Interp.lean` 指了路） | 1,500–2,500 行 |
| G4 | 切片装配（`sliceLangT` → `SpaceDecider`，含 `y` 枚举 + 空间复用） | **装配定理已证** | 300–600 行 |
| G5 | 编码器从一元换成可解析前缀码 | §1 用一元绕开了 | 150 行 |
| G6 | `109` 的实现（把 G1–G5 装到 `tqbfOracle` 上） | 形状已钉死 | 200 行 |

**注意 G1 是新增的**：原路 `PSPACE ⊆ OracleP upspaceOracle` 是**白送**的
（`tagQueryOTM`：把 `tagEncode i x` 打出来问一句），改道后它变成**整个项目里最贵的一条定理**
（config 图可达性 + `∃middle` doubling 构造 + 一台「在多项式时间内打出 QBF」的打印机器）。

**为什么 109 需要 G1，而我原以为不需要**：`SliceGapFor` 只给「一个 `SpaceDecider`」，
但坍缩需要的是「该语言 ∈ `P^A`」。把「`SpaceDecider` 判定的语言」搬进 `P^A` 的唯一桥
就是 `PSPACE ⊆ P^A`。原路用 `enumSpaceDecider_surjective` 把 `s` 认成 `spaceLang i` 再用
`tagQueryOTM`；TQBF 路没有这种「编号 + 直接问」的捷径，只能真做完全性。

## 3. ④ 总成本，以及和原路的对比

| 项 | `upspaceOracle`（原路） | **TQBF** | `codeOracle`（仓库已有，§4） |
|---|---|---|---|
| `PSPACE ⊆ P^A` | ✅ 已证（`tagQueryOTM`，~40 行） | ❌ **2,000–4,000** | ❌ 打印机器 400–800 |
| 切片义务 / `NP^A ⊆ PSPACE` | ❌ **方向不可证**（`NP^A ⊆ PSPACE` 假） | ✅ 结构清晰（G2+G3+G4） | ✅ 同左（不需要 QBF 判定器） |
| 解释器（跑 `enumDecider j`） | 要（1,500–2,500） | 要（1,500–2,500） | 要（1,500–2,500，**无算术**） |
| 不可计算枚举 | ❌ 类型层就写不出 | ✅ 无关 | ✅ 无关 |
| `d_i` 无界 | ❌ 致命（`query_space_unbounded`） | ✅ 固定 `c` | ✅ `S < |query|`（`codeBits_budget_lt_length`） |
| **总估** | **不可证（不是工作量问题）** | **~5,000–9,000** | **~2,500–4,000** |

**省在哪**：TQBF 把「自指 + 无界指数 + 不可计算枚举」三堵墙一次性拆掉 —— 查询变成
「一个公式的真值」，答它只需**一个固定指数**，这是结构性的胜利（§2.1）。

**贵在哪**：`PSPACE ⊆ P^TQBF`。原路这条是送的（因为 oracle 就是 PSPACE 真值），
TQBF 路要**真做 TQBF 完全性**——这是本仓库零基础、且已知很贵的一块（config 编码、
转移关系公式、`∃middle` doubling、打印机器四件套）。

## 4. 顺手量到的一条更便宜的路：`codeOracle`

仓库里**已经有**这条路的编码层（`CodeCodec.codeBits` / `codeOracle_codeBits`）：
查询串 = `codeBits s z S = |S+1| 0 |len z+1| 0 z <转移表>`，即
**机器代码 + 输入 + 一元空间预算** 全写进查询里。它有三个好性质：

1. **`S < |query|`**（`codeBits_budget_lt_length`，本批新证）⇒ 「回答一个查询所需空间
   ≤ 查询长度的多项式」是**逐条成立**的，没有 `d_i` 无界问题；
2. 解码是**纯扫描**（数一元段），**不需要整数平方根/长除法** —— 原路 `tagDecode` 之后
   算 `|x|^{d_i}` 才需要的那些算术全免；
3. `PSPACE ⊆ P^codeOracle` = 「把 `s` 的代码 + `x` + 一元 `|x|^d+d` 打到带上，问一句」
   —— **一台打印机器**，不是 TQBF 完全性。`PvsNP/CodeOracle.lean` 已经有 `codeBits_inj`
   和 `codeOracle_codeBits`（编码/解码语义），剩下的就是打印 + 装配。

**唯一同样的贵项**：解释器（跑 `enumDecider j`）—— 任何路都躲不掉，因为它就是
`NP^A ⊆ PSPACE` 的内容。

**所以我的建议**：要动 109，先做 `codeOracle`（2,500–4,000 行），TQBF 留作后备。
两者共享 G3（解释器）与 G4（装配），先做 `codeOracle` 不浪费任何工作量。

## 5. 诚实清单（这轮**没**做的）

1. **`Qbf.encode` 是一元码**（不是为了好看，是为了 §1 三行证完注入性）。换成可解析前缀码
   是 ~150 行，且与 `CodeCodec` 的风格对齐 —— 列为待办，**不是**隐藏假设。
2. **通用 QBF 判定机没做**，只做了无交替的一档（`¬^k 1`）。§2.2 的增量是**估算**。
3. **G1（TQBF 完全性）零基础**：本文件只把它钉成 `Prop`（`TqbfObligations.1`），
   **没有**任何部分结果。这是改道的主要风险，别把它当「工作量问题」轻描淡写 ——
   它是**定理级**的工程（config 编码 + doubling），只是**方向确定能成**（不像原路那样方向就假）。
4. **`FixedExponentOracle` 只是个定义**，没有实例；`Qbf.isTrue` 对**自由变量**的公式取
   `false` 赋值 —— 对闭式才对，用的时候要保证闭式（`allq/exq` 覆盖全部变量）。
5. **没碰 `Collapse.lean`**：`exists_slice_space_decider` 的 `sorry` 还在。改道的「接入」
   是 `tqbf_route_of_obligations`，它把 `sorry` 换成两条 `Prop`。

## 6. 本批交付清单（`PvsNP/TqbfRoute.lean`，~700 行）

| 块 | 内容 |
|---|---|
| §1 | `Qbf` + `eval` + `isTrue` + `encode` + `encode_inj`（+ 3 条内核抽查） |
| §2 | `tqbfOracle` + `tqbfOracle_iff` + `tqbfOracle_encode` |
| §3 | `oracleSliceLang`(+`_upspace`) · `SliceGapFor` · `sliceGapFor_upspace_iff` · **`bgs_collapse_of_pspace_and_slice`** · `TqbfObligations` · `tqbf_route_of_obligations` · `FixedExponentOracle` |
| §4 | `codeBits_budget_lt_length` · `codeOracle_budget_bounded_by_query` |
| §5 | `negChainTM` · 8 条单步 · `outG` · `outG_acc_or_rej` · `negChain_run_stateG` · `negChain_decides`（空间 `2n+2`）+ 5 条 `decide` 抽查 |

`Audit.lean` 登记 9 条，全部只依赖 `propext / Classical.choice / Quot.sound`。
