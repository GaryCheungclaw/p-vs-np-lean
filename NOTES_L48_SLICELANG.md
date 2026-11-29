# L48 · `SliceFamilyCorrect` 的语言半：`rejectedCandLang` ↔ `sliceOf`

**文件**：`PvsNP/SliceFamilyLang.lean`（新文件，**不改任何已存在 `.lean`**，479 行）
**依赖**：`PvsNP.SliceFamilyFront`（`sliceChainFront_accepts_iff` / `sliceMachineFront`）、
`PvsNP.SliceFamilyOracle`（`chainOTM_accepts_iff` / `sliceMachineOracle`）、
`PvsNP.SliceFamilyAssembly`（`sliceFamilyCorrect_of_lang_space` / `SliceFamilyLang`）、
`PvsNP.CleanVerifier`
**gate**：`lake env lean PvsNP/SliceFamilyLang.lean` → **EXIT=0**
**公理**：`propext` / `Classical.choice` / `Quot.sound`（八个 `#print axioms` 均已审计，无 `sorryAx`）

---

## 0. 交付对照

| # | 要求 | 结果 |
|---|---|---|
| 1 | `x ∈ rejectedCandLang B m ↔ x ∈ sliceOf W q` 两个方向各自成定理 | **成，但带正确接口**：`rejB_iff_sliceOf`（纯 `TM`，`:118`）、`rejO_iff_sliceOf`（oracle，`:189`）。前提是验证器桥 `∀ y, |y| = m → (RejB B y ↔ y ∈ W)` |
| 2 | 上述等价**无条件**成立 | **证否**：`unconditional_iff_false`（`:160`），具体反例 `rejAllTM` + `W = ∅` |
| 3 | 桥不许当假设 | **成**：`rejO_iff_not_mem`（`:248`）从 `CleanHaltsB_O` + `DecidesHome` **推出** `RejO ↔ y ∉ V` |
| 4 | `sliceFamilyCorrect_lang` | **成**：`:345`（`SliceFamilyLang` 的语言那半，逐字 `SliceFamilyAssembly.SliceFamilyLang`） |
| 5 | `W ∈ OracleP A` 的见证机语义 ↔ 切片集合 | **成（`Vᶜ` 口径）**：`selChain_lang_compl`（`:418`） |
| 6 | 本 NOTES | 就是这份 |

**一句话结论**：这条等价**只有在验证器是「补语言判定器」时才对**。
`rejectedCandLang` 问的是「存在候选被**拒绝**」，`sliceOf W q` 问的是「存在候选**属于** `W`」。
仓库里 `W ∈ OracleP A` 给的是 `W` 的**判定器**（`accept ⟺ ∈ W`），它的「拒绝」
恰好等于「不属于 `W`」。所以枚举机认出的语言是 **`sliceOf Wᶜ q`**，不是 `sliceOf W q`。
要么喂它 `Wᶜ` 的判定器（交换 accept/reject 的机器，机械但需要一次机器构造），
要么把 `SliceFamilyCorrect` 的目标语言取成 `Wᶜ`。**这不是缺口 4 的笔误，是极性问题。**

---

## 1. 逐字定义对齐（都读过定义体，没凭记忆）

```lean
-- SliceFamilyAssembly.lean:125（纯 TM）
def rejectedCandLang (B : TM Qb (Option Bool)) (m : ℕ) : Language :=
  {_x | ∃ (t : ℕ) (s : List Bool), s.length = m ∧
      B.run t (EnumLoop.homeBlanks B.start s 1) = EnumLoop.homeBlanks B.reject s 1}

-- SliceFamilyOracle.lean:62（oracle 版）
def rejectedCandLangO (B : OTM Qb (Option Bool)) (A) (m : ℕ) : Language :=
  {_x | ∃ (t : ℕ) (s : List Bool), s.length = m ∧
      B.orun A t (EnumLoopOracle.ohomeAt B.start s []) = EnumLoopOracle.ohomeAt B.reject s []}

-- FinalBGS.lean（切片语言）
def sliceOf (W : Language) (q : ℕ[X]) : Language :=
  {x | ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ W}
```

`rejectedCandLang`/`rejectedCandLangO` 的 `_x` 是**占位符**（成员关系与 `x` 无关），
`sliceOf` 的成员关系一般**依赖** `x.length`。`mem_rejectedCandLang`（`:72`）/
`mem_rejectedCandLangO`（`:79`）把前者摊成

```
x ∈ rejectedCandLang B m ↔ ∃ s, s.length = m ∧ RejB B s
```

即「存在长度 `m` 的被拒候选」—— 与 `sliceOf` 的 `∃ y, |y| = m ∧ y ∈ W` 逐字平行，
差别只在 **`RejB`（拒绝）vs `∈ W`（属于）**。

---

## 2. 无条件版是**假命题**（机检反例，`:130-166`）

```lean
def rejAllTM : TM (Fin 2) (Option Bool) where
  start := 0; accept := 1; reject := 0; blank := none
  inp := fun b => some b; δ := fun _ a => (0, a, Dir.stay)
```

`start = reject` ⇒ 起手就在拒绝态 ⇒ `rejAllTM_rej : ∀ y, RejB rejAllTM y`（`:143`）。
于是 `nil_mem_rejectedCandLang_rejAllTM : [] ∈ rejectedCandLang rejAllTM m`（`:147`，候选 `0^m`），
而 `nil_not_mem_sliceOf_empty : [] ∉ sliceOf ∅ q`（`:153`）。合起来：

```lean
unconditional_iff_false :
  ¬ ([] ∈ rejectedCandLang rejAllTM 0 ↔ [] ∈ sliceOf (∅ : Language) Polynomial.X)
```

⇒ 任务书那条**不加前提的**等价不成立；必须补「`B` 的拒绝 = `W` 的成员关系」。

---

## 3. 桥从哪来：`DecidesHome` + `CleanHaltsB_O`（`:205-306`）

### 3.1 接口

```lean
def DecidesHome (B : OTM Qb (Option Bool)) (A) (V : Language) (m b : ℕ) : Prop :=
  ∀ y, y.length = m →
    ((∃ t ≤ b, B.orun A t (ohomeAt B.start y []) = ohomeAt B.accept y []) ↔ y ∈ V)
```

即「`B` 在长度 `m` 的候选上**干净接受** ⟺ 属于 `V`」。配 `EnumLoopOracle.CleanHaltsB_O B A m b`
（每个候选在 `b` 步内**干净**停在 `ohomeAt accept y []` 或 `ohomeAt reject y []`，且首次）。

### 3.2 结论

```lean
rejO_iff_not_mem (hne : B.reject ≠ B.accept) (hclean : CleanHaltsB_O B A m b)
  (hdec : DecidesHome B A V m b) (hy : y.length = m) : RejO B A y ↔ y ∉ V
```

证明要点（**不是**把目标抄一遍）：

* 干净停机只有两个出口 ⇒ 「不接受」必须走拒绝出口（`hexit` 的两选一）；
* 出口**唯一**：若 `t` 处停在拒绝出口、`t'` 处停在接受出口，则用
  `orun_le_const`（`:239`，停机态是固定点）把两趟轨迹对齐，得
  `ohomeAt accept y [] = ohomeAt reject y []`，与 `hne` 矛盾（`ohomeAt_accept_ne_reject :220`）；
* `RejO` 的见证时间 `k` 与干净停机时间 `t` 分两种情形（`k < t` 用 `CleanHalts` 的
  「`t` 之前不停机」排除，`t ≤ k` 用固定点对齐），两种情况汇到同一个矛盾。

⇒ 桥是**证出来**的，不是假设；两条接口都是机器级事实（不提切片、不提 `x`）。

### 3.3 为什么不能用 `ODecidesInTime`（重要）

`ODecidesInTime B A V T` 是 **`init` 形**（`B.orun A (T |y|) (B.oinit y)`），
而枚举循环是 **`homeAt` 形**（`ohomeAt B.start y []`）。两者差一格左侧空白，
L29 `NOTES_L29_CLEANVERIFIER.md` 与 `PvsNP/InitToHome.lean` 已把
`InitToHomeAtBridge` 机检成**假命题**。所以「`init` 形判定器」**推不出**这条桥，
`CleanHalts*` 这套 homeAt 形接口不是冗余 —— 它是必需的。这也是为什么本文件把
`DecidesHome`（homeAt 形）当成接口，而不是 `ODecidesInTime`。

---

## 4. 已机检清单（名字 : 行号）

| 名字 | 内容 |
|---|---|
| `RejB` :62 / `RejO` :66 | 「干净拒绝」的两种口径 |
| `mem_rejectedCandLang` :72 / `mem_rejectedCandLangO` :79 | 摊成「∃ 长度 `m` 的被拒候选」|
| `mem_sliceOf_of_rejB` :99 / `rejB_of_mem_sliceOf` :108 / `rejB_iff_sliceOf` :118 | **纯 `TM` 双向** |
| `rejAllTM` :134 + `unconditional_iff_false` :160 | **无条件版证否** |
| `mem_sliceOf_of_rejO` :169 / `rejO_of_mem_sliceOf` :178 / `rejO_iff_sliceOf` :189 | **oracle 双向** |
| `DecidesHome` :208 + `rejO_iff_not_mem` :248 | 桥从接口推出（极性 `Vᶜ`）|
| `SliceFamilyLangExists` :311 | 语言部分（去 `T` 下标）|
| `sliceFamilyLang_of_timeBound` :322 / `sliceFamilyCorrect_lang` :345 | `SliceFamilyLang` 的装配 |
| `selChain` :365 / `selChain_eq_sliceMachineOracle` :373 | 枚举整链的 `SliceMachine`（与 L37 同一台机，`rfl`）|
| `selChain_accept_exists_iff` :385 | `∃ 步数接受` 与整链同步 |
| `selChain_lang_compl` :418 | **语言半（`Vᶜ` 口径）** |
| `not_lang_of_fixed_m` :439 | `m` 固定的机族**结构性**给不出语言半 |

---

## 5. 语言半怎么填 `SliceFamilyLang`

`SliceFamilyAssembly.lean:61` 的逐字定义：

```lean
def SliceFamilyLang (A) (sel : (W) → ℕ[X] → SliceMachine) : Prop :=
  ∀ W q, W ∈ OracleP A → ∀ x,
    (x ∈ sliceOf W q ↔
      ((sel W q).M.orun A ((sel W q).T x.length) ((sel W q).M.oinit x)).cfg.state
        = (sel W q).M.accept)
```

本文件把它拆成**两件独立的事**（`:311`、`:322`）：

1. `SliceFamilyLangExists`：`x ∈ sliceOf W q ↔ ∃ T, 在 `T` 步接受`（**语言**）；
2. `hT`：`x ∈ sliceOf W q → ∃ T0 ≤ (sel W q).T x.length, 在 `T0` 步接受`（**步数账**）。

`sliceFamilyLang_of_timeBound`（`:322`）证明 1 + 2 ⇒ `SliceFamilyLang`：接受态是固定点
（`OTM.orun_of_halted`），所以「早于预算到达」⇒「正好在预算那步到达」。
`sliceFamilyCorrect_lang`（`:345`）就是这条的出口名。

**第 1 件这一轮证到哪一步**：`selChain_lang_compl`（`:418`）给出

```
(∃ T, selChain 接受) ↔ x ∈ sliceOf Vᶜ q      （q 是常数多项式 m = q.eval）
```

前提：`chainOTM_accepts_iff` 的形状条件 + `CleanHaltsB_O` + `DecidesHome V` + `hq: ∀n, q.eval n = m`。
`solve` 链：`selChain_accept_exists_iff` → `chainOTM_accepts_iff` → `rejO_iff_sliceOf` ∧ `rejO_iff_not_mem`。

---

## 6. 与预算半合并成完整 `SliceFamilyCorrect`：出口规格

`FinalBGS.SliceFamilyCorrect A sel`（逐字）：

```lean
∀ W q, W ∈ OracleP A → ∀ x,
  x ∈ sliceOf W q ↔ OAcceptsInSpace (sel W q).M A x ((sel W q).S x.length) ((sel W q).T x.length)
```

`OAcceptsInSpace` = 「`T` 步停在接受态」 ∧ 「全程 `space ≤ S`」。所以：

```
SliceFamilyCorrect A sel
  = SliceFamilyLang A sel            -- 语言半（§5）
  + SliceFamilySpace A sel           -- 空间半
  由 sliceFamilyCorrect_of_lang_space（SliceFamilyAssembly:78）装配
```

### 6.1 前提清单（要凑齐 `SliceFamilyCorrect`，还差这些）

记 `sel := fun W q => selChain (B W) (l W) (mOf q) (dOf …)`：

| # | 前提 | 状态 | 供给 |
|---|---|---|---|
| L-a | `hq : ∀ n, q.eval n = polyEval coeffs n`（L39 的桥）| **有（已绿）** | `SliceFamilyFront.sliceChainFront_accepts_iff` 的参数 |
| L-b | `CleanHaltsB_O (B W) A m b` | **有（接口）** | L29 `CleanVerifier`（真验证器满足）|
| L-c | `DecidesHome (B W) A V m b`，`V = (目标切片语言)ᶜ` | **新（本文件）** | 交换判定器 accept/reject 的机器（见 §7）|
| L-d | 语言部分：`x ∈ sliceOf W q ↔ ∃T 接受` | **有（本文件 :418 的 `Vᶜ` 版）** | 目标取 `Wᶜ` 时直接用 |
| L-e | 步数账 `hT`：接受时间 ≤ `T |x|` | **缺（L36 §5 缺口 5）** | `frontSteps ≤ configCount k 3 (n^d+d)` 的一次式；`configCount` 单调 + `run_stable` |
| P-a | `SliceFamilySpace`：全程 `space ≤ S` | **有（L47）** | `sliceMachineOracle_bufBudgetFinal`（`SliceFamilyBudget3:101`，前提只剩 `hhalts`）⇒ `BufBudgetRun` ⇒ 逐时刻 `space + buf ≤ n^d+d` ⇒ `space ≤ S` |

**P-a 的接口已经实测接通**：`BufBudgetRun (selChain B l m (budgetD l m b)).M A (budgetD l m b)`
由 `simpa [SliceFamilyLang.selChain_eq_sliceMachineOracle] using sliceMachineOracle_bufBudgetFinal …` 直接得到
（`selChain` 与 L37 的 `sliceMachineOracle` 是 `rfl` 同一台机，已机检）。

### 6.2 还差的两处（精确陈述）

1. **`q ↦ 机器` 的表示层（G-F 的最后一里）**：`SliceFamilyLang` 对**所有** `q` 量化，
   而 `selChain (B W) (l W) m d` 的 `m` 是常数。`not_lang_of_fixed_m`（`:439`）机检了
   「`m` 固定的机族必然认不出非常数切片」。所以 `sel W q` 必须用**前端机**
   （`SliceFamilyFront.sliceMachineFront`，`m = polyEval coeffs |x|` 由机器物化），
   并把 `q` 转成 `coeffs`。仓库里**没有** `coeffsOf : ℕ[X] → List ℕ` 与
   `polyEval (coeffsOf q) n = q.eval n`（L36 §5 缺口 1 的另一面）——这条要新造。
2. **步数账 L-e**：`sliceChainFront_accepts_iff` 只给 `∃ T`；要 `T ≤ configCount k 3 (n^d+d)`
   需要 `frontSteps … ≤ configCount …`（`frontSteps_eq'` 已把左边摊成
   `2|x| + 6 + hsteps |x| + ctsteps (polyEval coeffs |x|)`，右边用 `configCount` 的
   `≥ 2^S` 下界，纯算术 + `CertEnum` 的步数界）。

3. **（可选，最省事）** 如果要保住 `sliceOf W q` 的原口径，需要一台
   `swapHalt : OTM Qb (Option Bool) → OTM Qb (Option Bool)`（accept/reject 互换，
   状态用 `Equiv.swap` 重标 + `TM.reindex`/`OTMProof.reindex_orun` 搬运）。
   仓库的 `CleanVerifier.cleanWrap` 的出口是 `inr 0`/`inr 1`，交换就是一次 `Fin 2` 重标，
   约 40–60 行。**没做**（本轮时间花在证桥与双向等价上）。

---

## 7. 坑（给后续）

* `EnumLoopOracle.ohomeAt B.start y []` 与 `B.oinit y` **不同**（左侧空白），
  别想着「用 `ODecidesInTime` 直接换掉 `CleanHaltsB_O`」——`InitToHome.lean` 已证否。
* `sliceMachineOracle` 的 `.M` 与 `(chainOTM B l m).mapSym gammaEquiv` 是 **defeq 但不 defeq 到 `rw` 的程度**
  （`Fin (sliceMachineOracle …).k` 与 `Fin (stateCard …)` 的 `DecidableEq` 实例是**数据**不是证明，
  `simp only [sliceMachineOracle, sliceChainOracle]` 之后实例对不上，`synthInstanceFailed`）。
  解法：自己写 `selChain`（`k` 直接写成 `stateCard …`），再证
  `selChain = sliceMachineOracle`（`rfl`）这样两边都能用。**这是本轮最坑的一处。**
* `mapSym_orun` / `mapSym_oinit` 的显式参数顺序是 `(e) (M) (he) (O) (t) (c)`；
  `rw [mapSym_orun he]` 会把 `he` 当成 `e`，报 `synthInstanceFailed`。
* `orun_le_const`（`:239`）这条「停机后往前往后对齐」的引理要**两个方向都用**
  （哪一侧先停机，就用那一侧当锚点），只写一个方向会卡在 `t < k` 的分支。
* `rejectedCandLang` 的 `_x` 是占位符：任何「`x ∈ rejectedCandLang …` 关于 `x` 的结论」
  都只能是**与 `x` 无关**的那种，别把它当切片语言用。
