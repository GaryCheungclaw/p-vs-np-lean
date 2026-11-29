/-
# L26 · 切片家族装配：把已绿的件接向 `SliceFamilyCorrect`

## 这一轮要的是什么

`PvsNP/FinalBGS.lean`（`cac3c49`）的第 3 条前提是

```
SliceFamilyCorrect A sel : ∀ W q, W ∈ OracleP A → ∀ x,
  x ∈ sliceOf W q ↔ OAcceptsInSpace (sel W q).M A x ((sel W q).S x.length) ((sel W q).T x.length)
```

本文件把这件事拆成**语言半**与**空间半**（§1），然后逐半处理：

| 半 | 本轮结论 | 依据 |
|---|---|---|
| 语言半 | **固定 `m` 的枚举复合机：成**（`sliceChain_accepts_iff`）；**一般 `q`：不成**，且有机器可检的必要性见证（§2） | `unaryPrinter_chain_accept_iff` + `sliceChain_accept_indep` + `no_fixed_m_slice_chain_for_nil_slice` |
| 空间/步数半 | **`d` 能算出来**：一个 `d` 同时盖住 `2^m` 步枚举与 `space ≤ n^d+d`（§3） | `enum_budget_fits` |

## §2 的两条结论（都机检）

1. `sliceChain_accepts_iff`：现有零件的复合机
   `sliceChainTM B l m = encInputTM m tab ▸ chainTM B l.length` 从 `init x` 能到接受态
   ⟺ 存在长度 `m` 的被拒候选 —— 这是 `UnaryPrinter.unaryPrinter_chain_accept_iff` 的
   「语言」形（右端与 `x` 无关）。
2. `no_fixed_m_slice_chain_for_nil_slice`：由 1 立刻得**接受与否与 `x` 无关**，
   于是**任何**固定 `m` 的复合机都认不出非常数切片
   （具体见证：`sliceOf {[]} X = {x | x = []}`）——所以「`m = q.eval |x|` 随输入变」
   这件事**必须**由一台前端机物化，这不是偷懒，是结构性的。

## 缺口（不在本文件，见 `NOTES_L26_SLICEFAM.md`）

* **G-F**：前端机（`x ↦ encInput (q.eval |x|) tab (0^{q.eval |x|})`）。`EnumChainFull` 已把
  它钉成单点接口 `ChainFront`，本体不在仓库。
* **G-O**：带 oracle 的枚举循环。`EnumLoop.loopTM` 是**纯** `TM`，内层验证器要查 `A`
  （因为 `W ∈ OracleP A`），现有零件没有 OTM 版枚举循环。
* **G-K**：把 `TM (St ⊕ …) (Option Bool)` 搬成 `OTM (Fin k) (Fin 3)`。
  **本轮查清：这条不是纯胶水** —— `UnaryPrinter.St` 带 `writeR (r : List Bool)`，状态集**无限**
  （`St_infinite`），`CollapseFinal.exists_fin_form` 那条 `Fintype.equivFin` 路线对它不适用；
  搬进 `Fin k` 必须先把 `writeR` 的深度有界化（改状态空间 = 造机器）。

判据：零 sorry / 零 admit；`#print axioms` 见文件末尾。
-/

import PvsNP.FinalBGS
import PvsNP.UnaryPrinter
import PvsNP.CertEnum
import PvsNP.PolyInterface

namespace PvsNP

open Polynomial

/-! ## §1 `SliceFamilyCorrect` 的分解：语言半 + 空间半

`OAcceptsInSpace M A x S T` 按定义是两件事的合取（`OracleInline.lean:132`）：
「`T` 步时停在接受态」与「全程空间 `≤ S`」。所以 `SliceFamilyCorrect` 可以逐字拆开，
装配时两半可以分开交、分开验。 -/

/-- **语言半**：`(sel W q).M` 在 `(sel W q).T` 步内停在接受态 ⟺ `x ∈ sliceOf W q`。 -/
def SliceFamilyLang (A : List Bool → Bool)
    (sel : (W : Language) → ℕ[X] → SliceMachine) : Prop :=
  ∀ (W : Language) (q : ℕ[X]), W ∈ OracleP A → ∀ x : List Bool,
    (x ∈ sliceOf W q ↔
      ((sel W q).M.orun A ((sel W q).T x.length) ((sel W q).M.oinit x)).cfg.state
        = (sel W q).M.accept)

/-- **空间半**（**无条件**版：对每个 `x`、每步都卡空间）：
`(sel W q).M` 全程空间 `≤ |x|^d + d`（`d = (sel W q).d`）。 -/
def SliceFamilySpace (A : List Bool → Bool)
    (sel : (W : Language) → ℕ[X] → SliceMachine) : Prop :=
  ∀ (W : Language) (q : ℕ[X]), W ∈ OracleP A → ∀ (x : List Bool) (t : ℕ),
    t ≤ (sel W q).T x.length →
      ((sel W q).M.orun A t ((sel W q).M.oinit x)).cfg.space ≤ (sel W q).S x.length

/-- **装配方向（充分条件）**：语言半 + 空间半 ⇒ `SliceFamilyCorrect`。
（`OAcceptsInSpace` 是「停接受 ∧ 全程空间」的合取，两半正好各补一块。） -/
theorem sliceFamilyCorrect_of_lang_space {A : List Bool → Bool}
    {sel : (W : Language) → ℕ[X] → SliceMachine}
    (h1 : SliceFamilyLang A sel) (h2 : SliceFamilySpace A sel) : SliceFamilyCorrect A sel := by
  intro W q hW x
  constructor
  · intro hx
    exact ⟨(h1 W q hW x).mp hx, fun t ht => h2 W q hW x t ht⟩
  · rintro ⟨hacc, -⟩
    exact (h1 W q hW x).mpr hacc

/-- **`SliceFamilyCorrect` 给出的两件事（不对称，逐字）**：
* 语言半的**一个方向**：`x ∈ sliceOf W q` ⇒ 停机在接受态；
* 空间只对「属于切片的 `x`」被保证（`OAcceptsInSpace` 是与 `x ∈` 双向绑的合取）。 -/
theorem accepts_and_space_of_mem {A : List Bool → Bool}
    {sel : (W : Language) → ℕ[X] → SliceMachine}
    (h : SliceFamilyCorrect A sel) {W : Language} {q : ℕ[X]} (hW : W ∈ OracleP A)
    {x : List Bool} (hx : x ∈ sliceOf W q) :
    ((sel W q).M.orun A ((sel W q).T x.length) ((sel W q).M.oinit x)).cfg.state
        = (sel W q).M.accept ∧
      (∀ t ≤ (sel W q).T x.length,
        ((sel W q).M.orun A t ((sel W q).M.oinit x)).cfg.space ≤ (sel W q).S x.length) :=
  (h W q hW x).mp hx

/-- `SliceFamilyCorrect` 的**唯一能单独拿出来的语言方向**：
「属于切片的 `x` ⇒ 停机接受」（反方向要搭配空间半，见 `sliceFamilyCorrect_of_lang_space`）。 -/
theorem accepts_of_mem {A : List Bool → Bool}
    {sel : (W : Language) → ℕ[X] → SliceMachine}
    (h : SliceFamilyCorrect A sel) {W : Language} {q : ℕ[X]} (hW : W ∈ OracleP A)
    {x : List Bool} (hx : x ∈ sliceOf W q) :
    ((sel W q).M.orun A ((sel W q).T x.length) ((sel W q).M.oinit x)).cfg.state
        = (sel W q).M.accept :=
  ((h W q hW x).mp hx).1

/-! ## §2 语言半：固定 `m` 的枚举复合机

现有零件里**唯一**已接通的整机是
`UnaryPrinter.encInputTM m tab ▸ EnumChain.chainTM B l.length`
（`unaryPrinter_chain_accept_iff`）。它在 `m` 固定、内层机 `B` 是**纯** `TM` 这两条上成立。
下面把它写成可复用的名字，并把「语言」从「存在被拒候选」摊成集合语言。 -/

/-- 语言半里的复合机：入口机（打印 `encInput m tab (0^m)`）▸ 整链（`stripTM ▸ padBlankTM ▸ loopTM B`）。 -/
abbrev sliceChainTM {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    TM (UnaryPrinter.St ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool) :=
  (UnaryPrinter.encInputTM m (l.flatMap CodeBits.unary)).seq (EnumChain.chainTM B l.length)

/-- 「存在长度 `m` 的被拒候选」写成语言（**与 `x` 无关**：`x` 是占位符，见 `_indep`）。 -/
def rejectedCandLang {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (m : ℕ) : Language :=
  {_x | ∃ (t : ℕ) (s : List Bool), s.length = m ∧
      B.run t (EnumLoop.homeBlanks B.start s 1) = EnumLoop.homeBlanks B.reject s 1}

/-- **语言正确性（固定 `m`）**：复合机从 `init x` 能到接受态 ⟺ `x ∈ rejectedCandLang B m`。
右端与 `x` 无关 —— 这正是 `UnaryPrinter.unaryPrinter_chain_accept_iff` 的内容。 -/
theorem sliceChain_accepts_iff {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) (hm : 1 ≤ m) {b : ℕ} (hclean : EnumLoop.CleanHaltsPTB B m b 1)
    (x : List Bool) :
    (∃ T, ((sliceChainTM B l m).run T ((sliceChainTM B l m).init x)).state
        = (sliceChainTM B l m).accept)
      ↔ x ∈ rejectedCandLang B m :=
  UnaryPrinter.unaryPrinter_chain_accept_iff B l m hblank hne hsA hsR hl hm hclean

/-- **接受与否与 `x` 无关**（`sliceChain_accepts_iff` 的直接推论）。 -/
theorem sliceChain_accept_indep {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) (hm : 1 ≤ m) {b : ℕ} (hclean : EnumLoop.CleanHaltsPTB B m b 1)
    (x y : List Bool) :
    (∃ T, ((sliceChainTM B l m).run T ((sliceChainTM B l m).init x)).state
        = (sliceChainTM B l m).accept)
      ↔ (∃ T, ((sliceChainTM B l m).run T ((sliceChainTM B l m).init y)).state
        = (sliceChainTM B l m).accept) :=
  (sliceChain_accepts_iff B l m hblank hne hsA hsR hl hm hclean x).trans
    ((sliceChain_accepts_iff B l m hblank hne hsA hsR hl hm hclean y).symm)

/-- 若某台固定 `m` 的复合机认出语言 `L`，则 `L` 的成员关系与输入无关。 -/
theorem decided_lang_indep {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ) (L : Language)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) (hm : 1 ≤ m) {b : ℕ} (hclean : EnumLoop.CleanHaltsPTB B m b 1)
    (hdec : ∀ x : List Bool,
      (x ∈ L ↔ ∃ T, ((sliceChainTM B l m).run T ((sliceChainTM B l m).init x)).state
        = (sliceChainTM B l m).accept))
    (x y : List Bool) : (x ∈ L ↔ y ∈ L) :=
  (hdec x).trans ((sliceChain_accept_indep B l m hblank hne hsA hsR hl hm hclean x y).trans
    (hdec y).symm)

/-! ### §2b 一个具体的非常数切片：`sliceOf {[]} X = {x | x = []}`

`{y | y = []}` 是「只含空字」的语言；`q = X`（即 `q.eval n = n`）。于是
`x ∈ sliceOf {[]} X ↔ ∃ y, |y| = |x| ∧ y = []` ⟺ `|x| = 0` ⟺ `x = []`。
这个切片语言**非常数**（`[]` 进、`[true]` 不进），所以它是上面那条负结果的见证。 -/

/-- `sliceOf {[]} X = {x | x = []}`（逐字：`y` 只能是 `[]`，长度只能是 `0`）。 -/
theorem mem_sliceOf_nil_X (x : List Bool) :
    x ∈ sliceOf ({y : List Bool | y = []} : Language) Polynomial.X ↔ x = [] := by
  rw [mem_sliceOf]
  constructor
  · rintro ⟨y, hylen, hy⟩
    subst hy
    have h0 : x.length = 0 := by
      have := hylen.symm
      simpa using this
    exact List.eq_nil_of_length_eq_zero h0
  · intro hx
    subst hx
    exact ⟨[], by simp, rfl⟩

/-- **结构性负结果**：**任何**固定 `m` 的枚举复合机都认不出这个切片，从而
`SliceFamilyCorrect` 的 `q.eval |x|` 依赖**必须**由前端机物化（缺口 G-F 不是遗漏）。 -/
theorem no_fixed_m_slice_chain_for_nil_slice {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) (hm : 1 ≤ m) {b : ℕ} (hclean : EnumLoop.CleanHaltsPTB B m b 1) :
    ¬ ∀ x : List Bool,
      (x ∈ sliceOf ({y : List Bool | y = []} : Language) Polynomial.X ↔
        ∃ T, ((sliceChainTM B l m).run T ((sliceChainTM B l m).init x)).state
          = (sliceChainTM B l m).accept) := by
  intro hdec
  have hindep := sliceChain_accept_indep B l m hblank hne hsA hsR hl hm hclean [] [true]
  have hnil : ([] : List Bool) ∈ sliceOf ({y : List Bool | y = []} : Language) Polynomial.X :=
    (mem_sliceOf_nil_X []).mpr rfl
  have hcons : ([true] : List Bool) ∉ sliceOf ({y : List Bool | y = []} : Language) Polynomial.X := by
    rw [mem_sliceOf_nil_X]
    simp
  exact hcons ((hdec [true]).mpr (hindep.mp ((hdec []).mp hnil)))

/-! ## §3 空间/步数半：`d` 显式存在，且同时盖住 `2^m` 步枚举与空间

`FinalBGS.SliceMachine.T = configCount k m (n^d + d)`，而 `configCount k mw S =
k(S+1)(mw+1)^S + 1 ≥ 2^S`。于是**只要 `d` 让「枚举步数的指数」和「空间」都 ≤ `n^d+d`**，
时间预算就自动够 —— 这正是 `CertEnum.certEnum_halts_space` 的步数
`2^m(b+2m+7)+b+m+2` 需要的那条（`PolyInterface` 抬头点名的 G4 纯算术）。 -/

/-- `configCount` 吃掉 `2^m`（`m` 不大于空间预算）：`Budget.two_pow_le_configCount` 的直接组合。 -/
theorem two_pow_le_configCount_of_le {k mw S m : ℕ} (hk : 1 ≤ k) (hmw : 1 ≤ mw)
    (hmS : m ≤ S) : 2 ^ m ≤ configCount k mw S :=
  (Nat.pow_le_pow_right (by norm_num) hmS).trans (two_pow_le_configCount hk hmw)

/-- **步数项 + 常数项 ≤ `2^(3m+b+8)`**：`2^m·(b+2m+7)` 的指数上界（把多项式因子塞进指数）。 -/
theorem enum_steps_le_two_pow (b m : ℕ) :
    2 ^ m * (b + 2 * m + 7) + (b + m + 2) ≤ 2 ^ (3 * m + b + 8) := by
  have hA : b + 2 * m + 7 < 2 ^ (b + 2 * m + 7) := Nat.lt_two_pow_self (n := b + 2 * m + 7)
  have hB : 2 ^ m * (b + 2 * m + 7) ≤ 2 ^ m * 2 ^ (b + 2 * m + 7) :=
    Nat.mul_le_mul_left _ (le_of_lt hA)
  have hC : 2 ^ m * 2 ^ (b + 2 * m + 7) = 2 ^ (3 * m + b + 7) := by
    rw [← Nat.pow_add]; ring_nf
  have hD : b + m + 2 ≤ 2 ^ (b + 2 * m + 7) := by
    have hlt : b + m + 2 ≤ b + 2 * m + 7 := by omega
    exact le_trans hlt (le_of_lt hA)
  have hE : 2 ^ (3 * m + b + 7) + 2 ^ (b + 2 * m + 7) ≤ 2 ^ (3 * m + b + 8) := by
    have hle : b + 2 * m + 7 ≤ 3 * m + b + 7 := by omega
    have hmono : 2 ^ (b + 2 * m + 7) ≤ 2 ^ (3 * m + b + 7) :=
      Nat.pow_le_pow_right (by norm_num) hle
    have hsum : 2 ^ (3 * m + b + 7) + 2 ^ (3 * m + b + 7) = 2 ^ (3 * m + b + 8) := by
      rw [show 3 * m + b + 8 = 3 * m + b + 7 + 1 by omega, Nat.pow_succ]
      ring
    omega
  calc 2 ^ m * (b + 2 * m + 7) + (b + m + 2)
      ≤ 2 ^ (3 * m + b + 7) + 2 ^ (b + 2 * m + 7) := by
        rw [hC] at hB
        exact Nat.add_le_add hB hD
    _ ≤ 2 ^ (3 * m + b + 8) := hE

/-- `PolyStep ⇒ 单一指数 d`（`PolyStep` 口径的 `exists_d`，直接用 `PolyBound` 的规划）。 -/
theorem exists_d_le_of_polyStep {f : ℕ → ℕ} (hf : PolyStep f) :
    ∃ d, ∀ n, f n ≤ n ^ d + d := by
  obtain ⟨p, hp⟩ := polyStep_to_poly hf
  obtain ⟨D, hD⟩ := exists_plan_two p p
  exact ⟨D, fun n => le_trans (hp n) (hD n).1⟩

/-- `q.eval` 是 `PolyStep`（`q.eval n ≤ q.eval n`，直接喂 `poly_to_polyStep`）。 -/
theorem polyStep_eval (q : ℕ[X]) : PolyStep (fun n => q.eval n) :=
  poly_to_polyStep ⟨q, fun _ => le_refl _⟩

/-- **核心算术（G4）**：存在单一 `d`，使
1. `q.eval n + 2 ≤ n^d + d`（空间：`certEnum_halts_space` 的 `m+2`，`m = q.eval n`）；
2. `2^(q.eval n)·(b+2q.eval n+7) + b + q.eval n + 2 ≤ configCount k mw (n^d + d)`
   （步数：枚举的 `2^m` 趟塞进 `configCount` 指数预算，不需要它自己是多项式）。 -/
theorem enum_budget_fits (b k mw : ℕ) (hk : 1 ≤ k) (hmw : 1 ≤ mw) (q : ℕ[X]) :
    ∃ d, ∀ n : ℕ,
      q.eval n + 2 ≤ n ^ d + d ∧
      2 ^ (q.eval n) * (b + 2 * q.eval n + 7) + (b + q.eval n + 2)
        ≤ configCount k mw (n ^ d + d) := by
  have hq : PolyStep (fun n => 3 * q.eval n + b + 8) :=
    PolyStep.add (PolyStep.add (PolyStep.mul (PolyStep.const 3) (polyStep_eval q))
      (PolyStep.const b)) (PolyStep.const 8)
  obtain ⟨d, hd⟩ := exists_d_le_of_polyStep hq
  refine ⟨d, fun n => ?_⟩
  have hS : 3 * q.eval n + b + 8 ≤ n ^ d + d := hd n
  constructor
  · omega
  · have hsteps := enum_steps_le_two_pow b (q.eval n)
    have hb : 1 ≤ mw := hmw
    have h2 : 2 ^ (3 * q.eval n + b + 8) ≤ configCount k mw (n ^ d + d) :=
      two_pow_le_configCount_of_le hk hb hS
    exact hsteps.trans h2

/-! ## §4 本轮把「能接的都接了」的清单（口径对照）

* **接上了**：`SliceFamilyCorrect` 的**定义级分解**（§1）；固定 `m` 复合机的**语言正确性**
  （§2，逐字取自 `unaryPrinter_chain_accept_iff`）；**`d` 的存在与显式来源**（§3），
  包括 `2^m` 步数塞进 `configCount`。
* **没接上（且不是遗漏）**：
  + **G-F 前端机**：`sliceChainTM` 的 `m` 是**常数**参数；`SliceFamilyCorrect` 要 `m = q.eval |x|`。
    §2b 给出机器可检的必要性：固定 `m` 的复合机认出的语言与 `x` 无关，非常数切片必然认不出。
  + **G-O 带 oracle 的枚举**：`EnumLoop.loopTM : TM Qb (Option Bool)`，`B.run` 是纯 `TM` 运行；
    `W ∈ OracleP A` 的内层验证器要查 `A`，现有零件没有 OTM 版枚举循环。
  + **G-K 形态搬运**（**本轮查清：不是纯胶水**）：`SliceMachine.M : OTM (Fin k) (Fin 3)` 要求状态集**有限**。
    `CollapseFinal.exists_fin_form` 的 `reindex` + `Fintype.equivFin` 只对有限状态型（`Qb ⊕ Fin 6`）成立；
    而整链的打印机半边 `UnaryPrinter.St` 带 `writeR (r : List Bool)`，状态集**无限**
    （`St_infinite`），所以这条搬运对 `sliceChainTM` **不适用**。要搬进 `Fin k` 必须先把
    `writeR` 的深度**有界化**（改那台机的状态空间 = 造机器，不在本轮预算）。
    障碍只在打印机那半：整链侧 `chainTM` 的状态是
    `Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))`，`Qb` 有限时它就有限。
-/

/-! ## §5 「G-K 不是纯胶水」的机检依据：`UnaryPrinter.St` 无限

`SliceMachine` 的 `k` 是 `Fin k` 的界，也就是状态数断言。任何 `Fintype` 路线
（`Fintype.equivFin`）都要求状态型有限。这一节证明打印机状态型**不是**有限的，
因此那条现成搬运对 `sliceChainTM` 这个复合机不适用 —— 必须先把 `writeR` 的有穷深度参数化。 -/

/-- `UnaryPrinter.St` 的基数无界（`writeR` 把 `List Bool` 单射进来）。
于是 `Fintype UnaryPrinter.St` 不可能存在，`Fintype.equivFin` 那条搬运用不上。 -/
theorem St_infinite : Infinite UnaryPrinter.St :=
  Infinite.of_injective UnaryPrinter.St.writeR
    (fun _ _ h => UnaryPrinter.St.writeR.inj h)

end PvsNP

#print axioms PvsNP.sliceFamilyCorrect_of_lang_space
#print axioms PvsNP.accepts_and_space_of_mem
#print axioms PvsNP.accepts_of_mem
#print axioms PvsNP.sliceChain_accepts_iff
#print axioms PvsNP.sliceChain_accept_indep
#print axioms PvsNP.decided_lang_indep
#print axioms PvsNP.mem_sliceOf_nil_X
#print axioms PvsNP.no_fixed_m_slice_chain_for_nil_slice
#print axioms PvsNP.two_pow_le_configCount_of_le
#print axioms PvsNP.enum_steps_le_two_pow
#print axioms PvsNP.exists_d_le_of_polyStep
#print axioms PvsNP.polyStep_eval
#print axioms PvsNP.enum_budget_fits
#print axioms PvsNP.St_infinite
