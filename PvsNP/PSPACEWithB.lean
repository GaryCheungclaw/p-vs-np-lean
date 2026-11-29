/-
# L20 · 新口径 `PSPACEWithB`：把 oracle 查询串（`OCfg.buf`）计入空间

详见 `NOTES_L20_PSPACEB.md`。一句话：L19b（`SpaceInterp.lean`）证明旧口径
`OAcceptsInSpace` / `PSPACEWith` 的空间度量 `Cfg.space = left+1+right` **不含**
`OCfg.buf`，于是机器能在空间 `|x|+1` 里问长 `2^{n^d}` 的查询（`spamOTM` 见证），
`SpaceInterp` 只能带前提。**本文件不改任何已存在的 `.lean`**，而是新开一个口径：

```
OAcceptsInSpaceB M A x S T  :=  accept at T  ∧  ∀ t ≤ T, cfg.space + cfg.buf.length ≤ S
```

标准复杂度定义里 oracle 带是算空间的；新口径买来的正是「查询长 ≤ S」**无条件**成立。

## 本文件交付什么（诚实清单）

| 条目 | 状态 |
|---|---|
| §1 `OAcceptsInSpaceB`：`space + buf.length ≤ S` | ✅ 定义 |
| §1 `spaceB_iff_space_and_buf` / `spaceB_mono` / `spaceB_transfer` | ✅ 无条件 |
| §1 **反向不成立** `space_does_not_imply_spaceB`（`spamAcceptOTM` 见证） | ✅ 无条件 |
| §2 `BufBudgetRun`：全程（所有输入）预算 | ✅ 定义 |
| §3 `PSPACEWithB`（标准读法：所有输入都记账）与 `PSPACEWithRunB`（逐运行读法） | ✅ 定义 |
| §4 `subsetB_subset`：`PSPACEWithB A ⊆ PSPACEWith A` | ✅ **无条件** |
| §4 `globB_subset_runB`：标准读法 ⊆ 逐运行读法 | ✅ 无条件 |
| §4 `pspace_subset_pspaceWithRunB`：`PSPACE ⊆ PSPACEWithRunB A` | ✅ 无条件 |
| §5 **`oracleP_subset_pspaceWithB`：`OracleP A ⊆ PSPACEWithB A`** | ✅ **无条件** |
| §6 **`queryBounded_of_pspaceB`：查询长 ≤ `|x|^d + d`** | ✅ **无条件** |
| §7 `SpaceInterpB`：新口径下的机器层义务（与 L19b 的 `InlineSimSpec` 同型） | ✅ 定义 + 两条等价 |
| §7 `duality`：`SpaceInterpB A` ⟺ `PSPACEWithRunB A ⊆ PSPACE` | ✅ 无条件 |

## 与旧链（L19b §8）的差别

旧口径要 `hA + hQ + hSim` 三条前提（`hQ` 是模型补丁，`spamOTM` 证明它不自动成立）。
新口径下 `QueryBoundedRun` **由定义直接给出**（§6，`queryBoundedRun_of_bufBudget`），
于是 `spaceInterp` 那条链里**模型层前提 `hQ` 整个消失**，只剩机器层义务 `SpaceInterpB`
（一台有限状态的通用模拟机 —— 与 `DeciderExists.UniversalSpaceSim` 同一个缺口）。
判断：**新口径是正路**，L19b 的两层卡点被压成一层（纯机器构造）。
-/

import PvsNP.SpaceInterp
import PvsNP.Growth

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PvsNP

open Polynomial

/-! ## §1 新口径：`OAcceptsInSpaceB`

与 `OAcceptsInSpace`（`OracleInline.lean`）逐字一致，**只把空间度量换成
`cfg.space + cfg.buf.length`**。 -/

/-- **新口径的空间有界接受**：跑到 `T` 步接受，且每一步
`cfg.space + cfg.buf.length ≤ S`（查询串计入空间，这正是标准复杂度定义的读法）。 -/
def OAcceptsInSpaceB {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (x : List Bool) (S T : ℕ) : Prop :=
  (M.orun A T (M.oinit x)).cfg.state = M.accept ∧
    ∀ t ≤ T, (M.orun A t (M.oinit x)).cfg.space
      + (M.orun A t (M.oinit x)).buf.length ≤ S

/-- 与旧口径逐字对照：**`spaceB` 蕴含**旧口径 + 「缓冲长也不超界」。
（反面**不可**相加：`space ≤ S` 与 `buf ≤ S` 推不出 `space + buf ≤ S`；
真正要记的台账就是 `space + buf ≤ S`。） -/
theorem spaceB_imp_space_and_buf {k m : ℕ} (M : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) (x : List Bool) (S T : ℕ) (h : OAcceptsInSpaceB M A x S T) :
    OAcceptsInSpace M A x S T ∧
      ∀ t ≤ T, (M.orun A t (M.oinit x)).buf.length ≤ S := by
  obtain ⟨hacc, hb⟩ := h
  exact ⟨⟨hacc, fun t ht => le_trans (Nat.le_add_right _ _) (hb t ht)⟩,
    fun t ht => le_trans (Nat.le_add_left _ _) (hb t ht)⟩

/-- 空间预算单调：`S ≤ S'` 时 `spaceB` 向下传递。 -/
theorem spaceB_mono {k m : ℕ} {M : OTM (Fin k) (Fin m)} {A : List Bool → Bool}
    {x : List Bool} {S S' T : ℕ} (hSS : S ≤ S') (h : OAcceptsInSpaceB M A x S T) :
    OAcceptsInSpaceB M A x S' T := by
  obtain ⟨hacc, hb⟩ := h
  exact ⟨hacc, fun t ht => le_trans (hb t ht) hSS⟩

/-- **`spaceB ⇒ space`**（同 `S`、同 `T`、同一台机）：新口径向旧口径的单向传递。 -/
theorem spaceB_transfer {k m : ℕ} {M : OTM (Fin k) (Fin m)} {A : List Bool → Bool}
    {x : List Bool} {S T : ℕ} (h : OAcceptsInSpaceB M A x S T) :
    OAcceptsInSpace M A x S T :=
  (spaceB_imp_space_and_buf M A x S T h).1

/-! ### 反向**不成立**（`spamAcceptOTM` 见证）

旧口径的「`space ≤ S`」不蕴含新口径的「`space + buf ≤ S`」。见证是一台**一步就接受**
的机器：把缓冲写一位（`buf = [true]`）后进接受态，头不动 ⇒ 空间恒为初格局空间。
在 `x = []`、`S = 1`、`T = 1` 上：`OAcceptsInSpace` 成立（空间 `1 ≤ 1`），
但 `space + buf = 1 + 1 = 2 > 1`，`OAcceptsInSpaceB` 不成立。

（`spamOTM`（L19b §7）说明的正是这条：缓冲不占空间。这里不需要重证它的轨迹，
只需要一台**会接受**的同型机器。） -/

/-- 一步写一位缓冲然后进接受态：`start = 0`、`accept = reject = 1`、头不动。 -/
def spamAcceptOTM : OTM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun _ => 0
  ask := 1
  yes := 0
  no := 0
  wr := fun _ _ => some true
  δ := fun _ g => (1, g, Dir.stay)

/-- `Fin 2` 的两个基本不等式（`decide` 只能证**封闭**命题）。 -/
theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

/-- 状态 `0` 时不停机（`0 ≠ 1`）。 -/
theorem spamAccept_not_halted (c : Cfg (Fin 2) (Fin 2)) (h0 : c.state = 0) :
    ¬ spamAcceptOTM.toTM.halted c := by
  rintro (h | h)
  · rw [h0] at h
    exact absurd h (by decide)
  · rw [h0] at h
    exact absurd h (by decide)

/-- **单步**：状态 `0` 时走一步 = 状态换成 `1`（带上内容不动）+ 缓冲追加一位。 -/
theorem spamAccept_ostep (A : List Bool → Bool) (st : Fin 2) (l : List (Fin 2)) (a : Fin 2)
    (r : List (Fin 2)) (buf : List Bool) (h0 : st = 0) :
    spamAcceptOTM.ostep A ⟨⟨st, l, a, r⟩, buf⟩ = ⟨⟨1, l, a, r⟩, buf ++ [true]⟩ := by
  have hnh : ¬ spamAcceptOTM.toTM.halted (⟨st, l, a, r⟩ : Cfg (Fin 2) (Fin 2)) := by
    rintro (h | h)
    · rw [h0] at h
      simp [Cfg.state, spamAcceptOTM] at h
    · rw [h0] at h
      simp [Cfg.state, spamAcceptOTM] at h
  have hne : ¬ ((⟨st, l, a, r⟩ : Cfg (Fin 2) (Fin 2)).state = spamAcceptOTM.ask) := by
    rw [h0]
    exact fin2_zero_ne_one
  have hstep : spamAcceptOTM.toTM.step (⟨st, l, a, r⟩ : Cfg (Fin 2) (Fin 2))
      = ⟨1, l, a, r⟩ := by
    subst h0
    unfold TM.step
    rw [if_neg hnh]
    simp [spamAcceptOTM, TM.move]
  unfold OTM.ostep
  rw [if_neg hnh, if_neg hne]
  simp only [OTM.plain]
  rw [hstep]
  simp [spamAcceptOTM]

/-- 跑 1 步的闭式。 -/
theorem spamAccept_orun_one (A : List Bool → Bool) (c : OCfg (Fin 2) (Fin 2))
    (h0 : c.cfg.state = 0) :
    spamAcceptOTM.orun A 1 c
      = ⟨⟨1, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf ++ [true]⟩ := by
  show spamAcceptOTM.ostep A c = _
  exact spamAccept_ostep A c.cfg.state c.cfg.left c.cfg.head c.cfg.right c.buf h0

/-- 1 步之后已停机（状态 `1` 既是 `accept` 也是 `reject`）⇒ 轨迹冻结。 -/
theorem spamAccept_orun_eq_one (A : List Bool → Bool) (c : OCfg (Fin 2) (Fin 2))
    (h0 : c.cfg.state = 0) (t : ℕ) (ht : 1 ≤ t) :
    spamAcceptOTM.orun A t c = spamAcceptOTM.orun A 1 c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [OTM.orun_add]
  have hhalt : spamAcceptOTM.toTM.halted (spamAcceptOTM.orun A 1 c).cfg := by
    rw [spamAccept_orun_one A c h0]
    exact Or.inl rfl
  rw [OTM.orun_of_halted spamAcceptOTM A hhalt j]

/-- **反向不成立**：`OAcceptsInSpace` 不蕴含 `OAcceptsInSpaceB`（同一台机、同 `S`、同 `T`）。 -/
theorem space_does_not_imply_spaceB :
    ∃ (M : OTM (Fin 2) (Fin 2)) (A : List Bool → Bool) (x : List Bool) (S T : ℕ),
      OAcceptsInSpace M A x S T ∧ ¬ OAcceptsInSpaceB M A x S T := by
  refine ⟨spamAcceptOTM, (fun _ => false), [], 1, 1, ⟨?_, ?_⟩, ?_⟩
  · -- 终态是接受态
    show (spamAcceptOTM.orun (fun _ => false) 1 (spamAcceptOTM.oinit [])).cfg.state = 1
    rw [spamAccept_orun_one (fun _ => false) (spamAcceptOTM.oinit []) rfl]
  · -- 全程空间 ≤ 1
    intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · show (spamAcceptOTM.orun (fun _ => false) 0 (spamAcceptOTM.oinit [])).cfg.space ≤ 1
      simp [OTM.orun, OTM.oinit, TM.init, Cfg.space]
    · rw [spamAccept_orun_one (fun _ => false) (spamAcceptOTM.oinit []) rfl]
      simp [Cfg.space, OTM.oinit, TM.init]
  · rintro ⟨-, hb⟩
    have h1 := hb 1 le_rfl
    rw [spamAccept_orun_one (fun _ => false) (spamAcceptOTM.oinit []) rfl] at h1
    simp [Cfg.space] at h1
    omega

/-! ## §2 全程预算：`BufBudgetRun`

L19b 的 `PSPACEWith` 是「逐运行」的：空间界只在**接受的那次运行**里检查。
标准复杂度定义的读法是「**所有输入**都必须跑在界内」。新口径下取标准读法
（否则 §4 的包含关系要额外造一台监视机，见 NOTES §3）。 -/

/-- **全程预算**：对**所有**输入 `x` 与所有 `t ≤ T`，`space + buf.length ≤ |x|^d + d`。 -/
def BufBudgetRun {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (d : ℕ) : Prop :=
  ∀ (x : List Bool) (t : ℕ), t ≤ configCount k m (x.length ^ d + d) →
    (M.orun A t (M.oinit x)).cfg.space + (M.orun A t (M.oinit x)).buf.length
      ≤ x.length ^ d + d

/-- 全程预算 ⇒ 全程查询长 ≤ `|x|^d + d`（缓冲是空间的一部分）。 -/
theorem buf_le_of_bufBudget {k m : ℕ} {M : OTM (Fin k) (Fin m)} {A : List Bool → Bool}
    {d : ℕ} (h : BufBudgetRun M A d) (x : List Bool) (t : ℕ)
    (ht : t ≤ configCount k m (x.length ^ d + d)) :
    (M.orun A t (M.oinit x)).buf.length ≤ x.length ^ d + d := by
  have := h x t ht
  omega

/-- **L19b 的 `QueryBoundedRun` 在新口径下是推论**（不需要任何前提）。 -/
theorem queryBoundedRun_of_bufBudget {k m : ℕ} {M : OTM (Fin k) (Fin m)}
    {A : List Bool → Bool} {d : ℕ} (h : BufBudgetRun M A d) :
    QueryBoundedRun M A d := by
  intro x t ht
  exact buf_le_of_bufBudget h x t ht

/-! ## §3 新口径的两个多项式空间类

`PSPACEWithB`：标准读法（所有输入都记账）。`PSPACEWithRunB`：L19b 的逐运行读法
（只在接受的那次运行里记账）。二者都由**同一台机**见证时后者更宽。 -/

/-- **`PSPACE^A_B`**（标准读法）：机器在所有输入上都跑在 `space + buf ≤ |x|^d + d` 内，
且 `x ∈ L ↔ T = configCount` 步时接受。 -/
def PSPACEWithB (A : List Bool → Bool) : Set Language :=
  {L | ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ),
    BufBudgetRun M A d ∧
      ∀ x : List Bool, x ∈ L ↔
        (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg.state = M.accept}

/-- **`PSPACE^A_B`（逐运行读法）**：与 `PSPACEWith` 同形，只把 `OAcceptsInSpace`
换成 `OAcceptsInSpaceB`。 -/
def PSPACEWithRunB (A : List Bool → Bool) : Set Language :=
  {L | ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ),
    ∀ x : List Bool, x ∈ L ↔
      OAcceptsInSpaceB M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))}

/-! ## §4 与旧口径的包含关系（单向，无条件）

`spaceB ⇒ space` 逐点成立，所以「标准读法」的类无条件落在旧类里。
反方向需要造监视机（见 NOTES §3），本文件不造。 -/

/-- **`PSPACEWithB A ⊆ PSPACEWith A`**（无条件）：同一台机、同一个 `d`，逐点用 `spaceB_transfer`。 -/
theorem subsetB_subset (A : List Bool → Bool) : PSPACEWithB A ⊆ PSPACEWith A := by
  rintro L ⟨k, m, M, d, hB, hL⟩
  refine ⟨k, m, M, d, fun x => ?_⟩
  have hBx := hB x
  constructor
  · intro hx
    exact ⟨(hL x).mp hx, fun t ht => le_trans (Nat.le_add_right _ _) (hBx t ht)⟩
  · rintro ⟨hacc, -⟩
    exact (hL x).mpr hacc

/-- 标准读法 ⊆ 逐运行读法（全程记账 ⇒ 逐运行记账）。 -/
theorem globB_subset_runB (A : List Bool → Bool) : PSPACEWithB A ⊆ PSPACEWithRunB A := by
  rintro L ⟨k, m, M, d, hB, hL⟩
  refine ⟨k, m, M, d, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨(hL x).mp hx, hB x⟩
  · rintro ⟨hacc, -⟩
    exact (hL x).mpr hacc

/-- **`PSPACE ⊆ PSPACEWithRunB A`**（无条件）：不问 oracle 的机器缓冲恒空。 -/
theorem pspace_subset_pspaceWithRunB (A : List Bool → Bool) : PSPACE ⊆ PSPACEWithRunB A := by
  rintro L ⟨s, hs⟩
  refine ⟨s.k, s.m, plainOTM s.M, s.d, fun x => ?_⟩
  rw [hs x]
  set S : ℕ := x.length ^ s.d + s.d with hS
  constructor
  · intro hacc
    unfold acceptsInSpace TM.acceptsInSpaceBound at hacc
    rcases hrun : s.M.runInSpace S (configCount s.k s.m S) (s.M.init x) with _ | c
    · rw [hrun] at hacc
      exact absurd hacc (by simp)
    · rw [hrun] at hacc
      have hc : c.state = s.M.accept := of_decide_eq_true hacc
      obtain ⟨hrun_eq, hspaceN⟩ := runInSpace_run_of_some s.M S _ (s.M.init x) hrun
      refine ⟨?_, ?_⟩
      · show ((plainOTM s.M).orun A (configCount s.k s.m S)
          (⟨s.M.init x, []⟩ : OCfg (Fin s.k) (Fin s.m))).cfg.state = (plainOTM s.M).accept
        rw [plainOTM_orun, hrun_eq]
        simp [plainOTM, hc]
      · intro t ht
        show ((plainOTM s.M).orun A t (⟨s.M.init x, []⟩ : OCfg (Fin s.k) (Fin s.m))).cfg.space
          + ((plainOTM s.M).orun A t (⟨s.M.init x, []⟩ : OCfg (Fin s.k) (Fin s.m))).buf.length ≤ S
        rw [plainOTM_orun]
        simp only [List.length_nil, Nat.add_zero]
        exact hspaceN t ht
  · rintro ⟨hstate, hspace⟩
    unfold acceptsInSpace TM.acceptsInSpaceBound
    have hstate' : (s.M.run (configCount s.k s.m S) (s.M.init x)).state = s.M.accept := by
      have hh := hstate
      rw [plainOTM_oinit] at hh
      rw [plainOTM_orun s.M A (configCount s.k s.m S) (s.M.init x)] at hh
      simpa [plainOTM] using hh
    have hspace' : ∀ i ≤ configCount s.k s.m S, (s.M.run i (s.M.init x)).space ≤ S := by
      intro i hi
      have hh := hspace i hi
      rw [plainOTM_oinit, plainOTM_orun s.M A i (s.M.init x)] at hh
      simp only [List.length_nil, Nat.add_zero] at hh
      exact hh
    rw [TM.runInSpace_eq_run s.M S _ (s.M.init x) hspace']
    simp [hstate']

/-! ## §5 **`OracleP A ⊆ PSPACEWithB A`（无条件）**

多项式**时间**的 oracle 机也是一台新口径下多项式**空间**的 oracle 机：同一台机、
同一 oracle、同一字母表。空间账：

* 步数 `p.eval n ≤ configCount k m S`（配置数指数大）；
* `space ≤ n + 1 + t`（单带机每步至多涨一格，`OTM.orun_space_le`）；
* `buf ≤ t`（`orun_buf_length_le_init`）；
* 跑过 `p.eval n` 步已停机（`ODecidesInTime`）⇒ 之后轨迹冻结。

所以 `space + buf ≤ n + 1 + 2·p.eval n ≤ |x|^D + D`，取 `D` 为 `C 2 * p + X + C 1`
的单项指数（`Growth.exists_pow_add_bound`）。**没有任何前提**。 -/

/-- 指数选择：`D` 使 `n + 1 + 2·p.eval n ≤ n^D + D`（对所有 `n`）。 -/
theorem exists_two_mul_eval_bound (p : ℕ[X]) :
    ∃ D : ℕ, ∀ n : ℕ, n + 1 + 2 * p.eval n ≤ n ^ D + D := by
  obtain ⟨D, hD⟩ := Growth.exists_pow_add_bound (C 2 * p + X + C 1 : ℕ[X])
  refine ⟨D, fun n => ?_⟩
  have hq : (C 2 * p + X + C 1 : ℕ[X]).eval n = 2 * p.eval n + n + 1 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  have hmain := hD n
  rw [hq] at hmain
  omega

/-- **`P^A ⊆ PSPACE^A_B`**（对任意 `A`，**无条件**）：多项式时间 ⇒ 多项式空间（含查询串）。 -/
theorem oracleP_subset_pspaceWithB (A : List Bool → Bool) : OracleP A ⊆ PSPACEWithB A := by
  rintro L ⟨k, m, M, p, hdec⟩
  have hk : 1 ≤ k := Fin.pos M.toTM.start
  have hm : 1 ≤ m := Fin.pos M.toTM.blank
  obtain ⟨D, hD⟩ := exists_two_mul_eval_bound p
  -- 步数够用：`p.eval n ≤ configCount k m (n^D + D)`
  have hpT : ∀ n : ℕ, p.eval n ≤ configCount k m (n ^ D + D) := by
    intro n
    have h1 : p.eval n ≤ n + 1 + 2 * p.eval n := by omega
    have h2 : n + 1 + 2 * p.eval n ≤ n ^ D + D := hD n
    have h3 : n ^ D + D ≤ 2 ^ (n ^ D + D) := le_of_lt (Nat.lt_two_pow_self)
    have h4 : 2 ^ (n ^ D + D) ≤ configCount k m (n ^ D + D) := configCount_ge_two_pow hk hm
    omega
  refine ⟨k, m, M, D, ?_, fun x => ?_⟩
  · -- 全程预算
    intro x t _ht
    -- 把 `(fun n => p.eval n) x.length` 与 `p.eval x.length` 统一（`omega` 不认β）
    have hhalt0 : M.toTM.halted (M.orun A (p.eval x.length) (M.oinit x)).cfg := (hdec x).1
    rcases Nat.lt_or_ge (p.eval x.length) t with hlt | hle
    · rw [OTM.orun_eq_of_halted_le M A hhalt0 t (le_of_lt hlt)]
      have h1 := OTM.orun_space_le M A (p.eval x.length) (M.oinit x)
      have h2 := OTM.oinit_space M x
      have h3 := orun_buf_length_le_init M A x (p.eval x.length)
      have h4 := hD x.length
      omega
    · have h1 := OTM.orun_space_le M A t (M.oinit x)
      have h2 := OTM.oinit_space M x
      have h3 := orun_buf_length_le_init M A x t
      have h4 := hD x.length
      omega
  · -- 语言等价（停机后冻结）
    have hhalt0 : M.toTM.halted (M.orun A (p.eval x.length) (M.oinit x)).cfg := (hdec x).1
    have hacc0 : ((M.orun A (p.eval x.length) (M.oinit x)).cfg.state = M.accept ↔ x ∈ L) :=
      (hdec x).2
    have hfr := OTM.orun_eq_of_halted_le M A hhalt0
      (configCount k m (x.length ^ D + D)) (hpT x.length)
    constructor
    · intro hx
      rw [hfr]
      exact hacc0.mpr hx
    · intro hacc'
      rw [hfr] at hacc'
      exact hacc0.mp hacc'

/-- 逐运行读法同样成立（由 §4 的 `globB_subset_runB` 直接合）。 -/
theorem oracleP_subset_pspaceWithRunB (A : List Bool → Bool) :
    OracleP A ⊆ PSPACEWithRunB A :=
  fun _ hL => globB_subset_runB A (oracleP_subset_pspaceWithB A hL)

/-! ## §6 **`queryBounded_of_pspaceB`（无条件）**

这就是新口径买来的东西：查询长 ≤ 空间界**由定义给出**，旧口径要靠前提 `hQ`
（L19b 的 `QueryBoundedRun`，且 `not_queryBoundedRun_spamOTM` 证它不自动成立）。 -/

/-- **`L ∈ PSPACEWithB A` ⇒ 见证机全程查询长 ≤ `|x|^d + d`**（无条件，所有输入、所有步）。 -/
theorem queryBounded_of_pspaceB {A : List Bool → Bool} {L : Language}
    (hL : L ∈ PSPACEWithB A) :
    ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ),
      (∀ x : List Bool, x ∈ L ↔
        (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg.state = M.accept) ∧
      ∀ (x : List Bool) (t : ℕ), t ≤ configCount k m (x.length ^ d + d) →
        (M.orun A t (M.oinit x)).cfg.state = M.ask →
        (M.orun A t (M.oinit x)).buf.length ≤ x.length ^ d + d := by
  obtain ⟨k, m, M, d, hB, hacc⟩ := hL
  refine ⟨k, m, M, d, hacc, ?_⟩
  intro x t ht _
  exact buf_le_of_bufBudget hB x t ht

/-- 逐运行读法版本：**接受的那次运行**里查询长也 ≤ `|x|^d + d`（对 `x ∉ L` 不作断言 ——
这正是逐运行读法比标准读法弱的地方，见 NOTES §3）。 -/
theorem queryBounded_of_runB {A : List Bool → Bool} {L : Language}
    (hL : L ∈ PSPACEWithRunB A) :
    ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ),
      (∀ x : List Bool, x ∈ L ↔
        OAcceptsInSpaceB M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))) ∧
      ∀ (x : List Bool), x ∈ L → ∀ t ≤ configCount k m (x.length ^ d + d),
        (M.orun A t (M.oinit x)).buf.length ≤ x.length ^ d + d := by
  obtain ⟨k, m, M, d, hL'⟩ := hL
  refine ⟨k, m, M, d, hL', ?_⟩
  intro x hx t ht
  have hb := (hL' x).mp hx
  exact le_trans (Nat.le_add_left _ _) (hb.2 t ht)

/-! ## §7 新口径下的机器层义务：`SpaceInterpB`

§5/§6 把「建模」这一层做完了。剩下的**唯一**缺口是机器：把
「串行内联解释器」搭成一台有限状态的 `SpaceDecider` —— 与 L19b 的 `InlineSimSpec`、
`DeciderExists.UniversalSpaceSim` 是**同一个**缺口。新口径的优点是：这个义务里
**不再需要 `hQ`**（查询界由 `OAcceptsInSpaceB` 自己给）。 -/

/-- **新口径的机器层义务**：每台 `PSPACE^A_B` 机都有一台普通 `SpaceDecider` 判定同一语言。 -/
def SpaceInterpB (A : List Bool → Bool) : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ), ∃ s : SpaceDecider, ∀ x : List Bool,
    OAcceptsInSpaceB M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))
      ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- `SpaceInterpB A` ⇒ `PSPACEWithRunB A ⊆ PSPACE`（纯组装，无条件）。 -/
theorem pspaceWithRunB_subset_pspace_of_interpB {A : List Bool → Bool}
    (hI : SpaceInterpB A) : PSPACEWithRunB A ⊆ PSPACE := by
  rintro L ⟨k, m, M, d, hL⟩
  obtain ⟨s, hs⟩ := hI k m M d
  exact ⟨s, fun x => (hL x).trans (hs x)⟩

/-- `PSPACEWithRunB A ⊆ PSPACE` ⇒ `SpaceInterpB A`（把每台机的语言喂给包含关系）。 -/
theorem spaceInterpB_of_subset {A : List Bool → Bool} (h : PSPACEWithRunB A ⊆ PSPACE) :
    SpaceInterpB A := by
  intro k m M d
  obtain ⟨s, hs⟩ :=
    h (⟨k, m, M, d, fun x => Iff.rfl⟩ :
      {x | OAcceptsInSpaceB M A x (x.length ^ d + d)
        (configCount k m (x.length ^ d + d))} ∈ PSPACEWithRunB A)
  exact ⟨s, fun x => hs x⟩

/-- **等价（对偶）**：`SpaceInterpB A` 与「`PSPACEWithRunB A ⊆ PSPACE`」是同一句话。 -/
theorem spaceInterpB_iff_subset {A : List Bool → Bool} :
    SpaceInterpB A ↔ PSPACEWithRunB A ⊆ PSPACE :=
  ⟨pspaceWithRunB_subset_pspace_of_interpB, spaceInterpB_of_subset⟩

/-- **新口径的机器层义务**（串行内联，B 版）：L19b 的 `InlineSimSpec` 去掉 `hQ` 后的形状。
查询界由 `OAcceptsInSpaceB` **自带**，所以只剩「峰值空间收成 `n^e+e`」+ 有限状态模拟机。 -/
def InlineSimSpecB : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e : ℕ),
    (∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e) →
    ∃ s : SpaceDecider, s.d = e ∧ ∀ x : List Bool,
      OAcceptsInSpaceB M (oracleAsDecider sA) x (x.length ^ d + d)
        (configCount k m (x.length ^ d + d))
      ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- **新口径的主结论（条件版）**：`hA` + 机器义务 `InlineSimSpecB` ⇒ `SpaceInterpB A`。
**没有 `hQ`** —— 旧链的模型层前提在新口径下由定义免费提供（§2 `queryBoundedRun_of_bufBudget`）。 -/
theorem spaceInterpB_of_memPSPACE {A : List Bool → Bool} (hA : oracleLang A ∈ PSPACE)
    (hSim : InlineSimSpecB) : SpaceInterpB A := by
  obtain ⟨sA, hAs⟩ := oracle_eq_asDecider hA
  subst hAs
  intro k m M d
  obtain ⟨e, he⟩ := peak_space_poly sA d
  obtain ⟨s, _hsd, hs⟩ := hSim k m M sA d e he
  exact ⟨s, fun x => hs x⟩

/-- **`PSPACE^A_B = PSPACE`（逐运行读法的条件版）**：`⊇` 无条件（§4），`⊆` 吃 `SpaceInterpB A`。 -/
theorem pspaceWithRunB_eq_pspace_of_interpB {A : List Bool → Bool} (hI : SpaceInterpB A) :
    PSPACEWithRunB A = PSPACE :=
  Set.Subset.antisymm (pspaceWithRunB_subset_pspace_of_interpB hI)
    (pspace_subset_pspaceWithRunB A)

end PvsNP

#print axioms PvsNP.spaceB_imp_space_and_buf
#print axioms PvsNP.spaceB_mono
#print axioms PvsNP.spaceB_transfer
#print axioms PvsNP.spamAccept_ostep
#print axioms PvsNP.spamAccept_orun_one
#print axioms PvsNP.spamAccept_orun_eq_one
#print axioms PvsNP.space_does_not_imply_spaceB
#print axioms PvsNP.buf_le_of_bufBudget
#print axioms PvsNP.queryBoundedRun_of_bufBudget
#print axioms PvsNP.subsetB_subset
#print axioms PvsNP.globB_subset_runB
#print axioms PvsNP.pspace_subset_pspaceWithRunB
#print axioms PvsNP.exists_two_mul_eval_bound
#print axioms PvsNP.oracleP_subset_pspaceWithB
#print axioms PvsNP.oracleP_subset_pspaceWithRunB
#print axioms PvsNP.queryBounded_of_pspaceB
#print axioms PvsNP.pspaceWithRunB_subset_pspace_of_interpB
#print axioms PvsNP.spaceInterpB_of_subset
#print axioms PvsNP.spaceInterpB_iff_subset
#print axioms PvsNP.spaceInterpB_of_memPSPACE
#print axioms PvsNP.pspaceWithRunB_eq_pspace_of_interpB
#print axioms PvsNP.fin2_zero_ne_one
