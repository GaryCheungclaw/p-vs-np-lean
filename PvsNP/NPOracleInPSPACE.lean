/-
# L16 · `NP^A ⊆ PSPACE^A`（带 oracle 的非确定机进多项式空间）

详见 `NOTES_L16_NPPSPACE.md`。一句话：**「多项式长的非确定路径」在多项式空间里
可以用深度优先搜索复现（只留一条路径，不枚举 `2^p` 条）** —— 这就是 `NP^A ⊆ PSPACE^A`
的全部数学内容；机器层的落差在 `NPSliceSearchWith`（见 §6）。

## 用到的两个类（都是仓库既有定义，本文件不重定义）

* `NP^A`：`PvsNP.OracleNP A = OracleP A ∪ OracleNPSlice A`（`Relativization.lean`）。
  框架里**没有**非确定机（`NOTES_L7_CERT.md` 已钉死），本文件 §1 补 `NOTM`
  （非确定 oracle 机）作为**路径语义**的载体，只为 §3–§4 的 DFS 服务。
* `PSPACE^A`：`PvsNP.PSPACEWith A`（`OracleInPSPACE.lean`，`OAcceptsInSpace` 形状：
  空间 `|x|^d+d`、步数 `configCount`）。**不是** `PSPACE` 的别名，是显式的 oracle 机类。

## 交付

| 条目 | 状态 |
|---|---|
| §2 `OTM.ostep_space_le` / `orun_space_le` / `orun_eq_of_ge_halt`（空间账） | ✅ 无条件 |
| §3 `ndRunSpace_space_le` / `dfsGo_iff` / `dfsPeak_le` | ✅ 无条件 |
| §4 `ndPath_to_space`（长度 `T`、格数 `S` 的路径 ⇒ 搜索只要 `T+S` 格） | ✅ 无条件 |
| §5 `oracleP_subset_pspaceWith`：`P^A ⊆ PSPACE^A` | ✅ **无条件** |
| §6 `oracleNPSlice_subset_pspaceWith` / `npOracle_subset_pspaceOracle` | ⚠️ 需机器义务 `NPSliceSearchWith A` |
| §7 `p_eq_np_of_pspace_subset_p` | ⚠️ 除 `PSPACE ⊆ P^A` 外**还需要** `PSPACE^A ⊆ P^A`（NOTES §5 说明为何省不掉） |

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
本文件不改任何已存在 `.lean`。
-/

import PvsNP.OracleInPSPACE
import PvsNP.Clock
import PvsNP.Verifier

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PvsNP

open Polynomial

/-! ## §1 非确定 oracle 机（路径语义）

`NOTM` = `OTM` + 一个「猜测态」谓词和一张「按猜测位选后继」的表。
一步：停机 ⇒ 停住；猜测态 ⇒ 消耗一个猜测位换状态（带子不动）；否则走 `OTM.ostep`。 -/

structure NOTM (Q Γ : Type) extends OTM Q Γ where
  isGuess : Q → Bool
  guess : Q → Bool → Q

namespace NOTM

variable {Q Γ : Type} [DecidableEq Q]

/-- 猜测步：只换状态，带子与查询缓冲都不动。 -/
def gstep (M : NOTM Q Γ) (b : Bool) (c : OCfg Q Γ) : OCfg Q Γ :=
  ⟨{ c.cfg with state := M.guess c.cfg.state b }, c.buf⟩

theorem gstep_space (M : NOTM Q Γ) (b : Bool) (c : OCfg Q Γ) :
    (gstep M b c).cfg.space = c.cfg.space := rfl

/-- **沿一条猜测串跑**，并在每一步检查格数 ≤ `S`。
返回 `some c` ⟺ 路径走得通（猜测位够用）且全程不超空间。 -/
def ndRunSpace (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ) :
    ℕ → OCfg Q Γ → List Bool → Option (OCfg Q Γ)
  | 0, c, _ => if c.cfg.space ≤ S then some c else none
  | t + 1, c, ws =>
    if c.cfg.space ≤ S then
      if M.toOTM.toTM.halted c.cfg then some c
      else if M.isGuess c.cfg.state = true then
        match ws with
        | [] => none
        | b :: ws' => ndRunSpace M O S t (gstep M b c) ws'
      else ndRunSpace M O S t (M.toOTM.ostep O c) ws
    else none

theorem ndRunSpace_zero (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ)
    (c : OCfg Q Γ) (ws : List Bool) :
    ndRunSpace M O S 0 c ws = (if c.cfg.space ≤ S then some c else none) := rfl

theorem ndRunSpace_succ (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ)
    (t : ℕ) (c : OCfg Q Γ) (ws : List Bool) :
    ndRunSpace M O S (t + 1) c ws =
      (if c.cfg.space ≤ S then
        if M.toOTM.toTM.halted c.cfg then some c
        else if M.isGuess c.cfg.state = true then
          (match ws with
           | [] => none
           | b :: ws' => ndRunSpace M O S t (gstep M b c) ws')
        else ndRunSpace M O S t (M.toOTM.ostep O c) ws
      else none) := rfl

/-- **非确定接受（空间/时间口径）**：存在一条长度 ≤ `T` 的猜测串，
沿它跑 `T` 步全程格数 ≤ `S`，终态 `accept`。 -/
def NDAcceptsInSpace (M : NOTM Q Γ) (O : List Bool → Bool) (x : List Bool) (S T : ℕ) : Prop :=
  ∃ (w : List Bool) (c : OCfg Q Γ),
    w.length ≤ T ∧ ndRunSpace M O S T (M.toOTM.oinit x) w = some c
      ∧ c.cfg.state = M.toOTM.accept

/-- `ndRunSpace` 成功时，末格局格数不超预算（构造性检查的第一半）。 -/
theorem ndRunSpace_space_le (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ) :
    ∀ (t : ℕ) (c c' : OCfg Q Γ) (ws : List Bool),
      ndRunSpace M O S t c ws = some c' → c'.cfg.space ≤ S
  | 0, c, c', ws, h => by
      rw [ndRunSpace_zero] at h
      by_cases hs : c.cfg.space ≤ S
      · rw [if_pos hs, Option.some.injEq] at h
        subst h; exact hs
      · rw [if_neg hs] at h
        exact absurd h (by simp)
  | t + 1, c, c', ws, h => by
      rw [ndRunSpace_succ] at h
      by_cases hs : c.cfg.space ≤ S
      · rw [if_pos hs] at h
        by_cases hhalt : M.toOTM.toTM.halted c.cfg
        · rw [if_pos hhalt, Option.some.injEq] at h
          subst h; exact hs
        · rw [if_neg hhalt] at h
          by_cases hg : M.isGuess c.cfg.state = true
          · rw [if_pos hg] at h
            cases ws with
            | nil => simp at h
            | cons b ws' =>
              simp only [] at h
              exact ndRunSpace_space_le M O S t _ _ _ h
          · rw [if_neg hg] at h
            exact ndRunSpace_space_le M O S t _ _ _ h
      · rw [if_neg hs] at h
        exact absurd h (by simp)

end NOTM

/-! ## §2 oracle 机的空间账（`OSTEP` 每步至多涨一格，`answer` 不涨）

这一段只谈 `OTM`，供 §3 的 DFS 与 §5 的时间→空间转换共用。 -/

namespace OTM

variable {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)

/-- `answer` 只改状态、清缓冲，带子不动 ⇒ 格数不变。 -/
theorem answer_space (c : OCfg Q Γ) (b : Bool) : (M.answer c b).cfg.space = c.cfg.space := rfl

/-- `plain` 的一步就走 `TM.step` ⇒ 格数至多涨一格（`step_space_le`）。 -/
theorem plain_space (c : OCfg Q Γ) : (M.plain c).cfg.space ≤ c.cfg.space + 1 :=
  step_space_le M.toTM c.cfg

/-- **一步空间账**：`ostep` 的格数至多涨一格（三个分支：停 / 答 / 走）。 -/
theorem ostep_space_le (O : List Bool → Bool) (c : OCfg Q Γ) :
    (M.ostep O c).cfg.space ≤ c.cfg.space + 1 := by
  unfold OTM.ostep
  by_cases hh : M.toTM.halted c.cfg
  · rw [if_pos hh]; exact Nat.le_succ _
  · rw [if_neg hh]
    by_cases ha : c.cfg.state = M.ask
    · rw [if_pos ha, answer_space]; exact Nat.le_succ _
    · rw [if_neg ha]; exact plain_space M c

/-- **`t` 步空间账**：`orun` 的格数 ≤ 初格局 + `t`。 -/
theorem orun_space_le (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg Q Γ), (M.orun O t c).cfg.space ≤ c.cfg.space + t
  | 0, c => Nat.le_refl _
  | t + 1, c => by
      rw [OTM.orun]
      have h1 := orun_space_le O t (M.ostep O c)
      have h2 := ostep_space_le M O c
      omega

/-- **初格局格数**：`oinit x` 的带上格数 ≤ `|x| + 1`（空串时只有一格空白）。 -/
theorem oinit_space (x : List Bool) : (M.oinit x).cfg.space ≤ x.length + 1 := by
  cases x with
  | nil => simp [OTM.oinit, TM.init, Cfg.space]
  | cons b bs =>
    simp only [OTM.oinit, TM.init, Cfg.space, List.length_cons, List.length_map,
      List.length_nil]
    omega

/-- **停机后冻结**：`t₀` 步之后已停，则 `t ≥ t₀` 步的格局与 `t₀` 步相同。 -/
theorem orun_eq_of_halted_le (O : List Bool → Bool) {c : OCfg Q Γ} {t₀ : ℕ}
    (h : M.toTM.halted (M.orun O t₀ c).cfg) (t : ℕ) (ht : t₀ ≤ t) :
    M.orun O t c = M.orun O t₀ c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  calc M.orun O (t₀ + j) c = M.orun O j (M.orun O t₀ c) := OTM.orun_add M O t₀ j c
    _ = M.orun O t₀ c := OTM.orun_of_halted M O h j

end OTM

/-! ## §3 深度优先搜索：只留一条路径

`dfsGo M O S t c w`：`t` 是剩余深度，`c` 是当前格局，`w` 是从根到 `c` 的猜测串
（**显式在手** —— 这就是 DFS 的全部工作记忆）。返回「子树里有没有接受叶子」。 -/

namespace NOTM

variable {Q Γ : Type} [DecidableEq Q]

def dfsGo (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ) :
    ℕ → OCfg Q Γ → List Bool → Bool
  | 0, c, _ => if c.cfg.space ≤ S then decide (c.cfg.state = M.toOTM.accept) else false
  | t + 1, c, w =>
    if c.cfg.space ≤ S then
      if M.toOTM.toTM.halted c.cfg then decide (c.cfg.state = M.toOTM.accept)
      else if M.isGuess c.cfg.state = true then
        dfsGo M O S t (gstep M false c) (w ++ [false])
          || dfsGo M O S t (gstep M true c) (w ++ [true])
      else dfsGo M O S t (M.toOTM.ostep O c) w
    else false

theorem dfsGo_zero (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ)
    (c : OCfg Q Γ) (w : List Bool) :
    dfsGo M O S 0 c w
      = (if c.cfg.space ≤ S then decide (c.cfg.state = M.toOTM.accept) else false) := rfl

theorem dfsGo_succ (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ)
    (t : ℕ) (c : OCfg Q Γ) (w : List Bool) :
    dfsGo M O S (t + 1) c w =
      (if c.cfg.space ≤ S then
        if M.toOTM.toTM.halted c.cfg then decide (c.cfg.state = M.toOTM.accept)
        else if M.isGuess c.cfg.state = true then
          dfsGo M O S t (gstep M false c) (w ++ [false])
            || dfsGo M O S t (gstep M true c) (w ++ [true])
        else dfsGo M O S t (M.toOTM.ostep O c) w
      else false) := rfl

/-- 在手的路径 `w` 不参与判定（它只是记账）：DFS 的答案与 `w` 无关。 -/
theorem dfsGo_w_irrel (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ) :
    ∀ (t : ℕ) (c : OCfg Q Γ) (w w' : List Bool),
      dfsGo M O S t c w = dfsGo M O S t c w' := by
  intro t
  induction t with
  | zero => intro c w w'; rw [dfsGo_zero, dfsGo_zero]
  | succ t ih =>
    intro c w w'
    rw [dfsGo_succ, dfsGo_succ]
    by_cases hs : c.cfg.space ≤ S
    · rw [if_pos hs, if_pos hs]
      by_cases hhalt : M.toOTM.toTM.halted c.cfg
      · rw [if_pos hhalt, if_pos hhalt]
      · rw [if_neg hhalt, if_neg hhalt]
        by_cases hg : M.isGuess c.cfg.state = true
        · rw [if_pos hg, if_pos hg, ih (gstep M false c) (w ++ [false]) (w' ++ [false]),
            ih (gstep M true c) (w ++ [true]) (w' ++ [true])]
        · rw [if_neg hg, if_neg hg, ih (M.toOTM.ostep O c) w w']
    · rw [if_neg hs, if_neg hs]

/-- **DFS 正确性**：`dfsGo` 返回 `true` ⟺ 存在一条长度 ≤ 剩余深度的接受路径。
（`w` 不影响答案：它只是在手的路径，不参与判定。） -/
theorem dfsGo_iff (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ) :
    ∀ (t : ℕ) (c : OCfg Q Γ) (w : List Bool),
      dfsGo M O S t c w = true ↔
        ∃ (ws : List Bool) (c' : OCfg Q Γ),
          ndRunSpace M O S t c ws = some c' ∧ c'.cfg.state = M.toOTM.accept := by
  intro t
  induction t with
  | zero =>
    intro c w
    rw [dfsGo_zero]
    by_cases hs : c.cfg.space ≤ S
    · rw [if_pos hs]
      constructor
      · intro h
        exact ⟨[], c, by rw [ndRunSpace_zero, if_pos hs], of_decide_eq_true h⟩
      · rintro ⟨ws, c', h1, h2⟩
        rw [ndRunSpace_zero, if_pos hs, Option.some.injEq] at h1
        subst h1
        exact decide_eq_true h2
    · rw [if_neg hs]
      exact ⟨fun h => absurd h (by simp), fun ⟨ws, c', h1, _⟩ => by
        rw [ndRunSpace_zero, if_neg hs] at h1
        exact absurd h1 (by simp)⟩
  | succ t ih =>
    intro c w
    by_cases hs : c.cfg.space ≤ S
    · by_cases hhalt : M.toOTM.toTM.halted c.cfg
      · rw [dfsGo_succ, if_pos hs, if_pos hhalt]
        refine ⟨?_, ?_⟩
        · intro ha
          exact ⟨[], c, by rw [ndRunSpace_succ, if_pos hs, if_pos hhalt],
            of_decide_eq_true ha⟩
        · rintro ⟨ws, c', hrun, hacc⟩
          rw [ndRunSpace_succ, if_pos hs, if_pos hhalt, Option.some.injEq] at hrun
          subst hrun
          exact decide_eq_true hacc
      · by_cases hg : M.isGuess c.cfg.state = true
        · rw [dfsGo_succ, if_pos hs, if_neg hhalt, if_pos hg, Bool.or_eq_true]
          refine ⟨?_, ?_⟩
          · rintro (hf | ht)
            · obtain ⟨ws, c', hrun, hacc⟩ := (ih (gstep M false c) (w ++ [false])).mp hf
              exact ⟨false :: ws, c', by
                rw [ndRunSpace_succ, if_pos hs, if_neg hhalt, if_pos hg]; exact hrun, hacc⟩
            · obtain ⟨ws, c', hrun, hacc⟩ := (ih (gstep M true c) (w ++ [true])).mp ht
              exact ⟨true :: ws, c', by
                rw [ndRunSpace_succ, if_pos hs, if_neg hhalt, if_pos hg]; exact hrun, hacc⟩
          · rintro ⟨ws, c', hrun, hacc⟩
            cases ws with
            | nil =>
              rw [ndRunSpace_succ, if_pos hs, if_neg hhalt, if_pos hg] at hrun
              exact absurd hrun (by simp)
            | cons b ws' =>
              rw [ndRunSpace_succ, if_pos hs, if_neg hhalt, if_pos hg] at hrun
              simp only [] at hrun
              cases b
              · exact Or.inl ((ih (gstep M false c) (w ++ [false])).mpr ⟨ws', c', hrun, hacc⟩)
              · exact Or.inr ((ih (gstep M true c) (w ++ [true])).mpr ⟨ws', c', hrun, hacc⟩)
        · rw [dfsGo_succ, if_pos hs, if_neg hhalt, if_neg hg]
          rw [ih (M.toOTM.ostep O c) w]
          exact ⟨fun ⟨ws, c', hrun, hacc⟩ => ⟨ws, c', by
              rw [ndRunSpace_succ, if_pos hs, if_neg hhalt, if_neg hg]; exact hrun, hacc⟩,
            fun ⟨ws, c', hrun, hacc⟩ => by
              rw [ndRunSpace_succ, if_pos hs, if_neg hhalt, if_neg hg] at hrun
              exact ⟨ws, c', hrun, hacc⟩⟩
    · rw [dfsGo_succ, if_neg hs]
      refine ⟨fun h => absurd h (by simp), ?_⟩
      rintro ⟨ws, c', hrun, hacc⟩
      rw [ndRunSpace_succ, if_neg hs] at hrun
      exact absurd hrun (by simp)

/-- **DFS 期间同时在手的最大格数**：路径长度 + 当前格局带长，取递归树上的最大值。 -/
noncomputable def dfsPeak (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ) :
    ℕ → OCfg Q Γ → List Bool → ℕ
  | 0, c, w => w.length + c.cfg.space
  | t + 1, c, w =>
    max (w.length + c.cfg.space)
      (if c.cfg.space ≤ S then
        if M.toOTM.toTM.halted c.cfg then 0
        else if M.isGuess c.cfg.state = true then
          max (dfsPeak M O S t (gstep M false c) (w ++ [false]))
            (dfsPeak M O S t (gstep M true c) (w ++ [true]))
        else dfsPeak M O S t (M.toOTM.ostep O c) w
      else 0)

theorem dfsPeak_zero (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ)
    (c : OCfg Q Γ) (w : List Bool) : dfsPeak M O S 0 c w = w.length + c.cfg.space := rfl

theorem dfsPeak_succ (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ)
    (t : ℕ) (c : OCfg Q Γ) (w : List Bool) :
    dfsPeak M O S (t + 1) c w =
      max (w.length + c.cfg.space)
        (if c.cfg.space ≤ S then
          if M.toOTM.toTM.halted c.cfg then 0
          else if M.isGuess c.cfg.state = true then
            max (dfsPeak M O S t (gstep M false c) (w ++ [false]))
              (dfsPeak M O S t (gstep M true c) (w ++ [true]))
          else dfsPeak M O S t (M.toOTM.ostep O c) w
        else 0) := rfl

/-- **`dfsPeak` 的界**：从 `(w, c)` 出发、剩余深度 `t`，全程在手格数
`≤ w.length + c.cfg.space + t` —— 路径至多涨 1 位、格局至多涨 1 格，
DFS 从不复制整棵树（这就是「只留一条路径」）。 -/
theorem dfsPeak_le (M : NOTM Q Γ) (O : List Bool → Bool) (S : ℕ) :
    ∀ (t : ℕ) (c : OCfg Q Γ) (w : List Bool),
      dfsPeak M O S t c w ≤ w.length + c.cfg.space + t := by
  intro t
  induction t with
  | zero => intro c w; rw [dfsPeak_zero]; omega
  | succ t ih =>
    intro c w
    rw [dfsPeak_succ]
    refine max_le (by omega) ?_
    by_cases hs : c.cfg.space ≤ S
    · rw [if_pos hs]
      by_cases hhalt : M.toOTM.toTM.halted c.cfg
      · rw [if_pos hhalt]; omega
      · rw [if_neg hhalt]
        by_cases hg : M.isGuess c.cfg.state = true
        · rw [if_pos hg]
          refine max_le ?_ ?_
          · have h := ih (gstep M false c) (w ++ [false])
            rw [gstep_space, List.length_append] at h
            simp only [List.length_singleton] at h
            omega
          · have h := ih (gstep M true c) (w ++ [true])
            rw [gstep_space, List.length_append] at h
            simp only [List.length_singleton] at h
            omega
        · rw [if_neg hg]
          have h1 := ih (M.toOTM.ostep O c) w
          have h2 := OTM.ostep_space_le M.toOTM O c
          omega
    · rw [if_neg hs]; omega

end NOTM

/-! ## §4 `ndPath_to_space`：路径长度 `T` + 格数 `S` ⇒ 搜索空间 `T + S`

「非确定」在**空间**上的全部代价就是「一条路径」：`T` 位猜测 + `S` 格带子。
候选总数 `2^T` 只是**时间**上的，DFS 不需要存它。 -/

/-- **`ndPath_to_space`**：若存在一条长度 ≤ `T`、全程格数 ≤ `S` 的接受路径，
则
* DFS 能在「路径 + 当前格局」只有 `T + S + 1` 格的记忆下把它**找出来**（`dfsGo = true`），
  且搜索过程中同时在手的格数 `≤ |x| + 1 + T`（与 `2^T` 无关）；
* 见证本身满足 `w.length + c.cfg.space ≤ T + S`。

这条引理**没有**提到 `2^T`：搜索是深度优先的，不是枚举。 -/
theorem ndPath_to_space {k m : ℕ} (M : NOTM (Fin k) (Fin m)) (O : List Bool → Bool)
    {x : List Bool} {S T : ℕ} (h : NOTM.NDAcceptsInSpace M O x S T) :
    (∃ (w : List Bool) (c : OCfg (Fin k) (Fin m)),
      w.length ≤ T ∧ c.cfg.space ≤ S ∧ w.length + c.cfg.space ≤ T + S
        ∧ NOTM.dfsGo M O S T (M.toOTM.oinit x) w = true)
    ∧ NOTM.dfsPeak M O S T (M.toOTM.oinit x) [] ≤ x.length + 1 + T := by
  obtain ⟨w, c, hwT, hrun, hacc⟩ := h
  have hcS : c.cfg.space ≤ S := NOTM.ndRunSpace_space_le M O S T _ _ _ hrun
  refine ⟨⟨w, c, hwT, hcS, by omega, ?_⟩, ?_⟩
  · rw [NOTM.dfsGo_w_irrel M O S T (M.toOTM.oinit x) w []]
    exact (NOTM.dfsGo_iff M O S T (M.toOTM.oinit x) []).mpr ⟨w, c, hrun, hacc⟩
  · have h1 := NOTM.dfsPeak_le M O S T (M.toOTM.oinit x) []
    have h2 := OTM.oinit_space M.toOTM x
    simp only [List.length_nil, Nat.zero_add] at h1
    omega

/-! ## §5 `P^A ⊆ PSPACE^A`（**无条件**）：同一台机，换空间账

poly-**time** oracle 机 `M`（预算 `p.eval |x|`）也是一台空间 `|x|^d + d` 的 oracle 机：
取 `d = p.eval 1 + p.natDegree + 5`，则
* 步数 `p.eval |x| ≤ configCount k m (|x|^d+d)`（配置数指数大，够用）；
* 全程格数 `≤ |x| + 1 + p.eval |x| ≤ |x|^d + d`（单带机每步至多涨一格）。
**不需要**任何解释器：机器、oracle、字母表全都不变。 -/

/-- 多项式求值的显式空间档：`n + 1 + p.eval n ≤ n^d + d`，`d = p.eval 1 + p.natDegree + 5`。 -/
theorem eval_add_le_pow_add (p : ℕ[X]) (n : ℕ) :
    n + 1 + p.eval n ≤ n ^ (p.eval 1 + p.natDegree + 5) + (p.eval 1 + p.natDegree + 5) := by
  have hAq : p.eval n ≤ n ^ (p.eval 1 + p.natDegree) + (p.eval 1 + p.natDegree) :=
    Growth.eval_le_pow_add p n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have hc : p.eval 0 = p.coeff 0 := Growth.eval_zero_eq_coeff p
    have hle : p.coeff 0 ≤ p.eval 1 + p.natDegree := by
      have h := Growth.coeff_zero_le_eval_one p
      omega
    have hz : (0 : ℕ) ^ (p.eval 1 + p.natDegree + 5) = 0 := Nat.zero_pow (by omega)
    rw [hc, hz]
    omega
  · rcases Nat.eq_or_lt_of_le hpos with h1 | h2
    · have hn : n = 1 := h1.symm
      calc n + 1 + p.eval n = 1 + 1 + p.eval 1 := by rw [hn]
        _ ≤ 1 + (p.eval 1 + p.natDegree + 5) := by omega
        _ = n ^ (p.eval 1 + p.natDegree + 5) + (p.eval 1 + p.natDegree + 5) := by
              rw [hn]
              simp
    · have hAle : p.eval 1 + p.natDegree ≤ n ^ (p.eval 1 + p.natDegree) :=
        Growth.le_pow_self _ n h2
      have hp1 : p.eval n ≤ n ^ (p.eval 1 + p.natDegree + 1) := by
        calc p.eval n
            ≤ n ^ (p.eval 1 + p.natDegree) + (p.eval 1 + p.natDegree) := hAq
          _ ≤ n ^ (p.eval 1 + p.natDegree) + n ^ (p.eval 1 + p.natDegree) :=
              Nat.add_le_add_left hAle _
          _ = 2 * n ^ (p.eval 1 + p.natDegree) := by omega
          _ ≤ n * n ^ (p.eval 1 + p.natDegree) := Nat.mul_le_mul_right _ h2
          _ = n ^ (p.eval 1 + p.natDegree + 1) := by rw [pow_succ']
      have hn1 : n + 1 ≤ n ^ (p.eval 1 + p.natDegree + 2) := by
        have h2' : n ^ 2 ≤ n ^ (p.eval 1 + p.natDegree + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hnn : n + 1 ≤ n ^ 2 := by
          have hmul : n * 2 ≤ n * n := Nat.mul_le_mul_left n h2
          have e : n ^ 2 = n * n := pow_two n
          omega
        exact le_trans hnn h2'
      have hp2 : p.eval n ≤ n ^ (p.eval 1 + p.natDegree + 2) :=
        le_trans hp1 (Nat.pow_le_pow_right (by omega) (by omega))
      have hsum : n + 1 + p.eval n ≤ 2 * n ^ (p.eval 1 + p.natDegree + 2) := by omega
      have h2p : 2 * n ^ (p.eval 1 + p.natDegree + 2)
          ≤ n ^ (p.eval 1 + p.natDegree + 3) := by
        have e : n ^ (p.eval 1 + p.natDegree + 3)
            = n * n ^ (p.eval 1 + p.natDegree + 2) := by
          rw [show p.eval 1 + p.natDegree + 3 = (p.eval 1 + p.natDegree + 2) + 1 from rfl,
            pow_succ']
        rw [e]
        exact Nat.mul_le_mul_right _ h2
      have hfin : n ^ (p.eval 1 + p.natDegree + 3) ≤ n ^ (p.eval 1 + p.natDegree + 5) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- **`P^A ⊆ PSPACE^A`**（对任意 oracle `A`，**无条件**）。 -/
theorem oracleP_subset_pspaceWith (A : List Bool → Bool) : OracleP A ⊆ PSPACEWith A := by
  rintro L ⟨k, m, M, p, hdec⟩
  have hk : 1 ≤ k := Fin.pos M.toTM.start
  have hm : 1 ≤ m := Fin.pos M.toTM.blank
  refine ⟨k, m, M, p.eval 1 + p.natDegree + 5, fun x => ?_⟩
  set S : ℕ := x.length ^ (p.eval 1 + p.natDegree + 5) + (p.eval 1 + p.natDegree + 5) with hS
  set T : ℕ := configCount k m S with hT
  obtain ⟨hhalt, hacc⟩ := hdec x
  have hpS : p.eval x.length ≤ S := by
    have h := eval_add_le_pow_add p x.length
    rw [hS]; omega
  have hTbig : p.eval x.length ≤ T := by
    have hSlt : S < 2 ^ S := Nat.lt_two_pow_self (n := S)
    have h1 : (2 : ℕ) ^ S ≤ (m + 1) ^ S := Nat.pow_le_pow_left (by omega) S
    have h2 : 0 < k * (S + 1) := Nat.mul_pos (by omega) (by omega)
    have h3 : (m + 1) ^ S ≤ k * (S + 1) * (m + 1) ^ S := Nat.le_mul_of_pos_left _ h2
    rw [hT]
    unfold configCount
    omega
  have hspaceT0 : (M.orun A (p.eval x.length) (M.oinit x)).cfg.space ≤ S := by
    have h1 := OTM.orun_space_le M A (p.eval x.length) (M.oinit x)
    have h2 := OTM.oinit_space M x
    have h3 := eval_add_le_pow_add p x.length
    rw [hS]
    omega
  refine ⟨?_, ?_⟩
  · intro hx
    have hacc0 : (M.orun A (p.eval x.length) (M.oinit x)).cfg.state = M.accept := hacc.mpr hx
    refine ⟨?_, ?_⟩
    · show (M.orun A T (M.oinit x)).cfg.state = M.accept
      rw [OTM.orun_eq_of_halted_le M A hhalt T hTbig, hacc0]
    · intro t ht
      by_cases htp : t ≤ p.eval x.length
      · have h1 := OTM.orun_space_le M A t (M.oinit x)
        have h2 := OTM.oinit_space M x
        have h3 := eval_add_le_pow_add p x.length
        rw [hS]
        omega
      · have hge : p.eval x.length ≤ t := by omega
        rw [OTM.orun_eq_of_halted_le M A hhalt t hge]
        exact hspaceT0
  · rintro ⟨hstate, _⟩
    have hfr := OTM.orun_eq_of_halted_le M A hhalt T hTbig
    have hacc0 : (M.orun A (p.eval x.length) (M.oinit x)).cfg.state = M.accept := by
      rw [← hfr]; exact hstate
    exact hacc.mp hacc0

/-! ## §6 切片那一半：`OracleNPSlice A ⊆ PSPACE^A`（需机器义务）

数学内容已在 §3–§4：`∃ y` 的搜索只要「路径 + 内层验证器的格局」= `q(|x|) + S_inner`
格。缺的是**机器**：一台 PSPACE^A 机要做「`2^m` 个候选逐个内联跑验证器 `M_W`」，
这就是 `NOTES_L7_CERT.md` / `NOTES_L8_CERTENUM.md` 记的枚举机工程
（`certEnum` 序列；估 1500–3000 行，含字母表桥与通用解释器）。
本文件把该义务写成**精确**的 `Prop`，不用 sorry、不用假定理。 -/

/-- **机器义务（切片搜索机）**：`W ∈ P^A` 与证书长度多项式 `q` 给定，
存在一台 PSPACE^A 机判定 `∃ y, |y| = q.eval |x| ∧ y ∈ W`。
`PSPACE^A` 这一侧的 oracle 仍是同一个 `A` —— 所以**不需要**把 `A` 消掉，
只需要把「枚举 + 内联验证」拼成机器。 -/
def NPSliceSearchWith (A : List Bool → Bool) : Prop :=
  ∀ (W : Language) (q : ℕ[X]), W ∈ OracleP A →
    ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ), ∀ x : List Bool,
      (∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ W) ↔
        OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))

/-- 义务 ⇒ 切片那一半（纯组装）。 -/
theorem oracleNPSlice_subset_pspaceWith {A : List Bool → Bool} (h : NPSliceSearchWith A) :
    OracleNPSlice A ⊆ PSPACEWith A := by
  rintro L ⟨W, hW, q, hL⟩
  obtain ⟨k, m, M, d, hM⟩ := h W q hW
  exact ⟨k, m, M, d, fun x => (hL x).trans (hM x)⟩

/-- **`NP^A ⊆ PSPACE^A`**：`P^A` 那一半无条件（§5），切片那一半吃 `NPSliceSearchWith A`。 -/
theorem npOracle_subset_pspaceOracle {A : List Bool → Bool} (h : NPSliceSearchWith A) :
    OracleNP A ⊆ PSPACEWith A := by
  intro L hL
  rcases hL with hL | hL
  · exact oracleP_subset_pspaceWith A hL
  · exact oracleNPSlice_subset_pspaceWith h hL

/-! ## §7 收口：`PSPACE ⊆ P^A` ⇒ `P^A = NP^A`

`P^A ⊆ NP^A` 是定义（`OracleP_subset_OracleNP`）；反向只要把 `NP^A ⊆ PSPACE^A`
和 `PSPACE^A ⊆ P^A` 接起来。

⚠️ **诚实的注记（NOTES §5 有完整论证）**：`PSPACE ⊆ P^A` **单独推不出**
`PSPACE^A ⊆ P^A`。理由不是技术性的而是计数的：`PSPACE^A` 的机器要跑 `2^(n^d)` 步、
可能问**指数多个**不同查询，而 `P^A` 只有多项式时间 ⇒ 最多问多项式多条。
`PSPACE ⊆ P^A` 只说明「PSPACE 里的语言能在 `P^A` 里算」，**不**说明 `A` 本身
（`A ∉ PSPACE` 完全可以）。所以下面把 `PSPACE^A ⊆ P^A` 单列成前提；
在 `A ∈ PSPACE` + 解释器义务的额外假设下，它由 L11 的 `pspaceOracle_eq_pspace` 供给。 -/

/-- **`PSPACE ⊆ P^A` ⇒ `P^A = NP^A`**（把「`PSPACE^A ⊆ P^A`」与「`NP^A ⊆ PSPACE^A`」接起来）。 -/
theorem p_eq_np_of_pspace_subset_p {A : List Bool → Bool}
    (_hPS : PSPACE ⊆ OracleP A) (hSeg : PSPACEWith A ⊆ OracleP A)
    (hNP : OracleNP A ⊆ PSPACEWith A) : OracleP A = OracleNP A :=
  Set.Subset.antisymm (OracleP_subset_OracleNP A) (Set.Subset.trans hNP hSeg)

/-- 同一结论，`PSPACE^A ⊆ P^A` 由 `A ∈ PSPACE` + L11 的解释器义务 `SpaceInterp A` 供给
（此时 `PSPACE^A = PSPACE ⊆ P^A`）。 -/
theorem p_eq_np_of_pspace_subset_p_of_oracle_memPSPACE {A : List Bool → Bool}
    (hPS : PSPACE ⊆ OracleP A) (hA : oracleLang A ∈ PSPACE) (hI : SpaceInterp A)
    (hNP : OracleNP A ⊆ PSPACEWith A) : OracleP A = OracleNP A :=
  p_eq_np_of_pspace_subset_p hPS (Set.Subset.trans (pspaceOracle_eq_pspace hA hI) hPS) hNP

end PvsNP

#print axioms PvsNP.NOTM.ndRunSpace_space_le
#print axioms PvsNP.OTM.ostep_space_le
#print axioms PvsNP.OTM.orun_space_le
#print axioms PvsNP.OTM.oinit_space
#print axioms PvsNP.OTM.orun_eq_of_halted_le
#print axioms PvsNP.NOTM.dfsGo_iff
#print axioms PvsNP.NOTM.dfsPeak_le
#print axioms PvsNP.ndPath_to_space
#print axioms PvsNP.eval_add_le_pow_add
#print axioms PvsNP.oracleP_subset_pspaceWith
#print axioms PvsNP.oracleNPSlice_subset_pspaceWith
#print axioms PvsNP.npOracle_subset_pspaceOracle
#print axioms PvsNP.p_eq_np_of_pspace_subset_p
#print axioms PvsNP.p_eq_np_of_pspace_subset_p_of_oracle_memPSPACE
