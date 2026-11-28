import PvsNP.PrepFullH

/-!
# `PrepGlueH`（P18 第七棒）：prep 链与六台段的**真串接**

## 1. 为什么需要 `revHaltTM`

`PrepSeqH.prepRun_run` 的出口态是 `some (0, hz)`（`revTM` 的走段起点态），而
`revTM.accept = none`（`revTM` 读到非 `hs` 才落 `none`）。所以在 `TM.seq` 的交接步
（只在 `Sum.inl M.accept` 上触发）上，`revTM` 走完**不会**交接 —— 它会把末尾的
`hm` 也当块内符号再搬一遍。`revHaltTM` 是修正件：δ 与 `revTM` 逐字相同（相位 0/2/3
一字不改），只做两处改动：

* 相位 `1` 读到 `hm`（块后终点标记）时改落**真停机态** `some (4, hz)`（并左移一格，
  把刚才多存进去的 `hs` 换回来）；
* 增加冻结态 `some (4, hz)`：`accept := some (4, hz)`、`reject := none`。

于是 `revHaltTM.run (4·|S| + 2) ⟨(0,hz), L, hs, S ++ hm::T⟩ = ⟨accept, S.reverse ++ L, hs, hm::T⟩`：
**带子与 `revTM` 走完 `4·|S|` 步后逐字一致**（只在出口多花 2 步落在停机态）。

## 2. 交付

| # | 定理 | 内容 |
|---|---|---|
| ① | `revHalt_run` / `revHalt_noHalt` / `revHalt_tape_eq_revTM` | 4·|S|+2 步走到停机态 `accept`，带子逐字同 `revTM`；途中不停机 |
| ② | **`mulTape_pad_left`** | `mulTape` 左带**两格**空白也无害（第一步踩掉一格、第二步造一格，出口逐字 `exit`）+ `padC2_demo`（`decide`） |
| ③ | **`prepChain_run`** | `prepHaltTM 1 ▸ fullTM` 一条定理：`⟨stExit, [], hm, hs :: (blk ++ hm::T)⟩` ↦ skipMul 入口形 |

零 `sorry`、零 `admit`。`PrepFullH` 已提交件一字不改（只在注释里指它）。

步数账（③）：`(1+1+N+1+(4|S|+2)) + 1 + tB`，其中 `N = 1`、`S = blk q m g`、
`tB` 来自 `PrepFullH.full_run`。
-/

set_option autoImplicit false

namespace PvsNP
namespace PrepGlueH

open PvsNP.HeadTM3
open PvsNP.PrepSeqH

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4096

/-! ## 1. `revHaltTM`：`revTM` 的收尾停机变体 -/

/-- 状态集与 `revTM` 相同；`some (4, hz)` 是新增的冻结接受态。 -/
abbrev QH : Type := RevCellsH.QH

/-- 转移：相位 `0/2/3` 与 `RevCellsH.revδ` 逐字相同；相位 `1` 多一条「读到 `hm` ⇒ 停机」。 -/
def revhδ : QH → ΓH → QH × ΓH × Dir
  | none, g => (none, g, Dir.stay)
  | some (0, _), g => if g = hs then (some (1, hz), hs, Dir.right) else (none, g, Dir.stay)
  | some (1, _), g => if g = hm then (some (4, hz), g, Dir.left) else (some (2, g), g, Dir.left)
  | some (2, b), g => (some (3, b), b, Dir.right)
  | some (3, b), g => (some (0, hz), hs, Dir.stay)
  | some (4, _), g => (some (4, hz), g, Dir.stay)
  | some (_, _), g => (none, g, Dir.stay)

/-- 收尾停机机：`accept = some (4, hz)`、`reject = none`。 -/
def revHaltTM : TM QH ΓH where
  start := some (0, hz)
  accept := some (4, hz)
  reject := none
  blank := hz
  inp := inpB
  δ := revhδ

theorem revHaltTM_blank : revHaltTM.blank = hz := rfl

/-- `run 1 = step`（`rfl`）。 -/
theorem run_one (c : Cfg QH ΓH) : revHaltTM.run 1 c = revHaltTM.step c := rfl

theorem revHalt_halted_iff (q : QH) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    revHaltTM.halted ⟨q, L, g, R⟩ ↔ q = some (4, hz) ∨ q = none := by
  simp [TM.halted, revHaltTM]

/-! ### 单步（四个相位 + 收尾） -/

theorem hstep_run (a b : ΓH) (L R : List ΓH) :
    revHaltTM.step (⟨some (0, a), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (1, hz), hs :: L, b, R⟩ := by
  have hnh : ¬ revHaltTM.halted (⟨some (0, a), L, hs, b :: R⟩ : Cfg QH ΓH) := by
    rw [revHalt_halted_iff]; simp
  unfold TM.step
  rw [if_neg hnh]
  simp [revHaltTM, revhδ, TM.move]

theorem hstep_carry (c b : ΓH) (hb : b ≠ hm) (L R : List ΓH) :
    revHaltTM.step (⟨some (1, hz), c :: L, b, R⟩ : Cfg QH ΓH)
      = ⟨some (2, b), L, c, b :: R⟩ := by
  have hnh : ¬ revHaltTM.halted (⟨some (1, hz), c :: L, b, R⟩ : Cfg QH ΓH) := by
    rw [revHalt_halted_iff]; simp
  unfold TM.step
  rw [if_neg hnh]
  simp [revHaltTM, revhδ, TM.move, hb]

theorem hstep_carry_hm (c : ΓH) (L T : List ΓH) :
    revHaltTM.step (⟨some (1, hz), c :: L, hm, T⟩ : Cfg QH ΓH)
      = ⟨some (4, hz), L, c, hm :: T⟩ := by
  have hnh : ¬ revHaltTM.halted (⟨some (1, hz), c :: L, hm, T⟩ : Cfg QH ΓH) := by
    rw [revHalt_halted_iff]; simp
  unfold TM.step
  rw [if_neg hnh]
  simp [revHaltTM, revhδ, TM.move]

theorem hstep_atA' (b : ΓH) (L R : List ΓH) :
    revHaltTM.step (⟨some (2, b), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (3, b), b :: L, b, R⟩ := by
  have hnh : ¬ revHaltTM.halted (⟨some (2, b), L, hs, b :: R⟩ : Cfg QH ΓH) := by
    rw [revHalt_halted_iff]; simp
  unfold TM.step
  rw [if_neg hnh]
  simp [revHaltTM, revhδ, TM.move]

theorem hstep_atB (b : ΓH) (L R : List ΓH) :
    revHaltTM.step (⟨some (3, b), L, b, R⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), L, hs, R⟩ := by
  have hnh : ¬ revHaltTM.halted (⟨some (3, b), L, b, R⟩ : Cfg QH ΓH) := by
    rw [revHalt_halted_iff]; simp
  unfold TM.step
  rw [if_neg hnh]
  simp [revHaltTM, revhδ, TM.move]

/-! ### 一次相邻交换：4 步（与 `revTM` 同相位链） -/

theorem hswap4 (b : ΓH) (hb : b ≠ hm) (L R : List ΓH) :
    revHaltTM.run 4 (⟨some (0, hz), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), b :: L, hs, R⟩ := by
  have h1 : revHaltTM.step (⟨some (0, hz), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (1, hz), hs :: L, b, R⟩ := hstep_run hz b L R
  have h2 : revHaltTM.step (⟨some (1, hz), hs :: L, b, R⟩ : Cfg QH ΓH)
      = ⟨some (2, b), L, hs, b :: R⟩ := hstep_carry hs b hb L R
  have h3 : revHaltTM.step (⟨some (2, b), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (3, b), b :: L, b, R⟩ := hstep_atA' b L R
  have h4 : revHaltTM.step (⟨some (3, b), b :: L, b, R⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), b :: L, hs, R⟩ := hstep_atB b (b :: L) R
  simp only [show (4 : ℕ) = 3 + 1 by norm_num, show (3 : ℕ) = 2 + 1 by norm_num,
    show (2 : ℕ) = 1 + 1 by norm_num, TM.run]
  rw [h1, h2, h3, h4]

/-! ### 横扫：`4·|S|` 步，出口状态仍是走段起点态 -/

theorem hwalk (S : List ΓH) (hS : hm ∉ S) (L T : List ΓH) :
    revHaltTM.run (4 * S.length) (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), S.reverse ++ L, hs, hm :: T⟩ := by
  induction S generalizing L with
  | nil => simp [TM.run]
  | cons b S ih =>
    have hb : b ≠ hm := fun h => hS (h ▸ List.mem_cons_self)
    have hS' : hm ∉ S := fun h => hS (List.mem_cons_of_mem b h)
    rw [show 4 * (b :: S).length = 4 + 4 * S.length by
          simp only [List.length_cons]; ring,
      TM.run_add (M := revHaltTM)]
    rw [show (b :: S) ++ hm :: T = b :: (S ++ hm :: T) from rfl]
    rw [hswap4 b hb L (S ++ hm :: T), ih hS' (b :: L)]
    simp [List.reverse_cons, List.append_assoc]

/-! ### 收尾两步：落 `accept`，带子一字不动 -/

theorem hend (L T : List ΓH) :
    revHaltTM.run 2 (⟨some (0, hz), L, hs, hm :: T⟩ : Cfg QH ΓH)
      = ⟨some (4, hz), L, hs, hm :: T⟩ := by
  have h1 : revHaltTM.step (⟨some (0, hz), L, hs, hm :: T⟩ : Cfg QH ΓH)
      = ⟨some (1, hz), hs :: L, hm, T⟩ := hstep_run hz hm L T
  have h2 : revHaltTM.step (⟨some (1, hz), hs :: L, hm, T⟩ : Cfg QH ΓH)
      = ⟨some (4, hz), L, hs, hm :: T⟩ := hstep_carry_hm hs L T
  simp only [show (2 : ℕ) = 1 + 1 by norm_num, TM.run]
  rw [h1, h2]

/-- 交换的 4 步也不停机。 -/
theorem hswap4_nh (b : ΓH) (hb : b ≠ hm) (L R : List ΓH) :
    NoHaltG revHaltTM (⟨some (0, hz), L, hs, b :: R⟩ : Cfg QH ΓH) 4 := by
  have h1 : revHaltTM.run 1 (⟨some (0, hz), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (1, hz), hs :: L, b, R⟩ := hstep_run hz b L R
  have h2 : revHaltTM.run 2 (⟨some (0, hz), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (2, b), L, hs, b :: R⟩ := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, TM.run_add, h1, run_one,
      hstep_carry hs b hb L R]
  have h3 : revHaltTM.run 3 (⟨some (0, hz), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (3, b), b :: L, b, R⟩ := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, TM.run_add, h2, run_one, hstep_atA' b L R]
  intro j hj
  rcases Nat.lt_or_ge j 1 with hj0 | hj1
  · have h : j = 0 := by omega
    subst h
    rw [show revHaltTM.run 0 (⟨some (0, hz), L, hs, b :: R⟩ : Cfg QH ΓH)
        = ⟨some (0, hz), L, hs, b :: R⟩ from rfl, revHalt_halted_iff]
    simp
  rcases Nat.lt_or_ge j 2 with hj1' | hj2
  · have h : j = 1 := by omega
    subst h
    rw [h1, revHalt_halted_iff]; simp
  rcases Nat.lt_or_ge j 3 with hj2' | hj3
  · have h : j = 2 := by omega
    subst h
    rw [h2, revHalt_halted_iff]; simp
  · have h : j = 3 := by omega
    subst h
    rw [h3, revHalt_halted_iff]; simp

/-- **① `revHalt_run`**：`4·|S| + 2` 步，出口是**真停机态** `accept`，带子逐字。 -/
theorem revHalt_walk_run (S : List ΓH) (hS : hm ∉ S) (L T : List ΓH) :
    revHaltTM.run (4 * S.length + 2) (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg QH ΓH)
      = ⟨revHaltTM.accept, S.reverse ++ L, hs, hm :: T⟩ := by
  rw [TM.run_add (m := 4 * S.length) (n := 2), hwalk S hS L T, hend (S.reverse ++ L) T]
  rfl

/-- **① `revHalt_noHalt`**：整段 `4·|S| + 2` 步内一步不进停机态。 -/
theorem revHalt_noHalt (S : List ΓH) (hS : hm ∉ S) (L T : List ΓH) :
    NoHaltG revHaltTM (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg QH ΓH)
      (4 * S.length + 2) := by
  -- 横扫部分
  have hwalknh : NoHaltG revHaltTM
      (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg QH ΓH) (4 * S.length) := by
    induction S generalizing L with
    | nil => intro j hj; simp at hj
    | cons b S' ih =>
      have hb : b ≠ hm := fun h => hS (h ▸ List.mem_cons_self)
      have hS' : hm ∉ S' := fun h => hS (List.mem_cons_of_mem b h)
      rw [show 4 * (b :: S').length = 4 + 4 * S'.length by
            simp only [List.length_cons]; ring]
      rw [show (b :: S') ++ hm :: T = b :: (S' ++ hm :: T) from rfl]
      refine NoHaltG.add (hswap4_nh b hb L (S' ++ hm :: T)) (hswap4 b hb L (S' ++ hm :: T)) ?_
      exact ih hS' (b :: L)
  -- 收尾两步
  have hendnh : NoHaltG revHaltTM (⟨some (0, hz), S.reverse ++ L, hs, hm :: T⟩ : Cfg QH ΓH) 2 := by
    intro j hj
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [show revHaltTM.run 0 (⟨some (0, hz), S.reverse ++ L, hs, hm :: T⟩ : Cfg QH ΓH)
          = ⟨some (0, hz), S.reverse ++ L, hs, hm :: T⟩ from rfl, revHalt_halted_iff]
      simp
    · have hj1 : j = 1 := by omega
      subst hj1
      rw [show revHaltTM.run 1 (⟨some (0, hz), S.reverse ++ L, hs, hm :: T⟩ : Cfg QH ΓH)
          = ⟨some (1, hz), hs :: (S.reverse ++ L), hm, T⟩ from hstep_run hz hm _ T,
        revHalt_halted_iff]
      simp
  exact NoHaltG.add hwalknh (hwalk S hS L T) hendnh

/-- `∃` 形（`seq_run_nh` 要的写法）。 -/
theorem revHalt_run (S : List ΓH) (hS : hm ∉ S) (L T : List ΓH) :
    ∃ t, revHaltTM.run t (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg QH ΓH)
        = ⟨revHaltTM.accept, S.reverse ++ L, hs, hm :: T⟩
      ∧ NoHaltG revHaltTM (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg QH ΓH) t :=
  ⟨4 * S.length + 2, revHalt_walk_run S hS L T, revHalt_noHalt S hS L T⟩

/-- **① 带子一致性**：`revHaltTM` 走完的带子与 `revTM` 走完 `4·|S|` 步的带子逐字相同。 -/
theorem revHalt_tape_eq_revTM (S : List ΓH) (hS : hm ∉ S) (L T : List ΓH) :
    ∃ t, revHaltTM.run t (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg QH ΓH)
        = ⟨revHaltTM.accept,
            (RevCellsH.revTM.run (4 * S.length)
              (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg RevCellsH.QH ΓH)).left,
            (RevCellsH.revTM.run (4 * S.length)
              (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg RevCellsH.QH ΓH)).head,
            (RevCellsH.revTM.run (4 * S.length)
              (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg RevCellsH.QH ΓH)).right⟩ := by
  refine ⟨4 * S.length + 2, ?_⟩
  rw [revHalt_walk_run S hS L T, RevCellsH.walk_swap S L T]

/-! ## 2. ② `mulTape` 左带两格空白也无害（`mulTape_pad_left`） -/

/-- 左带**两格**空白的入口（`kick` 之后弃置区为 `hz, hz` 的那一档）。 -/
def padC2 (a b : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, [hz, hz], hw,
    List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))⟩

/-- `run 1 = step`（`rfl`）。 -/
theorem mrun_one (c : Cfg ℕ ΓH) :
    PvsNP.MulOnTapeH.mulTape.run 1 c = PvsNP.MulOnTapeH.mulTape.step c := rfl

/-- 两格空白入口第一步：踩掉一格空白（`hz` 进头位、`hw` 进右带）。 -/
theorem padC2_step (a b : ℕ) (T : List ΓH) :
    PvsNP.MulOnTapeH.mulTape.step (padC2 a b T)
      = ⟨2, [hz], hz,
          hw :: (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))⟩ := by
  have h := PvsNP.MulOnTapeH.step_L (q := 1) (q' := 2) (by decide) hw hw hz [hz]
    (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))
    (PvsNP.MulOnTapeH.mδ1 hw)
  simpa [padC2] using h

/-- 第二步（左带还剩一格空白）：写 `hx`、再踩一格 ⇒ 左带清成 `[]`。 -/
theorem padC2_step2 (a b : ℕ) (T : List ΓH) :
    PvsNP.MulOnTapeH.mulTape.step
        (⟨2, [hz], hz,
          hw :: (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))⟩
          : Cfg ℕ ΓH)
      = ⟨3, [], hz,
          hx :: (hw :: (List.replicate (a - 1) hw ++
            (ho :: (List.replicate b hw ++ (ho :: T)))))⟩ := by
  have h := PvsNP.MulOnTapeH.step_L (q := 2) (q' := 3) (by decide) hz hx hz []
    (hw :: (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))))
    (PvsNP.MulOnTapeH.mδ2 hz)
  simpa using h

/-- 标准入口（一格空白）第二步：**同一个**格局 `⟨3, [], hz, hx :: …⟩`。 -/
theorem padC_step2 (a b : ℕ) (T : List ΓH) :
    PvsNP.MulOnTapeH.mulTape.step
        (⟨2, [], hz,
          hw :: (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))⟩
          : Cfg ℕ ΓH)
      = ⟨3, [], hz,
          hx :: (hw :: (List.replicate (a - 1) hw ++
            (ho :: (List.replicate b hw ++ (ho :: T)))))⟩ := by
  have h := PvsNP.MulOnTapeH.step_L_nil (q := 2) (q' := 3) (by decide) hz hx
    (hw :: (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))))
    (PvsNP.MulOnTapeH.mδ2 hz)
  simpa using h

/-- 两格空白与一格空白：**两步后**落到同一格局（第一步踩掉一格、第二步造一格）。 -/
theorem padC2_run_two (a b : ℕ) (T : List ΓH) :
    PvsNP.MulOnTapeH.mulTape.run 2 (padC2 a b T)
      = PvsNP.MulOnTapeH.mulTape.run 2 (PrepFullH.padC a b T) := by
  have hA : PvsNP.MulOnTapeH.mulTape.run 2 (padC2 a b T)
      = ⟨3, [], hz,
          hx :: (hw :: (List.replicate (a - 1) hw ++
            (ho :: (List.replicate b hw ++ (ho :: T)))))⟩ := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, TM.run_add,
      show PvsNP.MulOnTapeH.mulTape.run 1 (PvsNP.MulOnTapeH.mulTape.run 1 (padC2 a b T))
          = PvsNP.MulOnTapeH.mulTape.step (PvsNP.MulOnTapeH.mulTape.step (padC2 a b T))
        from rfl,
      padC2_step, padC2_step2]
  have hB : PvsNP.MulOnTapeH.mulTape.run 2 (PrepFullH.padC a b T)
      = ⟨3, [], hz,
          hx :: (hw :: (List.replicate (a - 1) hw ++
            (ho :: (List.replicate b hw ++ (ho :: T)))))⟩ := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, TM.run_add,
      show PvsNP.MulOnTapeH.mulTape.run 1 (PvsNP.MulOnTapeH.mulTape.run 1 (PrepFullH.padC a b T))
          = PvsNP.MulOnTapeH.mulTape.step (PvsNP.MulOnTapeH.mulTape.step (PrepFullH.padC a b T))
        from rfl,
      PrepFullH.padC_step, padC_step2]
  rw [hA, hB]

/-- **② `mulTape_pad_left`**：左带 `[hz, hz]` 也能跑，出口逐字 `exit`（不多不少）。 -/
theorem mulTape_pad_left (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ s, PvsNP.MulOnTapeH.mulTape.run s (padC2 a b T) = PvsNP.MulOnTapeH.exit a b T
      ∧ NoHaltG PvsNP.MulOnTapeH.mulTape (padC2 a b T) s := by
  obtain ⟨s, hrun, hnh⟩ := PrepFullH.mulTape_pad_run a b ha hb T
  have hs2 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with h | h
    · exfalso
      interval_cases s
      · rw [show PvsNP.MulOnTapeH.mulTape.run 0 (PrepFullH.padC a b T) = PrepFullH.padC a b T
            from rfl] at hrun
        have hst := congrArg Cfg.state hrun
        simp [PrepFullH.padC, PvsNP.MulOnTapeH.exit] at hst
      · have hst := congrArg Cfg.state hrun
        rw [show PvsNP.MulOnTapeH.mulTape.run 1 (PrepFullH.padC a b T)
            = PvsNP.MulOnTapeH.mulTape.step (PrepFullH.padC a b T) from rfl,
          PrepFullH.padC_step] at hst
        simp [PvsNP.MulOnTapeH.exit] at hst
    · exact h
  refine ⟨s, ?_, ?_⟩
  · rw [show s = 2 + (s - 2) from by omega, TM.run_add, padC2_run_two, ← TM.run_add,
      show 2 + (s - 2) = s from by omega]
    exact hrun
  · intro j hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · rcases Nat.lt_or_ge j 1 with hj1 | hj1
      · have h : j = 0 := by omega
        subst h
        show ¬ PvsNP.MulOnTapeH.mulTape.halted (padC2 a b T)
        simp [TM.halted, PvsNP.MulOnTapeH.mulTape, padC2]
      · have h : j = 1 := by omega
        subst h
        rw [mrun_one, padC2_step]
        simp [TM.halted, PvsNP.MulOnTapeH.mulTape]
    · rw [show j = 2 + (j - 2) from by omega, TM.run_add, padC2_run_two, ← TM.run_add,
        show 2 + (j - 2) = j from by omega]
      exact hnh j hj

/-- `decide` 实例：两格空白跑两步，落到具体的 `⟨3, [], hz, hx :: hw :: ho :: hw :: ho⟩`。 -/
theorem padC2_demo :
    PvsNP.MulOnTapeH.mulTape.run 2 (padC2 1 1 [])
      = ⟨3, [], hz, [hx, hw, ho, hw, ho]⟩ := by
  decide

/-! ## 3. ③ `prepChain_run`：`prepRun`（停机变体）▸ 六台段一条定理 -/

/-- `phaseTM ▸ (skipTraceTM N ▸ revHaltTM)`。 -/
abbrev prepHaltTM (N : ℕ) : TM (RoundH.QT ⊕ (ℕ ⊕ QH)) ΓH :=
  RoundH.phaseTM.seq ((CarrierH.skipTraceTM N).seq revHaltTM)

/-- `hm` 不在三块串里。 -/
theorem hm_not_mem_blk (q m g : ℕ) : hm ∉ PvsNP.SegCMoveH.blk q m g := by
  have h1 : hm ≠ hw := Ne.symm hw_ne_hm
  have h2 : hm ≠ ho := Ne.symm ho_ne_hm
  simp [PvsNP.SegCMoveH.blk, h1, h2]

/-- **`prepHalt_run`**：`prepRun` 的停机变体 —— 出口态是真停机态 `accept`。 -/
theorem prepHalt_run (trace : List ΓH) (L0 S T : List ΓH) (hS : hm ∉ S) :
    ∃ t,
      (prepHaltTM (hm :: trace.reverse).length).run t
          (⟨Sum.inl RoundH.stExit, L0, hm,
            trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg (RoundH.QT ⊕ (ℕ ⊕ QH)) ΓH)
        = ⟨Sum.inr (Sum.inr revHaltTM.accept),
            S.reverse ++ (List.replicate (hm :: trace.reverse).length hz ++ L0), hs, hm :: T⟩
      ∧ NoHaltG (prepHaltTM (hm :: trace.reverse).length)
          (⟨Sum.inl RoundH.stExit, L0, hm,
            trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg (RoundH.QT ⊕ (ℕ ⊕ QH)) ΓH) t := by
  -- 段 2+3：`skipTraceTM ▸ revHaltTM`
  have hskiprun : (CarrierH.skipTraceTM (hm :: trace.reverse).length).run
      (hm :: trace.reverse).length
      (HeadTM3.cfH (2 * (hm :: trace.reverse).length) L0
        (hm :: (trace.reverse ++ hs :: (S ++ hm :: T))))
      = HeadTM3.cfH 0 (List.replicate (hm :: trace.reverse).length hz ++ L0)
          (hs :: (S ++ hm :: T)) := by
    simpa [CarrierH.skipTraceSteps] using CarrierH.skipTrace_run trace hs L0 (S ++ hm :: T)
  have hskipnh : NoHaltG (CarrierH.skipTraceTM (hm :: trace.reverse).length)
      (HeadTM3.cfH (2 * (hm :: trace.reverse).length) L0
        (hm :: (trace.reverse ++ hs :: (S ++ hm :: T))))
      (hm :: trace.reverse).length :=
    CarrierH.skipTrace_noHalt (hm :: trace.reverse).length (hm :: trace.reverse) L0
      (hs :: (S ++ hm :: T))
  obtain ⟨tR, hrevrun, hrevnh⟩ := revHalt_run S hS
    (List.replicate (hm :: trace.reverse).length hz ++ L0) T
  obtain ⟨hinrun, hinnh⟩ := seq_run_nh (CarrierH.skipTraceTM (hm :: trace.reverse).length)
    revHaltTM
    (by rw [CarrierH.skipTraceTM_blank, revHaltTM_blank])
    (HeadTM3.cfH (2 * (hm :: trace.reverse).length) L0
      (hm :: (trace.reverse ++ hs :: (S ++ hm :: T))))
    (⟨some (0, hz), List.replicate (hm :: trace.reverse).length hz ++ L0, hs,
      S ++ hm :: T⟩ : Cfg QH ΓH)
    (⟨revHaltTM.accept, S.reverse ++ (List.replicate (hm :: trace.reverse).length hz ++ L0),
      hs, hm :: T⟩ : Cfg QH ΓH)
    (hm :: trace.reverse).length tR hskiprun hskipnh hrevrun hrevnh
  -- 段 1：`phaseTM`
  have hphaserun : RoundH.phaseTM.run 1
      (⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg RoundH.QT ΓH)
      = ⟨RoundH.stEntry, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ :=
    RoundH.phaseTM_run L0 hm _
  have hphasenh : NoHaltG RoundH.phaseTM
      (⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg RoundH.QT ΓH) 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [show RoundH.phaseTM.run 0
        (⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg RoundH.QT ΓH)
        = ⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ from rfl]
    exact RoundH.phaseTM_not_halted_start L0 hm _
  obtain ⟨hr, hnh⟩ := seq_run_nh RoundH.phaseTM
    ((CarrierH.skipTraceTM (hm :: trace.reverse).length).seq revHaltTM)
    (by rw [show RoundH.phaseTM.blank = hz from rfl]; rfl)
    (⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg RoundH.QT ΓH)
    (⟨Sum.inl (2 * (hm :: trace.reverse).length), L0, hm,
      trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg (ℕ ⊕ QH) ΓH)
    (⟨Sum.inr revHaltTM.accept,
      S.reverse ++ (List.replicate (hm :: trace.reverse).length hz ++ L0),
      hs, hm :: T⟩ : Cfg (ℕ ⊕ QH) ΓH)
    1 ((hm :: trace.reverse).length + 1 + tR) hphaserun hphasenh hinrun hinnh
  exact ⟨1 + 1 + ((hm :: trace.reverse).length + 1 + tR), hr, hnh⟩

/-- 整条：`prepHaltTM 1 ▸ fullTM`（`PrepFullH` 的六台段）。 -/
abbrev prepChainTM : TM ((RoundH.QT ⊕ (ℕ ⊕ QH)) ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))))) ΓH :=
  (prepHaltTM 1).seq PrepFullH.fullTM

/-- **③ `prepChain_run`**：从 `prepRun` 的入口（= `stepHTM` 出口形）一路到 skipMul 入口形，
一条定理、真 TM 步（`revHaltTM` 的收尾让 `seq` 的交接步打得着）。 -/
theorem prepChain_run (q m g : ℕ) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m) (hg1 : 1 ≤ g)
    (T : List ΓH) :
    ∃ t, prepChainTM.run t
        (⟨Sum.inl (Sum.inl RoundH.stExit), [], hm,
          hs :: (PvsNP.SegCMoveH.blk q m g ++ hm :: T)⟩
          : Cfg ((RoundH.QT ⊕ (ℕ ⊕ QH)) ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))))) ΓH)
        = ⟨prepChainTM.accept, List.replicate (q * m + g) hw ++ [hm], hz,
            PrepFullH.wallR q m g (PvsNP.SegCMoveH.c0 :: (hm :: T))⟩
      ∧ NoHaltG prepChainTM
          (⟨Sum.inl (Sum.inl RoundH.stExit), [], hm,
            hs :: (PvsNP.SegCMoveH.blk q m g ++ hm :: T)⟩
            : Cfg ((RoundH.QT ⊕ (ℕ ⊕ QH)) ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))))) ΓH) t := by
  obtain ⟨tA, hrunA, hnhA⟩ := prepHalt_run [] [] (PvsNP.SegCMoveH.blk q m g) T
    (hm_not_mem_blk q m g)
  have hrunA' : (prepHaltTM 1).run tA
      (⟨Sum.inl RoundH.stExit, [], hm,
        hs :: (PvsNP.SegCMoveH.blk q m g ++ hm :: T)⟩
        : Cfg (RoundH.QT ⊕ (ℕ ⊕ QH)) ΓH)
      = ⟨(prepHaltTM 1).accept, PvsNP.SegCMoveH.blkRev q m g ++ [hz], hs, hm :: T⟩ := by
    have hz1 : (List.replicate (hm :: ([] : List ΓH).reverse).length hz ++ ([] : List ΓH))
        = [hz] := rfl
    refine hrunA.trans ?_
    rw [hz1, ← PvsNP.SegCMoveH.blkRev_eq]
    rfl
  obtain ⟨tB, hrunB, hnhB⟩ := PrepFullH.full_run q m g hq1 hm1 hg1 T
  obtain ⟨hr, hnh⟩ := seq_run_nh (prepHaltTM 1) PrepFullH.fullTM
    (by rw [show (prepHaltTM 1).blank = hz from rfl,
      show PrepFullH.fullTM.blank = hz from rfl])
    (⟨Sum.inl RoundH.stExit, [], hm,
      hs :: (PvsNP.SegCMoveH.blk q m g ++ hm :: T)⟩ : Cfg (RoundH.QT ⊕ (ℕ ⊕ QH)) ΓH)
    (⟨PrepFullH.fullTM.start, PvsNP.SegCMoveH.blkRev q m g ++ [hz], hs, hm :: T⟩
      : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))))) ΓH)
    (⟨PrepFullH.fullTM.accept, List.replicate (q * m + g) hw ++ [hm], hz,
        PrepFullH.wallR q m g (PvsNP.SegCMoveH.c0 :: (hm :: T))⟩
      : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))))) ΓH)
    tA tB hrunA' hnhA hrunB hnhB
  exact ⟨tA + 1 + tB, hr, hnh⟩

end PrepGlueH
end PvsNP

#print axioms PvsNP.PrepGlueH.hwalk
#print axioms PvsNP.PrepGlueH.revHalt_walk_run
#print axioms PvsNP.PrepGlueH.revHalt_noHalt
#print axioms PvsNP.PrepGlueH.revHalt_run
#print axioms PvsNP.PrepGlueH.revHalt_tape_eq_revTM
#print axioms PvsNP.PrepGlueH.padC2_run_two
#print axioms PvsNP.PrepGlueH.mulTape_pad_left
#print axioms PvsNP.PrepGlueH.padC2_demo
#print axioms PvsNP.PrepGlueH.prepHalt_run
#print axioms PvsNP.PrepGlueH.prepChain_run
