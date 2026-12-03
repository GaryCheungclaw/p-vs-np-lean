/-
# L12t · 上升入口补边：`bkJoin → base`（**候选修法**）

本文件**只新建**，不改任何已存在文件；`realTM15p` 原封不动。零 `sorry` / `admit` / 新 `axiom`；
公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 改的是什么（只有一条控制边）

L12r 实测死点：`bkJoin` 的像只有 `mergeSel13 c`（`mergeAll/mergeAny`），而上升段唯一入口
`peekGo` 的上游是 `backOpen`，`backOpen` 的上游是 `base`。**`bkJoin → base` 这条边不存在**，
上升段永远接不上。

候选修法 `delta15q`：**只**把 `bkJoin` 相的出口改到 `base`，并把进位复位成 `bl`
（即状态字 **44**）；其余状态逐字沿用 `delta15p`。方向取 `Dir.stay`：
本卡只补控制边，带面一格不动（旧边不变、带面差项分列，互不掺）。

## 带面差项（诚实登记，单独一节 §6）

控制边通了 ≠ 带面语义对了：`base` 支每步写 `symOf bl = 0` 并右移一格，所以从圈体出口
（头 `blankA = 4`、右带空）3 步到 `peekGo` 时，右带**仍是空的**、`md` 不在带上；
`enc13` 的 `peekGo` 入口要求右带 `md :: R`。这一格差与 `107 ≠ 44` 无关，是另一笔账。

## 数字

`bkJoin z1 = 107`、`base bl = 44`、`backOpen bl = 32`、`peekGo bl = 84`；
`107 ≠ 44`、`108 ≠ 107`、`44 ≠ 84`。
-/

import PvsNP.SavitchPopAlignFix
import PvsNP.SavitchAscendRun
import PvsNP.SavitchLapRun

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAscendEntry

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverBackFix SavitchEnc13Shapes SavitchBaseAlign SavitchAscendAlign
  SavitchPopAlignFix SavitchAscendRun SavitchLapRun

/-! ## §1 新机 `realTM15q`：δ 只在 `bkJoin` 相分叉 -/

/-- 相号判定：状态是否在 `bkJoin` 相（26 号相）。 -/
def bkJoin? (s : Fin 108) : Prop := phOf13 s = .bkJoin

instance bkJoin?_dec (s : Fin 108) : Decidable (bkJoin? s) := by
  unfold bkJoin?
  infer_instance

instance : DecidablePred bkJoin? := bkJoin?_dec

/-- 候选修法：`bkJoin` 的出口改到 `base`（状态字 44，进位复位 `bl`），
其余逐字 `delta15p`。方向 `stay`：只补控制边，带面一格不动。 -/
def delta15q (s : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  if _h : bkJoin? s then (st13 (.p11 (.p10 .base)) SG.bl, g, Dir.stay) else delta15p s g

/-- 补边真机器：状态/字母表/初末态不变，只换 `δ`。 -/
def realTM15q : TM (Fin 108) Alph := { realTM15p with δ := delta15q }

/-- 非停机（与 `not_halted15p` 同证明；`accept`/`reject` 未动）。 -/
theorem not_halted15q {p : Ph13} (hp : p ≠ .p11 (.p10 .halt)) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM15q.halted (⟨st13 p c, l, a, r⟩ : Cfg (Fin 108) Alph) :=
  not_halted15p hp c l a r

/-! ## §2 δ 的单支 + 状态字重构 -/

/-- `bkJoin` 相的状态确实判为 `bkJoin?`。 -/
theorem bkJoin?_st13 (c : SG) : bkJoin? (st13 .bkJoin c) := by
  unfold bkJoin?
  rw [phOf13_st]

/-- `base` 相不是 `bkJoin?`。 -/
theorem not_bkJoin_base (c : SG) : ¬ bkJoin? (st13 (.p11 (.p10 .base)) c) := by
  unfold bkJoin?
  rw [phOf13_st]
  decide

/-- `backOpen` 相不是 `bkJoin?`。 -/
theorem not_bkJoin_backOpen (c : SG) : ¬ bkJoin? (sbOpen c) := by
  unfold bkJoin? sbOpen
  rw [phOf13_st]
  decide

/-- **状态字重构**：`s` 就是它自己相位 + 进位的那台机器状态（108 个状态逐一验）。 -/
theorem st13_phOf13_carry (s : Fin 108) : st13 (phOf13 s) (carryOf13 s) = s := by
  revert s
  decide

/-- `bkJoin?` 恰是「`bkJoin` 相的某个状态字」。 -/
theorem bkJoin?_iff (s : Fin 108) : bkJoin? s ↔ ∃ c, s = st13 .bkJoin c := by
  constructor
  · intro h
    have h1 : st13 (phOf13 s) (carryOf13 s) = s := st13_phOf13_carry s
    rw [h] at h1
    exact ⟨carryOf13 s, h1.symm⟩
  · rintro ⟨c, rfl⟩
    exact bkJoin?_st13 c

/-- `bkJoin` 出口（唯一新边）：转 `base`（44 号状态），带面一格不动。 -/
theorem delta15q_bkJoin (c : SG) (g : Alph) :
    delta15q (st13 .bkJoin c) g = (st13 (.p11 (.p10 .base)) SG.bl, g, Dir.stay) := by
  unfold delta15q
  exact dite_eq_left (bkJoin?_st13 c)

/-- **旧边逐字不变（验收 1）**：非 `bkJoin` 相上 `delta15q = delta15p`。 -/
theorem delta15q_elsewhere (s : Fin 108) (g : Alph) (h : ¬ bkJoin? s) :
    delta15q s g = delta15p s g := by
  unfold delta15q
  exact dite_eq_right h

/-- `delta15p` 在 `bkJoin` 相仍是旧出口（`mergeSel13`）。 -/
theorem delta15p_bkJoin (c : SG) (g : Alph) :
    delta15p (st13 .bkJoin c) g = (st13 (.p11 (mergeSel13 c)) c, g, Dir.stay) := by
  rw [delta15p_eq_delta15_elsewhere (st13 .bkJoin c) g (by rw [phOf13_st]; decide)]
  exact delta15_bkJoin_gen c g

/-- 旧出口的相位永远不是 `base`（`mergeAll/mergeAny` ≠ `base`）。 -/
theorem phBase_ne_mergeSel (c : SG) :
    (.p11 (.p10 .base) : Ph13) ≠ .p11 (mergeSel13 c) := by
  cases c <;> decide

/-- **差异恰一条边（相 `bkJoin` × 任意符号）**： -/
theorem delta15q_only_one_edge (s : Fin 108) (g : Alph) :
    delta15q s g ≠ delta15p s g ↔ bkJoin? s := by
  constructor
  · intro hne
    by_contra h
    exact hne (delta15q_elsewhere s g h)
  · intro h
    obtain ⟨c, rfl⟩ := (bkJoin?_iff s).mp h
    rw [delta15q_bkJoin, delta15p_bkJoin]
    intro heq
    exact phBase_ne_mergeSel c (st13_inj (congrArg Prod.fst heq)).1

/-- 全机差异状态的个数：4（`bkJoin` 四进位），远小于 108。 -/
theorem delta15q_diff_four :
    (Finset.univ.filter (fun s : Fin 108 => bkJoin? s)).card = 4 := by
  decide

/-! ## §3 可达链（验收 2）：`bkJoin →(1) base →(1) backOpen →(1) peekGo` -/

/-- `delta15q` 在 `base` 相仍是旧支（写 `symOf c`、右移、转 `backOpen`）。 -/
theorem delta15q_base (c : SG) (g : Alph) :
    delta15q (st13 (.p11 (.p10 .base)) c) g
      = (st13 (.p11 (.p10 .backOpen)) c, symOf c, Dir.right) := by
  rw [delta15q_elsewhere _ _ (not_bkJoin_base c),
    delta15p_eq_delta15_elsewhere _ _ (by rw [phOf13_st]; decide)]
  exact delta15_base c g

/-- `delta15q` 在 `backOpen` 相仍是旧支（`stay`，转 `peekGo`）。 -/
theorem delta15q_backOpen (c : SG) (g : Alph) :
    delta15q (sbOpen c) g = (sPeek c, g, Dir.stay) := by
  rw [delta15q_elsewhere _ _ (not_bkJoin_backOpen c),
    delta15p_eq_delta15_elsewhere _ _ (by rw [phOf13_st]; decide)]
  exact delta15_backOpen c g

/-- `bkJoin` 单步（带面不动）。 -/
theorem step_bkJoin15q (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15q.step (⟨st13 .bkJoin c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩ := by
  have hlt := not_halted15q (p := .bkJoin) (by decide) c l g r
  have hδ := delta15q_bkJoin c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15q, realTM15p, realTM15]

/-- `base` 单步（任意头格）：写回进位、右移一格。 -/
theorem step_base15q (c : SG) (l : List Alph) (a : Alph) (r : List Alph) :
    realTM15q.step (⟨st13 (.p11 (.p10 .base)) c, l, a, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .backOpen)) c, symOf c :: l, r.headD blankA, r.tail⟩ := by
  have hlt := not_halted15q (p := .p11 (.p10 .base)) (by decide) c l a r
  have hδ := delta15q_base c a
  simp only [TM.step, hlt, ite_false]
  cases r with
  | nil => simp [TM.move, hδ, realTM15q, realTM15p, realTM15]
  | cons b t => simp [TM.move, hδ, realTM15q, realTM15p, realTM15]

/-- `backOpen` 单步（写回原符、`stay`）。 -/
theorem step_backOpen15q (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15q.step (⟨sbOpen c, l, g, r⟩ : Cfg (Fin 108) Alph) = ⟨sPeek c, l, g, r⟩ := by
  have hlt := not_halted15q (p := .p11 (.p10 .backOpen)) (by decide) c l g r
  have hδ := delta15q_backOpen c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15q, realTM15p, realTM15]

/-- `bkJoin →(1) base`：`stay`，带面逐字不动。 -/
theorem bkJoin_to_base (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15q.run 1 ⟨st13 .bkJoin c, l, g, r⟩
      = ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩ := by
  show realTM15q.step _ = _
  exact step_bkJoin15q c l g r

/-- **3 步整段**：`bkJoin`（进位随意）→ `peekGo bl`，末端带面 = 起点带面 + 写回的一格。 -/
theorem ascend_chain3 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15q.run 3 ⟨st13 .bkJoin c, l, g, r⟩
      = ⟨sPeek SG.bl, symOf SG.bl :: l, r.headD blankA, r.tail⟩ := by
  rw [show (3 : ℕ) = 1 + (1 + 1) from by omega,
    TM.run_add (m := 1) (n := 1 + 1), TM.run_add (m := 1) (n := 1)]
  rw [show realTM15q.run 1 ⟨st13 .bkJoin c, l, g, r⟩
        = ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩ from step_bkJoin15q c l g r]
  rw [show realTM15q.run 1 ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩
        = ⟨st13 (.p11 (.p10 .backOpen)) SG.bl, symOf SG.bl :: l, r.headD blankA, r.tail⟩
        from step_base15q SG.bl l g r]
  rw [show realTM15q.run 1 ⟨sbOpen SG.bl, symOf SG.bl :: l, r.headD blankA, r.tail⟩
        = ⟨sPeek SG.bl, symOf SG.bl :: l, r.headD blankA, r.tail⟩
        from step_backOpen15q SG.bl (symOf SG.bl :: l) (r.headD blankA) r.tail]

/-- **上升段可达（验收 2 的 ∃ 形）**：任何 `bkJoin` 起点 3 步进 `peekGo` 相。 -/
theorem ascend_reachable (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    ∃ n, phOf13 ((realTM15q.run n ⟨st13 .bkJoin c, l, g, r⟩).state)
      = .p11 (.p10 .peekGo) := by
  refine ⟨3, ?_⟩
  rw [ascend_chain3]
  exact phOf13_st _ _

/-- 圈体出口形状（`lap_run` 的 `rest = []` 形：头 `blankA`、右带空）3 步到 `peekGo`。 -/
theorem lap_exit_reachable (l : List Alph) :
    realTM15q.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩
      = ⟨sPeek SG.bl, symOf SG.bl :: l, blankA, []⟩ := by
  rw [ascend_chain3]
  rfl

/-! ## §4 数字（`#eval` + 定理，有 `≠`） -/

#eval (st13 .bkJoin SG.z1).val                      -- 107
#eval (st13 (.p11 (.p10 .base)) SG.bl).val          -- 44
#eval (st13 (.p11 (.p10 .backOpen)) SG.bl).val       -- 32
#eval (sPeek SG.bl).val                              -- 84
#eval (realTM15q.run 1 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).state.val  -- 44
#eval (realTM15q.run 2 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).state.val  -- 32
#eval (realTM15q.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).state.val  -- 84
#eval (delta15q (st13 .bkJoin SG.z1) (symOf SG.z1)).1.val               -- 44
#eval (delta15p (st13 .bkJoin SG.z1) (symOf SG.z1)).1.val               -- 51

/-- 状态字：`bkJoin z1 = 107`、`base bl = 44`、`peekGo bl = 84`。 -/
theorem words_107_44_84 :
    (st13 .bkJoin SG.z1).val = 107 ∧
    (st13 (.p11 (.p10 .base)) SG.bl).val = 44 ∧
    (sPeek SG.bl).val = 84 :=
  ⟨rfl, rfl, rfl⟩

/-- `107 ≠ 44`：新边落点不是旧出口。 -/
theorem word_107_ne_44 : (107 : ℕ) ≠ 44 := by decide

/-- `108 ≠ 107`：状态总数 ≠ `bkJoin z1` 的字面值。 -/
theorem word_108_ne_107 : (108 : ℕ) ≠ 107 := by decide

/-- `44 ≠ 84`：`base` 与 `peekGo` 仍是两站。 -/
theorem word_44_ne_84 : (44 : ℕ) ≠ 84 := by decide

/-- 差异状态数 4 ≠ 108（只动了一条边）。 -/
theorem diff_four_ne_108 : (4 : ℕ) ≠ 108 := by decide

/-! ## §5 公理自检 -/

#print axioms not_halted15q
#print axioms bkJoin?_iff
#print axioms delta15q_bkJoin
#print axioms delta15q_elsewhere
#print axioms delta15q_only_one_edge
#print axioms delta15q_diff_four
#print axioms bkJoin_to_base
#print axioms step_base15q
#print axioms ascend_chain3
#print axioms ascend_reachable
#print axioms lap_exit_reachable
#print axioms words_107_44_84
#print axioms word_107_ne_44
#print axioms word_108_ne_107

/-! ## §6 带面差项（单列，不混进上面的验收） -/

/-- 3 步后右带仍是空（`md` 不在带上）：控制边通了，带面账没结。 -/
theorem chain_right_empty (l : List Alph) :
    (realTM15q.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).right = [] := by
  rw [lap_exit_reachable]

/-- 空右带的头格是空白（4），而 `md` 是 1：`peekGo` 的 `md` 入口仍然对不上。 -/
theorem chain_head_not_md (l : List Alph) :
    (realTM15q.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).head ≠ symOf SG.md := by
  rw [lap_exit_reachable]
  show (blankA : Alph) ≠ symOf SG.md
  decide

/-- 差项就是一格写回：`base` 写 `symOf bl = 0`，带面空白是 4。 -/
theorem writeback_gap :
    (symOf SG.bl).val = 0 ∧ (blankA : Alph).val = 4 ∧ (0 : ℕ) ≠ 4 :=
  ⟨rfl, rfl, by decide⟩

#print axioms chain_right_empty
#print axioms chain_head_not_md
#print axioms writeback_gap

end SavitchAscendEntry
end PvsNP
