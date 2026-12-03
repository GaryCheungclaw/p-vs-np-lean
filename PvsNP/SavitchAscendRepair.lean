/-
# L12x · 上升入口的带面修复：`base` 支回写 `md`（**候选**）

本文件**只新建**，不改任何已有文件；`realTM15q`（以及 `realTM15p` / `realTM15`）原封不动，
新机 `realTM15r` 另起。零 `sorry` / `admit` / 新 `axiom`；公理 ⊆
`propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 修的是什么（一格写回）

L12t 把控制边 `bkJoin → base → backOpen → peekGo` 打通了，但 `base` 支每步写回
`symOf bl = 0` 并**右移**：3 步后头格仍是空白 4、右带空，`md` 不在带上（`0 ≠ 4`）。
而 `enc13` 的 `peekGo` 入口（默认 arm，`enc13_peekGo`）形状是
「左 = 栈、**头 = `headSym scratch`**、右 = `scratch` 尾」；要打中 `peekGo` 的 `md` 支
（`delta15_peek_md`：见 `md` 才进 `readParent`），就必须 `scratch = md :: R`。

修法：`base` 支写回 `md` 且方向 **`Dir.stay`**（卡上的首选；`right` 会造成回退，见下）。

- **为什么 `stay` 不是 `right`**：`enc13` 的 `base` 形状是「左 = 栈、头 = 空白、右 = 草稿」。
  写回一格后要落回「左 = 栈、头 = 草稿头」——写的那格必须**留在头格**上，`stay` 正好让
  头格 = `md`（即 `scratch` 变成 `md :: scr`）。若用 `right`，`md` 被压进**左带**（栈），
  头格还是空白 4，`peekGo` 的 `md` 支永远打不着（见 §6 的诚实登记）。
- **为什么写 `md`**：上升段每越过一层栈，就要给下一帧打帧标记 `md`；`peekGo` 正是拿
  `md` 当帧头识别的。

## 带面结论（验收 2、3）

- `base_writes_md`：`base` 支的写回符号 = `md`、方向 `stay`（δ 与单步两版）。
- `md_on_tape_after_chain`：3 步后**头格 = `md`**，头格起的右半带 = `md :: []`（R = []）。
  ⚠️ `left` / `right` 两个列表里都没有 `md`——`md` 在**头格**。卡面写的
  `md ∈ left ∨ md ∈ right` 按字面**不成立**（起点左带 `l` 任意，且 `stay` 不搬格）；
  成立且有用的是「`md` 上带（头格）= `enc13_peekGo` 要的 `headSym scratch`」。
  这是本卡与卡面措辞的唯一偏差，如实登记在 §6。
- `peek_entry_matches_enc13`：`run 2 (enc13 base …) = enc13 peekGo (scratch := md :: scr)`，
  与 `enc13` 的 `peekGo` 入口逐字对上（`base_align_md` + `backOpen_align_md`）。
- `chain_enters_readParent`：链走完再多一步就进 `readParent`（`md` 支真点火）。

## 数字

链上四站 107 / 44 / 32 / 84；`4 ≠ 0`、`0 ≠ 4`；修复前头格 4（`head == md` = false），
修复后头格 1 = `md`（true）。

## 范围

仍是候选；`descend → depthTst` 未接（不在本卡范围）。
-/

import PvsNP.SavitchAscendEntry
import PvsNP.SavitchEnc13Shapes

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAscendRepair

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverBackFix SavitchEnc13Shapes SavitchBaseAlign SavitchAscendAlign
  SavitchPopAlignFix SavitchAscendRun SavitchLapRun SavitchAscendEntry

/-! ## §1 新机 `realTM15r`：δ 只在 `base` 相重新写带 -/

/-- 相号判定：状态是否在 `base` 相（11 号相位）。 -/
def basePhase? (s : Fin 108) : Prop := phOf13 s = .p11 (.p10 .base)

instance basePhase?_dec (s : Fin 108) : Decidable (basePhase? s) := by
  unfold basePhase?
  infer_instance

instance : DecidablePred basePhase? := basePhase?_dec

/-- 带符号 `md`（卡面上的 `Alph.md`；`Alph = Fin 5` 里它就是 `symOf SG.md = 1`）。 -/
abbrev mdA : Alph := symOf SG.md

/-- 候选修法：`base` 的出口**写回 `md` + `stay`**（头格留着 md，scratch 变成 `md :: scr`），
其余逐字 `delta15q`（控制边修复原样保留）。 -/
def delta15r (s : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  if _h : basePhase? s then
    (st13 (.p11 (.p10 .backOpen)) (carryOf13 s), mdA, Dir.stay)
  else delta15q s g

/-- 带面修好的真机器：状态/字母表/初末态不变，只换 `δ`。 -/
def realTM15r : TM (Fin 108) Alph := { realTM15q with δ := delta15r }

/-- 非停机（与 `not_halted15p` 同证明；halt 两态未动）。 -/
theorem not_halted15r {p : Ph13} (hp : p ≠ .p11 (.p10 .halt)) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM15r.halted (⟨st13 p c, l, a, r⟩ : Cfg (Fin 108) Alph) :=
  not_halted15p hp c l a r

/-! ## §2 δ 的单支：`base` 新支 + 旧支原样 -/

/-- `base` 相的状态确实判为 `basePhase?`。 -/
theorem basePhase?_st13 (c : SG) : basePhase? (st13 (.p11 (.p10 .base)) c) := by
  unfold basePhase?
  rw [phOf13_st]

/-- `bkJoin` 相不是 `basePhase?`。 -/
theorem not_basePhase_bkJoin (c : SG) : ¬ basePhase? (st13 .bkJoin c) := by
  unfold basePhase?
  rw [phOf13_st]
  decide

/-- `backOpen` 相不是 `basePhase?`。 -/
theorem not_basePhase_backOpen (c : SG) : ¬ basePhase? (sbOpen c) := by
  unfold basePhase? sbOpen
  rw [phOf13_st]
  decide

/-- `peekGo` 相不是 `basePhase?`。 -/
theorem not_basePhase_peek (c : SG) : ¬ basePhase? (sPeek c) := by
  unfold basePhase? sPeek
  rw [phOf13_st]
  decide

/-- `bkJoin?` 的 `peekGo` 版：`peekGo` 相不是 `bkJoin?`。 -/
theorem not_bkJoin_peek (c : SG) : ¬ bkJoin? (sPeek c) := by
  unfold bkJoin? sPeek
  rw [phOf13_st]
  decide

/-- **`base` 新支（验收 1）**：写回 `md`、`stay`、转 `backOpen`。 -/
theorem base_writes_md (c : SG) (g : Alph) :
    delta15r (st13 (.p11 (.p10 .base)) c) g
      = (st13 (.p11 (.p10 .backOpen)) c, mdA, Dir.stay) := by
  unfold delta15r
  rw [dite_eq_left (basePhase?_st13 c), carryOf13_st]

/-- **旧支逐字不变**：非 `base` 相上 `delta15r = delta15q`。 -/
theorem delta15r_elsewhere (s : Fin 108) (g : Alph) (h : ¬ basePhase? s) :
    delta15r s g = delta15q s g := by
  unfold delta15r
  exact dite_eq_right h

/-- `bkJoin` 出口仍是 L12t 那条边（转 `base`、进位 `bl`）。 -/
theorem delta15r_bkJoin (c : SG) (g : Alph) :
    delta15r (st13 .bkJoin c) g = (st13 (.p11 (.p10 .base)) SG.bl, g, Dir.stay) := by
  rw [delta15r_elsewhere (st13 .bkJoin c) g (not_basePhase_bkJoin c)]
  exact delta15q_bkJoin c g

/-- `backOpen` 支原样：写回原符、`stay`、转 `peekGo`。 -/
theorem delta15r_backOpen (c : SG) (g : Alph) :
    delta15r (sbOpen c) g = (sPeek c, g, Dir.stay) := by
  rw [delta15r_elsewhere (sbOpen c) g (not_basePhase_backOpen c)]
  exact delta15q_backOpen c g

/-- `peekGo` 见 `md`：进 `readParent`（原样）。 -/
theorem delta15r_peek_md (c : SG) :
    delta15r (sPeek c) mdA = (sRead c, mdA, Dir.stay) := by
  rw [delta15r_elsewhere (sPeek c) mdA (not_basePhase_peek c),
    delta15q_elsewhere (sPeek c) mdA (not_bkJoin_peek c),
    delta15p_eq_delta15_elsewhere (sPeek c) mdA (by rw [phOf13_st]; decide)]
  exact delta15_peek_md c

/-! ## §3 单步（`Cfg` 逐字段） -/

/-- `bkJoin` 单步（带面不动）。 -/
theorem step_bkJoin15r (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15r.step (⟨st13 .bkJoin c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩ := by
  have hlt := not_halted15r (p := .bkJoin) (by decide) c l g r
  have hδ := delta15r_bkJoin c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15r, realTM15q, realTM15p, realTM15]

/-- **`base` 单步（带面修复本体）**：头格写成 `md`、不搬格、转 `backOpen`。 -/
theorem step_base15r (c : SG) (l : List Alph) (a : Alph) (r : List Alph) :
    realTM15r.step (⟨st13 (.p11 (.p10 .base)) c, l, a, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .backOpen)) c, l, mdA, r⟩ := by
  have hlt := not_halted15r (p := .p11 (.p10 .base)) (by decide) c l a r
  have hδ := base_writes_md c a
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15r, realTM15q, realTM15p, realTM15]

/-- `backOpen` 单步（写回原符、`stay`）。 -/
theorem step_backOpen15r (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15r.step (⟨sbOpen c, l, g, r⟩ : Cfg (Fin 108) Alph) = ⟨sPeek c, l, g, r⟩ := by
  have hlt := not_halted15r (p := .p11 (.p10 .backOpen)) (by decide) c l g r
  have hδ := delta15r_backOpen c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15r, realTM15q, realTM15p, realTM15]

/-- `peekGo` 见 `md` 的单步：进 `readParent`，带面一格不动。 -/
theorem step_peek_md15r (c : SG) (l : List Alph) (r : List Alph) :
    realTM15r.step (⟨sPeek c, l, mdA, r⟩ : Cfg (Fin 108) Alph)
      = ⟨sRead c, l, mdA, r⟩ := by
  have hlt := not_halted15r (p := .p11 (.p10 .peekGo)) (by decide) c l mdA r
  have hδ := delta15r_peek_md c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15r, realTM15q, realTM15p, realTM15]

/-! ## §4 链：`bkJoin →(1) base →(1) backOpen →(1) peekGo`（带 md） -/

/-- **3 步整段（验收 2）**：任意 `bkJoin` 起点 → `peekGo bl`，头格 = `md`、左右不动。 -/
theorem ascend_chain3 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15r.run 3 ⟨st13 .bkJoin c, l, g, r⟩ = ⟨sPeek SG.bl, l, mdA, r⟩ := by
  rw [show (3 : ℕ) = 1 + (1 + 1) from rfl,
    TM.run_add (m := 1) (n := 1 + 1), TM.run_add (m := 1) (n := 1)]
  rw [show realTM15r.run 1 ⟨st13 .bkJoin c, l, g, r⟩
        = ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩ from step_bkJoin15r c l g r]
  rw [show realTM15r.run 1 ⟨st13 (.p11 (.p10 .base)) SG.bl, l, g, r⟩
        = ⟨st13 (.p11 (.p10 .backOpen)) SG.bl, l, mdA, r⟩ from step_base15r SG.bl l g r]
  rw [show realTM15r.run 1 ⟨sbOpen SG.bl, l, mdA, r⟩
        = ⟨sPeek SG.bl, l, mdA, r⟩ from step_backOpen15r SG.bl l mdA r]

/-- 圈体出口形状（头 `blankA`、右带空）走 3 步：`md` 落到头格。 -/
theorem lap_exit_chain (l : List Alph) :
    realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩ = ⟨sPeek SG.bl, l, mdA, []⟩ := by
  rw [ascend_chain3]

/-- **md 上带（头格）**：`head = md`，且头格起的右半带 = `md :: []`。 -/
theorem md_on_tape_after_chain (l : List Alph) :
    (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).head = mdA ∧
    ((realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).head ::
      (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).right)
        = mdA :: ([] : List Alph) := by
  rw [lap_exit_chain]
  exact ⟨rfl, rfl⟩

/-- 同一条事实的归属版（从**头格起**的带上有 `md`；注意不是 `left`/`right` 里）。 -/
theorem md_mem_tape_from_head (l : List Alph) :
    mdA ∈ ((realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).head ::
      (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).right) := by
  rw [lap_exit_chain]
  simp

/-- **差项闭合**：原 `0 ≠ 4`（写回 `bl`=0、头空白=4）换成了 `1 = md` 落在头格。 -/
theorem gap_closed (l : List Alph) :
    (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).head = mdA ∧
    mdA ≠ symOf SG.bl ∧ mdA.val = 1 := by
  refine ⟨(md_on_tape_after_chain l).1, by decide, rfl⟩

/-- 闭合后的头格不是空白（`peekGo` 的空白支不会空转）。 -/
theorem head_ne_blank (l : List Alph) :
    (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).head ≠ blankA := by
  rw [lap_exit_chain]
  show mdA ≠ blankA
  decide

/-- 链走完再多一步：`md` 支点火，进 `readParent`。 -/
theorem chain_enters_readParent (l : List Alph) :
    (realTM15r.run 4 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).state = sRead SG.bl := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add (m := 3) (n := 1)]
  rw [show realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩
        = ⟨sPeek SG.bl, l, mdA, []⟩ from lap_exit_chain l]
  rw [show realTM15r.run 1 ⟨sPeek SG.bl, l, mdA, []⟩ = ⟨sRead SG.bl, l, mdA, []⟩
        from step_peek_md15r SG.bl l []]

/-! ## §5 与 `enc13` 对上（验收 3） -/

/-- **`base` 支对齐**：真机一步把 `enc13(base)` 变成 `enc13(backOpen, scratch := md :: scr)`。 -/
theorem base_align_md (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15r.step (enc13 n ⟨c, .p11 (.p10 .base), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .backOpen), stk, SG.md :: scr⟩ := by
  rw [enc13_base, enc13_backOpen]
  cases scr with
  | nil => rw [step_base15r]; rfl
  | cons b t => rw [step_base15r]; rfl

/-- `backOpen → peekGo` 对齐（`delta15r` 在 `backOpen` 相与旧机同）。 -/
theorem backOpen_align_md (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15r.step (enc13 n ⟨c, .p11 (.p10 .backOpen), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .peekGo), stk, scr⟩ := by
  rw [enc13_backOpen, enc13_peekGo]
  exact step_backOpen15r c (stk.map symOf) (headSym scr) (scr.tail.map symOf)

/-- **与 `enc13` 的 `peekGo` 入口逐字对上（验收 3）**：
`run 2` 把 `base` 入口变成 `peekGo` 入口，`scratch` 多出帧头 `md`。 -/
theorem peek_entry_matches_enc13 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15r.run 2 (enc13 n ⟨c, .p11 (.p10 .base), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .peekGo), stk, SG.md :: scr⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (m := 1) (n := 1)]
  rw [show realTM15r.run 1 (enc13 n ⟨c, .p11 (.p10 .base), stk, scr⟩)
        = enc13 n ⟨c, .p11 (.p10 .backOpen), stk, SG.md :: scr⟩
        from base_align_md n c stk scr]
  rw [show realTM15r.run 1 (enc13 n ⟨c, .p11 (.p10 .backOpen), stk, SG.md :: scr⟩)
        = enc13 n ⟨c, .p11 (.p10 .peekGo), stk, SG.md :: scr⟩
        from backOpen_align_md n c stk (SG.md :: scr)]

/-- 入口要的那一格（`headSym` 就是 `md`）。 -/
theorem peek_entry_head (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .peekGo), stk, SG.md :: scr⟩).head = mdA :=
  headSym_cons SG.md scr

/-! ## §6 诚实登记：`md` 在头格，不在 `left` / `right` -/

/-- 修复后 `right` 仍是 `[]`（`stay` 不搬格）：卡面「右带非空」按字面**未达成**，
达成的是「头格 = `md`」，即 `enc13` 的 `headSym scratch` 位置。 -/
theorem right_still_empty (l : List Alph) :
    (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, l, blankA, []⟩).right = ([] : List Alph) := by
  rw [lap_exit_chain]

/-- 修复前后各是什么：`q` 版头格 = 空白 4，`r` 版头格 = `md`（1）。 -/
theorem before_after :
    (realTM15q.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).head = blankA ∧
    (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).head = mdA := by
  refine ⟨?_, (md_on_tape_after_chain []).1⟩
  rw [show (3 : ℕ) = 1 + (1 + 1) from rfl,
    TM.run_add (m := 1) (n := 1 + 1), TM.run_add (m := 1) (n := 1)]
  rw [show realTM15q.run 1 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩
        = ⟨st13 (.p11 (.p10 .base)) SG.bl, [], blankA, []⟩ from step_bkJoin15q SG.z1 [] blankA []]
  rw [show realTM15q.run 1 ⟨st13 (.p11 (.p10 .base)) SG.bl, [], blankA, []⟩
        = ⟨st13 (.p11 (.p10 .backOpen)) SG.bl, symOf SG.bl :: [], blankA, []⟩
        from step_base15q SG.bl [] blankA []]
  rw [show realTM15q.run 1 ⟨sbOpen SG.bl, symOf SG.bl :: [], blankA, []⟩
        = ⟨sPeek SG.bl, symOf SG.bl :: [], blankA, []⟩
        from step_backOpen15q SG.bl (symOf SG.bl :: []) blankA []]

/-! ## §7 数字（`#eval` + 定理，两个方向都有 `≠`） -/

#eval (st13 .bkJoin SG.z1).val                      -- 107
#eval (st13 (.p11 (.p10 .base)) SG.bl).val          -- 44
#eval (st13 (.p11 (.p10 .backOpen)) SG.bl).val       -- 32
#eval (sPeek SG.bl).val                              -- 84
#eval (realTM15r.run 1 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).state.val  -- 44
#eval (realTM15r.run 2 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).state.val  -- 32
#eval (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).state.val  -- 84
#eval (realTM15r.run 4 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).state.val  -- 40

-- 修复前 vs 修复后（头格是不是 md；头格起的带上有无 md）
#eval (realTM15q.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).head == mdA   -- false
#eval (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).head == mdA   -- true
#eval (realTM15q.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).right.length   -- 0（空）
#eval (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).right.length   -- 0（仍空，诚实）
#eval ((realTM15q.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).head ::
        (realTM15q.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).right).contains mdA -- false
#eval ((realTM15r.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).head ::
        (realTM15r.run 3 ⟨st13 .bkJoin SG.z1, [], blankA, []⟩).right).contains mdA -- true

/-- 状态字：`bkJoin z1 = 107`、`base bl = 44`、`peekGo bl = 84`。 -/
theorem words_107_44_84 :
    (st13 .bkJoin SG.z1).val = 107 ∧
    (st13 (.p11 (.p10 .base)) SG.bl).val = 44 ∧
    (st13 (.p11 (.p10 .backOpen)) SG.bl).val = 32 ∧
    (sPeek SG.bl).val = 84 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `4 ≠ 0`：空白 ≠ `bl` 的带符号（方向一）。 -/
theorem four_ne_zero : (4 : ℕ) ≠ 0 := by decide

/-- `0 ≠ 4`：`bl` 的带符号 ≠ 空白（方向二，方向不同的第二个断言）。 -/
theorem zero_ne_four : (0 : ℕ) ≠ 4 := by decide

/-- `107 ≠ 44`：`bkJoin` 落点不是 `base` 本身。 -/
theorem word_107_ne_44 : (107 : ℕ) ≠ 44 := by decide

/-- `44 ≠ 32`：`base` 与 `backOpen` 是两站。 -/
theorem word_44_ne_32 : (44 : ℕ) ≠ 32 := by decide

/-- 旧写回值 0 与新写回值 1 不同（`0 ≠ 1`）。 -/
theorem old_writeback_ne_new : (symOf SG.bl).val ≠ mdA.val := by decide

/-! ## §8 公理自检 -/

#print axioms not_halted15r
#print axioms basePhase?_st13
#print axioms base_writes_md
#print axioms delta15r_elsewhere
#print axioms delta15r_bkJoin
#print axioms delta15r_peek_md
#print axioms step_bkJoin15r
#print axioms step_base15r
#print axioms step_backOpen15r
#print axioms ascend_chain3
#print axioms lap_exit_chain
#print axioms md_on_tape_after_chain
#print axioms md_mem_tape_from_head
#print axioms gap_closed
#print axioms head_ne_blank
#print axioms chain_enters_readParent
#print axioms base_align_md
#print axioms backOpen_align_md
#print axioms peek_entry_matches_enc13
#print axioms peek_entry_head
#print axioms right_still_empty
#print axioms before_after
#print axioms words_107_44_84
#print axioms four_ne_zero
#print axioms zero_ne_four
#print axioms word_107_ne_44
#print axioms word_44_ne_32
#print axioms old_writeback_ne_new

end SavitchAscendRepair
end PvsNP
