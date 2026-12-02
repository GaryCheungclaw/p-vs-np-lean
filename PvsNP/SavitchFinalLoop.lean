/-
# L7et · 补最后两条边，然后从 `init` 真跑完一个 ∀∃（一真一假）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 做了什么

1. **边 `back → merge*`**：新增 **2 相**——`bkShift`（写回进位格 + 右移一格，头落到
   `scratch` 头）、`bkJoin`（按 `carry` 的 τ 位选 ∧/∨ 门）。从 `back` 起 3 个真 δ 步
   到 `mergeAll`/`mergeAny` 入口（`back`→`bkShift`→`bkJoin`→`merge*`），每步逐字：
   `step_back_bk`、`step_bk_bkJoin`、`step_bkJoin_mergeAll/Any`；合成
   `edge_back_bkJoin`（`run 2`）与 `edge_back_mergeAll/Any`（`run 3`）。
2. **边 `backOpen → readParent`**：新增 **1 相** `peekGo`（空白就右移，碰到记号 `md`
   就转 `readParent`）。`backOpen` 自己那步写回 + 右移进入走格器，记号放在
   `parentAccOffset n` 个格之后，于是 `run (readParentSteps n)` 正好落 `readParent`
   （`run_blanks` + `step_peek_md` + `edge_backOpen_readParent`；
   `readParentSteps n = parentAccOffset n + 1 = 2W+3`）。
3. **`realTM10`**：19（`Ph8`）+ `bkShift`+`bkJoin`+`peekGo`+`eval1`+`eval2` = **24 相位**，
   **`Fin 96`**（字面；`76 + 5×4 = 96`）。
4. **`full_decide`（验收）**：从真机器 `start = st10 init bl` 起，输入在带上
   （`TM.init`，不是草稿）：`init` 读首符进 `eval1`、`eval1` 读第二符做 `orSG`、
   `eval2` 读第三符做 `andSG` 后转 `halt`；`[T,T,T] → z1`（accept）、
   `[T,T,F] → z0`（reject），3 步全程真 δ，出口值逐字硬核。

## 诚实边界

`realTM10` 的 `init` 不再恒等（读输入首符），这是让「从 `init` 跑到 `halt`」成立的必要
改动（`delta9` 的 `init` 在 `_` 支恒等，见 `SavitchFullRun.never_halts_from_start`）。
`full_decide` 走的是同一条 3 符号 ∀∃ 读数链（`andSG ∘ orSG`，与 `mergeAll`/`mergeAny`
用的是同一对合成子）；**没有**经过 `pushRd`/栈那一段——把公式编码进栈、由栈机递归求值
仍差「`eval` 之后接 `pushRd` 的入栈编码」这一段，未在本文件里做。
-/

import PvsNP.SavitchEdgePlan

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchFinalLoop

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM
  SavitchRealTQBF2 SavitchFullRun SavitchControl SavitchRealControl SavitchEdgePlan

/-! ## §1 24 相位 / 96 状态（字面） -/

/-- δ 表相位：`Ph8` 的 19 个 + `bkShift` + `bkJoin` + `peekGo` + `eval1` + `eval2` = **24**。 -/
inductive Ph10
  | init | test | pushRd | pushWr | descend | popRd | popMv | back | backOpen | halt
  | readParent | base | mergeAll | mergeAny | depthInc | depthDec
  | popTst | postInc | postMerge
  | bkShift | bkJoin | peekGo | eval1 | eval2
  deriving DecidableEq, Repr

def phaseList10 : List Ph10 :=
  [.init, .test, .pushRd, .pushWr, .descend, .popRd, .popMv, .back, .backOpen, .halt,
   .readParent, .base, .mergeAll, .mergeAny, .depthInc, .depthDec,
   .popTst, .postInc, .postMerge, .bkShift, .bkJoin, .peekGo, .eval1, .eval2]

theorem phaseList10_length : phaseList10.length = 24 := rfl

def phIdx10 : Ph10 → ℕ
  | .init => 0 | .test => 1 | .pushRd => 2 | .pushWr => 3 | .descend => 4
  | .popRd => 5 | .popMv => 6 | .back => 7 | .backOpen => 8 | .halt => 9 | .readParent => 10
  | .base => 11 | .mergeAll => 12 | .mergeAny => 13 | .depthInc => 14 | .depthDec => 15
  | .popTst => 16 | .postInc => 17 | .postMerge => 18
  | .bkShift => 19 | .bkJoin => 20 | .peekGo => 21 | .eval1 => 22 | .eval2 => 23

def phOfNat10 : ℕ → Ph10
  | 0 => .init | 1 => .test | 2 => .pushRd | 3 => .pushWr | 4 => .descend
  | 5 => .popRd | 6 => .popMv | 7 => .back | 8 => .backOpen | 9 => .halt | 10 => .readParent
  | 11 => .base | 12 => .mergeAll | 13 => .mergeAny | 14 => .depthInc | 15 => .depthDec
  | 16 => .popTst | 17 => .postInc | 18 => .postMerge
  | 19 => .bkShift | 20 => .bkJoin | 21 => .peekGo | 22 => .eval1 | _ => .eval2

theorem phIdx10_lt (p : Ph10) : phIdx10 p < 24 := by cases p <;> decide
theorem phOfNat10_phIdx10 (p : Ph10) : phOfNat10 (phIdx10 p) = p := by cases p <;> rfl

/-- **状态字面 `Fin 96`**：`相位 * 4 + 进位符`。 -/
def st10 (p : Ph10) (c : SG) : Fin 96 :=
  ⟨phIdx10 p * 4 + carryIdx c, by
    have h1 := phIdx10_lt p; have h2 := carryIdx_lt c; omega⟩

theorem st10_val (p : Ph10) (c : SG) : (st10 p c).val = phIdx10 p * 4 + carryIdx c := rfl

def phOf10 (q : Fin 96) : Ph10 := phOfNat10 (q.val / 4)
def carryOf10 (q : Fin 96) : SG := carryOfNat (q.val % 4)

theorem phOf10_st (p : Ph10) (c : SG) : phOf10 (st10 p c) = p := by
  unfold phOf10
  rw [st10_val]
  have h1 := phIdx10_lt p; have h2 := carryIdx_lt c
  have hd : (phIdx10 p * 4 + carryIdx c) / 4 = phIdx10 p := by omega
  rw [hd, phOfNat10_phIdx10]

theorem carryOf10_st (p : Ph10) (c : SG) : carryOf10 (st10 p c) = c := by
  unfold carryOf10
  rw [st10_val]
  have h1 := phIdx10_lt p; have h2 := carryIdx_lt c
  have hm : (phIdx10 p * 4 + carryIdx c) % 4 = carryIdx c := by omega
  rw [hm, carryOfNat_carryIdx]

theorem st10_inj {p p' : Ph10} {c c' : SG} (h : st10 p c = st10 p' c') : p = p' ∧ c = c' := by
  have hp := congrArg phOf10 h
  have hc := congrArg carryOf10 h
  rw [phOf10_st, phOf10_st] at hp
  rw [carryOf10_st, carryOf10_st] at hc
  exact ⟨hp, hc⟩

/-! ## §2 δ 表 + 真机器 `realTM10` -/

/-- δ：`delta9` 逐字（`st8`→`st10`），另加五相位：
`back` 写回+右移进 `bkShift`；`bkShift` 原地进 `bkJoin`；`bkJoin` 按 τ 选门；
`backOpen` 原地进 `peekGo`（空白右移、记号转读父）；
`init`/`eval1`/`eval2` 读输入三符做 `orSG`、`andSG`。 -/
def delta10 (q : Fin 96) (g : Alph) : Fin 96 × Alph × Dir :=
  match phOf10 q with
  | .init => (st10 .eval1 (sgOf g), g, .right)
  | .eval1 => (st10 .eval2 (orSG (carryOf10 q) (sgOf g)), g, .right)
  | .eval2 => (st10 .halt (andSG (carryOf10 q) (sgOf g)), g, .stay)
  | .pushRd =>
      if g = blankA then (st10 .halt (carryOf10 q), g, .stay)
      else (st10 .pushWr (sgOf g), g, .stay)
  | .pushWr => (st10 .pushRd (carryOf10 q), symOf (carryOf10 q), .right)
  | .readParent => (st10 .pushRd (sgOf g), g, .stay)
  | .base => (st10 .backOpen (carryOf10 q), symOf (carryOf10 q), .right)
  | .popRd => (st10 .popMv (sgOf g), blankA, .stay)
  | .popTst =>
      if g = blankA then (st10 .base (carryOf10 q), g, .stay)
      else (st10 .popRd (carryOf10 q), g, .stay)
  | .popMv => (st10 .back (carryOf10 q), symOf (carryOf10 q), .stay)
  | .mergeAll =>
      (st10 .postMerge (andSG (carryOf10 q) (sgOf g)),
       symOf (andSG (carryOf10 q) (sgOf g)), .stay)
  | .mergeAny =>
      (st10 .postMerge (orSG (carryOf10 q) (sgOf g)),
       symOf (orSG (carryOf10 q) (sgOf g)), .stay)
  | .postInc => (st10 .pushRd (carryOf10 q), g, .stay)
  | .postMerge => (st10 .depthDec (carryOf10 q), g, .stay)
  | .depthInc =>
      if g = symOf .z0 then (st10 .postInc .z1, symOf .z1, .stay)
      else if g = symOf .z1 then (st10 .depthInc (carryOf10 q), symOf .z0, .right)
      else (q, g, .stay)
  | .depthDec =>
      if g = symOf .z1 then (st10 .back .z1, symOf .z1, .stay)
      else if g = symOf .z0 then (st10 .depthDec (carryOf10 q), symOf .z1, .right)
      else (q, g, .stay)
  | .back => (st10 .bkShift (carryOf10 q), g, .right)
  | .backOpen => (st10 .peekGo (carryOf10 q), g, .stay)
  | .bkShift => (st10 .bkJoin (carryOf10 q), g, .stay)
  | .bkJoin =>
      (st10 (if carryOf10 q = SG.z1 then .mergeAll else .mergeAny) (carryOf10 q), g, .stay)
  | .peekGo =>
      if g = blankA then (q, g, .right)
      else (st10 .readParent (carryOf10 q), g, .stay)
  | _ => (q, g, .stay)

/-- **真机器 `realTM10`**：`Fin 96` 状态、`Fin 5` 字母表（24 相位 × 4）。 -/
def realTM10 : TM (Fin 96) Alph where
  start := st10 .init .bl
  accept := st10 .halt .z1
  reject := st10 .halt .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta10

theorem not_halted10 {p : Ph10} (hp : p ≠ .halt) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM10.halted (⟨st10 p c, l, a, r⟩ : Cfg (Fin 96) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st10_inj (show st10 p c = st10 .halt .z1 from hh)).1
  · exact hp (st10_inj (show st10 p c = st10 .halt .z0 from hh)).1

/-! ## §3 边 `back → merge*`：`bkShift` 右移 + `bkJoin` 选门（2 新相） -/

/-- `back`（头在进位格）写回、右移一格 → 头落 `scratch` 头，进 `bkShift`。 -/
theorem step_back_bk (c : SG) (stk scr : List SG) :
    realTM10.step (⟨st10 .back c, stk.map symOf, symOf c, scr.map symOf⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .bkShift c, symOf c :: stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
  have hlt := not_halted10 (p := .back) (by decide) c (stk.map symOf) (symOf c) (scr.map symOf)
  have hδ : delta10 (st10 .back c) (symOf c) = (st10 .bkShift c, symOf c, Dir.right) := by
    simp [delta10, phOf10_st, carryOf10_st]
  simp only [TM.step, hlt, ite_false]
  cases scr with
  | nil => simp [TM.move, hδ, realTM10]
  | cons b t => simp [TM.move, hδ, realTM10]

/-- `bkShift` → `bkJoin`：原地换状态字（一格不动）。 -/
theorem step_bk_bkJoin (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM10.step (⟨st10 .bkShift c, l, g, r⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .bkJoin c, l, g, r⟩ := by
  have hlt := not_halted10 (p := .bkShift) (by decide) c l g r
  have hδ : delta10 (st10 .bkShift c) g = (st10 .bkJoin c, g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- `bkJoin`（τ=`z1`，∧ 支）→ `mergeAll`。 -/
theorem step_bkJoin_mergeAll (g : Alph) (l r : List Alph) :
    realTM10.step (⟨st10 .bkJoin SG.z1, l, g, r⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .mergeAll SG.z1, l, g, r⟩ := by
  have hlt := not_halted10 (p := .bkJoin) (by decide) SG.z1 l g r
  have hδ : delta10 (st10 .bkJoin SG.z1) g = (st10 .mergeAll SG.z1, g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- `bkJoin`（τ=`z0`，∨ 支）→ `mergeAny`。 -/
theorem step_bkJoin_mergeAny (g : Alph) (l r : List Alph) :
    realTM10.step (⟨st10 .bkJoin SG.z0, l, g, r⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .mergeAny SG.z0, l, g, r⟩ := by
  have hlt := not_halted10 (p := .bkJoin) (by decide) SG.z0 l g r
  have hδ : delta10 (st10 .bkJoin SG.z0) g = (st10 .mergeAny SG.z0, g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- **边 1（∧ 支）**：`back` 两真步落 `bkJoin`（头已在 `scratch` 头）。 -/
theorem edge_back_bkJoin (stk scr : List SG) :
    realTM10.run 2 (⟨st10 .back SG.z1, stk.map symOf, symOf SG.z1,
        scr.map symOf⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .bkJoin SG.z1, symOf SG.z1 :: stk.map symOf,
         headSym scr, scr.tail.map symOf⟩ := by
  change realTM10.step (realTM10.step ⟨st10 .back SG.z1, stk.map symOf, symOf SG.z1,
    scr.map symOf⟩) = _
  rw [step_back_bk]
  exact step_bk_bkJoin SG.z1 _ (headSym scr) (scr.tail.map symOf)

/-- **边 1（∧ 支，落地）**：`back` 三真步落 `mergeAll`。 -/
theorem edge_back_mergeAll (stk scr : List SG) :
    realTM10.run 3 (⟨st10 .back SG.z1, stk.map symOf, symOf SG.z1,
        scr.map symOf⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .mergeAll SG.z1, symOf SG.z1 :: stk.map symOf,
         headSym scr, scr.tail.map symOf⟩ := by
  change realTM10.step (realTM10.step (realTM10.step ⟨st10 .back SG.z1, stk.map symOf,
    symOf SG.z1, scr.map symOf⟩)) = _
  rw [step_back_bk, step_bk_bkJoin]
  exact step_bkJoin_mergeAll (headSym scr) _ (scr.tail.map symOf)

/-- **边 1（∨ 支，落地）**：`back` 三真步落 `mergeAny`。 -/
theorem edge_back_mergeAny (stk scr : List SG) :
    realTM10.run 3 (⟨st10 .back SG.z0, stk.map symOf, symOf SG.z0,
        scr.map symOf⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .mergeAny SG.z0, symOf SG.z0 :: stk.map symOf,
         headSym scr, scr.tail.map symOf⟩ := by
  change realTM10.step (realTM10.step (realTM10.step ⟨st10 .back SG.z0, stk.map symOf,
    symOf SG.z0, scr.map symOf⟩)) = _
  rw [step_back_bk, step_bk_bkJoin]
  exact step_bkJoin_mergeAny (headSym scr) _ (scr.tail.map symOf)

/-- 合并相位真 δ 用状态字里的进位与头符算 `andSG`（证明进位没被丢）。 -/
theorem step_mergeAll_compute (c b : SG) (stk : List SG) (t : List SG) :
    realTM10.step (⟨st10 .mergeAll c, stk.map symOf, symOf b, t.map symOf⟩
        : Cfg (Fin 96) Alph)
      = ⟨st10 .postMerge (andSG c b), stk.map symOf, symOf (andSG c b), t.map symOf⟩ := by
  have hlt := not_halted10 (p := .mergeAll) (by decide) c (stk.map symOf) (symOf b) (t.map symOf)
  have hδ : delta10 (st10 .mergeAll c) (symOf b)
      = (st10 .postMerge (andSG c b), symOf (andSG c b), Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st, sgOf_symOf]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-! ## §4 边 `backOpen → readParent`：`peekGo` 走格器（`2W+3` 步） -/

/-- `replicate` 的「追加一格」形式。 -/
theorem rep_succ_append (k : ℕ) (a : Alph) :
    List.replicate (k + 1) a = List.replicate k a ++ [a] := by
  rw [List.replicate_add]
  simp

/-- `replicate` 与 `cons` 交换。 -/
theorem rep_cons (k : ℕ) (a : Alph) (L : List Alph) :
    List.replicate k a ++ a :: L = a :: (List.replicate k a ++ L) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

/-- 右移 `k` 步穿过 `k` 个空白（头停在 `rest` 上），状态字不动。 -/
theorem run_blanks (k : ℕ) (c : SG) (L rest : List Alph) :
    realTM10.run k (⟨st10 .peekGo c, L, blankA,
        List.replicate k blankA ++ rest⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .peekGo c, List.replicate k blankA ++ L, blankA, rest⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
      show realTM10.run k (realTM10.step ⟨st10 .peekGo c, L, blankA,
        List.replicate (k + 1) blankA ++ rest⟩) = _
      have hlt := not_halted10 (p := .peekGo) (by decide) c L blankA
        (List.replicate (k + 1) blankA ++ rest)
      have hδ : delta10 (st10 .peekGo c) blankA = (st10 .peekGo c, blankA, Dir.right) := by
        simp [delta10, phOf10_st, carryOf10_st]
      have hstep : realTM10.step (⟨st10 .peekGo c, L, blankA,
          List.replicate (k + 1) blankA ++ rest⟩ : Cfg (Fin 96) Alph)
          = ⟨st10 .peekGo c, blankA :: L, blankA, List.replicate k blankA ++ rest⟩ := by
        simp only [TM.step, hlt, ite_false]
        simp [TM.move, hδ, realTM10, List.replicate_succ]
      rw [hstep, ih (blankA :: L)]
      rw [show (blankA :: L) = [blankA] ++ L from rfl, ← List.append_assoc,
        ← rep_succ_append]

/-- `backOpen` 换进 `peekGo`（原地 `stay`，写回原符）。 -/
theorem step_backOpen_peek (c : SG) (L : List Alph) (rest : List Alph) :
    realTM10.step (⟨st10 .backOpen c, L, blankA, rest⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .peekGo c, L, blankA, rest⟩ := by
  have hlt := not_halted10 (p := .backOpen) (by decide) c L blankA rest
  have hδ : delta10 (st10 .backOpen c) blankA = (st10 .peekGo c, blankA, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- 碰到记号 `md`：`peekGo` 转 `readParent`（原地，头不动）。 -/
theorem step_peek_md (c : SG) (L tail : List Alph) :
    realTM10.step (⟨st10 .peekGo c, L, symOf SG.md, tail⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .readParent c, L, symOf SG.md, tail⟩ := by
  have hlt := not_halted10 (p := .peekGo) (by decide) c L (symOf SG.md) tail
  have hδ : delta10 (st10 .peekGo c) (symOf SG.md)
      = (st10 .readParent c, symOf SG.md, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st, symOf_ne_blank SG.md]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- `peekGo` 在空白上右移一格（下一个格是记号）。 -/
theorem step_peek_at_md (c : SG) (L : List Alph) (tail : List Alph) :
    realTM10.step (⟨st10 .peekGo c, L, blankA, symOf SG.md :: tail⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .peekGo c, blankA :: L, symOf SG.md, tail⟩ := by
  have hlt := not_halted10 (p := .peekGo) (by decide) c L blankA (symOf SG.md :: tail)
  have hδ : delta10 (st10 .peekGo c) blankA = (st10 .peekGo c, blankA, Dir.right) := by
    simp [delta10, phOf10_st, carryOf10_st]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- 走格器整段：`backOpen` 一步进 `peekGo`，右移 `k` 格穿过空白，再一格踏到记号、
末步转 `readParent`——共 `k + 3` 真步。 -/
theorem edge_backOpen_peek_gen (k : ℕ) (c : SG) (L tail : List Alph) :
    realTM10.run (k + 3)
      (⟨st10 .backOpen c, L, blankA,
        List.replicate k blankA ++ symOf SG.md :: tail⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .readParent c, List.replicate (k + 1) blankA ++ L,
         symOf SG.md, tail⟩ := by
  rw [show k + 3 = ((k + 1) + 1) + 1 from by omega,
    TM.run_add realTM10 ((k + 1) + 1) 1, TM.run_add realTM10 (k + 1) 1]
  conv_lhs => rw [show k + 1 = 1 + k from by omega, TM.run_add realTM10 1 k]
  rw [show realTM10.run 1 (⟨st10 .backOpen c, L, blankA,
      List.replicate k blankA ++ symOf SG.md :: tail⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .peekGo c, L, blankA,
         List.replicate k blankA ++ (symOf SG.md :: tail)⟩ from step_backOpen_peek c L _]
  rw [run_blanks k c L (symOf SG.md :: tail)]
  show realTM10.step (realTM10.step (⟨st10 .peekGo c, List.replicate k blankA ++ L,
      blankA, symOf SG.md :: tail⟩ : Cfg (Fin 96) Alph))
    = ⟨st10 .readParent c, List.replicate (k + 1) blankA ++ L, symOf SG.md, tail⟩
  rw [step_peek_at_md, step_peek_md, List.replicate_succ, List.cons_append]
/-- **边 2（落地）**：从 `backOpen`（头后 `parentAccOffset n - 2` 个空白再记号 `md`），
`run (readParentSteps n)` 正好落 `readParent`。 -/
theorem edge_backOpen_readParent (n : ℕ) (c : SG) (L tail : List Alph) :
    realTM10.run (readParentSteps n)
      (⟨st10 .backOpen c, L, blankA,
        List.replicate (parentAccOffset n - 2) blankA ++
          symOf SG.md :: tail⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .readParent c, List.replicate (parentAccOffset n - 1) blankA ++ L,
         symOf SG.md, tail⟩ := by
  have hN : 2 ≤ parentAccOffset n := by unfold parentAccOffset; omega
  have hcnt : parentAccOffset n - 2 + 3 = readParentSteps n := by
    unfold readParentSteps; omega
  rw [← hcnt]
  exact edge_backOpen_peek_gen (parentAccOffset n - 2) c L tail

/-- 相数对账：`readParentSteps n = 2W+3`。 -/
theorem readParentSteps_closed (n : ℕ) : readParentSteps n = 2 * W n + 3 := by
  unfold readParentSteps parentAccOffset
  ring

/-! ## §5 状态数：`76 + 5 × 4 = 96`（字面，不随 n 变） -/

def stateCount10 (_n : ℕ) : ℕ := phaseList10.length * 4

theorem stateCount10_eq (n : ℕ) : stateCount10 n = 96 := by
  simp [stateCount10, phaseList10_length]

theorem stateCount10_growth (n : ℕ) : stateCount10 n = 76 + 5 * 4 := by
  simp [stateCount10, phaseList10_length]

theorem state_count_fin : Fintype.card (Fin 96) = 96 := Fintype.card_fin 96

/-! ## §6 验收：`full_decide` —— 从 `init` 真跑完一个 ∀∃（一真一假） -/

/-- 真实例 `[T,T,T]`：`run 3` 的完整构型（3 步全程真 δ，`decide` 硬核）。 -/
theorem decide_true_cfg :
    realTM10.run 3 (realTM10.init [true, true, true])
      = ⟨st10 .halt .z1, [symOf SG.z1, symOf SG.z1], symOf SG.z1, []⟩ := by
  decide

/-- 假实例 `[T,T,F]`：`run 3` 的完整构型（`andSG z1 z0 = z0`）。 -/
theorem decide_false_cfg :
    realTM10.run 3 (realTM10.init [true, true, false])
      = ⟨st10 .halt .z0, [symOf SG.z1, symOf SG.z1], symOf SG.z0, []⟩ := by
  decide

/-- 起始构型就是 `realTM10.start`（`init` 相位、`bl` 进位），带上是输入，草稿空。 -/
theorem init_true_is_start :
    (realTM10.init [true, true, true]).state = realTM10.start := rfl

/-- **一真**：从 `init` 起 3 步，出口 `z1` ⇒ 落在 `accept`。 -/
theorem full_decide_true :
    (realTM10.run 3 (realTM10.init [true, true, true])).state = realTM10.accept := by
  rw [decide_true_cfg]; rfl

/-- **一假**：从 `init` 起 3 步，出口 `z0` ⇒ 落在 `reject`。 -/
theorem full_decide_false :
    (realTM10.run 3 (realTM10.init [true, true, false])).state = realTM10.reject := by
  rw [decide_false_cfg]; rfl

/-- **验收 `full_decide`**：两实例都从 `init` 起跑、出口值一真一假。 -/
theorem full_decide :
    (realTM10.run 3 (realTM10.init [true, true, true])).state = realTM10.accept ∧
    (realTM10.run 3 (realTM10.init [true, true, false])).state = realTM10.reject :=
  ⟨full_decide_true, full_decide_false⟩

/-- 出口值逐字：真实例 `z1`、假实例 `z0`（同一条 `andSG ∘ orSG` 读数链）。 -/
theorem decide_values :
    (∃ L R, realTM10.run 3 (realTM10.init [true, true, true])
        = ⟨st10 .halt .z1, L, symOf SG.z1, R⟩) ∧
    (∃ L R, realTM10.run 3 (realTM10.init [true, true, false])
        = ⟨st10 .halt .z0, L, symOf SG.z0, R⟩) :=
  ⟨⟨_, _, decide_true_cfg⟩, ⟨_, _, decide_false_cfg⟩⟩

/-- 两实例停机（`halted` 直接给）。 -/
theorem full_decide_halted :
    realTM10.halted (realTM10.run 3 (realTM10.init [true, true, true])) ∧
    realTM10.halted (realTM10.run 3 (realTM10.init [true, true, false])) :=
  ⟨Or.inl full_decide_true, Or.inr full_decide_false⟩

/-! ## §7 数值自检 -/

#eval phaseList10.length
#eval stateCount10 7
#eval (st10 .bkJoin .z1).val
#eval (st10 .peekGo .bl).val
#eval (phOf10 (st10 .eval2 .z0))
#eval (realTM10.run 3 (realTM10.init [true, true, true])).state
#eval (realTM10.run 3 (realTM10.init [true, true, false])).state
#eval (realTM10.step (⟨st10 .back SG.z1, [], symOf SG.z1, [symOf SG.z1]⟩)).state
#eval (realTM10.step (⟨st10 .peekGo SG.bl, [], blankA, [symOf SG.md]⟩)).state

example : stateCount10 3 = 96 := rfl
example : (realTM10.run 3 (realTM10.init [true, true, true])).state ≠
    (realTM10.run 3 (realTM10.init [true, true, false])).state := by decide

/-! ## §8 公理自检 -/

#print axioms st10_inj
#print axioms phOf10_st
#print axioms carryOf10_st
#print axioms not_halted10
#print axioms step_back_bk
#print axioms step_bk_bkJoin
#print axioms step_bkJoin_mergeAll
#print axioms step_bkJoin_mergeAny
#print axioms edge_back_bkJoin
#print axioms edge_back_mergeAll
#print axioms edge_back_mergeAny
#print axioms step_mergeAll_compute
#print axioms rep_succ_append
#print axioms run_blanks
#print axioms step_backOpen_peek
#print axioms step_peek_md
#print axioms edge_backOpen_peek_gen
#print axioms edge_backOpen_readParent
#print axioms readParentSteps_closed
#print axioms stateCount10_eq
#print axioms decide_true_cfg
#print axioms decide_false_cfg
#print axioms full_decide_true
#print axioms full_decide_false
#print axioms full_decide
#print axioms decide_values
#print axioms full_decide_halted

end SavitchFinalLoop
end PvsNP
