/-
# A51 · `back → popTst` 入边（A47 留下的唯一断点）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 结论（先给数）

| 项 | 数 | 对比 |
|---|---|---|
| 相数 `backPopTstPhases` | **1**（不新增相位，直接用 `popTst`） | 与 `backOpen→readParent` 同为 1 相 |
| 步数 `backPopTstSteps` | **1** 真 δ 步 | 对比那条走格边 `2W+3` **步**（w4 → 11，w5 → 13），`1 ≠ 11`、`1 ≠ 13` |
| 代价（诚实登记） | 落点口右带多**一格**（`symOf carry :: scratch`），`+1 ≠ 0` | 与 L11i 的 `enc13_popTst_shifted` 同款登记 |

`back` 的头在**进位格**，其左邻格**就是**栈顶格（`enc9` 的 `left = stack.map`，
最近格在前）。所以 `back` 只要「把读到的进位符原样写回（写 `g` 不变）+ `Dir.left`」，
**一步**就落到 `popTst` 的头位，进位预算在状态字里原样带过去（`st9 .popTst c`）。
不需要多相搬运：距离是 **1 格**，不是 `2W+2` 格。

## 诚实边界（不藏）

1. **落点口的右带多一格**：`TM.move` 的 `left` 支必然把当前头格（进位格，
   符号仍是 `symOf carry`）推进右带 → 右带 = `symOf carry :: scratch`。
   故 `enc10` 的 `popTst` 口定义成 `right = symOf carry :: scratch.map`。
   这与 `enc9` 的 `popTst` 口**不同**（`enc10_popTst_ne_enc9`，差一格）；
   照 L11i（`SavitchPopAlignFix`）的「对齐口径」登记，**不冒充** 逐字相等。
2. 这个多出来的进位格**保留进位符号**（不是空白），信息不丢；它是「上一轮
   pop 的进位格留在带面上」的残留，每卸一层栈会多留一格（`right_len_shift` 的口径）。
   下游 `popRd`/`popMv` 要接着走，口得同样右移一格——**不是本卡范围**，此处不证。
3. `back` 在 `realTM9` 里本来就是**恒等死相**（δ = `(q, g, .stay)`），全机没有别处
   依赖它；改这一臂不动任何别的边（`agree_off_new` + `agree_new_phases` 逐相钉死）。
-/

import PvsNP.SavitchEdgeClose

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchBackPopTst

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM
  SavitchRealTQBF2 SavitchFullRun SavitchControl SavitchRealControl SavitchEdgeClose

/-! ## §1 两个状态字速记 -/

/-- `back` 在 `Fin 76` 里的状态字（`7*4 + cid`）。 -/
abbrev sBack (c : SG) : Fin 76 := st9 (.p7 .back) c

/-- `popTst` 在 `Fin 76` 里的状态字（`16*4 + cid`）。 -/
abbrev sPopTst (c : SG) : Fin 76 := st9 .popTst c

/-- 数值：`back(z1) = 31`、`popTst(z1) = 67`、`base(bl) = 44`。 -/
theorem state_vals :
    (sBack SG.z1).val = 31 ∧ (sPopTst SG.z1).val = 67 ∧
      (st9 (.p7 .base) SG.bl).val = 44 := by decide

/-- `back` 与 `popTst` 是不同状态（`31 ≠ 67` 的相位级说法）。 -/
theorem back_ne_popTst {c c' : SG} : sBack c ≠ sPopTst c' := by
  intro h
  exact absurd (st9_inj h).1 (by decide)

/-! ## §2 `enc10`：只把 `popTst` 口右移一格（进位格留带面），其余逐字 `enc9` -/

/-- 编码：`popTst` 口 = 左 `stack.tail`、头 `stack` 顶、右 **`symOf carry :: scratch`**
（比 `enc9` 多一格：`back` 的进位格留在带面上）；`back` 口与 `enc9` 逐字；其余逐字。 -/
def enc10 (n : ℕ) (s : K9) (p : Ph9) : Cfg (Fin 76) Alph :=
  match p with
  | .popTst =>
      ⟨sPopTst s.carry, s.stack.tail.map symOf, headSym s.stack,
       symOf s.carry :: s.scratch.map symOf⟩
  | p => enc9 n s p

/-- `enc10` 的 `back` 口与 `enc9` 逐字（起点没动）。 -/
theorem enc10_back (n : ℕ) (s : K9) :
    enc10 n s (.p7 .back) = enc9 n s (.p7 .back) := rfl

/-- `enc10` 的 `back` 口展开（逐字）。 -/
theorem enc10_back_shape (n : ℕ) (s : K9) :
    (enc10 n s (.p7 .back) : Cfg (Fin 76) Alph)
      = ⟨sBack s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩ := rfl

/-- `enc10` 的 `popTst` 口展开（多一格）。 -/
theorem enc10_popTst_shape (n : ℕ) (s : K9) :
    (enc10 n s .popTst : Cfg (Fin 76) Alph)
      = ⟨sPopTst s.carry, s.stack.tail.map symOf, headSym s.stack,
         symOf s.carry :: s.scratch.map symOf⟩ := rfl

/-- `enc9` 的 `popTst` 口展开（对照：没有那一格）。 -/
theorem enc9_popTst_shape (n : ℕ) (s : K9) :
    (enc9 n s .popTst : Cfg (Fin 76) Alph)
      = ⟨sPopTst s.carry, s.stack.tail.map symOf, headSym s.stack,
         s.scratch.map symOf⟩ := rfl

/-- 非 `popTst` 相位的编码与 `enc9` 逐字（`rfl`）。 -/
theorem enc10_off_popTst (n : ℕ) (s : K9) (p : Ph9) (hp : p ≠ .popTst) :
    enc10 n s p = enc9 n s p := by
  cases p with
  | popTst => exact absurd rfl hp
  | p7 p => rfl
  | depthIncGo => rfl
  | mergeGo => rfl

/-! ## §3 `delta10` / `realTM10`：只改 `back` 一臂 -/

/-- δ：`back` 把读到的符**原样写回**（`g`）、`Dir.left`，落 `popTst`；
其余逐字 `delta9`。 -/
def delta10 (q : Fin 76) (g : Alph) : Fin 76 × Alph × Dir :=
  match phOf9 q with
  | .p7 .back => (sPopTst (carryOf9 q), g, Dir.left)
  | _ => delta9 q g

/-- **真机器 `realTM10`**：状态/字母表/起停与 `realTM9` 同，只换 `δ`。 -/
def realTM10 : TM (Fin 76) Alph := { realTM9 with δ := delta10 }

theorem realTM10_start : realTM10.start = realTM9.start := rfl
theorem realTM10_accept : realTM10.accept = realTM9.accept := rfl
theorem realTM10_reject : realTM10.reject = realTM9.reject := rfl
theorem realTM10_blank : realTM10.blank = realTM9.blank := rfl

/-- 空白符没动：`realTM9.blank = blankA`。 -/
theorem realTM9_blank_eq : realTM9.blank = blankA := rfl
theorem realTM10_inp (b : Bool) : realTM10.inp b = realTM9.inp b := rfl

/-- 状态数没变（19 相 × 4 = 76）；本卡**零新相**。 -/
def newPhasesAdded : ℕ := 0
theorem stateCount_unchanged : phaseList9.length = 19 := phaseList9_length
theorem new_phases_zero : newPhasesAdded = 0 := rfl
theorem machineStates10 : Fintype.card (Fin 76) = 76 := Fintype.card_fin 76

/-- 非停机（`accept`/`reject` 与 `realTM9` 同）。 -/
theorem not_halted10 {p : Ph9} (hp : p ≠ .p7 .halt) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM10.halted (⟨st9 p c, l, a, r⟩ : Cfg (Fin 76) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st9_inj (show st9 p c = st9 (.p7 .halt) .z1 from hh)).1
  · exact hp (st9_inj (show st9 p c = st9 (.p7 .halt) .z0 from hh)).1

/-! ## §4 δ 的两支：改的那臂 / 没改的臂 -/

/-- **`back` 一臂**：写回 `g`、左移一格、落 `popTst`（进位原样进状态字）。 -/
theorem delta10_back (c : SG) (g : Alph) :
    delta10 (sBack c) g = (sPopTst c, g, Dir.left) := by
  simp [delta10, sBack, phOf9_st, carryOf9_st]

/-- `realTM9` 的 `back` 一臂：恒等死相（`(q, g, .stay)`）——改前对照。 -/
theorem delta9_back_stay (c : SG) (g : Alph) :
    delta9 (sBack c) g = (sBack c, g, Dir.stay) := by
  have h := SavitchEdgeClose.agree_off_new .back c g
    (by decide) (by decide) (by decide)
  rw [h]
  show lift9 (delta8 (st7 .back c) g) = (liftQ9 (st7 .back c), g, Dir.stay)
  simp [lift9, delta8, SavitchRealTQBF2.delta, phOf7_st]

/-- **改的臂真改了**：同一状态同一符号，落点/方向都不同（`67 ≠ 31`）。 -/
theorem back_arm_changed (c : SG) (g : Alph) :
    delta10 (sBack c) g ≠ delta9 (sBack c) g := by
  rw [delta10_back, delta9_back_stay]
  intro h
  have h1 := congrArg (fun t : Fin 76 × Alph × Dir => t.1) h
  have h2 := congrArg (fun t : Fin 76 × Alph × Dir => t.2.2) h
  simp only at h1 h2
  exact absurd (st9_inj h1).1 (by decide)

/-- **`agree_off_new`**：`Ph7` 全体相位里，除 `back` 之外与 `delta9` 逐字相同。 -/
theorem agree_off_new (p : Ph7) (hp : p ≠ .back) (c : SG) (g : Alph) :
    delta10 (st9 (.p7 p) c) g = delta9 (st9 (.p7 p) c) g := by
  cases p <;> simp_all [delta10, phOf9_st]

/-- 三个 A47 新相（`popTst` / `depthIncGo` / `mergeGo`）同样逐字不变。 -/
theorem agree_new_phases (c : SG) (g : Alph) :
    delta10 (st9 .popTst c) g = delta9 (st9 .popTst c) g ∧
    delta10 (st9 .depthIncGo c) g = delta9 (st9 .depthIncGo c) g ∧
    delta10 (st9 .mergeGo c) g = delta9 (st9 .mergeGo c) g := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [delta10, phOf9_st]

/-- **覆盖汇总**：`Ph9` 的任一相位上，δ 差异只可能落在 `back` 块。 -/
theorem delta10_agrees_off_back (p : Ph9) (hp : p ≠ .p7 .back) (c : SG) (g : Alph) :
    delta10 (st9 p c) g = delta9 (st9 p c) g := by
  cases p with
  | p7 p =>
      cases p with
      | back => exact absurd rfl hp
      | _ => exact agree_off_new _ (by decide) c g
  | popTst => exact (agree_new_phases c g).1
  | depthIncGo => exact (agree_new_phases c g).2.1
  | mergeGo => exact (agree_new_phases c g).2.2

/-! ## §5 这条边：1 真 δ 步 -/

/-- **物理单步**：头在进位格（`symOf c`）、左带 `stk`、右带 `scr`；
一步后头落**栈顶格**，进位格（写回的 `symOf c`）进右带。 -/
theorem step_back_popTst10 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM10.step
        (⟨sBack c, stk.map symOf, symOf c, scr.map symOf⟩ : Cfg (Fin 76) Alph)
      = ⟨sPopTst c, stk.tail.map symOf, headSym stk,
         symOf c :: scr.map symOf⟩ := by
  have hlt := not_halted10 (p := .p7 .back) (by decide) c (stk.map symOf)
    (symOf c) (scr.map symOf)
  have hδ : delta10 (sBack c) (symOf c) = (sPopTst c, symOf c, Dir.left) :=
    delta10_back c (symOf c)
  have hstep : realTM10.step
      (⟨sBack c, stk.map symOf, symOf c, scr.map symOf⟩ : Cfg (Fin 76) Alph)
      = realTM10.move (sPopTst c) (stk.map symOf) (symOf c) (scr.map symOf) Dir.left := by
    simp only [TM.step, hlt, ite_false]
    simp [realTM10, hδ]
  rw [hstep]
  cases stk with
  | nil => simp [TM.move, headSym_nil, realTM10_blank, realTM9_blank_eq]
  | cons a t => simp [TM.move, headSym_cons]

/-- **`edge_back_popTst`**：`back` 口一步到 `popTst` 口（`enc10` 口径，逐字相等）。 -/
theorem edge_back_popTst (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM10.step (enc10 n ⟨c, stk, scr⟩ (.p7 .back)) = enc10 n ⟨c, stk, scr⟩ .popTst := by
  rw [enc10_back_shape, enc10_popTst_shape]
  exact step_back_popTst10 n c stk scr

/-- `run 1` 版（与 `edge_back_popTst` 同一件事，口径更直）。 -/
theorem run_back_popTst (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM10.run 1 (enc10 n ⟨c, stk, scr⟩ (.p7 .back))
      = enc10 n ⟨c, stk, scr⟩ .popTst :=
  edge_back_popTst n c stk scr

/-- **空栈也落对**：左带空 → 左移落空白格（`headSym [] = blankA`），仍是 `popTst` 口。 -/
theorem edge_back_popTst_nil (n : ℕ) (c : SG) (scr : List SG) :
    realTM10.step (enc10 n ⟨c, [], scr⟩ (.p7 .back)) = enc10 n ⟨c, [], scr⟩ .popTst :=
  edge_back_popTst n c [] scr

/-- 落点不空转：`popTst` 口不是停机口（真能继续读下一格）。 -/
theorem edge_back_popTst_not_halted (n : ℕ) (c : SG) (stk scr : List SG) :
    ¬ realTM10.halted (realTM10.run 1 (enc10 n ⟨c, stk, scr⟩ (.p7 .back))) := by
  rw [run_back_popTst]
  exact not_halted10 (p := .popTst) (by decide) _ _ _ _

/-! ## §6 相数 / 步数（具体数 + 对比 `2W+3`） -/

/-- 本边用几**相**：1（不新增相位，`popTst` 本来就在 19 相里）。 -/
def backPopTstPhases : ℕ := 1

/-- 本边用几**步**：1（真 δ 单步）。 -/
def backPopTstSteps : ℕ := 1

theorem steps_eq_phases : backPopTstSteps = backPopTstPhases := rfl

/-- 对照口径：`backOpen → readParent` 的走格步数 = `2W+3`（L10d 的 `readParentSteps`）。 -/
def walkSteps (n : ℕ) : ℕ := 2 * W n + 3

/-- w=4（n=4，`W 4 = 4`）→ `2*4+3 = 11`。 -/
theorem walk_steps_w4 : walkSteps 4 = 11 := by
  unfold walkSteps W
  decide

/-- w=5（n=8，`W 8 = 5`）→ `2*5+3 = 13`。 -/
theorem walk_steps_w5 : walkSteps 8 = 13 := by
  unfold walkSteps W
  decide

/-- **`≠` 证据 1**：本边 1 相 vs 走格边的 11 步、13 步。 -/
theorem phases_ne_walk :
    backPopTstSteps ≠ walkSteps 4 ∧ backPopTstSteps ≠ walkSteps 8 := by
  rw [walk_steps_w4, walk_steps_w5]
  constructor <;> decide

/-- 对任意 `n`：本边步数严格小于走格边的 `2W+3` 步（`1 < 2*W n + 3`）。 -/
theorem steps_lt_walk (n : ℕ) : backPopTstSteps < walkSteps n := by
  unfold backPopTstSteps walkSteps W
  have := Nat.zero_le (Nat.log2 n)
  omega

/-- **具体对比数字**（字面）：`(本边相数, 本边步数, 走格步数 w4, 走格步数 w5) = (1,1,11,13)`。 -/
theorem cmp_table :
    (backPopTstPhases, backPopTstSteps, walkSteps 4, walkSteps 8) = (1, 1, 11, 13) := by
  rw [walk_steps_w4, walk_steps_w5]
  rfl

/-! ## §7 代价：落点口多一格（诚实登记，非逐字相等） -/

/-- 右带长度 +1：`(symOf c :: r).length = r.length + 1`。 -/
theorem right_len_shift (c : SG) (r : List Alph) :
    (symOf c :: r).length = r.length + 1 := by simp

/-- **`≠` 证据 2**：`enc10` 的 `popTst` 口与 `enc9` **不是**同一个构型（右带差一格）。 -/
theorem enc10_popTst_ne_enc9 (n : ℕ) (s : K9) :
    enc10 n s .popTst ≠ enc9 n s .popTst := by
  rw [enc10_popTst_shape, enc9_popTst_shape]
  intro h
  have hlen := congrArg (fun cfg : Cfg (Fin 76) Alph => cfg.right.length) h
  simp at hlen

/-- 空草稿也看得到那一格：`[symOf z1].length = 1 ≠ 0`。 -/
theorem shifted_scratch_nonempty :
    (symOf SG.z1 :: ([] : List Alph)).length = 1 ∧ ([] : List Alph).length = 0 := by
  decide

/-! ## §8 数值自检（w=4/k=5 与 w=5/k=13 两条链各跑一次） -/

#eval backPopTstPhases
#eval backPopTstSteps
#eval walkSteps 4
#eval walkSteps 8
#eval phaseList9.length
#eval Fintype.card (Fin 76)

-- w = 4（n = 4，W 4 = 4），k = 5：栈 = [z1, z0, md]，草稿 = [z0, md, z1]
#eval decide (realTM10.run 1
        (enc10 4 ⟨SG.z1, [SG.z0, SG.md], [SG.z0]⟩ (.p7 .back))
      = enc10 4 ⟨SG.z1, [SG.z0, SG.md], [SG.z0]⟩ .popTst)
#eval (realTM10.run 1
        (enc10 4 ⟨SG.z1, [SG.z0, SG.md], [SG.z0]⟩ (.p7 .back))).head.val
#eval decide ((realTM10.run 1
        (enc10 4 ⟨SG.z1, [SG.z0, SG.md], [SG.z0]⟩ (.p7 .back))).head
      = (enc10 4 ⟨SG.z1, [SG.z0, SG.md], [SG.z0]⟩ .popTst).head)
#eval (realTM10.run 1
        (enc10 4 ⟨SG.z1, [SG.z0, SG.md], [SG.z0]⟩ (.p7 .back))).state.val

-- w = 5（n = 8，W 8 = 5），k = 13：栈 = [z0, z1, z1]，草稿 = [z1, z0]
#eval decide (realTM10.run 1
        (enc10 8 ⟨SG.z0, [SG.z1, SG.z1], [SG.z1]⟩ (.p7 .back))
      = enc10 8 ⟨SG.z0, [SG.z1, SG.z1], [SG.z1]⟩ .popTst)
#eval (realTM10.run 1
        (enc10 8 ⟨SG.z0, [SG.z1, SG.z1], [SG.z1]⟩ (.p7 .back))).head.val
#eval decide ((realTM10.run 1
        (enc10 8 ⟨SG.z0, [SG.z1, SG.z1], [SG.z1]⟩ (.p7 .back))).head
      = (enc10 8 ⟨SG.z0, [SG.z1, SG.z1], [SG.z1]⟩ .popTst).head)
#eval (realTM10.run 1
        (enc10 8 ⟨SG.z0, [SG.z1, SG.z1], [SG.z1]⟩ (.p7 .back))).state.val

-- 空栈：头落空白（`4`），仍是 popTst 口
#eval decide (realTM10.run 1 (enc10 4 ⟨SG.z1, [], [SG.z0]⟩ (.p7 .back))
      = enc10 4 ⟨SG.z1, [], [SG.z0]⟩ .popTst)
#eval (realTM10.run 1 (enc10 4 ⟨SG.z1, [], [SG.z0]⟩ (.p7 .back))).head.val

-- 对照：同一位置跑 `realTM9`（旧机）仍是恒等死相（状态字不变 = 31）
#eval (realTM9.run 1 (enc9 4 ⟨SG.z1, [SG.z0, SG.md], [SG.z0]⟩ (.p7 .back))).state.val

example (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM10.step (enc10 n ⟨c, stk, scr⟩ (.p7 .back)) = enc10 n ⟨c, stk, scr⟩ .popTst :=
  edge_back_popTst n c stk scr
example : backPopTstPhases = 1 := rfl
example : backPopTstPhases ≠ walkSteps 4 := by rw [walk_steps_w4]; decide

/-! ## §9 公理自检 -/

#print axioms state_vals
#print axioms back_ne_popTst
#print axioms enc10_off_popTst
#print axioms not_halted10
#print axioms delta10_back
#print axioms delta9_back_stay
#print axioms back_arm_changed
#print axioms agree_off_new
#print axioms agree_new_phases
#print axioms delta10_agrees_off_back
#print axioms step_back_popTst10
#print axioms edge_back_popTst
#print axioms run_back_popTst
#print axioms edge_back_popTst_not_halted
#print axioms steps_lt_walk
#print axioms cmp_table
#print axioms enc10_popTst_ne_enc9
#print axioms right_len_shift

end SavitchBackPopTst
end PvsNP
