/-
# L7eg · 补拒绝路径：`realTM4` 真有假实例（不是恒接受）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 病根落在哪一层（诚实定位）

`realTM3`（`SavitchDecidePhases.lean`）`init/test` 的 δ 是：「`init` 扫带面、读到空白就
`st2 .test .bl`」（**进位符被强制清零写成 `.bl`**），`test` 头格非 `md` 就 `.halt .z1`。
输入编码（`inp true = z1`、`inp false = z0`）里没有 `md`，所以 `init` 扫完必落空白，
`test` 见空白必接受 ⇒ `realTM3` 全真无假（`SavitchEndToEnd.realTM3_always_accepts`）。

**问题不在编码层**（`z0/z1` 完全可区分），**在相位层**：`init` 到 `.test` 的那一步把
「最后读到的符号」丢掉了（进位符归 `.bl`）。于是 `test` 手上没有任何可判的依据。

## 本卡做法：`realTM4` 保留进位、`test` 按进位分真/假两支

`realTM4` 状态空间**同 `Fin 36`**（9 相位 × 4 进位符，字面写死、不随 `n` 变），只改两处 δ：

1. `init` 读到空白：**进位符原样带进 `.test`**（`st2 .test (carryOf2 q)`），不再清零；
2. `test`：读**头格**（`md` ⇒ `.descend`，保留对半切入口）**且读进位符**
   （`z0` ⇒ `.halt .z0` 拒绝；否则 `.halt .z1` 接受）。

于是单符号输入 `[false]`（进位 = `z0`）落 **`.halt .z0`（拒绝）**，
单符号输入 `[true]`（进位 = `z1`）落 **`.halt .z1`（接受）**——一真一假，用的是本体机器。

验收：`not_always_accepts`（用 `realTM4` 本体跑出 `z0`）、`accepts_true_case`（跑出 `z1`）。
-/

import PvsNP.SavitchDecidePhases

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchReject

open SavitchStackTM SavitchRealTM SavitchRealTMPop SavitchDecidePhases

/-! ## §1 `realTM4`：`init` 保留进位、`test` 按进位分真/假 -/

/-- δ：`init` 扫带面、读到空白把**当前进位符**带进 `.test`（不清零）；
`test` 头格 `md` ⇒ `.descend`，否则按**进位符**：`z0` ⇒ `.halt .z0`，其余 ⇒ `.halt .z1`。
其余相位（`push*/pop*/back/halt`）沿用恒等（本卡不动，见文件头「诚实定位」）。 -/
def delta4 (q : Fin 36) (g : Alph) : Fin 36 × Alph × Dir :=
  match phOf2 q with
  | .init =>
      if g = blankA then (st2 .test (carryOf2 q), g, .stay)
      else (st2 .init (sgOf g), g, .right)
  | .test =>
      if g = symOf SG.md then (st2 .descend (carryOf2 q), g, .stay)
      else if carryOf2 q = SG.z0 then (st2 .halt SG.z0, g, .stay)
      else (st2 .halt SG.z1, g, .stay)
  | .descend => (st2 .test (sgOf g), g, .left)
  | _ => (q, g, .stay)

/-- **真机器 `realTM4`**：`Fin 36` 状态、`Fin 5` 字母表（与 `realTM3` 同状态空间）。 -/
def realTM4 : TM (Fin 36) Alph where
  start := st2 .init .bl
  accept := st2 .halt SG.z1
  reject := st2 .halt SG.z0
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta4

/-- 状态数就是字面 `36`（9 相位 × 4 进位符，`δ` 内容无关）。 -/
theorem state_count4 : Fintype.card (Fin 36) = 36 := Fintype.card_fin 36

/-- 状态数写成 `n` 的函数也是常数 36（不随 `n` 变）。 -/
def stateCount4 (_n : ℕ) : ℕ := 36
theorem stateCount4_eq (n : ℕ) : stateCount4 n = 36 := rfl
theorem stateCount4_indep (n m : ℕ) : stateCount4 n = stateCount4 m := rfl

/-- 接受态 / 拒绝态逐字（同 `realTM3`）。 -/
theorem accept4 : realTM4.accept = st2 .halt SG.z1 := rfl
theorem reject4 : realTM4.reject = st2 .halt SG.z0 := rfl

/-- 非 `halt` 相位绝不落在停机态（`st2` 单射）。 -/
theorem not_halted_of_ph {p : Ph2} (hp : p ≠ .halt)
    (c : SG) (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM4.halted ⟨st2 p c, l, a, r⟩ := by
  intro hh
  rcases hh with hh | hh
  · have h' : st2 p c = st2 .halt SG.z1 := hh
    exact hp (st2_inj h').1
  · have h' : st2 p c = st2 .halt SG.z0 := hh
    exact hp (st2_inj h').1

/-! ## §2 `init`：扫带面，落 `.test` 并保留进位 -/

/-- 输入符号非空白（`inp b` 是 `z0`/`z1` 的编码）。 -/
theorem inp_ne_blank (b : Bool) : realTM4.inp b ≠ blankA := by
  cases b <;> decide

/-- `init` 读空白：写回、`stay`、转 `.test`，**进位符原样带过去**（不是 `.bl`）。 -/
theorem init_step_blank (c : SG) (l r : List Alph) :
    realTM4.step ⟨st2 .init c, l, blankA, r⟩ = ⟨st2 .test c, l, blankA, r⟩ := by
  have hlt := not_halted_of_ph (p := .init) (by decide) c l blankA r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM4, delta4, phOf2_st, carryOf2_st, TM.move]

/-- `init` 读非空白且右带空：写回、`right`，进位符 := 读到的符号，仍 `.init`。 -/
theorem init_step_nonblank_nil (c : SG) (l : List Alph) (a : Alph) (ha : a ≠ blankA) :
    realTM4.step ⟨st2 .init c, l, a, []⟩
      = ⟨st2 .init (sgOf a), a :: l, blankA, []⟩ := by
  have hlt := not_halted_of_ph (p := .init) (by decide) c l a []
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM4, delta4, phOf2_st, TM.move, ha]

/-- `init` 读非空白且右带有：写回、`right`，进位符 := 读到的符号，仍 `.init`。 -/
theorem init_step_nonblank_cons (c : SG) (l : List Alph) (a : Alph) (ha : a ≠ blankA)
    (b : Alph) (r' : List Alph) :
    realTM4.step ⟨st2 .init c, l, a, b :: r'⟩
      = ⟨st2 .init (sgOf a), a :: l, b, r'⟩ := by
  have hlt := not_halted_of_ph (p := .init) (by decide) c l a (b :: r')
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM4, delta4, phOf2_st, TM.move, ha]

/-! ## §3 `test`：读头格（`md` ⇒ 切）+ 读进位符（`z0` ⇒ 拒绝 / 其余 ⇒ 接受） -/

/-- **`test` 非平凡支**：头格 = `md` ⇒ `.descend`（保留对半切入口），写回、`stay`。 -/
theorem test_step_md (c : SG) (l r : List Alph) :
    realTM4.step ⟨st2 .test c, l, symOf SG.md, r⟩
      = ⟨st2 .descend c, l, symOf SG.md, r⟩ := by
  have hlt := not_halted_of_ph (p := .test) (by decide) c l (symOf SG.md) r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM4, delta4, phOf2_st, carryOf2_st, TM.move]

/-- **`test` 拒绝支（真分支之一）**：头格 ≠ `md` 且进位符 = `z0` ⇒ `.halt .z0`（拒绝）。 -/
theorem test_step_reject (l : List Alph) (g : Alph) (r : List Alph)
    (hg : g ≠ symOf SG.md) :
    realTM4.step ⟨st2 .test SG.z0, l, g, r⟩ = ⟨st2 .halt SG.z0, l, g, r⟩ := by
  have hlt := not_halted_of_ph (p := .test) (by decide) SG.z0 l g r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM4, delta4, phOf2_st, carryOf2_st, TM.move, hg]

/-- **`test` 接受支（真分支之二）**：头格 ≠ `md` 且进位符 = `z1` ⇒ `.halt .z1`（接受）。 -/
theorem test_step_accept (l : List Alph) (g : Alph) (r : List Alph)
    (hg : g ≠ symOf SG.md) :
    realTM4.step ⟨st2 .test SG.z1, l, g, r⟩ = ⟨st2 .halt SG.z1, l, g, r⟩ := by
  have hlt := not_halted_of_ph (p := .test) (by decide) SG.z1 l g r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM4, delta4, phOf2_st, carryOf2_st, TM.move, hg]

/-- **拒绝分支见证**：同一 `test` 相位、同一头格内容、同一左/右带，只改**进位符**
（`z0` vs `z1`），落点分别是 `.halt .z0` 与 `.halt .z1`（不同停机态）。这不是恒等相位。 -/
theorem reject_branch_ne (l : List Alph) (g : Alph) (r : List Alph)
    (hg : g ≠ symOf SG.md) :
    (realTM4.step ⟨st2 .test SG.z0, l, g, r⟩).state
      ≠ (realTM4.step ⟨st2 .test SG.z1, l, g, r⟩).state := by
  rw [test_step_reject l g r hg, test_step_accept l g r hg]
  intro h
  exact absurd (st2_inj h).2 (by decide)

/-! ## §4 单符号输入：`init` 两步到 `.test`，进位符 = 输入符号 -/

/-- `sgOf (inp false)` = `z0`。 -/
theorem sgOf_inp_false : sgOf (realTM4.inp false) = SG.z0 := by
  simp [realTM4, sgOf_symOf]

/-- `sgOf (inp true)` = `z1`。 -/
theorem sgOf_inp_true : sgOf (realTM4.inp true) = SG.z1 := by
  simp [realTM4, sgOf_symOf]

/-- **两次单步**：从 `init [b]` 走 2 步到 `.test`，进位符 = `sgOf (inp b)`（即 `inp b` 的位）。 -/
theorem run_two_singleton (b : Bool) :
    realTM4.run 2 (realTM4.init [b])
      = ⟨st2 .test (sgOf (realTM4.inp b)), [realTM4.inp b], blankA, []⟩ := by
  have hb : realTM4.inp b ≠ blankA := inp_ne_blank b
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  simp only [TM.run]
  rw [show realTM4.init [b] = ⟨st2 .init SG.bl, [], realTM4.inp b, []⟩ from rfl]
  rw [init_step_nonblank_nil SG.bl [] (realTM4.inp b) hb]
  rw [init_step_blank (sgOf (realTM4.inp b)) [realTM4.inp b] []]

/-! ## §5 端到端：两个实例一真一假（本体机器 `realTM4`） -/

/-- 输入 `[false]`：3 步掉进 `.halt .z0`（拒绝），出口构型逐字。 -/
theorem run_false :
    realTM4.run 3 (realTM4.init [false])
      = ⟨st2 .halt SG.z0, [realTM4.inp false], blankA, []⟩ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add]
  show realTM4.step (realTM4.run 2 (realTM4.init [false])) = _
  rw [run_two_singleton false, sgOf_inp_false]
  rw [test_step_reject [realTM4.inp false] blankA [] blank_ne_md]

/-- 输入 `[true]`：3 步掉进 `.halt .z1`（接受），出口构型逐字。 -/
theorem run_true :
    realTM4.run 3 (realTM4.init [true])
      = ⟨st2 .halt SG.z1, [realTM4.inp true], blankA, []⟩ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add]
  show realTM4.step (realTM4.run 2 (realTM4.init [true])) = _
  rw [run_two_singleton true, sgOf_inp_true]
  rw [test_step_accept [realTM4.inp true] blankA [] blank_ne_md]

/-- **`not_always_accepts`（唯一验收）**：`realTM4` 本体在输入 `[false]` 上跑 3 步，
落在**拒绝态** `realTM4.reject = st2 .halt .z0`——不是恒接受，真有假实例。 -/
theorem not_always_accepts :
    (realTM4.run 3 (realTM4.init [false])).state = realTM4.reject := by
  rw [run_false]; rfl

/-- **`accepts_true_case`**：`realTM4` 本体在输入 `[true]` 上跑 3 步，落在接受态 `z1`。 -/
theorem accepts_true_case :
    (realTM4.run 3 (realTM4.init [true])).state = realTM4.accept := by
  rw [run_true]; rfl

/-- 单一判据（两实例合一）：3 步后的状态 = 输入真值对应的接受/拒绝态。 -/
theorem decides_singleton (b : Bool) :
    (realTM4.run 3 (realTM4.init [b])).state =
      (if b then realTM4.accept else realTM4.reject) := by
  cases b
  · rw [not_always_accepts]; rfl
  · rw [accepts_true_case]; rfl

/-! ## §6 `#eval` 证据（两个实例） -/

#eval (realTM4.run 3 (realTM4.init [false])).state
#eval (realTM4.run 3 (realTM4.init [true])).state
#eval (realTM4.run 3 (realTM4.init [false])).state == realTM4.reject
#eval (realTM4.run 3 (realTM4.init [true])).state == realTM4.accept
#eval realTM4.reject
#eval realTM4.accept

/-! ## §7 公理自检 -/

#print axioms init_step_blank
#print axioms test_step_md
#print axioms test_step_reject
#print axioms test_step_accept
#print axioms reject_branch_ne
#print axioms run_two_singleton
#print axioms run_false
#print axioms run_true
#print axioms not_always_accepts
#print axioms accepts_true_case
#print axioms decides_singleton

end SavitchReject
end PvsNP
