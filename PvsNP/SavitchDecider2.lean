/-
# L7eh · 用 `realTM4` 重填 `SpaceDecider`，本体判两个实例

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 做了什么

1. `savitch36' = ⟨36, 5, realTM4, d = 15⟩`：把 `SavitchDecider.savitch36` 里的
   `realTM2` 换成 `realTM4`（`SavitchReject`，`Fin 36` 本体，真有拒绝路径）。
   **`d` 仍是 15**：状态数仍是字面 `36`（`stateCount4`），§2 的算术依据不变（§1）。
2. `decider_ok'`：重证「接受 ⇔ 停在 `st2 .halt .z1`」（进位符 = 1）——通用定理
   `acceptsInSpace_true_iff` 直接套 `realTM4`。
3. **`decider_rejects`（验收）**：`acceptsInSpace realTM4 [false] 15 = false`。
   用 `space_false_le`（空间 ≤ 15）+ `TM.runInSpace_eq_run` + `run_stable` 把
   `runInSpace` 钉到 `some (run 3 ...) = some ⟨halt z0, ...⟩`，再 `decide` 出假。
4. 两实例端到端（本体）：`[true,true]` 接受、`[true,false]` 拒绝，出口进位符一真一假。
   ⚠️ 诚实标注：`realTM4` 的 `init` 只保留**最后读到的符号**，所以这**不是合取**——
   `[false,true]` 也接受。缺的相位见 §5（`pairRead` / 累积相位）。
-/

import PvsNP.SavitchDecider
import PvsNP.SavitchReject

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDecider2

open SavitchStackTM SavitchRealTM SavitchRealTMPop
open SavitchReject SavitchDecider

/-! ## §1 实例：把 `realTM2` 换成 `realTM4`，`d` 仍 15 -/

/-- **接线实例**：`Fin 36` 本体机器 `realTM4` 塞进 `SpaceDecider`，`d = 15` 不变。 -/
def savitch36' : SpaceDecider where
  k := 36
  m := 5
  M := realTM4
  d := 15

@[simp] theorem savitch36'_k : savitch36'.k = 36 := rfl
@[simp] theorem savitch36'_m : savitch36'.m = 5 := rfl
@[simp] theorem savitch36'_d : savitch36'.d = 15 := rfl
/-- 机器字段就是 `realTM4` 本体，逐字（不是另造的玩具机）。 -/
theorem savitch36'_M : savitch36'.M = realTM4 := rfl

/-- `d` 不需要改：状态数与 `realTM3/realTM2` 同为字面 `36`，故 `d = 15` 的算术依据不破。 -/
theorem d_unchanged : savitch36'.d = 15 ∧ stateCount4 0 = savitch36'.k := by
  refine ⟨rfl, ?_⟩
  simp [SavitchReject.stateCount4, savitch36']

/-- `k` 仍是 `Fin 36` 的基数。 -/
theorem k_eq_card' : savitch36'.k = Fintype.card (Fin 36) := by simp [savitch36']

/-- `m` 仍是 `Alph = Fin 5` 的基数。 -/
theorem m_eq_card' : savitch36'.m = Fintype.card Alph := by simp [savitch36', Alph]

/-! ## §2 `decider_ok'`：接受 ⇔ 停在 `st2 .halt .z1`（进位符 = 1） -/

/-- **`decider_ok'`**：`savitch36'` 说「接受」⇔ 跑完停在 `st2 .halt .z1`；
`z0`（= 0）是拒绝。与 `SavitchDecider.decider_ok` 同口径，机器换成 `realTM4`。 -/
theorem decider_ok' (x : List Bool) (S : ℕ) :
    acceptsInSpace savitch36'.M x S = true ↔
      ∃ c : Cfg (Fin 36) Alph,
        realTM4.runInSpace S (configCount 36 5 S) (realTM4.init x) = some c ∧
          ∃ b : SG, c.state = st2 .halt b ∧ b = SG.z1 := by
  show acceptsInSpace realTM4 x S = true ↔ _
  rw [acceptsInSpace_true_iff]
  constructor
  · rintro ⟨c, hc, hacc⟩
    exact ⟨c, hc, SG.z1, by rw [hacc, accept4], rfl⟩
  · rintro ⟨c, hc, b, hb, hz⟩
    subst hz
    exact ⟨c, hc, hb.trans accept4.symm⟩

/-- 通用：`runInSpace` 返回 `some c` 且 `c.state ≠ accept` ⇒ `acceptsInSpaceBound = false`。 -/
theorem acceptsInSpaceBound_false_of {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (S tmax : ℕ) (c : Cfg (Fin k) (Fin m))
    (hr : M.runInSpace S tmax (M.init x) = some c) (hne : c.state ≠ M.accept) :
    M.acceptsInSpaceBound x S tmax = false := by
  unfold TM.acceptsInSpaceBound
  rw [hr]
  show decide (c.state = M.accept) = false
  simp [hne]

/-- 通用：`runInSpace` 返回 `some c` 且 `c.state = accept` ⇒ `acceptsInSpaceBound = true`。 -/
theorem acceptsInSpaceBound_true_of {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (S tmax : ℕ) (c : Cfg (Fin k) (Fin m))
    (hr : M.runInSpace S tmax (M.init x) = some c) (hacc : c.state = M.accept) :
    M.acceptsInSpaceBound x S tmax = true := by
  unfold TM.acceptsInSpaceBound
  rw [hr]
  show decide (c.state = M.accept) = true
  simp [hacc]

/-! ## §3 `[false]`：3 步停机、全程空间 ≤ 15、`runInSpace` 钉到拒绝态 -/

/-- `[false]` 在 3 步内停机（停在 `z0` = 拒绝态）。 -/
theorem halts3_false : realTM4.haltsWithin [false] 3 := by
  show realTM4.halted (realTM4.run 3 (realTM4.init [false]))
  rw [run_false]
  exact Or.inr reject4.symm

/-- `[true]` 在 3 步内停机（停在 `z1` = 接受态）。 -/
theorem halts3_true : realTM4.haltsWithin [true] 3 := by
  show realTM4.halted (realTM4.run 3 (realTM4.init [true]))
  rw [run_true]
  exact Or.inl accept4.symm

/-- `[false]` 全程带面 ≤ 15：3 步前用 `space_run_init_le`（≤ |x|+1+i ≤ 5），
3 步后已停机、构型冻结（`run_stable`），空间恰为 2。 -/
theorem space_false_le (i : ℕ) : (realTM4.run i (realTM4.init [false])).space ≤ 15 := by
  rcases Nat.lt_or_ge i 3 with h | h
  · have h1 := space_run_init_le realTM4 [false] i
    simp only [List.length_cons, List.length_nil] at h1
    omega
  · rw [TM.run_stable realTM4 halts3_false h, run_false]
    simp only [Cfg.space, List.length_cons, List.length_nil]
    omega

/-- `[true]` 全程带面 ≤ 15（同上）。 -/
theorem space_true_le (i : ℕ) : (realTM4.run i (realTM4.init [true])).space ≤ 15 := by
  rcases Nat.lt_or_ge i 3 with h | h
  · have h1 := space_run_init_le realTM4 [true] i
    simp only [List.length_cons, List.length_nil] at h1
    omega
  · rw [TM.run_stable realTM4 halts3_true h, run_true]
    simp only [Cfg.space, List.length_cons, List.length_nil]
    omega

/-- `runInSpace 15 t [false]` 钉到 `⟨halt z0, ...⟩`（`t ≥ 3`）。 -/
theorem runInSpace_false (t : ℕ) (ht : 3 ≤ t) :
    realTM4.runInSpace 15 t (realTM4.init [false])
      = some ⟨st2 .halt SG.z0, [realTM4.inp false], blankA, []⟩ := by
  rw [TM.runInSpace_eq_run realTM4 15 t (realTM4.init [false]) (fun i _ => space_false_le i)]
  rw [TM.run_stable realTM4 halts3_false ht, run_false]

/-- `runInSpace 15 t [true]` 钉到 `⟨halt z1, ...⟩`（`t ≥ 3`）。 -/
theorem runInSpace_true (t : ℕ) (ht : 3 ≤ t) :
    realTM4.runInSpace 15 t (realTM4.init [true])
      = some ⟨st2 .halt SG.z1, [realTM4.inp true], blankA, []⟩ := by
  rw [TM.runInSpace_eq_run realTM4 15 t (realTM4.init [true]) (fun i _ => space_true_le i)]
  rw [TM.run_stable realTM4 halts3_true ht, run_true]

/-! ## §4 `decider_rejects`（验收）与接受对偶 -/

/-- 停机态 `z0 ≠ z1`：`st2 .halt .z0` 不是接受态。 -/
theorem halt_z0_ne_accept : st2 .halt SG.z0 ≠ realTM4.accept := by
  intro h
  rw [accept4] at h
  exact absurd (st2_inj h).2 (by decide)

/-- **`decider_rejects`（唯一验收）**：`acceptsInSpace` 对具体输入 `[false]` 为假。
3 步停在 `halt z0`，空间 2 ≤ 15 ⇒ `runInSpace` 返回该拒绝构型 ⇒ `decide` 出 `false`。 -/
theorem decider_rejects : acceptsInSpace realTM4 [false] 15 = false := by
  have hcc : 3 ≤ configCount 36 5 15 := by
    unfold configCount
    norm_num
  exact acceptsInSpaceBound_false_of realTM4 [false] 15 (configCount 36 5 15)
    ⟨st2 .halt SG.z0, [realTM4.inp false], blankA, []⟩
    (runInSpace_false (configCount 36 5 15) hcc) halt_z0_ne_accept

/-- 对偶：`[true]` 接受（本体机器真判一真一假）。 -/
theorem decider_accepts : acceptsInSpace realTM4 [true] 15 = true := by
  have hcc : 3 ≤ configCount 36 5 15 := by
    unfold configCount
    norm_num
  exact acceptsInSpaceBound_true_of realTM4 [true] 15 (configCount 36 5 15)
    ⟨st2 .halt SG.z1, [realTM4.inp true], blankA, []⟩
    (runInSpace_true (configCount 36 5 15) hcc) accept4.symm

/-- 接线版本：`savitch36'.M` 上也判出假（与 `decider_rejects` 同，字段逐字）。 -/
theorem decider_rejects' : acceptsInSpace savitch36'.M [false] 15 = false :=
  decider_rejects

/-! ## §5 两符号输入：本体真跑（但只读最后一格，不是合取） -/

/-- `[b1,b2]` 跑 4 步：`init` 右扫两位、进位符 = **最后一位** `sgOf (inp b2)`，
`test` 见空白按进位分 `.halt z0` / `.halt z1`。 -/
theorem run_four_two (b1 b2 : Bool) :
    realTM4.run 4 (realTM4.init [b1, b2]) =
      (match b2 with
       | false => ⟨st2 .halt SG.z0, [realTM4.inp false, realTM4.inp b1], blankA, []⟩
       | true => ⟨st2 .halt SG.z1, [realTM4.inp true, realTM4.inp b1], blankA, []⟩) := by
  have h1 : realTM4.inp b1 ≠ blankA := inp_ne_blank b1
  have h2 : realTM4.inp b2 ≠ blankA := inp_ne_blank b2
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add,
      show (3 : ℕ) = 2 + 1 from rfl, TM.run_add,
      show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  simp only [TM.run]
  rw [show realTM4.init [b1, b2]
        = ⟨st2 .init SG.bl, [], realTM4.inp b1, [realTM4.inp b2]⟩ from rfl]
  rw [init_step_nonblank_cons SG.bl [] (realTM4.inp b1) h1 (realTM4.inp b2) []]
  cases b2 with
  | false =>
      rw [init_step_nonblank_nil (sgOf (realTM4.inp b1)) [realTM4.inp b1] (realTM4.inp false) h2]
      rw [init_step_blank (sgOf (realTM4.inp false)) [realTM4.inp false, realTM4.inp b1] []]
      rw [sgOf_inp_false]
      rw [test_step_reject [realTM4.inp false, realTM4.inp b1] blankA [] SavitchDecidePhases.blank_ne_md]
  | true =>
      rw [init_step_nonblank_nil (sgOf (realTM4.inp b1)) [realTM4.inp b1] (realTM4.inp true) h2]
      rw [init_step_blank (sgOf (realTM4.inp true)) [realTM4.inp true, realTM4.inp b1] []]
      rw [sgOf_inp_true]
      rw [test_step_accept [realTM4.inp true, realTM4.inp b1] blankA [] SavitchDecidePhases.blank_ne_md]

/-- 实例一：`[true,true]` → 接受态 `z1`。 -/
theorem accepts_tt :
    (realTM4.run 4 (realTM4.init [true, true])).state = realTM4.accept := by
  rw [run_four_two true true]
  rfl

/-- 实例二：`[true,false]` → 拒绝态 `z0`。出口与 `[true,true]` 一真一假。 -/
theorem rejects_tf :
    (realTM4.run 4 (realTM4.init [true, false])).state = realTM4.reject := by
  rw [run_four_two true false]
  rfl

/-- ⚠️ 诚实见证：`[false,true]` 也接受 ⇒ 该机读的是**最后一格**，不是合取。 -/
theorem accepts_ft :
    (realTM4.run 4 (realTM4.init [false, true])).state = realTM4.accept := by
  rw [run_four_two false true]
  rfl

/-! ### 缺的相位（第 3 条若要真合取）

`realTM4` 的 `init` 每读一格就覆盖进位符（`init_step_nonblank_*` 里 `sgOf a`），
`test` 只看得见最后一格 ⇒ `[F,T]` 与 `[T,T]` 都接受，判成「末位拷贝」而非 `x∧y`。
真合取需要「两变元读入」相位（记 `pairRead`）：先用一个相位读**第一位**并记在进位符里、
转 `.init` 系相位读**第二位**，再在 `test` 里按「两位 = `z1`」才接受。它可复用
`Ph2` 里现在恒等的 `pushRd/pushWr` 两相，状态空间仍 `Fin 36`、`d = 15` 不变；
本卡不做（按卡「做完 1–2 就交」，本条只指明缺口）。

## §6 自检 -/

#eval (realTM4.run 3 (realTM4.init [false])).state == realTM4.reject
#eval (realTM4.run 3 (realTM4.init [true])).state == realTM4.accept
#eval (realTM4.run 4 (realTM4.init [true, true])).state == realTM4.accept
#eval (realTM4.run 4 (realTM4.init [true, false])).state == realTM4.reject
#eval (realTM4.run 4 (realTM4.init [false, true])).state == realTM4.accept
#eval acceptsInSpace realTM4 [false] 15
#eval acceptsInSpace realTM4 [true] 15

example : savitch36'.k = 36 := rfl
example : savitch36'.m = 5 := rfl
example : savitch36'.d = 15 := rfl
example : (savitch36'.M).accept = st2 .halt SG.z1 := rfl

#print axioms savitch36'_M
#print axioms d_unchanged
#print axioms decider_ok'
#print axioms acceptsInSpaceBound_false_of
#print axioms halts3_false
#print axioms space_false_le
#print axioms runInSpace_false
#print axioms decider_rejects
#print axioms decider_accepts
#print axioms run_four_two
#print axioms accepts_tt
#print axioms rejects_tf
#print axioms accepts_ft

end SavitchDecider2
end PvsNP
