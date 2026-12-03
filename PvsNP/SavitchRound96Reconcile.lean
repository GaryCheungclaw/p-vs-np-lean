/-
# L10e · `SavitchRound96` 与 `SavitchPushExit` 两份并存收口

本文件**只新建**，不改任何已存在文件（`SavitchRound96.lean` / `SavitchPushExit.lean`
原封不动）。零 `sorry` / `admit` / 新 `axiom`；公理只
`propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 问题与交付

两份并存：旧机 `realTM10 : TM (Fin 96)` 的 `pushRd` 读到空白转 `halt`（真死点），
新机 `realTM11 : TM (Fin 100)` 改指 `postPush → test`。下游若误用旧定理，会把
「到不了 `test`」当成真的。本文件把两份的差异**机检钉死**：

1. `delta_agree_except_pushRd_blank`：除「`pushRd` 且读空白」外，逐相
   `delta11 (liftQ q) g = lift3 (delta10 q g)`（24 相全对，`q` 任意 `Fin 96`）。
2. `delta_disagree_pushRd_blank`：正是那一格不一致——旧机下一相 `halt`、
   新机下一相 `postPush`，状态字 **`96+cid` vs `36+cid`**，具体数不同。
3. `old_halt_stuck` / `old_never_test`：旧机上压完帧是**死点**，`test` 永不可达
   （引用 `SavitchRound96.halt_run_stuck` / `round_never_test`，不重证）。
4. `new_reaches_test`：新机 `2·|L|+2` 步真落到 `test`（引用 `push_then_test`），
   并给一条具体 `L` 的数字（`[z1,z0]` → 6 步 → 状态字 `6`）。
5. `downstream_must_use_11`：注释级结论——凡「压完帧去 `test`」的下游必须用
   `realTM11`；用 `realTM10` 得到的是死点。
-/

import PvsNP.SavitchPushExit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchRound96Reconcile

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchPushExit

/-! ## §1 字面工具：`Fin 96` 的状态就是它的规范形 -/

theorem phIdx10_phOfNat10 {n : ℕ} (h : n < 24) : phIdx10 (phOfNat10 n) = n := by
  interval_cases n <;> rfl

theorem carryIdx_carryOfNat {m : ℕ} (h : m < 4) : carryIdx (carryOfNat m) = m := by
  interval_cases m <;> rfl

/-- **规范形**：任意 `q : Fin 96` 都恰是「相位 × 4 + 进位」那个字面值本身。 -/
theorem st10_self (q : Fin 96) : st10 (phOf10 q) (carryOf10 q) = q := by
  refine Fin.ext ?_
  rw [st10_val]
  show phIdx10 (phOf10 q) * 4 + carryIdx (carryOf10 q) = q.val
  unfold phOf10 carryOf10
  rw [phIdx10_phOfNat10 (by have := q.isLt; omega),
    carryIdx_carryOfNat (Nat.mod_lt _ (by decide))]
  have h := Nat.div_add_mod q.val 4
  omega

/-- 抬到 `Fin 100` 不改字面值。 -/
theorem liftQ_val (q : Fin 96) : (liftQ q).val = q.val := rfl

/-- `halt` 抬到 `Fin 100` 后的字面值：`36 + cid`（`phIdx10 .halt = 9`）。 -/
theorem liftQ_halt_val (c : SG) : (liftQ (st10 .halt c)).val = 36 + carryIdx c := by
  show (st10 .halt c).val = 36 + carryIdx c
  simp [st10_val, phIdx10]

/-! ## §2 `delta11` 在 `Ph10` 相位上的两条桥（除 `pushRd`+空白外逐字一致） -/

/-- `delta11` 在**任一** `Ph10` 相位（非 `pushRd`）上都只是 `delta10` 的 `lift3`。 -/
theorem delta11_p10_ne_pushRd (p : Ph10) (hp : p ≠ .pushRd) (c : SG) (g : Alph) :
    delta11 (st11 (.p10 p) c) g = lift3 (delta10 (st10 p c) g) := by
  cases p <;>
    simp_all [delta11, phOf11_st, carryOf11_st, delta10, phOf10_st, carryOf10_st, lift3]

/-- `delta11` 在 `pushRd` 读到**非空白**时也只是 `delta10` 的 `lift3`。 -/
theorem delta11_p10_pushRd (c : SG) (g : Alph) (hg : g ≠ blankA) :
    delta11 (st11 (.p10 .pushRd) c) g = lift3 (delta10 (st10 .pushRd c) g) := by
  have hL : delta11 (st11 (.p10 .pushRd) c) g
      = (st11 (.p10 .pushWr) (sgOf g), g, Dir.stay) := by
    simp [delta11, phOf11_st, carryOf11_st, hg]
  have hR : lift3 (delta10 (st10 .pushRd c) g)
      = (st11 (.p10 .pushWr) (sgOf g), g, Dir.stay) := by
    rw [show delta10 (st10 .pushRd c) g = (st10 .pushWr (sgOf g), g, Dir.stay) from by
      simp [delta10, phOf10_st, carryOf10_st, hg]]
    simp [lift3, st11_lift]
  rw [hL, hR]

/-! ## §3 验收一：除 `pushRd`+空白外逐相一致（24 相全覆盖） -/

/-- **`delta_agree_except_pushRd_blank`**：对任意 `q : Fin 96`、任意 `g : Alph`，
只要不是「`phOf10 q = .pushRd` 且 `g = blankA`」这一格，
就有 `delta11 (liftQ q) g = lift3 (delta10 q g)`（相位/写字/方向逐字相同）。 -/
theorem delta_agree_except_pushRd_blank (q : Fin 96) (g : Alph)
    (h : ¬ (phOf10 q = .pushRd ∧ g = blankA)) :
    delta11 (liftQ q) g = lift3 (delta10 q g) := by
  have hq : q = st10 (phOf10 q) (carryOf10 q) := (st10_self q).symm
  rw [hq, ← st11_lift]
  by_cases hp : phOf10 q = .pushRd
  · have hg : g ≠ blankA := fun hb => h ⟨hp, hb⟩
    rw [hp]
    exact delta11_p10_pushRd _ g hg
  · exact delta11_p10_ne_pushRd (phOf10 q) hp (carryOf10 q) g

/-! ## §4 验收二：正是那一格不一致（状态字 `96+cid` vs `36+cid`） -/

/-- **`delta_disagree_pushRd_blank`**：`pushRd` 读到空白这一格，两份**真的不同**：
- 新机 `delta11` 下一相 `postPush`，状态字 `96 + cid`；
- 旧机 `delta10` 下一相 `halt`，抬到 `Fin 100` 是 `36 + cid`；
- 两个状态字**具体数不同**（差 60），所以旧定理不能当新定理用。 -/
theorem delta_disagree_pushRd_blank (c : SG) :
    delta11 (liftQ (st10 .pushRd c)) blankA = (st11 .postPush c, blankA, Dir.stay)
      ∧ delta10 (st10 .pushRd c) blankA = (st10 .halt c, blankA, Dir.stay)
      ∧ (st11 .postPush c).val = 96 + carryIdx c
      ∧ (liftQ (st10 .halt c)).val = 36 + carryIdx c
      ∧ (st11 .postPush c).val ≠ (liftQ (st10 .halt c)).val := by
  have h11 : delta11 (liftQ (st10 .pushRd c)) blankA
      = (st11 .postPush c, blankA, Dir.stay) := by
    rw [← st11_lift]
    exact delta11_pushRd_blank c
  have h10 : delta10 (st10 .pushRd c) blankA
      = (st10 .halt c, blankA, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  refine ⟨h11, h10, st11_postPush c, liftQ_halt_val c, ?_⟩
  rw [st11_postPush, liftQ_halt_val]
  omega

/-- 下一相也钉死：新机结果相位是 `postPush`，旧机结果相位是 `halt`（不同相）。 -/
theorem delta_disagree_phase (c : SG) :
    phOf11 (delta11 (liftQ (st10 .pushRd c)) blankA).1 = .postPush
      ∧ phOf10 (delta10 (st10 .pushRd c) blankA).1 = .halt := by
  have h11 : delta11 (liftQ (st10 .pushRd c)) blankA
      = (st11 .postPush c, blankA, Dir.stay) := by
    rw [← st11_lift]
    exact delta11_pushRd_blank c
  have h10 : delta10 (st10 .pushRd c) blankA
      = (st10 .halt c, blankA, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  rw [h11, h10]
  exact ⟨phOf11_st .postPush c, phOf10_st .halt c⟩

/-! ## §5 旧机：压完帧是死点，`test` 永不可达（适用范围 = `realTM10`） -/

/-- **`old_halt_stuck`**：旧机 `realTM10` 进 `halt` 后任意步不动（引用不重证）。 -/
theorem old_halt_stuck (c : SG) (l : List Alph) (g : Alph) (r : List Alph) (k : ℕ) :
    realTM10.run k (⟨st10 .halt c, l, g, r⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .halt c, l, g, r⟩ :=
  SavitchRound96.halt_run_stuck c l g r k

/-- **`round_never_test` 的适用范围是 `realTM10`（旧机）**：在旧机上，压完一整段
（`2·|L|+1` 步）之后任意 `k` 步，状态都到不了 `test`。这条**不能**搬到 `realTM11`。 -/
theorem old_never_test (L : List SG) (stk : List SG) (c : SG) (k : ℕ) (c' : SG) :
    (realTM10.run k (realTM10.run (2 * L.length + 1)
        (⟨st10 .pushRd c, stk.map symOf, headSym L, L.tail.map symOf⟩
          : Cfg (Fin 96) Alph))).state ≠ st10 .test c' :=
  SavitchRound96.round_never_test L stk c k c'

/-! ## §6 新机：`2·|L|+2` 步真落到 `test` -/

/-- **`new_reaches_test`**：新机 `realTM11` 从 `pushRd` 入口起 `2·|L|+2` 步
（压相 `2·|L|` + 撞空白 1 + `postPush→test` 1）**落到 `test`**，带面逐字。 -/
theorem new_reaches_test (L : List SG) (stk : List SG) (c : SG) :
    realTM11.run (2 * L.length + 2)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .test) (lastCarry11 c L), (L.reverse ++ stk).map symOf, blankA, []⟩ :=
  push_then_test L stk c

/-- 落到 `test` 后不是停机（`test` 相位 ≠ `halt`，真能往下跑）。 -/
theorem new_test_not_halted (L : List SG) (stk : List SG) (c : SG) :
    ¬ realTM11.halted (realTM11.run (2 * L.length + 2)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)) :=
  push_then_test_not_halted L stk c

/-- 具体数字：`L = [z1, z0]`（`|L| = 2`，共 `2·2+2 = 6` 步）落到 `test`，
进位是最后读到的 `z0`（`carryIdx = 2`），状态字 = `1*4+2 = 6`
（而旧机此处已进 `halt`，字面 `36+2 = 38`）。 -/
example :
    (realTM11.run 6 (⟨st11 (.p10 .pushRd) SG.bl, [], headSym [SG.z1, SG.z0],
        ([SG.z1, SG.z0]).tail.map symOf⟩ : Cfg (Fin 100) Alph)).state.val = 6
    ∧ (liftQ (st10 .halt SG.z0)).val = 38 := by
  refine ⟨?_, ?_⟩
  · decide
  · rw [liftQ_halt_val]
    decide

/-! ## §7 下游口径（注释级结论，不硬造定理） -/

/-- **`downstream_must_use_11`（口径钉死）**：凡是要用到「压完帧 → 去 `test`」
这一行为的下游，**必须**用 `realTM11`：

- 用 `realTM11`：`push_then_test` / `new_reaches_test` 给出 `2·|L|+2` 步真落到
  `test`，且 `new_test_not_halted` 保证非停机（可以继续 `descend`）。
- 用 `realTM10`（旧机）：`pushRd` 空白支直接进 `halt`（`delta_disagree_pushRd_blank`
  显示字面 `36+cid`），而 `halt` 是死点（`old_halt_stuck`），`test` 永不可达
  （`old_never_test` / `SavitchRound96.round_never_test`）。

换句话说：`SavitchRound96` 里的 `round_never_test` 是**否定结论**，只对旧机成立；
任何「压完帧能去 `test`」的正向结论只能挂在 `realTM11` 上，两者不可混用。 -/
theorem downstream_must_use_11 (L : List SG) (stk : List SG) (c : SG) :
    -- 新机到 test（正向）
    (realTM11.run (2 * L.length + 2)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)).state = st11 (.p10 .test) (lastCarry11 c L)
    -- 旧机到不了 test（负向，仅旧机）
    ∧ ∀ k c', (realTM10.run k (realTM10.run (2 * L.length + 1)
        (⟨st10 .pushRd c, stk.map symOf, headSym L, L.tail.map symOf⟩
          : Cfg (Fin 96) Alph))).state ≠ st10 .test c' := by
  refine ⟨?_, fun k c' => old_never_test L stk c k c'⟩
  rw [push_then_test]

/-! ## §8 数值自检 -/

#eval (st11 .postPush SG.bl).val
#eval (liftQ (st10 .halt SG.bl)).val
#eval (realTM11.run 6 (⟨st11 (.p10 .pushRd) SG.bl, [], headSym [SG.z1, SG.z0],
        ([SG.z1, SG.z0]).tail.map symOf⟩ : Cfg (Fin 100) Alph)).state.val

/-! ## §9 公理自检 -/

#print axioms st10_self
#print axioms liftQ_halt_val
#print axioms delta11_p10_ne_pushRd
#print axioms delta11_p10_pushRd
#print axioms delta_agree_except_pushRd_blank
#print axioms delta_disagree_pushRd_blank
#print axioms delta_disagree_phase
#print axioms old_halt_stuck
#print axioms old_never_test
#print axioms new_reaches_test
#print axioms new_test_not_halted
#print axioms downstream_must_use_11

end SavitchRound96Reconcile
end PvsNP
