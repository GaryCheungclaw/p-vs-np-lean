/-
# L11c · 对账：`delta13` 相对 `delta12` 到底丢了几条控制边

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 一句话结论

**`delta13` 相对 `delta12` 丢了 3 条控制边（`test` / `descend` / `postPush`），
共 60 / 540 对 `(q, g)` 不一致；`init` 的 3 符号语义两边一样，是第 4 处、独立的问题。**

## 为什么要对账

`delta13`（`Fin 108`）把 `Ph11` 的相位委托给 `delta11`，而 `delta11` 又把 `Ph10` 相位
委托给 `delta10`；`delta10` 的 `_ => (q, g, .stay)` 把 `.test` / `.descend` 吃成固定点，
`delta11` 的 `postPush` 又是旧口径 `→ test`。`delta12`（`Fin 100`）里这三条是对的。
本文件造一台审计用对照机 `delta13fix`：**只把这三条边按 `delta12` 修好**，
其余逐字照抄 `delta13`，然后机器点数：差异恰好 `3 相 × 4 进位 × 5 字母 = 60`。

-/

import PvsNP.SavitchBackMerge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDeltaReconcile

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge

/-! ## §1 对照机 `delta13fix`（审计用，不是新真机、不叫 `realTM14`）

`delta13` + 三条控制边取 `delta12` 的口径，其余（`back`/`bkShift`/`bkJoin`/全部 `Ph10`
尾部相位）逐字照抄 `delta13`。 -/
def delta13fix (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .p11 (.p10 .test) => lift3_13 (delta12 (st11 (.p10 .test) (carryOf13 q)) g)
  | .p11 (.p10 .descend) => lift3_13 (delta12 (st11 (.p10 .descend) (carryOf13 q)) g)
  | .p11 .postPush => lift3_13 (delta12 (st11 .postPush (carryOf13 q)) g)
  | _ => delta13 q g

theorem lift3_13_st11 (p : Ph11) (c : SG) (g : Alph) (d : Dir) :
    lift3_13 (st11 p c, g, d) = (st13 (.p11 p) c, g, d) := by
  simp [lift3_13, st13_lift]

/-! ## §2 逐对点数：`108 × 5 = 540` 里恰好 60 对不同 -/

/-- 全状态空间（108 状态 × 5 字母）里 `delta13fix` 与 `delta13` 不等的对数。 -/
def diffCount : ℕ :=
  ((Finset.univ : Finset (Fin 108 × Alph)).filter
    (fun p => decide (delta13fix p.1 p.2 ≠ delta13 p.1 p.2))).card

set_option maxRecDepth 1000000 in
/-- 机器点数（`#eval` 与定理双证）：`60`。 -/
theorem diffCount_eq : diffCount = 60 := by decide

theorem totalPairs_eq : Fintype.card (Fin 108 × Alph) = 540 := by
  simp [Alph]

/-- 一致对数 `540 - 60 = 480`。 -/
theorem agreeCount_eq : 540 - diffCount = 480 := by
  rw [diffCount_eq]

/-! ## §3 三条差异：逐条给具体数值（16 / 8 / 64 vs 4 / 16 / 4） -/

theorem st13_test_val (c : SG) : (st13 (.p11 (.p10 .test)) c).val = 4 + carryIdx c := rfl
theorem st13_descend_val (c : SG) : (st13 (.p11 (.p10 .descend)) c).val = 16 + carryIdx c := rfl
theorem st13_pushRd_val (c : SG) : (st13 (.p11 (.p10 .pushRd)) c).val = 8 + carryIdx c := rfl
theorem st13_popTst_val (c : SG) : (st13 (.p11 (.p10 .popTst)) c).val = 64 + carryIdx c := rfl
theorem st13_postPush_val (c : SG) : (st13 (.p11 .postPush) c).val = 96 + carryIdx c := rfl

/-- `delta11` 在 `test` 上是固定点（它把 `.test` 交给 `delta10` 的 `_` 支）。 -/
theorem delta11_test (c : SG) (g : Alph) :
    delta11 (st11 (.p10 .test) c) g = (st11 (.p10 .test) c, g, Dir.stay) := by
  have hq : phOf11 (st11 (.p10 .test) c) = .p10 .test := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .test) c) = c := carryOf11_st _ c
  have h10 : delta10 (st10 .test c) g = (st10 .test c, g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .test c, g, Dir.stay) = (st11 (.p10 .test) c, g, Dir.stay) := by
    simp [lift3, st11_lift]
  simp only [delta11, hq, hc, h10, hfin]

theorem delta11_descend (c : SG) (g : Alph) :
    delta11 (st11 (.p10 .descend) c) g = (st11 (.p10 .descend) c, g, Dir.stay) := by
  have hq : phOf11 (st11 (.p10 .descend) c) = .p10 .descend := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .descend) c) = c := carryOf11_st _ c
  have h10 : delta10 (st10 .descend c) g = (st10 .descend c, g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .descend c, g, Dir.stay) = (st11 (.p10 .descend) c, g, Dir.stay) := by
    simp [lift3, st11_lift]
  simp only [delta11, hq, hc, h10, hfin]

theorem delta13_test (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 .test)) c) g = (st13 (.p11 (.p10 .test)) c, g, Dir.stay) := by
  rw [delta13_p11 (.p10 .test) (by decide) c g, delta11_test, lift3_13_st11]

theorem delta13_descend (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 .descend)) c) g
      = (st13 (.p11 (.p10 .descend)) c, g, Dir.stay) := by
  rw [delta13_p11 (.p10 .descend) (by decide) c g, delta11_descend, lift3_13_st11]

theorem delta13_postPush (c : SG) (g : Alph) :
    delta13 (st13 (.p11 .postPush) c) g = (st13 (.p11 (.p10 .test)) c, g, Dir.stay) := by
  rw [delta13_p11 .postPush (by decide) c g, delta11_postPush, lift3_13_st11]

theorem delta13fix_test (c : SG) (g : Alph) :
    delta13fix (st13 (.p11 (.p10 .test)) c) g
      = (st13 (.p11 (.p10 .descend)) c, g, Dir.stay) := by
  simp [delta13fix, phOf13_st, carryOf13_st, delta12_test, lift3_13_st11]

theorem delta13fix_descend (c : SG) (g : Alph) :
    delta13fix (st13 (.p11 (.p10 .descend)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, g, Dir.stay) := by
  simp [delta13fix, phOf13_st, carryOf13_st, delta12_descend, lift3_13_st11]

theorem delta13fix_postPush (c : SG) (g : Alph) :
    delta13fix (st13 (.p11 .postPush) c) g
      = (st13 (.p11 (.p10 .popTst)) c, g, Dir.stay) := by
  simp [delta13fix, phOf13_st, carryOf13_st, delta12_postPush, lift3_13_st11]

theorem diff_test (c : SG) (g : Alph) :
    delta13fix (st13 (.p11 (.p10 .test)) c) g ≠ delta13 (st13 (.p11 (.p10 .test)) c) g := by
  rw [delta13fix_test, delta13_test]
  intro h
  have h1 : st13 (.p11 (.p10 .descend)) c = st13 (.p11 (.p10 .test)) c :=
    congrArg (fun t : Fin 108 × Alph × Dir => t.1) h
  have h2 := congrArg Fin.val h1
  rw [st13_descend_val, st13_test_val] at h2
  omega

theorem diff_descend (c : SG) (g : Alph) :
    delta13fix (st13 (.p11 (.p10 .descend)) c) g
      ≠ delta13 (st13 (.p11 (.p10 .descend)) c) g := by
  rw [delta13fix_descend, delta13_descend]
  intro h
  have h1 : st13 (.p11 (.p10 .pushRd)) c = st13 (.p11 (.p10 .descend)) c :=
    congrArg (fun t : Fin 108 × Alph × Dir => t.1) h
  have h2 := congrArg Fin.val h1
  rw [st13_pushRd_val, st13_descend_val] at h2
  omega

theorem diff_postPush (c : SG) (g : Alph) :
    delta13fix (st13 (.p11 .postPush) c) g ≠ delta13 (st13 (.p11 .postPush) c) g := by
  rw [delta13fix_postPush, delta13_postPush]
  intro h
  have h1 : st13 (.p11 (.p10 .popTst)) c = st13 (.p11 (.p10 .test)) c :=
    congrArg (fun t : Fin 108 × Alph × Dir => t.1) h
  have h2 := congrArg Fin.val h1
  rw [st13_popTst_val, st13_test_val] at h2
  omega

/-! ## §4 对照组：这四组边没被改坏（两机逐字同值） -/

theorem agree_pushRd_blank (c : SG) :
    delta13fix (st13 (.p11 (.p10 .pushRd)) c) blankA
      = (st13 (.p11 .postPush) c, blankA, Dir.stay) := by
  have h : delta13fix (st13 (.p11 (.p10 .pushRd)) c) blankA
      = delta13 (st13 (.p11 (.p10 .pushRd)) c) blankA := by
    simp [delta13fix, phOf13_st, carryOf13_st]
  rw [h, delta13_p11 (.p10 .pushRd) (by decide) c blankA, delta11_pushRd_blank,
    lift3_13_st11]

theorem agree_pushRd_nonblank (c : SG) (g : Alph) (hg : g ≠ blankA) :
    delta13fix (st13 (.p11 (.p10 .pushRd)) c) g
      = (st13 (.p11 (.p10 .pushWr)) (sgOf g), g, Dir.stay) := by
  have h : delta13fix (st13 (.p11 (.p10 .pushRd)) c) g
      = delta13 (st13 (.p11 (.p10 .pushRd)) c) g := by
    simp [delta13fix, phOf13_st, carryOf13_st]
  rw [h, delta13_p11 (.p10 .pushRd) (by decide) c g, delta11_pushRd_nonblank c g hg,
    lift3_13_st11]

theorem agree_back (c : SG) (g : Alph) :
    delta13fix (st13 (.p11 (.p10 .back)) c) g = (st13 .bkShift c, g, Dir.right) := by
  have h : delta13fix (st13 (.p11 (.p10 .back)) c) g
      = delta13 (st13 (.p11 (.p10 .back)) c) g := by
    simp [delta13fix, phOf13_st, carryOf13_st]
  rw [h, delta13_back]

theorem agree_bkShift (c : SG) (g : Alph) :
    delta13fix (st13 .bkShift c) g = (st13 .bkJoin c, g, Dir.stay) := by
  have h : delta13fix (st13 .bkShift c) g = delta13 (st13 .bkShift c) g := by
    simp [delta13fix, phOf13_st, carryOf13_st]
  rw [h, delta13_bkShift]

theorem agree_bkJoin_z1 (g : Alph) :
    delta13fix (st13 .bkJoin SG.z1) g
      = (st13 (.p11 (.p10 .mergeAll)) SG.z1, g, Dir.stay) := by
  have h : delta13fix (st13 .bkJoin SG.z1) g = delta13 (st13 .bkJoin SG.z1) g := by
    simp [delta13fix, phOf13_st, carryOf13_st]
  rw [h, delta13_bkJoin_z1]

theorem agree_bkJoin_z0 (g : Alph) :
    delta13fix (st13 .bkJoin SG.z0) g
      = (st13 (.p11 (.p10 .mergeAny)) SG.z0, g, Dir.stay) := by
  have h : delta13fix (st13 .bkJoin SG.z0) g = delta13 (st13 .bkJoin SG.z0) g := by
    simp [delta13fix, phOf13_st, carryOf13_st]
  rw [h, delta13_bkJoin_z0]

/-! ## §5 `init`：两机同语义，仍是 3 符号求值器（第 4 处、独立问题） -/

theorem delta11_init (c : SG) (g : Alph) :
    delta11 (st11 (.p10 .init) c) g = (st11 (.p10 .eval1) (sgOf g), g, Dir.right) := by
  have hq : phOf11 (st11 (.p10 .init) c) = .p10 .init := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .init) c) = c := carryOf11_st _ c
  have h10 : delta10 (st10 .init c) g = (st10 .eval1 (sgOf g), g, Dir.right) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .eval1 (sgOf g), g, Dir.right)
      = (st11 (.p10 .eval1) (sgOf g), g, Dir.right) := by
    simp [lift3, st11_lift]
  simp only [delta11, hq, hc, h10, hfin]

theorem delta13_init (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 .init)) c) g
      = (st13 (.p11 (.p10 .eval1)) (sgOf g), g, Dir.right) := by
  rw [delta13_p11 (.p10 .init) (by decide) c g, delta11_init, lift3_13_st11]

/-- `init` 这一对两机**一致**：它不在那 60 对里（是独立的第 4 处问题）。 -/
theorem init_not_in_diff (c : SG) (g : Alph) :
    delta13fix (st13 (.p11 (.p10 .init)) c) g
      = delta13 (st13 (.p11 (.p10 .init)) c) g := by
  simp [delta13fix, phOf13_st, carryOf13_st]

/-- **`init` 仍是 `eval1`（3 符号求值器，继承 `delta12 → delta10`），不是驱动入口**。 -/
theorem delta13fix_init_still_broken (c : SG) (g : Alph) :
    delta13fix (st13 (.p11 (.p10 .init)) c) g
      = (st13 (.p11 (.p10 .eval1)) (sgOf g), g, Dir.right) := by
  rw [init_not_in_diff, delta13_init]

/-- `init` 的落点 `eval1`（88+c）不是驱动入口 `test`（4+c）：差 84，永不相等。 -/
theorem init_target_ne_test (c : SG) (g : Alph) :
    (st13 (.p11 (.p10 .eval1)) (sgOf g)).val ≠ (st13 (.p11 (.p10 .test)) c).val := by
  have h1 := carryIdx_lt c
  have h2 := carryIdx_lt (sgOf g)
  show 88 + carryIdx (sgOf g) ≠ 4 + carryIdx c
  omega

#eval diffCount

#print axioms diffCount_eq
#print axioms diff_test
#print axioms diff_descend
#print axioms diff_postPush
#print axioms delta13fix_init_still_broken

end SavitchDeltaReconcile
end PvsNP
