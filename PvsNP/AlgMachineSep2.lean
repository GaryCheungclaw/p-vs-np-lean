/-
  PvsNP/AlgMachineSep2.lean

  **非真空分离**（S2-N68）：修 `AlgMachineSep.lean` 的「半个分离」。

  那里 `Asked` 一侧是空真：机器只问空串，而 `algOracleBit` 在空串上一律答
  `false`（`decQuery` 长度不符 → 解码失败 → 安全缺省），所以 `S (alg f)` 恒假，
  「存在 `f` 使机器接受」这个前提永远不成立。

  本文件把机器改成**问一个具体的非空、非立方体编码的点** `wQuery`，
  并让 `algOracleBit` 在该点上的回答是**真**的，于是：

  * `Asked` 的前提真的成立（`wAlg_true`：p = 3, nbits = 2, m = 1，f = 坐标投影）；
  * `Sharp` 仍被违反（`hSharp` 的反例换参数 p = 2, nbits = 1, m = 1，
    那里 `wQuery` 长度 4 ≠ 2，`decQuery` 解码失败，`alg f wQuery = false`，
    而自定义 oracle `wOracle` 在 `wQuery` 上答 `true`、在立方体查询上跟常数 `false`
    的 `f` 一致）。

  ## 那个插值点上到底答什么（先算清）

  `wQuery = [false, true, true, false]`，长度 4 = `(m+1)·nbits`（m = 1, nbits = 2）。
  按 `decQuery` 的位序（元素位在前、位下标在后）：

  * 前 2 位 `[false, true]` = 元素 `x 0` 的第 0、1 位（低位在前）→ `x 0 = 0 + 2 = 2`；
  * 后 2 位 `[true, false]` = 位下标 `j` → `j = 1 + 0 = 1`。

  所以它确实是一个**合法的非立方体查询**（立方体点的元素在 `{0,1}`，编码不出 `[false, true]`），
  问的是「`extPoly f` 在 `x = 2` 处的第 1 位」。

  取 `f = fun y : Fin 1 → Bool => y 0`。此时 `extPoly f = X 0`（多线性唯一性：
  两者在立方体上都是 `y ↦ if y 0 then 1 else 0`），因此

      eval (fun _ => 2) (extPoly f) = 2，  `2.val = 2`，`2.testBit 1 = true`

  ——**回答是 `true`**（`extPoly_firstCoord_eval` + `algOracleBit_wQuery_true`）。

  零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.AlgAW
import PvsNP.AlgExtFormula

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 那台问「wQuery」的机器 -/

/-- 状态：`0` 提问、`1` 接受（也是 `yes`）、`2` 拒绝（也是 `no`）。 -/
abbrev wState : Type := Fin 3

/-- 机器问的那条查询：`decQuery 3 2 1` 下解出 `x 0 = 2`、位下标 `j = 1`。 -/
def wQuery : List Bool := [false, true, true, false]

/-- **只问 `wQuery` 的机器**：在 `ask` 态对当前缓冲提问，接受当且仅当回答为 `true`。 -/
def wMachine : OTM wState Bool where
  toTM :=
    { start := 0
      accept := 1
      reject := 2
      blank := false
      inp := id
      δ := fun _ _ => (2, false, Dir.stay) }
  ask := 0
  yes := 1
  no := 2
  wr := fun _ _ => none

/-- 起始配置：已经在 `ask` 态，查询缓冲就是 `wQuery`。 -/
def wCfg : OCfg wState Bool := ⟨⟨0, [], false, []⟩, wQuery⟩

/-- **逐字算清**：跑 1 步后状态为 `if O wQuery = true then 1 else 2`。 -/
theorem wMachine_orun_one (O : List Bool → Bool) :
    (wMachine.orun O 1 wCfg).cfg.state = if O wQuery = true then (1 : wState) else 2 := by
  by_cases h : O wQuery = true
  · simp [wMachine, wCfg, OTM.orun, OTM.ostep, OTM.answer, TM.halted, h]
  · have hb : O wQuery = false := by simpa using h
    simp [wMachine, wCfg, OTM.orun, OTM.ostep, OTM.answer, TM.halted, hb]

/-- **机器命题的显式形式**：接受 ⇔ `O wQuery = true`。 -/
theorem wMachine_statement_iff (O : List Bool → Bool) :
    machineStatement wMachine 1 wCfg O ↔ O wQuery = true := by
  unfold machineStatement
  rw [wMachine_orun_one]
  by_cases h : O wQuery = true
  · simp [wMachine, h]
  · have hb : O wQuery = false := by simpa using h
    have hne : ¬ ((if O wQuery = true then (1 : wState) else 2) = 1) := by
      simp [hb]
    exact iff_of_false hne (by simp [hb])

/-! ## §2 `wQuery` 是 `encQuery 3 2 1 (2) 1`，也就是一个合法非立方体查询 -/

/-- `wQuery` 逐位就是 `encQuery 3 2 1 (fun _ => 2) 1`。 -/
theorem wQuery_eq_encQuery :
    wQuery = encQuery 3 2 1 (fun _ : Fin 1 => (2 : ZMod 3)) 1 := by
  decide

/-- `decQuery` 把它解回 `(x = 2, j = 1)`。 -/
theorem decQuery_wQuery :
    decQuery 3 2 1 wQuery = some (fun _ : Fin 1 => (2 : ZMod 3), 1) := by
  rw [wQuery_eq_encQuery]
  refine decQuery_encQuery (p := 3) (m := 1) (nbits := 2) (by norm_num) (by norm_num)
    (fun _ : Fin 1 => (2 : ZMod 3)) 1 ?_ (by norm_num)
  intro i
  exact (by decide : ((2 : ZMod 3)).val < 2 ^ 2)

/-- **插值值**：`extPoly (fun y => y 0) = X 0`，故在 `x = 2` 处取值 `2`。 -/
theorem extPoly_firstCoord_eval :
    MvPolynomial.eval (fun _ : Fin 1 => (2 : ZMod 3))
      (extPoly (R := ZMod 3) (fun y : Fin 1 → Bool => y 0)) = (2 : ZMod 3) := by
  have h : extPoly (R := ZMod 3) (fun y : Fin 1 → Bool => y 0) = MvPolynomial.X 0 := by
    unfold extPoly
    refine Eq.symm (mulExt_unique (p := MvPolynomial.X 0) ?_ ?_)
    · intro j
      rw [MvPolynomial.degreeOf_X]
      split <;> omega
    · intro x
      rw [MvPolynomial.eval_X]
      rfl
  rw [h, MvPolynomial.eval_X]

/-- **这个点上代数 oracle 答 `true`**（p = 3, nbits = 2, m = 1）。 -/
theorem algOracleBit_wQuery_true :
    algOracleBit 3 2 1 (fun y : Fin 1 → Bool => y 0) wQuery = true := by
  unfold algOracleBit
  rw [decQuery_wQuery]
  dsimp only
  rw [extPoly_firstCoord_eval]
  exact (by decide : ((2 : ZMod 3)).val.testBit 1 = true)

/-! ## §3 换参数到 (2, 1, 1)：同一个 `wQuery` 解码失败，答 `false` -/

/-- 长度不符（4 ≠ 2），`decQuery 2 1 1` 直接返回 `none`。 -/
theorem decQuery_wQuery_two : decQuery 2 1 1 wQuery = none := by
  simp [decQuery, wQuery]

/-- 在 (2, 1, 1) 下，任何函数在该点都被答 `false`。 -/
theorem algOracleBit_wQuery_false (f : (Fin 1 → Bool) → Bool) :
    algOracleBit 2 1 1 f wQuery = false := by
  unfold algOracleBit
  rw [decQuery_wQuery_two]

/-! ## §4 只认 `wQuery`、其他一律 `false` 的 oracle -/

/-- `wQuery ↦ true`，其余（含全部立方体查询）`↦ false`。 -/
def wOracle : List Bool → Bool := fun q => if q = wQuery then true else false

/-- 它在 `wQuery` 上答 `true`。 -/
theorem wOracle_self : wOracle wQuery = true := by simp [wOracle]

/-- 它在立方体点上与常 `false` 的 `f` 一致（立方体查询长度 2 ≠ 4）。 -/
theorem wOracle_extends_constFalse :
    ExtendsOnCube wOracle 2 1 1 (fun _ : Fin 1 → Bool => false) := by
  intro x
  have hne : encQuery 2 1 1 (cubePt (R := ZMod 2) x) 0 ≠ wQuery := by
    intro h
    have hlen : (encQuery 2 1 1 (cubePt (R := ZMod 2) x) 0).length = 2 := by
      rw [encQuery_length]
    have hw : wQuery.length = 4 := by simp [wQuery]
    rw [h] at hlen
    omega
  show (if encQuery 2 1 1 (cubePt (R := ZMod 2) x) 0 = wQuery then true else false) = false
  simp [hne]

/-! ## §5 主定理：非真空分离 -/

/-- **非真空分离**：存在机器与步数，使「机器接不接受」同时满足

    * `Asked`（`AlgebrizingOnAlgAsked`，由上游无条件给出）；
    * `Asked` 的**前提真的成立**：存在 `f`（p = 3, nbits = 2, m = 1）使机器接受 `alg f`；
    * `Sharp` 被违反（参数 (2, 1, 1) 的反例）。 -/
theorem machineStatement_not_sharp_nonvacuous :
    ∃ (Q Γ : Type) (_ : DecidableEq Q) (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ),
      AlgebrizingOnAlgAsked M t c (machineStatement M t c) ∧
      (∃ (p nbits m : ℕ) (_ : Fact p.Prime) (f : (Fin m → Bool) → Bool),
          machineStatement M t c (algOracleBit p nbits m f)) ∧
      ¬ AlgebrizingSharp (machineStatement M t c) := by
  refine ⟨wState, Bool, inferInstance, wMachine, 1, wCfg,
    machineStatement_algebrizingOnAlgAsked wMachine 1 wCfg, ?_, ?_⟩
  · -- Asked 的前提真的成立：p = 3, nbits = 2, m = 1，f = 坐标投影
    exact ⟨3, 2, 1, ⟨Nat.prime_three⟩, (fun y : Fin 1 → Bool => y 0),
      (wMachine_statement_iff _).mpr algOracleBit_wQuery_true⟩
  · -- Sharp 被违反：参数 (2, 1, 1)
    intro hSharp
    have hSA : machineStatement wMachine 1 wCfg wOracle :=
      (wMachine_statement_iff _).mpr wOracle_self
    have hconcl : machineStatement wMachine 1 wCfg
        (algOracleBit 2 1 1 (fun _ : Fin 1 → Bool => false)) :=
      hSharp wOracle 2 1 1 (fun _ : Fin 1 → Bool => false)
        wOracle_extends_constFalse hSA
    rw [wMachine_statement_iff] at hconcl
    rw [algOracleBit_wQuery_false] at hconcl
    exact absurd hconcl (by simp)

#print axioms machineStatement_not_sharp_nonvacuous

end PvsNP
