/-
  PvsNP/AlgMachineSep.lean

  **非退化分离**（S2-N66）：`machineStatement`（机器接不接受）满足 `Asked`，
  但**不**满足 `Sharp`。

  之前的反例 `botStatement`（只认 `⊥`）和 `topEqStatement`（只认恒 `⊤`）
  都是**退化**的：命题本身没有内容。本文件用的是正经谓词——
  「机器 `M` 从 `c` 出发跑 `t` 步后是否接受」。

  §1  一台极小的机器 `qMachine`：它只做一件事——在 `ask` 态里对**空串**提问。
      取 `c := qCfg` 直接把配置放在 `ask` 态、查询缓冲为空，
      于是 `t = 1` 时机器问的点恰是 `[]`，接受当且仅当 `O [] = true`。
  §2  `qMachine_statement_iff`：把这个谓词化成 `O [] = true`。
  §3  空串不是立方体查询：`encQuery` 的长度是 `(m+1)·nbits ≥ 1`，永远不是 `[]`，
      所以 `ExtendsOnCube` 对 `A []` 完全不管。
  §4  `algOracleBit` 在空串上答什么？——**先算清**：`decQuery` 长度不符 → `none`
      → `false`（`algOracleBit_nil`）。不是「插值算出来的」，是安全缺省。
  §5  分离：`A := emptyOracle`（只认空串）、`f := 常 false`。
      `A` 在立方体点上等于 `f`（因为立方体查询非空，`A` 在那里答 `false`），
      `S A` 成立（`A [] = true`），但 `S (alg f)` 不成立（`alg f [] = false`）。
      而机器命题无条件满足 `Asked`（上游 `machineStatement_algebrizingOnAlgAsked`）。

  零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.AlgAW

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 那台只问空串的机器 -/

/-- 状态：`0` 提问、`1` 接受（同时也是 `yes`）、`2` 拒绝（同时也是 `no`）。 -/
abbrev qState : Type := Fin 3

/-- **只问空串的机器**：唯一有意义的行为是「在 `ask` 态对当前缓冲提问」，
    接受当且仅当回答为 `true`。`δ` 是随便填的——机器在能走 `δ` 之前就已经
    走完 `ask` 分支并落进接受/拒绝态。 -/
def qMachine : OTM qState Bool where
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

/-- 起始配置：已经在 `ask` 态，查询缓冲为空（所以机器问的就是空串 `[]`）。 -/
def qCfg : OCfg qState Bool := ⟨⟨0, [], false, []⟩, []⟩

/-- 只认空串的 oracle：`[] ↦ true`，其余 `↦ false`。 -/
def emptyOracle : List Bool → Bool
  | [] => true
  | _ :: _ => false

/-- `emptyOracle` 在非空串上答 `false`。 -/
theorem emptyOracle_eq_false {w : List Bool} (h : w ≠ []) : emptyOracle w = false := by
  cases w with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-! ## §2 机器命题 = 「空串上答 `true`」 -/

/-- **逐字算清**：`qMachine` 从 `qCfg` 跑 1 步，落进 `yes`/`no` 态，
    即状态为 `if O [] then 1 else 2`。 -/
theorem qMachine_orun_one (O : List Bool → Bool) :
    (qMachine.orun O 1 qCfg).cfg.state = if O [] = true then (1 : qState) else 2 := by
  by_cases h : O [] = true
  · simp [qMachine, qCfg, OTM.orun, OTM.ostep, OTM.answer, TM.halted, h]
  · have hb : O [] = false := by simpa using h
    simp [qMachine, qCfg, OTM.orun, OTM.ostep, OTM.answer, TM.halted, hb]

/-- **机器命题的显式形式**：接受 ⇔ 空串上答 `true`。 -/
theorem qMachine_statement_iff (O : List Bool → Bool) :
    machineStatement qMachine 1 qCfg O ↔ O [] = true := by
  unfold machineStatement
  rw [qMachine_orun_one]
  by_cases h : O [] = true
  · simp [qMachine, h]
  · have hb : O [] = false := by simpa using h
    have hne : ¬ ((if O [] = true then (1 : qState) else 2) = 1) := by
      simp [hb]
    exact iff_of_false hne (by simp [hb])

/-! ## §3 空串不是立方体查询 -/

/-- 任何查询编码 `encQuery` 都非空（长度 `(m+1)·nbits ≥ 1`）。 -/
theorem encQuery_ne_nil {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (x : Fin m → ZMod p) (j : ℕ) : encQuery p nbits m x j ≠ [] := by
  intro h
  have hlen : (encQuery p nbits m x j).length = (m + 1) * nbits := encQuery_length p nbits m x j
  have hpos : 0 < (m + 1) * nbits := Nat.mul_pos (Nat.succ_pos m) hnb
  rw [h] at hlen
  simp at hlen
  omega

/-! ## §4 `algOracleBit` 在空串上的回答（不是插值，是解码失败） -/

/-- `algOracleBit` 在空串上答 `false`：`decQuery` 长度不符 → `none` → 安全缺省 `false`。 -/
theorem algOracleBit_nil_empty {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) : algOracleBit p nbits m f [] = false :=
  algOracleBit_nil hnb f

/-! ## §5 分离 -/

/-- **非退化分离**：存在一台机器与步数，使「机器接不接受」这个谓词满足 `Asked`
    但不满足 `Sharp`。

    * `Asked`：由上游 `machineStatement_algebrizingOnAlgAsked` 无条件给出；
    * `¬ Sharp`：反例 `A := emptyOracle`、`p = 2, nbits = m = 1`、`f := 常 false`。
      `A` 在立方体点上等于 `f`（§3：立方体查询非空，`A` 一律答 `false`），
      `S A` 成立（`A [] = true`），而 `S (alg f)` 不成立（§4：`alg f [] = false`）。 -/
theorem machineStatement_not_sharp :
    ∃ (Q Γ : Type) (_ : DecidableEq Q) (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ),
      AlgebrizingOnAlgAsked M t c (machineStatement M t c) ∧
      ¬ AlgebrizingSharp (machineStatement M t c) := by
  refine ⟨qState, Bool, inferInstance, qMachine, 1, qCfg,
    machineStatement_algebrizingOnAlgAsked qMachine 1 qCfg, ?_⟩
  intro hSharp
  -- `A` 在立方体点上等于常 `false`（立方体查询非空）
  have hExt : ExtendsOnCube emptyOracle 2 1 1 (fun _ : Fin 1 → Bool => false) := by
    intro x
    exact emptyOracle_eq_false (encQuery_ne_nil (by norm_num) (cubePt (R := ZMod 2) x) 0)
  -- `S A` 成立：机器在 `A` 下接受（空串答 `true`）
  have hSA : machineStatement qMachine 1 qCfg emptyOracle := by
    rw [qMachine_statement_iff]
    rfl
  -- Sharp 给出 `S (alg f)`，但那是 `false`
  have hconcl :
      machineStatement qMachine 1 qCfg (algOracleBit 2 1 1 (fun _ : Fin 1 → Bool => false)) :=
    hSharp emptyOracle 2 1 1 (fun _ : Fin 1 → Bool => false) hExt hSA
  rw [qMachine_statement_iff] at hconcl
  rw [algOracleBit_nil_empty (by norm_num) (fun _ : Fin 1 → Bool => false)] at hconcl
  exact absurd hconcl (by simp)

#print axioms machineStatement_not_sharp

end PvsNP
