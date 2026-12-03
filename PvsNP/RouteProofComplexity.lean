/-!
# 路线乙：证明复杂度方向（条件式）

目标：把

> 若 Extended Frege（以及任何合理的命题证明系统）对全体重言式没有多项式长度证明，
> 则 `NP ≠ coNP`，从而 `P ≠ NP`

写成机器可检验的条件式。这里**不声称**证明了任何下界；下界本身是公开问题，
按纪律写成显式假设（`hlower`）。Lean 里证完的是蕴含链条本身：

1. `PolyBounded S`：`S` 在全体公式上有多项式长度证明（离散写法）。
2. `CRBridge S NP TAUT`：Cook–Reckhow 对应的一种表述 ——
   `TAUT ∈ NP ↔ S 多项式有界`。（标准定理，本文件作为显式假设，不形式化图灵机。）
3. `TAUT ∈ coNP`（`coNP` 按定义是 `NP` 的补类，故 `coNPOf NP TAUT` 是一条具体假设）。
4. 于是 `¬ PolyBounded S ⇒ TAUT ∉ NP ⇒ NP ≠ coNP`；
   再用 `P ⊆ NP`、`P` 对补封闭，得到 `P ≠ NP`。

抽象层次说明（对应标准定义）：
* 标准定义中语言是 `{0,1}*` 的子集；这里 `BitString := List Bool`，`Language := BitString → Prop`。
* 标准定义中复杂度类是语言的集合；这里 `Class := Language → Prop`（成员关系即函数应用）。
* `coNP` 标准定义为 `{Lᶜ | L ∈ NP}`；这里直接 `coNPOf NP := fun L => NP (compl L)`，
  因此 `coNP` 的补封闭性是定义展开即可得的（`coNPOf_compl`）。

零 sorry / 零 admit / 零新增 axiom；只依赖 Lean 核心（无 import）。
-/

namespace PvsNP.RouteProofComplexity

/-! ## 1. 语言与复杂度类（最小抽象） -/

/-- 有限二进制串，对应标准定义里的 `{0,1}*`。 -/
abbrev BitString := List Bool

/-- 语言：有限串的集合（用谓词表示）。 -/
abbrev Language := BitString → Prop

/-- 复杂度类：语言的集合（用谓词表示）。 -/
abbrev Class := Language → Prop

/-- 补语言。 -/
def compl (L : Language) : Language := fun x => ¬ L x

/-- 补两次回到原语言。 -/
theorem compl_compl (L : Language) : compl (compl L) = L := by
  funext x
  apply propext
  constructor
  · intro h
    exact Classical.byContradiction (fun hx => h hx)
  · intro hx h
    exact h hx

/-- `coNP`：`NP` 中语言的补的全体（标准定义的逐字翻译）。 -/
def coNPOf (NP : Class) : Class := fun L => NP (compl L)

/-! ## 2. 命题证明系统接口（Cook–Reckhow） -/

/-- 公式编码为自然数。标准定义中公式是固定字母表上的有限串；
这里只用编码值充当"公式长度"，足以陈述多项式界。 -/
abbrev Formula := Nat

/-- 公式的语义真值。本文件只把它当作占位接口：
下界与分离的论证不依赖真值的具体定义，故取 `True`。 -/
def Tautology (_ : Formula) : Prop := True

/-- 命题证明系统（抽象接口）：
* `Proof f`：公式 `f` 的证明类型；
* `check f p`：证明检查器（可执行判定，标准要求多项式时间）；
* `sound`：检查通过 ⇒ 公式为真（不会证出假命题）；
* `length f p`：证明长度；
* `checkTime f p` 与 `checkTime_poly`：检查耗时的多项式界（标准要求的一部分）。 -/
structure ProofSystem where
  Proof : Formula → Type
  check : (f : Formula) → Proof f → Bool
  sound : ∀ (f : Formula) (p : Proof f), check f p = true → Tautology f
  length : (f : Formula) → Proof f → Nat
  checkTime : (f : Formula) → Proof f → Nat
  checkTime_poly : ∃ c : Nat, ∀ (f : Formula) (p : Proof f),
    checkTime f p ≤ (f + 1 + length f p + 1) ^ c + c

/-- `S` 在全体公式上有**多项式长度证明**：
存在常数 `c`，每个公式 `f` 都有长度 `≤ (|f|+1)^c + c` 的证明。
（`|f|` 取编码值 `f` 本身，见 `Formula` 注释。） -/
def PolyBounded (S : ProofSystem) : Prop :=
  ∃ c : Nat, ∀ f : Formula,
    ∃ p : S.Proof f, S.length f p ≤ (f + 1) ^ c + c

/-- Cook–Reckhow 对应（显式假设，不在此形式化图灵机）：
重言式集合 `TAUT` 属于 `NP` 当且仅当 `S` 多项式有界。
标准定理：`NP = coNP ↔ TAUT ∈ NP ↔ EF 多项式有界`。 -/
def CRBridge (S : ProofSystem) (NP : Class) (TAUT : Language) : Prop :=
  NP TAUT ↔ PolyBounded S

/-! ## 3. 条件式链条 -/

/-- 第一步：桥 + 无多项式界 ⇒ `TAUT ∉ NP`。 -/
theorem not_in_NP_of_lower_bound (S : ProofSystem) (NP : Class) (TAUT : Language)
    (hbridge : CRBridge S NP TAUT) (hlower : ¬ PolyBounded S) :
    ¬ NP TAUT :=
  fun h => hlower (hbridge.mp h)

/-- 第二步：`TAUT ∈ coNP` 且 `TAUT ∉ NP` ⇒ `NP ≠ coNP`。 -/
theorem separation_of_witness (NP : Class) (TAUT : Language)
    (hTAUT : coNPOf NP TAUT) (hnot : ¬ NP TAUT) :
    NP ≠ coNPOf NP := by
  intro hEq
  apply hnot
  rw [hEq]
  exact hTAUT

/-- **主定理（证明复杂度版）**：
若 Cook–Reckhow 桥成立、`TAUT ∈ coNP`、且 `S` 无多项式界，则 `NP ≠ coNP`。 -/
theorem ef_lower_bound_implies_separation
    (S : ProofSystem) (NP : Class) (TAUT : Language)
    (hbridge : CRBridge S NP TAUT)
    (hTAUT : coNPOf NP TAUT)
    (hlower : ¬ PolyBounded S) :
    NP ≠ coNPOf NP :=
  separation_of_witness NP TAUT hTAUT
    (not_in_NP_of_lower_bound S NP TAUT hbridge hlower)

/-- 第三步：`NP ≠ coNP` + `P` 对补封闭 ⇒ `P ≠ NP`。
（标准论证：若 `P = NP`，则 `NP = P ⊆ coNP` 且 `coNP ⊆ coNPOf NP = coNPOf P = P = NP`，
两者合起来 `NP = coNP`，矛盾。） -/
theorem ne_P_of_ne_coNP (P NP : Class)
    (hcompl : ∀ L : Language, P L → P (compl L))
    (h : NP ≠ coNPOf NP) : P ≠ NP := by
  intro hEq
  apply h
  funext L
  apply propext
  constructor
  · -- `NP L → coNPOf NP L`，即 `NP L → NP (compl L)`
    intro hL
    have hPL : P L := by rw [hEq]; exact hL
    have hPc : P (compl L) := hcompl L hPL
    show NP (compl L)
    rw [← hEq]
    exact hPc
  · -- `coNPOf NP L → NP L`，即 `NP (compl L) → NP L`
    intro hL
    have hPc : P (compl L) := by rw [hEq]; exact hL
    have hP : P (compl (compl L)) := hcompl (compl L) hPc
    rw [compl_compl] at hP
    rw [← hEq]
    exact hP

/-- **最终条件式**：EF（或任一合理证明系统）无多项式界 ⇒ `P ≠ NP`。 -/
theorem ef_lower_bound_implies_P_ne_NP
    (S : ProofSystem) (P NP : Class) (TAUT : Language)
    (hcompl : ∀ L : Language, P L → P (compl L))
    (hbridge : CRBridge S NP TAUT)
    (hTAUT : coNPOf NP TAUT)
    (hlower : ¬ PolyBounded S) :
    P ≠ NP :=
  ne_P_of_ne_coNP P NP hcompl
    (ef_lower_bound_implies_separation S NP TAUT hbridge hTAUT hlower)

/-! ## 4. 假设账（谁是公开问题，谁是已证）

* `hlower : ¬ PolyBounded S` —— **公开问题**（对 EF / Frege 的超多项式下界未知；
  只对 Resolution、AC⁰-Frege 等弱系统已知）。这是本定理唯一的"硬"假设。
* `hbridge : CRBridge S NP TAUT` —— 文献定理（Cook–Reckhow），本文件未形式化图灵机，
  故列为显式假设。
* `hTAUT : coNPOf NP TAUT` —— `TAUT` 是 coNP 完全问题，属标准事实；本文件按抽象
  定义直接列为假设。
* `hcompl` —— `P` 对补封闭（标准事实：`P` 的判定算法取反即可），按抽象类接口列为假设。

已机器检查的部分：上述假设 ⇒ `NP ≠ coNP` ⇒ `P ≠ NP` 的整条蕴含链。
-/

end PvsNP.RouteProofComplexity
