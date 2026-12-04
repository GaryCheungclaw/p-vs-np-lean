/-
# E13：`TAUT ∈ coNP` —— 把 E9 的显式假设变成定理

E9（`PvsNP/ProofSystemReal.lean`）建了真的 `Formula` / `eval` / `Tautology` 语义，
但把 `TAUT ∈ coNP` 作为 `lower_bound_separation` 的一条**显式假设** `hTAUT`
（`coNPOf NP TAUT`）留在那里。本文件把这条假设消掉：

1. 定义语义验证器 `Verifier`（见证类型 + `Bool` 检查器 + 见证长度），
   并由此定义 `NP`：可靠 + 完备 + 见证长度多项式有界。
2. `coNP L := NP (Lᶜ)`，直接复用 E9 的 `coNPOf`，保证与 E9 的定义**逐字一致**
   （`coNP = coNPOf NP` 是 `rfl`）。
3. 在真语法上证明反例存在性：
   `(¬ Tautology f) ↔ ∃ v, eval v f = false`（用经典逻辑，公理足迹如实标注）。
4. 给出**显式**赋值证书验证器 `assignVerifier`：证书是长度恰为 `bound f` 的
   `Bool` 列表，检查器只做「长度匹配 + 求值为假」。由此
   `taut_in_coNP : coNP TAUT` **无条件成立**。
5. 防退化：`TAUT ≠ SAT`（机器检验的区分实例），检查器既有接受也有拒绝，
   且「可靠但不必完备」「完备但不必可靠」两个方向都有具体见证 ——
   说明 `NP` 定义里的三条子句都不是自动成立的。

诚实边界（详见文件末尾 §6）：
* 本文件**没有**形式化图灵机，也没有把 `check` 限制为多项式时间。
  因此这里的 `NP` 是标准 NP 的**语义上近似**（偏大）。
* `Formula.size` 是一元计数（`var n` 记 `n + 1`），所以「多项式」是相对一元规模；
  二进制编码下 `bound f` 可能是 `|f|` 的指数。这一点在 §6 明写。
* 零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.ProofSystemReal

set_option autoImplicit false

namespace PvsNP.CoNPReal

open PvsNP.ProofSystemReal
open Formula

/-! ## 1. 语义验证器、`NP`、`coNP` -/

/-- 一个语义验证器：见证类型 `W`、检查器 `check`、见证长度 `wlen`。

`check` 是 `Bool` 值函数，`wlen` 只用于陈述多项式长度界。 -/
structure Verifier where
  W : Type
  check : Formula → W → Bool
  wlen : W → Nat

/-- 见证长度多项式有界：存在常数 `c`，凡被接受的见证都满足
`wlen w ≤ (|f| + 1)^c + c`。 -/
def PolyWitnessBound (V : Verifier) : Prop :=
  ∃ c : Nat, ∀ (f : Formula) (w : V.W), V.check f w = true →
    V.wlen w ≤ (Formula.size f + 1) ^ c + c

/-- `L ∈ NP`：存在一个验证器，满足

* **可靠性**：接受 ⇒ 属于 `L`；
* **完备性**：属于 `L` ⇒ 存在被接受的见证；
* **多项式见证长度界**。

注意：这里没有把 `check` 限制为多项式时间可计算 —— 见 §6 诚实账。 -/
def NP (L : Language) : Prop :=
  ∃ V : Verifier,
    (∀ (f : Formula) (w : V.W), V.check f w = true → L f) ∧
    (∀ f : Formula, L f → ∃ w : V.W, V.check f w = true) ∧
    PolyWitnessBound V

/-- `coNP`：补语言属于 `NP`。这里直接复用 E9 的 `coNPOf`，
因此本文件的 `coNP` 与 E9 假设 `hTAUT : coNPOf NP TAUT` 中的算子**同一个**。 -/
def coNP : Class := coNPOf NP

theorem coNP_iff (L : Language) : coNP L ↔ NP (compl L) := Iff.rfl

theorem coNP_apply (L : Language) : coNP L = NP (compl L) := rfl

/-! ## 2. 反例存在性（真语法上的核心引理） -/

/-- `f` 不是重言式，当且仅当存在一个让 `f` 求值为假的赋值。

正向需要经典逻辑：`¬ ∀ v, eval v f = true` ⇒ `∃ v, eval v f ≠ true`，
再用 `Bool` 只有两个值把 `≠ true` 化成 `= false`。 -/
theorem not_taut_iff_counterexample (f : Formula) :
    (¬ Tautology f) ↔ ∃ v : Nat → Bool, eval v f = false := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Classical.not_forall.mp h
    refine ⟨v, ?_⟩
    cases hx : eval v f with
    | false => rfl
    | true => exact absurd hx hv
  · rintro ⟨v, hv⟩ hT
    have h1 : eval v f = true := hT v
    rw [hv] at h1
    exact Bool.noConfusion h1

/-! ## 3. 显式赋值证书：编码、检查器、验证器 -/

/-- 把赋值的前 `n` 位编码成 `Bool` 列表（第 0 位在前）。 -/
def encodeAssign : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, v => v 0 :: encodeAssign n (fun k => v (k + 1))

/-- 取列表第 `k` 位，越界取 `false`。（自己定义，避免依赖 core 里
`List.getD` 的具体引理名。） -/
def nthD : List Bool → Nat → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: l, k + 1 => nthD l k

@[simp] theorem nthD_nil (k : Nat) : nthD [] k = false := rfl

@[simp] theorem nthD_zero (a : Bool) (l : List Bool) : nthD (a :: l) 0 = a := rfl

@[simp] theorem nthD_succ (a : Bool) (l : List Bool) (k : Nat) :
    nthD (a :: l) (k + 1) = nthD l k := rfl

/-- 把 `Bool` 列表当作赋值，越界一律 `false`。 -/
def listAssign (w : List Bool) : Nat → Bool := fun k => nthD w k

theorem encodeAssign_length : ∀ (n : Nat) (v : Nat → Bool),
    (encodeAssign n v).length = n
  | 0, _ => rfl
  | n + 1, v => by
      show (v 0 :: encodeAssign n (fun k => v (k + 1))).length = n + 1
      rw [List.length_cons, encodeAssign_length n (fun k => v (k + 1))]

/-- 编码确实还原出原来的前 `n` 位。 -/
theorem encodeAssign_nthD : ∀ (n : Nat) (v : Nat → Bool) (k : Nat), k < n →
    nthD (encodeAssign n v) k = v k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, v, 0, _ => rfl
  | n + 1, v, k + 1, hk => by
      show nthD (v 0 :: encodeAssign n (fun j => v (j + 1))) (k + 1) = v (k + 1)
      rw [nthD_succ]
      exact encodeAssign_nthD n (fun j => v (j + 1)) k (Nat.succ_lt_succ_iff.mp hk)

/-- 赋值证书检查器：证书必须恰好是 `bound f` 位，且让 `f` 求值为假。 -/
def assignCheck (f : Formula) (w : List Bool) : Bool :=
  decide (w.length = Formula.bound f) && !(eval (listAssign w) f)

/-- 检查器可靠：接受 ⇒ `f` 不是重言式。 -/
theorem assignCheck_sound {f : Formula} {w : List Bool}
    (h : assignCheck f w = true) : ¬ Tautology f := by
  unfold assignCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, hfalse⟩ := h
  have hev : eval (listAssign w) f = false := by
    cases hx : eval (listAssign w) f with
    | false => rfl
    | true =>
        rw [hx] at hfalse
        exact Bool.noConfusion hfalse
  intro hT
  have h1 : eval (listAssign w) f = true := hT (listAssign w)
  rw [hev] at h1
  exact Bool.noConfusion h1

/-- 检查器完备：不是重言式 ⇒ 存在被接受的证书（取反例赋值的前 `bound f` 位）。 -/
theorem assignCheck_complete {f : Formula} (h : ¬ Tautology f) :
    ∃ w : List Bool, assignCheck f w = true := by
  obtain ⟨v, hv⟩ := (not_taut_iff_counterexample f).mp h
  refine ⟨encodeAssign (Formula.bound f) v, ?_⟩
  unfold assignCheck
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · exact decide_eq_true_eq.mpr (encodeAssign_length (Formula.bound f) v)
  · have hcongr : eval v f = eval (listAssign (encodeAssign (Formula.bound f) v)) f := by
      apply eval_congr_of_varsBelow (Formula.varsBelow_bound f)
      intro k hk
      show v k = nthD (encodeAssign (Formula.bound f) v) k
      rw [encodeAssign_nthD (Formula.bound f) v k hk]
    rw [← hcongr, hv]
    rfl

/-- 赋值证书验证器。 -/
def assignVerifier : Verifier where
  W := List Bool
  check := assignCheck
  wlen := List.length

/-- 见证长度界：被接受的证书长度恰为 `bound f`，而 `bound f ≤ |f|`（一元规模）。 -/
theorem assignVerifier_polyBound : PolyWitnessBound assignVerifier := by
  refine ⟨1, ?_⟩
  intro f w h
  change assignCheck f w = true at h
  unfold assignCheck at h
  rw [Bool.and_eq_true] at h
  have hlen : w.length = Formula.bound f := of_decide_eq_true h.1
  show w.length ≤ (Formula.size f + 1) ^ 1 + 1
  rw [Nat.pow_one]
  have hle : Formula.bound f ≤ Formula.size f := Formula.bound_le_size f
  omega

/-- **主定理**：`TAUT ∈ coNP`，无条件。

证明是构造性的：见证就是反例赋值的前 `bound f` 位，
检查器 `assignCheck` 只查长度与一次求值，长度界 = `bound f ≤ |f|`。
这里没有任何额外假设 —— E9 的 `hTAUT` 被这一项替换。 -/
theorem taut_in_coNP : coNP TAUT := by
  show NP (compl TAUT)
  refine ⟨assignVerifier, ?_, ?_, assignVerifier_polyBound⟩
  · intro f w h
    exact assignCheck_sound h
  · intro f hf
    exact assignCheck_complete hf

/-- 与 E9 接口对齐：E9 里写作 `coNPOf NP TAUT` 的那条假设，现在是定理。 -/
theorem e9_hTAUT_discharged : coNPOf NP TAUT := taut_in_coNP

/-! ## 4. 防退化 -/

/-- 可满足性（同一 `Formula` 语法上的第二个谓词）。 -/
def SAT (f : Formula) : Prop := ∃ v : Nat → Bool, eval v f = true

theorem sat_var_zero : SAT (Formula.var 0) := ⟨fun _ => true, rfl⟩

theorem not_taut_var_zero : ¬ Tautology (Formula.var 0) := by
  intro h
  have h1 : eval (fun _ => false) (Formula.var 0) = true := h (fun _ => false)
  exact Bool.noConfusion h1

/-- **区分实例**：`x₀` 可满足但不是重言式，故 `SAT` 与 `TAUT` 不是同一个谓词。 -/
theorem SAT_ne_TAUT : SAT ≠ TAUT := by
  intro h
  have hsat : SAT (Formula.var 0) := sat_var_zero
  rw [h] at hsat
  exact not_taut_var_zero hsat

/-- 检查器不是恒真：空证书被拒绝。 -/
theorem assignCheck_rejects_nil : assignCheck (Formula.var 0) [] = false := by
  unfold assignCheck listAssign
  rfl

/-- 检查器确实接受一个证书（`x₀ := false`）。 -/
theorem assignCheck_accepts_false : assignCheck (Formula.var 0) [false] = true := by
  unfold assignCheck listAssign
  rfl

/-- 更强的说法：`assignCheck` 不是常量 `true`。 -/
theorem assignCheck_not_const_true :
    ¬ ∀ (f : Formula) (w : List Bool), assignCheck f w = true := by
  intro h
  have h1 : assignCheck (Formula.var 0) [] = true := h (Formula.var 0) []
  rw [assignCheck_rejects_nil] at h1
  exact Bool.noConfusion h1

/-- 「拒绝一切」的验证器。 -/
def neverVerifier : Verifier where
  W := Unit
  check := fun _ _ => false
  wlen := fun _ => 0

/-- 它是**可靠**的（空真地可靠）。 -/
theorem neverVerifier_sound : ∀ (f : Formula) (w : neverVerifier.W),
    neverVerifier.check f w = true → compl TAUT f := by
  intro _ _ h
  exact False.elim (Bool.noConfusion h)

/-- 但它**不完备**：`x₀` 不是重言式，却没有任何被接受的证书。
这说明 `NP` 定义里的完备性子句不是自动成立的。 -/
theorem neverVerifier_not_complete :
    ¬ ∀ f : Formula, compl TAUT f →
        ∃ w : neverVerifier.W, neverVerifier.check f w = true := by
  intro h
  obtain ⟨_, hw⟩ := h (Formula.var 0) not_taut_var_zero
  exact Bool.noConfusion hw

/-- 「接受一切」的验证器。 -/
def alwaysVerifier : Verifier where
  W := Unit
  check := fun _ _ => true
  wlen := fun _ => 0

/-- 它对**任意**语言都完备。 -/
theorem alwaysVerifier_complete (L : Language) : ∀ f : Formula, L f →
    ∃ w : alwaysVerifier.W, alwaysVerifier.check f w = true :=
  fun _ _ => ⟨(), rfl⟩

/-- 但它**不可靠**：把重言式 `x₀ ∨ ¬x₀` 也判进 `compl TAUT`。
这说明可靠性子句不是自动成立的。 -/
theorem alwaysVerifier_not_sound :
    ¬ ∀ (f : Formula) (w : alwaysVerifier.W),
        alwaysVerifier.check f w = true → compl TAUT f := by
  intro h
  exact (h (Formula.disj (Formula.var 0) (Formula.neg (Formula.var 0))) () rfl)
    (tautology_em (Formula.var 0))

/-! ## 5. 公理足迹 -/

#print axioms not_taut_iff_counterexample
#print axioms assignCheck_sound
#print axioms assignCheck_complete
#print axioms assignVerifier_polyBound
#print axioms taut_in_coNP
#print axioms SAT_ne_TAUT
#print axioms assignCheck_not_const_true
#print axioms neverVerifier_not_complete
#print axioms alwaysVerifier_not_sound

/-! ## 6. 诚实账（必读）

### 6.1 已经真正证成的

* `taut_in_coNP : coNP TAUT` —— **无条件**，零假设。
  构造性内容：见证 = 反例赋值的前 `bound f` 位（`List Bool`），
  检查器 `assignCheck` 只做「长度 = `bound f`」和「一次 `eval`」，
  长度界 `bound f ≤ size f`，因此 `PolyWitnessBound` 取 `c = 1` 成立。
* `not_taut_iff_counterexample` —— 真语法上的双向等价（正向用经典逻辑）。
* `SAT ≠ TAUT` —— 机器检验的区分实例 `x₀`。
* 定义非空真：`assignCheck` 既接受（`[false]`）又拒绝（`[]`）；
  `neverVerifier` 可靠但不完备；`alwaysVerifier` 完备但不可靠。
  三条子句（可靠 / 完备 / 长度界）各自都有独立内容。

### 6.2 仍然是假设 / 缺口（按严重程度排序）

1. **`check` 没有时间上界，`NP` 未接图灵机。**
   本文件的 `NP` 只要求「存在一个 `Bool` 检查器」。若允许任意（不可计算的）
   `Bool` 函数并用经典选择，则对**任意**语言 `L` 都可以取
   `W := Unit`、`check f _ := decide (L f)`（`Classical.propDecidable`），
   于是 `NP L` 对一切 `L` 成立。
   也就是说：**这个语义定义本身是 NP 的上近似，不能独立承载 `NP ≠ coNP` 的内容。**
   我们**没有**把这条退化性写成 Lean 定理，因为那会让本文件的主定理
   变成它的平凡推论；但它在数学上是成立的，读者必须知道。
   真正的收紧需要把 `check` 换成 `PvsNP.NondetTM` / `PvsNP.TuringMachine`
   里的多项式时间非确定机，并把 `wlen` 界与机器步数绑定。这是下一步的硬活。
2. **一元编码。**
   `Formula.size` 把 `var n` 记作 `n + 1`，所以 `bound f ≤ size f` 是相对
   一元规模的多项式。若按标准二进制编码，`bound f` 可以是 `|f|` 的指数，
   本文件的长度界就**不再是多项式**。E9 已声明同一约定，本文件沿用；
   要拿到标准的 `TAUT ∈ coNP`，需要二进制编码 + 对数长度的变元索引。
3. **`coNP` 复用了 `coNPOf`，但 `Class` 只是 `Language → Prop`。**
   没有 `P`、没有归约、没有完全性；`coNP` 只是「补语言在 `NP` 里」这一条。
   这足以替换 E9 的 `hTAUT`，但不足以谈论 `coNP`-完全性。
4. **`SAT` 只是为区分谓词而定义**，没有证明 `SAT ∈ NP`（在弱点 1 下它会
   平凡成立，所以证了也没有信息量）。

### 6.3 与 E9 的关系

E9 的 `lower_bound_separation` 需要四条假设：`hcrit`、`hhard`、`hTAUT`、`hlower`。
本文件的 `taut_in_coNP` 精确给出第三条（`e9_hTAUT_discharged` 是其别名），
其余三条原样保留。**本文件没有证明 `NP ≠ coNP`，也没有证明任何下界。**

### 6.4 纪律

零 `sorry` / 零 `admit` / 零新增 `axiom`。
`#print axioms` 见 §5；期望落在 `[propext]` 或
`[propext, Classical.choice, Quot.sound]` 内（`Classical.not_forall` 用到经典选择）。
-/

end PvsNP.CoNPReal
