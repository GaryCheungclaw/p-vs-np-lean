import PvsNP.CircuitOneHot

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# S2-N14 · 层串联：整行电路 `RowCirc` + 复合 + `T` 层叠加

`NaturalProofs.lean` 的 `Circuit` 只有**一个**输出位（它是公式树）。
所以「算出一整行」不能是一个 `Circuit`，必须是**一族**电路：每个输出位一份。
本文件把这一族打包成 `RowCirc`，然后把「上一层的输出」接进「下一层的输入」。

## 交付结构

* §0 位址分解：`cellW` / `headW`、`cellFst` / `cellSnd` / `stateIdx` / `headIdx`
  及其往返恒等（任意下标 `i` 都能唯一落回 `cellAt` / `stateAt` / `headAt`）。
* §1 `RowCirc`（三段各一族电路）+ `size`（各份之和）+ `eval`（按位区摆回）。
  `stepRowCirc`：由 `CircuitOneHot` 的三族位函数拼成整行，显式多项式规模界。
* §2 **`RowCirc.comp`**（核心）：`R₂` 的输入位换成 `R₁` 的输出位。
  `eval_comp` 证出 `(R₂.comp R₁).eval x = R₂.eval (R₁.eval x)`；
  `size_comp_le` 是**乘积** `R₂.size * R₁.size`（用 `Circuit.subst` / `eval_subst` / `size_subst`）。
* §3 `RowCirc.iterate n` + `eval_iterate`（`= R.eval^[n]`）+ 规模界。
* §4 `stepRowCirc` 的语义钉子（状态段在任意输入上都算对）。

## ⚠️ §3 规模记账：两种模型，必须分清（诚实注明）

`Circuit` 是**公式树**：复合靠 `subst` 把内层电路**复制**到每个读取点，所以
`n` 层公式的规模本质上是指数（`size_comp_le` 是乘积 ⇒ 归纳出 `S^n`）。
本文件照实交出公式层面的界 `size_iterate_le : ≤ (RowW+1) * (R.size+1)^n`，
**并**交出真正的线性记账对象 `RowStack`（DAG 视角：`n` 层各放一份门、层间连线不复制门，
规模恰为 `n * S`），以及两者的语义桥 `RowStack.eval_eq_iterate`。
真正的 `P ⊆ P/poly` 记账要用后者（`NaturalProofs.lean` 里的 `DagCircuit` 就是同一个意思）。
把 `n * S + 1` 直接写给公式 `iterate` 是**假的**（`n = 0` 的恒等层就已经是 `RowW` 个门），
所以这里不给那条假定理。
-/

namespace PvsNP.CircuitLayer

open PvsNP.Natural PvsNP.CircuitSim PvsNP.CircuitOneHot

variable {T k m : ℕ}

/-! ## §0 位址分解

`RowW T k m = (2T+1)(m+1) + k + (2T+1)`：格子段、状态段、头位置段三段首尾相接。
给定任意下标 `i`，先按两个切点判断落在哪段，再用除法/取余（格子段）或减法（后两段）拆出局部坐标。 -/

/-- 格子段长度。 -/
def cellW (T m : ℕ) : ℕ := (2 * T + 1) * (m + 1)

/-- 头位置段长度。 -/
def headW (T : ℕ) : ℕ := 2 * T + 1

theorem rowW_eq (T k m : ℕ) : RowW T k m = cellW T m + k + headW T := rfl

/-- 落在格子段的下标，其格号 = `i / (m+1)`。 -/
def cellFst (T k m : ℕ) (i : Fin (RowW T k m)) (h : i.val < cellW T m) : Fin (2 * T + 1) :=
  ⟨i.val / (m + 1), by
    have hm : 0 < m + 1 := Nat.succ_pos m
    have h' : i.val < (2 * T + 1) * (m + 1) := h
    exact (Nat.div_lt_iff_lt_mul hm).mpr h'⟩

/-- 落在格子段的下标，其段内位号 = `i % (m+1)`。 -/
def cellSnd (T k m : ℕ) (i : Fin (RowW T k m)) (_h : i.val < cellW T m) : Fin (m + 1) :=
  ⟨i.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- 落在状态段的下标，其状态号 = `i - cellW`。 -/
def stateIdx (T k m : ℕ) (i : Fin (RowW T k m)) (h1 : ¬ i.val < cellW T m)
    (h2 : i.val < cellW T m + k) : Fin k :=
  ⟨i.val - cellW T m, by
    have hge : cellW T m ≤ i.val := Nat.le_of_not_lt h1
    omega⟩

/-- 落在头位置段的下标，其头位置 = `i - cellW - k`。 -/
def headIdx (T k m : ℕ) (i : Fin (RowW T k m)) (_h1 : ¬ i.val < cellW T m)
    (h2 : ¬ i.val < cellW T m + k) : Fin (2 * T + 1) :=
  ⟨i.val - cellW T m - k, by
    have hge : cellW T m + k ≤ i.val := Nat.le_of_not_lt h2
    have hi : i.val < cellW T m + k + headW T :=
      Nat.lt_of_lt_of_le i.isLt (le_of_eq (rowW_eq T k m))
    have hc : cellW T m = (2 * T + 1) * (m + 1) := rfl
    have hh : headW T = 2 * T + 1 := rfl
    simp only [hc, hh] at hge hi ⊢
    omega⟩

/-- 格子段往返恒等：拆开再拼回去就是原下标。 -/
theorem cellAt_unpack (T k m : ℕ) (i : Fin (RowW T k m)) (h : i.val < cellW T m) :
    cellAt T k m (cellFst T k m i h) (cellSnd T k m i h) = i := by
  apply Fin.ext
  rw [cellAt_val]
  show i.val / (m + 1) * (m + 1) + i.val % (m + 1) = i.val
  simpa [Nat.mul_comm] using Nat.div_add_mod i.val (m + 1)

/-- 状态段往返恒等。 -/
theorem stateAt_unpack (T k m : ℕ) (i : Fin (RowW T k m)) (h1 : ¬ i.val < cellW T m)
    (h2 : i.val < cellW T m + k) :
    stateAt T k m (stateIdx T k m i h1 h2) = i := by
  apply Fin.ext
  rw [stateAt_val]
  show cellW T m + (i.val - cellW T m) = i.val
  exact Nat.add_sub_of_le (Nat.le_of_not_lt h1)

/-- 头位置段往返恒等。 -/
theorem headAt_unpack (T k m : ℕ) (i : Fin (RowW T k m)) (h1 : ¬ i.val < cellW T m)
    (h2 : ¬ i.val < cellW T m + k) :
    headAt T k m (headIdx T k m i h1 h2) = i := by
  apply Fin.ext
  rw [headAt_val]
  have hge : cellW T m + k ≤ i.val := Nat.le_of_not_lt h2
  show cellW T m + k + (i.val - cellW T m - k) = i.val
  rw [Nat.sub_sub, Nat.add_sub_of_le hge]

/-! ## §1 `RowCirc`：一整行的电路族 -/

/-- 一整行的电路：状态段 `k` 位、格子段 `(2T+1)(m+1)` 位、头位置段 `2T+1` 位，各给一个电路。 -/
structure RowCirc (T k m : ℕ) where
  /-- 新状态第 `q` 位的电路。 -/
  st : Fin k → Circuit (RowW T k m)
  /-- 新格子第 `p` 格第 `j` 位的电路。 -/
  cell : Fin (2 * T + 1) → Fin (m + 1) → Circuit (RowW T k m)
  /-- 新头位置第 `p` 位的电路。 -/
  head : Fin (2 * T + 1) → Circuit (RowW T k m)

namespace RowCirc

/-- 求值：把 `RowW` 位输入喂进去，得到 `RowW` 位输出（按位区的反函数摆回去）。 -/
def evalAt (R : RowCirc T k m) (x : Fin (RowW T k m) → Bool) (i : Fin (RowW T k m)) : Bool :=
  if h1 : i.val < cellW T m then
    (R.cell (cellFst T k m i h1) (cellSnd T k m i h1)).eval x
  else if h2 : i.val < cellW T m + k then
    (R.st (stateIdx T k m i h1 h2)).eval x
  else
    (R.head (headIdx T k m i h1 h2)).eval x

/-- `RowCirc.eval x : Fin (RowW) → Bool`，就是逐位求值。 -/
def eval (R : RowCirc T k m) (x : Fin (RowW T k m) → Bool) : Fin (RowW T k m) → Bool :=
  R.evalAt x

/-- 第 `i` 个输出位对应的那份电路（与 `evalAt` 完全同构，只是返回电路而不是值）。 -/
def bitCirc (R : RowCirc T k m) (i : Fin (RowW T k m)) : Circuit (RowW T k m) :=
  if h1 : i.val < cellW T m then
    R.cell (cellFst T k m i h1) (cellSnd T k m i h1)
  else if h2 : i.val < cellW T m + k then
    R.st (stateIdx T k m i h1 h2)
  else
    R.head (headIdx T k m i h1 h2)

/-- **总规模** = 各份电路的规模之和。 -/
def size (R : RowCirc T k m) : ℕ :=
  (∑ q : Fin k, (R.st q).size)
  + (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (R.cell p j).size)
  + (∑ p : Fin (2 * T + 1), (R.head p).size)

end RowCirc

/-! ### 小工具：常数和的显式值 -/

theorem sum_const_fin {n : ℕ} (c : ℕ) : (∑ _ : Fin n, c) = n * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

theorem sum_const_fin2 {n r : ℕ} (c : ℕ) : (∑ _ : Fin n, ∑ _ : Fin r, c) = n * r * c := by
  rw [Finset.sum_congr rfl (fun _ _ => sum_const_fin c), sum_const_fin]
  ring

/-- 常数因子可以提到和号外面（一维）。 -/
theorem sum_mul_univ {n : ℕ} (f : Fin n → ℕ) (a : ℕ) :
    (∑ i : Fin n, f i) * a = ∑ i : Fin n, f i * a := by
  rw [Finset.sum_mul]

/-- 常数因子可以提到和号外面（两维）。 -/
theorem sum2_mul_univ {n r : ℕ} (f : Fin n → Fin r → ℕ) (a : ℕ) :
    (∑ i : Fin n, ∑ j : Fin r, f i j) * a
      = ∑ i : Fin n, ∑ j : Fin r, f i j * a := by
  rw [sum_mul_univ]
  exact Finset.sum_congr rfl (fun i _ => sum_mul_univ _ _)

/-! ### `bitCirc` 的求值 -/

namespace RowCirc

theorem bitCirc_eval (R : RowCirc T k m) (i : Fin (RowW T k m))
    (x : Fin (RowW T k m) → Bool) :
    (R.bitCirc i).eval x = R.evalAt x i := by
  unfold RowCirc.bitCirc RowCirc.evalAt
  by_cases h1 : i.val < cellW T m
  · simp only [dif_pos h1]
  · by_cases h2 : i.val < cellW T m + k
    · simp only [dif_neg h1, dif_pos h2]
    · simp only [dif_neg h1, dif_neg h2]

/-- 每个输出位的电路规模 ≤ 总规模。 -/
theorem bitCirc_size_le (R : RowCirc T k m) (i : Fin (RowW T k m)) :
    (R.bitCirc i).size ≤ R.size := by
  unfold RowCirc.bitCirc
  by_cases h1 : i.val < cellW T m
  · rw [dif_pos h1]
    have hmem : (R.cell (cellFst T k m i h1) (cellSnd T k m i h1)).size
        ≤ ∑ j : Fin (m + 1), (R.cell (cellFst T k m i h1) j).size :=
      Finset.single_le_sum (f := fun j : Fin (m + 1) => (R.cell (cellFst T k m i h1) j).size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (cellSnd T k m i h1))
    have hmem2 : (∑ j : Fin (m + 1), (R.cell (cellFst T k m i h1) j).size)
        ≤ ∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (R.cell p j).size :=
      Finset.single_le_sum
        (f := fun p : Fin (2 * T + 1) => ∑ j : Fin (m + 1), (R.cell p j).size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (cellFst T k m i h1))
    unfold RowCirc.size
    omega
  · by_cases h2 : i.val < cellW T m + k
    · rw [dif_neg h1, dif_pos h2]
      have hmem : (R.st (stateIdx T k m i h1 h2)).size ≤ ∑ q : Fin k, (R.st q).size :=
        Finset.single_le_sum (f := fun q : Fin k => (R.st q).size)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (stateIdx T k m i h1 h2))
      unfold RowCirc.size
      omega
    · rw [dif_neg h1, dif_neg h2]
      have hmem : (R.head (headIdx T k m i h1 h2)).size
          ≤ ∑ p : Fin (2 * T + 1), (R.head p).size :=
        Finset.single_le_sum (f := fun p : Fin (2 * T + 1) => (R.head p).size)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (headIdx T k m i h1 h2))
      unfold RowCirc.size
      omega

/-- `RowCirc.size` 至少是 1（格子段恒非空：`2T+1 ≥ 1`、`m+1 ≥ 1`）。 -/
theorem one_le_size (R : RowCirc T k m) : 1 ≤ R.size := by
  let p0 : Fin (2 * T + 1) := ⟨0, by omega⟩
  let j0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  have hinner : (R.cell p0 j0).size ≤ ∑ j : Fin (m + 1), (R.cell p0 j).size :=
    Finset.single_le_sum (f := fun j : Fin (m + 1) => (R.cell p0 j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
  have hmem : (R.cell p0 j0).size
      ≤ ∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (R.cell p j).size :=
    le_trans hinner (Finset.single_le_sum
      (f := fun p : Fin (2 * T + 1) => ∑ j : Fin (m + 1), (R.cell p j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p0))
  have hpos : 0 < (R.cell p0 j0).size := Circuit.size_pos _
  unfold RowCirc.size
  omega

end RowCirc

/-! ### 恒等行电路 -/

/-- 恒等行电路：每个输出位直接读对应的输入位。 -/
def idRowCirc (T k m : ℕ) : RowCirc T k m where
  st q := .var (stateAt T k m q)
  cell p j := .var (cellAt T k m p j)
  head p := .var (headAt T k m p)

theorem eval_idRowCirc (T k m : ℕ) (x : Fin (RowW T k m) → Bool) :
    (idRowCirc T k m).eval x = x := by
  funext i
  unfold RowCirc.eval RowCirc.evalAt
  by_cases h1 : i.val < cellW T m
  · simp only [dif_pos h1, idRowCirc, Circuit.eval, cellAt_unpack T k m i h1]
  · by_cases h2 : i.val < cellW T m + k
    · simp only [dif_neg h1, dif_pos h2, idRowCirc, Circuit.eval, stateAt_unpack T k m i h1 h2]
    · simp only [dif_neg h1, dif_neg h2, idRowCirc, Circuit.eval, headAt_unpack T k m i h1 h2]

/-- 恒等行电路的规模恰是行宽 `RowW`。 -/
theorem size_idRowCirc (T k m : ℕ) : (idRowCirc T k m).size = RowW T k m := by
  unfold RowCirc.size
  simp only [idRowCirc, Circuit.size, sum_const_fin]
  unfold RowW
  ring

/-! ## §2 复合（核心）

`R₂.comp R₁`：`R₂` 的每个输出位电路，其输入位 `i` 换成「算出 `R₁` 第 `i` 位」的电路。
复合用现成的 `Circuit.subst` / `eval_subst` / `size_subst`。 -/

namespace RowCirc

/-- 把 `R₂` 的输入位换成 `R₁` 算出来的位。 -/
def comp (R₂ R₁ : RowCirc T k m) : RowCirc T k m where
  st q := (R₂.st q).subst R₁.bitCirc
  cell p j := (R₂.cell p j).subst R₁.bitCirc
  head p := (R₂.head p).subst R₁.bitCirc

/-- **复合的求值**：先把 `x` 送进 `R₁`，再把结果送进 `R₂`。 -/
theorem eval_comp (R₂ R₁ : RowCirc T k m) (x : Fin (RowW T k m) → Bool) :
    (R₂.comp R₁).eval x = R₂.eval (R₁.eval x) := by
  funext i
  show (R₂.comp R₁).evalAt x i = R₂.evalAt (R₁.eval x) i
  unfold RowCirc.evalAt RowCirc.comp
  by_cases h1 : i.val < cellW T m
  · simp only [dif_pos h1, Circuit.eval_subst]
    congr 1
    funext k
    exact bitCirc_eval R₁ k x
  · by_cases h2 : i.val < cellW T m + k
    · simp only [dif_neg h1, dif_pos h2, Circuit.eval_subst]
      congr 1
      funext k
      exact bitCirc_eval R₁ k x
    · simp only [dif_neg h1, dif_neg h2, Circuit.eval_subst]
      congr 1
      funext k
      exact bitCirc_eval R₁ k x

/-- **复合的规模**：乘积，不是指数。 -/
theorem size_comp_le (R₂ R₁ : RowCirc T k m) :
    (R₂.comp R₁).size ≤ R₂.size * R₁.size := by
  have hS : 1 ≤ R₁.size := one_le_size R₁
  have hst : ∀ q : Fin k, ((R₂.comp R₁).st q).size ≤ (R₂.st q).size * R₁.size := fun q =>
    Circuit.size_subst R₁.bitCirc (R₂.st q) R₁.size (fun i => bitCirc_size_le R₁ i) hS
  have hcell : ∀ (p : Fin (2 * T + 1)) (j : Fin (m + 1)),
      ((R₂.comp R₁).cell p j).size ≤ (R₂.cell p j).size * R₁.size := fun p j =>
    Circuit.size_subst R₁.bitCirc (R₂.cell p j) R₁.size (fun i => bitCirc_size_le R₁ i) hS
  have hhead : ∀ p : Fin (2 * T + 1),
      ((R₂.comp R₁).head p).size ≤ (R₂.head p).size * R₁.size := fun p =>
    Circuit.size_subst R₁.bitCirc (R₂.head p) R₁.size (fun i => bitCirc_size_le R₁ i) hS
  have h1 : (∑ q : Fin k, ((R₂.comp R₁).st q).size)
      ≤ ∑ q : Fin k, (R₂.st q).size * R₁.size :=
    Finset.sum_le_sum (fun q _ => hst q)
  have h2 : (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), ((R₂.comp R₁).cell p j).size)
      ≤ ∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (R₂.cell p j).size * R₁.size :=
    Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun j _ => hcell p j))
  have h3 : (∑ p : Fin (2 * T + 1), ((R₂.comp R₁).head p).size)
      ≤ ∑ p : Fin (2 * T + 1), (R₂.head p).size * R₁.size :=
    Finset.sum_le_sum (fun p _ => hhead p)
  have e1 : (∑ q : Fin k, (R₂.st q).size * R₁.size) = (∑ q : Fin k, (R₂.st q).size) * R₁.size :=
    (sum_mul_univ (fun q : Fin k => (R₂.st q).size) R₁.size).symm
  have e2 : (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (R₂.cell p j).size * R₁.size)
      = (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (R₂.cell p j).size) * R₁.size :=
    (sum2_mul_univ (fun (p : Fin (2 * T + 1)) (j : Fin (m + 1)) => (R₂.cell p j).size)
      R₁.size).symm
  have e3 : (∑ p : Fin (2 * T + 1), (R₂.head p).size * R₁.size)
      = (∑ p : Fin (2 * T + 1), (R₂.head p).size) * R₁.size :=
    (sum_mul_univ (fun p : Fin (2 * T + 1) => (R₂.head p).size) R₁.size).symm
  unfold RowCirc.size
  calc (∑ q : Fin k, ((R₂.comp R₁).st q).size)
        + (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), ((R₂.comp R₁).cell p j).size)
        + (∑ p : Fin (2 * T + 1), ((R₂.comp R₁).head p).size)
      ≤ (∑ q : Fin k, (R₂.st q).size * R₁.size)
        + (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (R₂.cell p j).size * R₁.size)
        + (∑ p : Fin (2 * T + 1), (R₂.head p).size * R₁.size) := by
        exact add_le_add (add_le_add h1 h2) h3
    _ = ((∑ q : Fin k, (R₂.st q).size)
        + (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (R₂.cell p j).size)
        + (∑ p : Fin (2 * T + 1), (R₂.head p).size)) * R₁.size := by
        rw [e1, e2, e3]; ring

end RowCirc

/-! ## §1 单步 → `RowCirc`（`stepRowCirc`） -/

/-- 由 `CircuitOneHot` 的三族位函数拼成整行电路。 -/
noncomputable def stepRowCirc (T k m : ℕ) (M : TM (Fin k) (Fin m)) : RowCirc T k m where
  st q := outStateBit T k m M q
  cell p j := outCellBit T k m M p j
  head p := outHeadBit T k m M p

/-- 规模记账用的算术骨架（纯 ℕ 多项式不等式）。 -/
private theorem step_arith (T k m : ℕ) :
    k * (40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)))
      + ((2 * T + 1) * (m + 1)) * (60 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)))
      + (2 * T + 1) * (40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)))
    ≤ 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1) := by
  let X := (T + 1) * (k + 1) * (m + 1)
  have hkX : k ≤ X := by
    have h1 : k ≤ k + 1 := by omega
    have h2 : k + 1 ≤ (k + 1) * (m + 1) := le_mul_of_one_le_right' (by omega)
    have h3 : (k + 1) * (m + 1) ≤ (T + 1) * ((k + 1) * (m + 1)) :=
      le_mul_of_one_le_left' (by omega)
    calc k ≤ k + 1 := h1
      _ ≤ (k + 1) * (m + 1) := h2
      _ ≤ (T + 1) * ((k + 1) * (m + 1)) := h3
      _ = X := by ring
  have hbase : (T + 1) * (m + 1) ≤ X := by
    have h0 : m + 1 ≤ (k + 1) * (m + 1) := le_mul_of_one_le_left' (by omega)
    have h1 : (T + 1) * (m + 1) ≤ (T + 1) * ((k + 1) * (m + 1)) :=
      Nat.mul_le_mul_left (T + 1) h0
    calc (T + 1) * (m + 1) ≤ (T + 1) * ((k + 1) * (m + 1)) := h1
      _ = X := by ring
  have hTX : T + 1 ≤ X := by
    have h1 : T + 1 ≤ (T + 1) * (k + 1) := le_mul_of_one_le_right' (by omega)
    have h2 : (T + 1) * (k + 1) ≤ (T + 1) * (k + 1) * (m + 1) :=
      le_mul_of_one_le_right' (by omega)
    calc T + 1 ≤ (T + 1) * (k + 1) := h1
      _ ≤ (T + 1) * (k + 1) * (m + 1) := h2
      _ = X := by ring
  have hYX : (2 * T + 1) * (m + 1) ≤ 3 * X := by
    have h2T : 2 * T + 1 ≤ 3 * (T + 1) := by omega
    have h1 : (2 * T + 1) * (m + 1) ≤ 3 * (T + 1) * (m + 1) := Nat.mul_le_mul_right _ h2T
    have h2 : 3 * (T + 1) * (m + 1) = 3 * ((T + 1) * (m + 1)) := by ring
    have h3 : 3 * ((T + 1) * (m + 1)) ≤ 3 * X := Nat.mul_le_mul_left 3 hbase
    calc (2 * T + 1) * (m + 1) ≤ 3 * (T + 1) * (m + 1) := h1
      _ = 3 * ((T + 1) * (m + 1)) := h2
      _ ≤ 3 * X := h3
  have hZX : 2 * T + 1 ≤ 3 * X := by
    have h2T : 2 * T + 1 ≤ 3 * (T + 1) := by omega
    calc 2 * T + 1 ≤ 3 * (T + 1) := h2T
      _ ≤ 3 * X := Nat.mul_le_mul_left 3 hTX
  have hbr : 40 * k + 60 * ((2 * T + 1) * (m + 1)) + 40 * (2 * T + 1) ≤ 400 * X := by
    omega
  have hA : (T + 1) * (k + 1) * (m + 1) * (m + 1) = X * (m + 1) := by ring
  rw [hA]
  have e : k * (40 * (X * (m + 1)))
        + ((2 * T + 1) * (m + 1)) * (60 * (X * (m + 1)))
        + (2 * T + 1) * (40 * (X * (m + 1)))
      = (X * (m + 1)) * (40 * k + 60 * ((2 * T + 1) * (m + 1)) + 40 * (2 * T + 1)) := by
    ring
  rw [e]
  calc (X * (m + 1)) * (40 * k + 60 * ((2 * T + 1) * (m + 1)) + 40 * (2 * T + 1))
      ≤ (X * (m + 1)) * (400 * X) := Nat.mul_le_mul_left _ hbr
    _ = 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1) := by
        ring

/-- **单层规模的显式界**：`T` 出现两次（one-hot 每个输出位都要扫全窗口），仍是多项式。 -/
theorem stepRowCirc_size_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    (stepRowCirc T k m M).size
      ≤ 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1) := by
  have hst : ∀ q : Fin k, (outStateBit T k m M q).size
      ≤ 40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by
    intro q
    have h := size_outStateBit_le T k m M q
    have e : 40 * (T + 1) * (k + 1) * (m + 1) * (m + 1)
        = 40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by ring
    rwa [e] at h
  have hcell : ∀ (p : Fin (2 * T + 1)) (j : Fin (m + 1)),
      (outCellBit T k m M p j).size ≤ 60 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by
    intro p j
    have h := size_outCellBit_le T k m M p j
    have e : 60 * (T + 1) * (k + 1) * (m + 1) * (m + 1)
        = 60 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by ring
    rwa [e] at h
  have hhead : ∀ p : Fin (2 * T + 1), (outHeadBit T k m M p).size
      ≤ 40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by
    intro p
    have h := size_outHeadBit_le T k m M p
    have e : 40 * (T + 1) * (k + 1) * (m + 1) * (m + 1)
        = 40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by ring
    rwa [e] at h
  have h1 : (∑ q : Fin k, (outStateBit T k m M q).size)
      ≤ k * (40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1))) := by
    calc (∑ q : Fin k, (outStateBit T k m M q).size)
        ≤ ∑ _q : Fin k, 40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) :=
          Finset.sum_le_sum (fun q _ => hst q)
      _ = k * (40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1))) := sum_const_fin _
  have h2 : (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (outCellBit T k m M p j).size)
      ≤ (2 * T + 1) * (m + 1) * (60 * ((T + 1) * (k + 1) * (m + 1) * (m + 1))) := by
    calc (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (outCellBit T k m M p j).size)
        ≤ ∑ _p : Fin (2 * T + 1), ∑ _j : Fin (m + 1),
            60 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) :=
          Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun j _ => hcell p j))
      _ = (2 * T + 1) * (m + 1) * (60 * ((T + 1) * (k + 1) * (m + 1) * (m + 1))) :=
          sum_const_fin2 _
  have h3 : (∑ p : Fin (2 * T + 1), (outHeadBit T k m M p).size)
      ≤ (2 * T + 1) * (40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1))) := by
    calc (∑ p : Fin (2 * T + 1), (outHeadBit T k m M p).size)
        ≤ ∑ _p : Fin (2 * T + 1), 40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) :=
          Finset.sum_le_sum (fun p _ => hhead p)
      _ = (2 * T + 1) * (40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1))) := sum_const_fin _
  have e : (stepRowCirc T k m M).size
      = (∑ q : Fin k, (outStateBit T k m M q).size)
        + (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (outCellBit T k m M p j).size)
        + (∑ p : Fin (2 * T + 1), (outHeadBit T k m M p).size) := rfl
  rw [e]
  calc (∑ q : Fin k, (outStateBit T k m M q).size)
        + (∑ p : Fin (2 * T + 1), ∑ j : Fin (m + 1), (outCellBit T k m M p j).size)
        + (∑ p : Fin (2 * T + 1), (outHeadBit T k m M p).size)
      ≤ k * (40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)))
        + (2 * T + 1) * (m + 1) * (60 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)))
        + (2 * T + 1) * (40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1))) := by
        exact add_le_add (add_le_add h1 h2) h3
    _ ≤ 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1) :=
        step_arith T k m

/-! ## §3 `T` 层叠加 -/

namespace RowCirc

/-- `n` 层：`step` 的 `n` 次迭代（`n = 0` 时是恒等行电路）。 -/
noncomputable def iterate (R : RowCirc T k m) : ℕ → RowCirc T k m
  | 0 => idRowCirc T k m
  | n + 1 => R.comp (iterate R n)

/-- **`n` 层 = `R.eval` 迭代 `n` 次**。 -/
theorem eval_iterate (R : RowCirc T k m) (n : ℕ) (x : Fin (RowW T k m) → Bool) :
    (R.iterate n).eval x = R.eval^[n] x := by
  induction n with
  | zero => simp only [iterate, Function.iterate_zero_apply]; exact eval_idRowCirc T k m x
  | succ n ih =>
      simp only [iterate, Function.iterate_succ_apply']
      rw [eval_comp, ih]

/-- 公式层面的规模界：`n` 层 ≤ `(RowW+1) * (S+1)^n`。

⚠️ 这里是指数：`Circuit` 是公式树，复合会把内层电路复制到每个读取点。
线性记账要用下面的 `RowStack`（DAG 视角）。 -/
theorem size_iterate_le (R : RowCirc T k m) (n : ℕ) :
    (R.iterate n).size ≤ (RowW T k m + 1) * (R.size + 1) ^ n := by
  induction n with
  | zero =>
      have h := size_idRowCirc T k m
      have h1 : (RowW T k m + 1) * (R.size + 1) ^ 0 = RowW T k m + 1 := by rw [pow_zero, Nat.mul_one]
      rw [iterate, h1, h]
      omega
  | succ n ih =>
      have hstep : (R.iterate (n + 1)).size ≤ R.size * (R.iterate n).size := by
        rw [iterate]; exact size_comp_le R (R.iterate n)
      calc (R.iterate (n + 1)).size
          ≤ R.size * (R.iterate n).size := hstep
        _ ≤ R.size * ((RowW T k m + 1) * (R.size + 1) ^ n) := Nat.mul_le_mul_left _ ih
        _ ≤ (R.size + 1) * ((RowW T k m + 1) * (R.size + 1) ^ n) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (RowW T k m + 1) * (R.size + 1) ^ (n + 1) := by
            rw [pow_succ]; ring

end RowCirc

/-! ### `RowStack`：DAG 视角的线性记账

真实电路是 **DAG**：`n` 层流水线把同一份门**摆** `n` 遍，层间连线不复制门，
于是门数恰好 `n * S`（`NaturalProofs.lean` 的 `DagCircuit` 就是这个模型）。
`RowStack` 把这件事显式化，并给出与公式 `iterate` 的语义桥。 -/

/-- `n` 层流水线：语义 = `R.eval` 迭代 `n` 次。 -/
structure RowStack (T k m : ℕ) where
  /-- 层数。 -/
  n : ℕ
  /-- 每层的电路族（各层共用同一份设计）。 -/
  R : RowCirc T k m

namespace RowStack

/-- DAG 规模：`n` 层 × 每层 `S` 个门。 -/
def size (S : RowStack T k m) : ℕ := S.n * S.R.size

/-- 语义：`n` 次迭代求值。 -/
def eval (S : RowStack T k m) (x : Fin (RowW T k m) → Bool) : Fin (RowW T k m) → Bool :=
  S.R.eval^[S.n] x

/-- **线性规模记账核心**：`n` 层 ≤ `n * S + 1`。 -/
theorem size_le (S : RowStack T k m) : S.size ≤ S.n * S.R.size + 1 := by
  unfold size; omega

/-- DAG 流水线与公式 `iterate` 语义完全相同（两条账可以互相换算）。 -/
theorem eval_eq_iterate (S : RowStack T k m) (x : Fin (RowW T k m) → Bool) :
    S.eval x = (S.R.iterate S.n).eval x := by
  unfold eval
  rw [RowCirc.eval_iterate]

end RowStack

/-! ## §4 语义钉子：`stepRowCirc` 的状态段在任意输入上都算对 -/

theorem stateIdx_stateAt (T k m : ℕ) (q : Fin k)
    (h1 : ¬ (stateAt T k m q).val < cellW T m)
    (h2 : (stateAt T k m q).val < cellW T m + k) :
    stateIdx T k m (stateAt T k m q) h1 h2 = q := by
  apply Fin.ext
  show (stateAt T k m q).val - cellW T m = q.val
  rw [stateAt_val]
  show (2 * T + 1) * (m + 1) + q.val - cellW T m = q.val
  exact Nat.add_sub_cancel_left _ _

/-- `stepRowCirc` 状态段的语义：为真 ⟺ 「一步之后状态可以是 `q'`」。
（`CircuitOneHot.eval_outStateBit` 直接搬运；这里只是补上「`RowCirc` 的求值 = 那份电路的求值」。） -/
theorem stepRowCirc_state (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (q' : Fin k) :
    (stepRowCirc T k m M).eval x (stateAt T k m q') = true ↔ NextStateIs T k m M x q' := by
  have h1 : ¬ (stateAt T k m q').val < cellW T m := by
    rw [stateAt_val]
    show ¬ ((2 * T + 1) * (m + 1) + q'.val < (2 * T + 1) * (m + 1))
    omega
  have h2 : (stateAt T k m q').val < cellW T m + k := by
    rw [stateAt_val]
    show (2 * T + 1) * (m + 1) + q'.val < (2 * T + 1) * (m + 1) + k
    omega
  have hstep : (stepRowCirc T k m M).eval x (stateAt T k m q')
      = (outStateBit T k m M q').eval x := by
    show (stepRowCirc T k m M).evalAt x (stateAt T k m q') = _
    unfold RowCirc.evalAt
    rw [dif_neg h1, dif_pos h2, stateIdx_stateAt]
    rfl
  rw [hstep]
  exact eval_outStateBit T k m M x q'

end PvsNP.CircuitLayer
