/-
  PvsNP/AlgOracleBit.lean

  代数 oracle 的**位编码**实现（S2-N40）。

  背景：Aaronson–Wigderson 的代数 oracle 一次要回答**一个域元素**，
  可现有 `OTM` 的 oracle 回答类型**硬绑 `Bool`**（`.wr` 出现 777 次，动它等于动地基）。
  唯一诚实的解法：把「一次查询一个域元素」拆成「一次查询一位」——
  机器问 `(点, 第 j 位)`，oracle 回答那一位。于是回答始终是 `Bool`，模型一行不改。

  §1  布尔函数 → 低次（多线性）扩展 `extPoly` 及其语义
  §2  域元素 ↔ 位串（`encVal` / `decVal`，低位在前）
  §3  查询编码 `encQuery` / `decQuery`（`m` 个域元素 + 一个位下标 → 位串）
  §4  `algOracleBit`：位编码版代数 oracle + 三条契约
  §5  诚实边界：位编码不是免费的，一次域元素查询 = `m·nbits` 次位查询

  设计要点：**不改 `OTM`**；oracle 形状仍是 `List Bool → Bool`。
  位串一律低位在前（LSB-first），与 `CircuitSim` 中的 `encVal` 口径一致。
-/
import PvsNP.AlgModel

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 布尔函数的低次（多线性）扩展 -/

/-- 布尔函数 `f` 的低次扩展：把 `true/false` 映成 `1/0`，再取多线性扩展。 -/
noncomputable def extPoly {m : ℕ} (R : Type*) [CommRing R] (f : (Fin m → Bool) → Bool) :
    MvPolynomial (Fin m) R :=
  mulExt (R := R) (fun x => if f x then (1 : R) else 0)

/-- 低次扩展仍多线性。 -/
theorem extPoly_multilinear {m : ℕ} (R : Type*) [CommRing R] (f : (Fin m → Bool) → Bool) :
    Multilinear (extPoly (m := m) R f) :=
  mulExt_multilinear _

/-- 语义：在布尔立方体点上，`extPoly` 与 `f` 的 `1/0` 化完全一致。 -/
theorem extPoly_eval_cube {m : ℕ} (R : Type*) [CommRing R] (f : (Fin m → Bool) → Bool)
    (x : Fin m → Bool) :
    MvPolynomial.eval (cubePt (R := R) x) (extPoly (m := m) R f)
      = if f x then (1 : R) else 0 := by
  unfold extPoly
  rw [mulExt_eval]

/-! ## §2 域元素 ↔ 位串 -/

/-- 把自然数 `v` 编成 `nbits` 位（低位在前）。 -/
def encBits (nbits v : ℕ) : List Bool :=
  (List.range nbits).map (fun j => v.testBit j)

@[simp] theorem encBits_length (nbits v : ℕ) : (encBits nbits v).length = nbits := by
  simp [encBits]

/-- 把 `a : ZMod p` 编成 `nbits` 位（低位在前，取自 `a.val`）。 -/
def encVal (p nbits : ℕ) (a : ZMod p) : List Bool :=
  encBits nbits a.val

@[simp] theorem encVal_length (p nbits : ℕ) (a : ZMod p) : (encVal p nbits a).length = nbits := by
  simp [encVal]

/-- 位串解回 `ZMod p`，越界（`≥ p`）返回 `none`。 -/
def decVal (p : ℕ) (w : List Bool) : Option (ZMod p) :=
  let v := Nat.ofBits (fun i : Fin w.length => w.getD i.val false)
  if h : v < p then some ((v : ZMod p)) else none

/-- `encVal` 的第 `j` 位就是 `a.val` 的第 `j` 位。 -/
theorem encVal_getD (p nbits : ℕ) (a : ZMod p) (j : Fin nbits) :
    (encVal p nbits a).getD j.val false = a.val.testBit j.val := by
  simp [encVal, encBits, List.getD_eq_getElem?_getD]

/-- **§2 往返**：`nbits` 够放下 `a.val` 时，`decVal ∘ encVal = some`。 -/
theorem decVal_encVal {p : ℕ} (hp : 0 < p) (nbits : ℕ) (a : ZMod p) (h : a.val < 2 ^ nbits) :
    decVal p (encVal p nbits a) = some a := by
  haveI : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  have hof : Nat.ofBits (fun i : Fin (encVal p nbits a).length =>
      (encVal p nbits a).getD i.val false) = a.val := by
    rw [encVal_length]
    have hfun : (fun i : Fin nbits => (encVal p nbits a).getD i.val false)
        = fun i : Fin nbits => a.val.testBit i.val := by
      funext i
      exact encVal_getD p nbits a i
    rw [hfun, Nat.ofBits_testBit, Nat.mod_eq_of_lt h]
  have hlt : a.val < p := ZMod.val_lt a
  simp only [decVal]
  rw [hof]
  simp [hlt]

/-- `decVal` 成功解出的元素，其 `val` 一定 `< p`。 -/
theorem decVal_some_lt {p : ℕ} {w : List Bool} {a : ZMod p}
    (h : decVal p w = some a) : a.val < p := by
  simp only [decVal] at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    subst h
    rw [ZMod.val_cast_of_lt hv]
    exact hv
  · simp at h

/-! ## §3 查询编码：`m` 个域元素 + 一个位下标 -/

/-- 一次查询 = `m` 个域元素 + 一个位下标，整体编成一条位串（低位在前）。
    位置 `t < m·nbits` 取第 `t / nbits` 个元素的第 `t % nbits` 位；
    位置 `t ≥ m·nbits` 取位下标 `j` 的第 `t - m·nbits` 位。 -/
def encQuery (p nbits m : ℕ) (x : Fin m → ZMod p) (j : ℕ) : List Bool :=
  (List.range ((m+1)*nbits)).map (fun t =>
    if ht : t < m * nbits then
      (x ⟨t / nbits, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩).val.testBit (t % nbits)
    else j.testBit (t - m * nbits))

@[simp] theorem encQuery_length (p nbits m : ℕ) (x : Fin m → ZMod p) (j : ℕ) :
    (encQuery p nbits m x j).length = (m + 1) * nbits := by
  simp [encQuery]

/-- 解码：格式不对（长度不符、某元素 `≥ p`）返回 `none`。 -/
def decQuery (p nbits m : ℕ) : List Bool → Option ((Fin m → ZMod p) × ℕ) :=
  fun w =>
    if h : w.length = (m+1)*nbits then
      if hall : (∀ i : Fin m,
          Nat.ofBits (fun k : Fin nbits => w.getD (nbits * i.val + k.val) false) < p) then
        some (fun i => ((Nat.ofBits (fun k : Fin nbits => w.getD (nbits * i.val + k.val) false) : ZMod p)),
              Nat.ofBits (fun k : Fin nbits => w.getD (m * nbits + k.val) false))
      else none
    else none

/-- 元素位的读取：`encQuery` 在第 `nbits·i + k` 位放的是元素 `i` 的第 `k` 位。 -/
theorem encQuery_elem_getD (p nbits m : ℕ) (x : Fin m → ZMod p) (j : ℕ)
    (i : Fin m) (k : Fin nbits) (hnb : 0 < nbits) :
    (encQuery p nbits m x j).getD (nbits * i.val + k.val) false = (x i).val.testBit k.val := by
  have hpos : nbits * i.val + k.val < (m+1)*nbits := by
    have := i.isLt; have := k.isLt; nlinarith [Nat.zero_le m]
  have hlt : nbits * i.val + k.val < m * nbits := by
    have := i.isLt; have := k.isLt; nlinarith [Nat.zero_le m]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [encQuery] using hpos),
    Option.getD_some]
  simp only [encQuery, List.getElem_map, List.getElem_range]
  rw [dif_pos hlt]
  have hdiv : (nbits * i.val + k.val) / nbits = i.val := by
    rw [Nat.mul_add_div hnb, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  have hmod : (nbits * i.val + k.val) % nbits = k.val := by
    rw [Nat.mul_comm nbits i.val]; exact Nat.mul_add_mod_of_lt k.isLt
  have hidx : (⟨(nbits * i.val + k.val) / nbits, by rw [hdiv]; exact i.isLt⟩ : Fin m) = i := by
    ext; exact hdiv
  rw [hidx, hmod]

/-- 位下标的读取：`encQuery` 在第 `m·nbits + k` 位放的是 `j` 的第 `k` 位。 -/
theorem encQuery_j_getD (p nbits m : ℕ) (x : Fin m → ZMod p) (j : ℕ) (k : Fin nbits) :
    (encQuery p nbits m x j).getD (m * nbits + k.val) false = j.testBit k.val := by
  have hpos : m * nbits + k.val < (m+1)*nbits := by have := k.isLt; nlinarith
  have hge : ¬ (m * nbits + k.val < m * nbits) := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [encQuery] using hpos),
    Option.getD_some]
  simp only [encQuery, List.getElem_map, List.getElem_range]
  rw [dif_neg hge]
  congr 1; omega

/-- **§3 往返**：`decQuery ∘ encQuery = some`，前提是每个元素的 `val`、以及位下标都放得进 `nbits` 位。 -/
theorem decQuery_encQuery {p m nbits : ℕ} (hp : 0 < p) (hnb : 0 < nbits) (x : Fin m → ZMod p) (j : ℕ)
    (hx : ∀ i, (x i).val < 2 ^ nbits) (hj : j < 2 ^ nbits) :
    decQuery p nbits m (encQuery p nbits m x j) = some (x, j) := by
  haveI : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  have hlen : (encQuery p nbits m x j).length = (m+1)*nbits := by simp [encQuery]
  have hElem : ∀ i : Fin m,
      Nat.ofBits (fun k : Fin nbits => (encQuery p nbits m x j).getD (nbits * i.val + k.val) false)
        = (x i).val := by
    intro i
    have hfun : (fun k : Fin nbits => (encQuery p nbits m x j).getD (nbits * i.val + k.val) false)
        = (fun k : Fin nbits => (x i).val.testBit k.val) := by
      funext k; exact encQuery_elem_getD p nbits m x j i k hnb
    rw [hfun, Nat.ofBits_testBit, Nat.mod_eq_of_lt (hx i)]
  have hJ : Nat.ofBits (fun k : Fin nbits => (encQuery p nbits m x j).getD (m * nbits + k.val) false)
      = j := by
    have hfun : (fun k : Fin nbits => (encQuery p nbits m x j).getD (m * nbits + k.val) false)
        = (fun k : Fin nbits => j.testBit k.val) := by
      funext k; exact encQuery_j_getD p nbits m x j k
    rw [hfun, Nat.ofBits_testBit, Nat.mod_eq_of_lt hj]
  simp only [decQuery]
  rw [dif_pos hlen, dif_pos (by intro i; rw [hElem i]; exact ZMod.val_lt (x i))]
  simp only [hElem, hJ, ZMod.natCast_zmod_val]

/-! ## §4 代数 oracle（位编码版） -/

/-- **代数 oracle（位编码版）**：问 `(点, 第 j 位)`，回答第 `j` 位。
    解码失败一律答 `false`（安全缺省）。回答始终是 `Bool`，可直接喂 `OTM.ostep`。 -/
noncomputable def algOracleBit (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) : List Bool → Bool :=
  fun w => match decQuery p nbits m w with
    | none => false
    | some (x, j) => ((MvPolynomial.eval x (extPoly (m := m) (ZMod p) f))).val.testBit j

/-- `cubePt` 的取值 `0/1` 一定放得进 `nbits` 位（`nbits > 0`）。 -/
theorem cubePt_val_lt {p nbits : ℕ} [Fact p.Prime] (hnb : 0 < nbits) {m : ℕ}
    (x : Fin m → Bool) (i : Fin m) : (cubePt (R := ZMod p) x i).val < 2 ^ nbits := by
  have hp1 : 1 < 2 ^ nbits := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ nbits := by apply Nat.pow_le_pow_right <;> omega
  unfold cubePt
  split
  · rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by norm_num,
      ZMod.val_cast_of_lt (by have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le; omega)]
    exact hp1
  · simp

/-- **① 语义**：在立方体点上，位编码 oracle 的第 `j` 位与原函数的 `1/0` 化完全一致。 -/
theorem algOracleBit_cube {p nbits : ℕ} (hp : 0 < p) [Fact p.Prime] (hnb : 0 < nbits) {m : ℕ}
    (f : (Fin m → Bool) → Bool) (x : Fin m → Bool) (j : ℕ) (hj : j < nbits) :
    algOracleBit p nbits m f (encQuery p nbits m (cubePt (R := ZMod p) x) j)
      = (if f x then (1 : ZMod p) else 0).val.testBit j := by
  have hx : ∀ i, (cubePt (R := ZMod p) x i).val < 2 ^ nbits := fun i => cubePt_val_lt hnb x i
  have hj' : j < 2 ^ nbits := lt_trans hj Nat.lt_two_pow_self
  unfold algOracleBit
  rw [decQuery_encQuery hp hnb (cubePt (R := ZMod p) x) j hx hj']
  simp only []
  rw [extPoly_eval_cube]

/-- **② 它确实是 `Bool → Bool`**：任何输入都只给出 `true` 或 `false`。 -/
theorem algOracleBit_isBool (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) :
    ∀ w : List Bool, algOracleBit p nbits m f w = true ∨ algOracleBit p nbits m f w = false := by
  intro w
  unfold algOracleBit
  cases h : decQuery p nbits m w with
  | none => exact Or.inr rfl
  | some xj =>
      obtain ⟨x, j⟩ := xj
      cases hb : ((MvPolynomial.eval x (extPoly (m := m) (ZMod p) f))).val.testBit j <;>
        simp [hb]

/-- **③ 形状检查**：位编码 oracle 可直接作为 `OTM.ostep` 的 oracle 参数，无需改动 `OTM`。 -/
noncomputable def ostep_with_bitOracle {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) (c : OCfg Q Γ) : OCfg Q Γ :=
  M.ostep (algOracleBit p nbits m f) c

/-! ## §5 诚实边界：位编码不是免费的 -/

/-- 一次「域元素查询」实际花掉 `m·nbits + nbits` 次**位**查询：
    `m` 个域元素各 `nbits` 位，外加位下标本身 `nbits` 位。
    「一次域元素查询 = `m·nbits` 次位查询」这个因子必须在复杂度记账里出现，不能白拿。 -/
theorem encQuery_bit_cost (p nbits m : ℕ) (x : Fin m → ZMod p) (j : ℕ) :
    (encQuery p nbits m x j).length = m * nbits + nbits := by
  rw [encQuery_length]; ring

/-- 域元素负载 `m·nbits` 位不超过总位数 `(m+1)·nbits`（那多出来的 `nbits` 是位下标本身）。 -/
theorem query_bit_load_le (m nbits : ℕ) : m * nbits ≤ (m + 1) * nbits := by
  apply Nat.mul_le_mul_right
  omega

/-- 因子不为零：非平凡的「多元素、非零位宽」查询确实要花至少一次位查询。 -/
theorem query_count_factor (m nbits : ℕ) (hm : 0 < m) (hnb : 0 < nbits) :
    1 ≤ m * nbits :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hm) (Nat.pos_iff_ne_zero.mp hnb))

end PvsNP
