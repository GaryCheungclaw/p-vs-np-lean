import PvsNP.NaturalProofs
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-!
# 步骤二 · L1 双射层：真值表、计数、块拼接

`NOTES_S2_NATURAL_SPEC.md` §3.2 / §4 线 A 的交付物。本文件不修改任何既有 `.lean`，
只 import `PvsNP.NaturalProofs`。

## 交付

1. `truthTable_length`   —— 真值表长度 = `2 ^ n`
2. `truthTable_injective` —— `truthTable` 是单射（构造 `bitIndexOf`，LSB-first 反解）
3. `card_boolFn`          —— `Fintype.card (BoolFn n) = 2 ^ (2 ^ n)`
4. `truthTable_concatFn`  —— 块拼接：块真值表按块号顺序首尾相接

## ⚠️ 关于第 4 条：任务卡给的类型有两处不成立，已做最小修正（内容未放宽）

任务卡原文

```
def concatFn {k n} (g : Fin (2 ^ k) → BoolFn n) : (Fin (2 ^ k) × Fin n) → Bool :=
  fun p => g p.1 p.2
theorem truthTable_concatFn ... :
    truthTable (fun p : Fin (2 ^ k) × Fin n => concatFn g p) = ...
```

1. **`g p.1 p.2` 类型不成立**：`g p.1 : BoolFn n = (Fin n → Bool) → Bool` 要一个向量，
   而 `p.2 : Fin n` 是一个下标。正确取法是先按 LSB-first 把 `p.2` 展开成输入向量
   （这就是本条要证的「块内偏移 ↔ 输入」关系）。
2. **乘积第二个分量应是 `Fin (2 ^ n)` 而不是 `Fin n`**：一块有 `2 ^ n` 个真值表项。
3. **`truthTable` 的域必须是 `Fin m`**：`truthTable` 的定义是
   `BoolFn m = (Fin m → Bool) → Bool`，乘积类型不是这种形状，故
   `truthTable (fun p : Fin (2 ^ k) × Fin n => ...)` 无法通过类型检查。

因此本文件的写法（内容等价，只是把类型修正成可编译的版本）：

- `concatFn g : (Fin (2^k) × Fin (2^n)) → Bool`，逐点 `concatFn g p = g p.1 (testBit p.2 ·)`；
- `concatFnSplit g : BoolFn (k + n)`：低 `n` 位（`offsetOf`）喂给块、高 `k` 位（`blockOf`）选块，
  即 `Fin (k+n) ≃ (Fin (2^k)) × (Fin (2^n))` 的位拆分；
- 主恒等式对 `concatFnSplit` 陈述，并由 `concatFnSplit_apply` 把逐点公式接回 `concatFn`。

块序为「块号在低位之后」：总索引 `q = i * 2^n + r`（块号 `i` 是高位、块内偏移 `r` 是低位），
与 `truthTable` 的 LSB-first 约定及 `List.ofFn_mul` 的分组顺序一致。

第 5 条（可选）落地为 `truthTable_concatFn_prod`：用 `finProdFinEquiv` 把
`Fin (2^k) × Fin (2^n)` 搬到 `Fin (2^k * 2^n)` 后同一恒等式成立。
-/

namespace PvsNP.Natural

open Classical

/-! ## 1. 真值表长度 -/

theorem truthTable_length {n : ℕ} (f : BoolFn n) : (truthTable f).length = 2 ^ n := by
  simp [truthTable]

/-- `truthTable` 就是 `List.ofFn`：第 `j` 项 = `f (testBit j)`。 -/
theorem truthTable_eq_ofFn {n : ℕ} (f : BoolFn n) :
    truthTable f = List.ofFn fun j : Fin (2 ^ n) => f (fun i => Nat.testBit j.val i.val) := by
  apply List.ext_getElem
  · simp [truthTable]
  · intro i _ _
    simp only [truthTable, List.getElem_map, List.getElem_ofFn, List.getElem_finRange]
    rfl

/-! ## 2. `bitIndexOf`：把输入向量打包成 `2 ^ n` 以内的自然数（LSB-first） -/

/-- 把 `x : Fin n → Bool` 视为二进制数（下标 0 是最低位）。 -/
def bitIndexOf {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

/-- `bitIndexOf` 与 Batteries 的 `Nat.ofBits` 一致。 -/
theorem bitIndexOf_eq_ofBits {n : ℕ} (x : Fin n → Bool) :
    bitIndexOf x = Nat.ofBits x := by
  induction n with
  | zero => simp [bitIndexOf, Nat.ofBits_zero]
  | succ n ih =>
    rw [bitIndexOf, Nat.ofBits_succ, Fin.sum_univ_succ]
    have h1 : (∑ i : Fin n, (if x i.succ then 2 ^ ((i.succ : Fin (n + 1)) : ℕ) else 0))
        = 2 * ∑ i : Fin n, (if x i.succ then 2 ^ ((i : Fin n) : ℕ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fin.val_succ, pow_succ]
      split <;> ring
    have h2 : (if x 0 then 2 ^ ((0 : Fin (n + 1)) : ℕ) else 0) = (x 0).toNat := by
      rw [Fin.val_zero, pow_zero]
      cases x 0 <;> rfl
    have h3 : bitIndexOf (x ∘ Fin.succ) =
        ∑ i : Fin n, (if x i.succ then 2 ^ ((i : Fin n) : ℕ) else 0) := rfl
    rw [h1, h2, ← ih, h3]
    ring

/-- `bitIndexOf` 的第 `i` 位还原 `x i`。 -/
theorem testBit_bitIndexOf {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Nat.testBit (bitIndexOf x) i.val = x i := by
  rw [bitIndexOf_eq_ofBits, Nat.testBit_ofBits_lt x i.val i.isLt]

/-- `bitIndexOf` 落在 `2 ^ n` 以内。 -/
theorem bitIndexOf_lt_two_pow {n : ℕ} (x : Fin n → Bool) :
    bitIndexOf x < 2 ^ n := by
  rw [bitIndexOf_eq_ofBits]
  exact Nat.ofBits_lt_two_pow x

/-- 向量 `fun i => testBit (bitIndexOf x) i` 就是 `x` 本身。 -/
theorem bitIndexOf_vec {n : ℕ} (x : Fin n → Bool) :
    (fun i : Fin n => Nat.testBit (bitIndexOf x) i.val) = x := by
  funext i
  exact testBit_bitIndexOf x i

/-! ## 3. `truthTable` 单射 -/

theorem truthTable_injective {n : ℕ} : Function.Injective (truthTable (n := n)) := by
  intro f g h
  rw [truthTable_eq_ofFn] at h
  rw [truthTable_eq_ofFn] at h
  have h' := List.ofFn_inj.mp h
  funext x
  have hx := congrFun h' ⟨bitIndexOf x, bitIndexOf_lt_two_pow x⟩
  rw [bitIndexOf_vec x] at hx
  exact hx

/-! ## 4. 计数 -/

theorem card_boolFn (n : ℕ) : Fintype.card (BoolFn n) = 2 ^ (2 ^ n) := by
  change Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n)
  rw [Fintype.card_fun, Fintype.card_fun]
  simp [Fintype.card_fin, Fintype.card_bool]


/-! ## 5. 块拼接

总索引拆成 `q = i * 2 ^ n + r`：`i` 是块号（高位），`r` 是块内偏移（低位）。
这与 `truthTable` 的 LSB-first 约定一致（低位在前），也与 `List.ofFn_mul` 的分组顺序一致。 -/

section Concat

variable {k n : ℕ}

/-- 乘积域上的拼接：(块号, 块内下标) 处的真值表项。

⚠️ 任务卡原文写 `fun p => g p.1 p.2`，类型不成立（`g p.1 : BoolFn n` 要一个向量
`Fin n → Bool`，而 `p.2 : Fin n`）。这里取它在索引层的正确含义：`p.2` 按 LSB-first
展开成输入向量后喂给第 `p.1` 块。 -/
def concatFn (g : Fin (2 ^ k) → BoolFn n) : (Fin (2 ^ k) × Fin (2 ^ n)) → Bool :=
  fun p => g p.1 (fun i => Nat.testBit p.2.val i.val)

/-- 逐点公式。 -/
theorem concatFn_apply (g : Fin (2 ^ k) → BoolFn n) (p : Fin (2 ^ k) × Fin (2 ^ n)) :
    concatFn g p = g p.1 (fun i => Nat.testBit p.2.val i.val) := rfl

/-- 把 `Fin (k + n) → Bool` 的高 `k` 位打包成块号（LSB-first）。 -/
def blockOf (x : Fin (k + n) → Bool) : Fin (2 ^ k) :=
  ⟨Nat.ofBits fun i : Fin k => x ⟨n + i.val, by omega⟩, Nat.ofBits_lt_two_pow _⟩

/-- 把低 `n` 位打包成块内下标（LSB-first）。 -/
def offsetOf (x : Fin (k + n) → Bool) : Fin (2 ^ n) :=
  ⟨Nat.ofBits fun i : Fin n => x ⟨i.val, by omega⟩, Nat.ofBits_lt_two_pow _⟩

/-- `concatFn` 在真值表友好的输入表示下：低 `n` 位喂块，高 `k` 位选块。 -/
def concatFnSplit (g : Fin (2 ^ k) → BoolFn n) : BoolFn (k + n) :=
  fun x => concatFn g (blockOf x, offsetOf x)

theorem concatFnSplit_apply (g : Fin (2 ^ k) → BoolFn n) (x : Fin (k + n) → Bool) :
    concatFnSplit g x = concatFn g (blockOf x, offsetOf x) := rfl

/-! ### 位拆分的小引理 -/

/-- 低位：`q % 2 ^ n` 在 `n` 位以内的位与 `q` 相同。 -/
theorem testBit_low {n : ℕ} (q : ℕ) (r : Fin n) :
    Nat.testBit (q % 2 ^ n) r.val = Nat.testBit q r.val := by
  rw [Nat.testBit_mod_two_pow]
  simp [r.isLt]

/-- 高位：把第 `n, n+1, …` 位打包，得到 `q / 2 ^ n`（多余的更高位被模掉）。 -/
theorem ofBits_high (q : ℕ) :
    Nat.ofBits (fun i : Fin k => Nat.testBit q (n + i.val)) = q / 2 ^ n % 2 ^ k := by
  rw [← Nat.ofBits_testBit (q / 2 ^ n) k]
  congr 1
  funext i
  rw [Nat.add_comm n (i : ℕ), Nat.testBit_add]

/-- `q < 2 ^ k * 2 ^ n ⇒ q / 2 ^ n < 2 ^ k`。 -/
theorem div_two_pow_lt (q : ℕ) (hq : q < 2 ^ k * 2 ^ n) : q / 2 ^ n < 2 ^ k := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]
  exact hq

/-- 同上，输入是 `2 ^ (k + n)` 的上界。 -/
theorem div_two_pow_lt' (q : ℕ) (hq : q < 2 ^ (k + n)) : q / 2 ^ n < 2 ^ k := by
  rw [pow_add] at hq
  exact div_two_pow_lt q hq

/-- `blockOf` 在 `truthTable` 给出的位向量上就是 `q / 2 ^ n`。 -/
theorem blockOf_bits (q : ℕ) (hq : q < 2 ^ k * 2 ^ n) :
    blockOf (k := k) (n := n) (fun i : Fin (k + n) => Nat.testBit q i.val)
      = ⟨q / 2 ^ n, div_two_pow_lt q hq⟩ := by
  apply Fin.ext
  show Nat.ofBits (fun i : Fin k => Nat.testBit q (n + i.val)) = q / 2 ^ n
  rw [ofBits_high, Nat.mod_eq_of_lt (div_two_pow_lt q hq)]

/-- `offsetOf` 在 `truthTable` 给出的位向量上就是 `q % 2 ^ n`。 -/
theorem offsetOf_bits (q : ℕ) :
    offsetOf (k := k) (n := n) (fun i : Fin (k + n) => Nat.testBit q i.val)
      = ⟨q % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
  apply Fin.ext
  show Nat.ofBits (fun i : Fin n => Nat.testBit q i.val) = q % 2 ^ n
  exact Nat.ofBits_testBit q n

/-- 拼接函数的逐点公式（`q` 是全局索引）。 -/
theorem concatFnSplit_bits (g : Fin (2 ^ k) → BoolFn n) (q : ℕ) (hq : q < 2 ^ (k + n)) :
    concatFnSplit g (fun i : Fin (k + n) => Nat.testBit q i.val)
      = g ⟨q / 2 ^ n, div_two_pow_lt' q hq⟩ (fun r : Fin n => Nat.testBit (q % 2 ^ n) r.val) := by
  have hq' : q < 2 ^ k * 2 ^ n := by rw [pow_add] at hq; exact hq
  have hb : blockOf (k := k) (n := n) (fun i : Fin (k + n) => Nat.testBit q i.val)
      = ⟨q / 2 ^ n, div_two_pow_lt' q hq⟩ := by
    rw [blockOf_bits q hq']
  have ho : offsetOf (k := k) (n := n) (fun i : Fin (k + n) => Nat.testBit q i.val)
      = ⟨q % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := offsetOf_bits q
  rw [concatFnSplit, concatFn, hb, ho]

/-! ### 主恒等式 -/

theorem truthTable_concatFn (g : Fin (2 ^ k) → BoolFn n) :
    truthTable (concatFnSplit g) =
      (List.ofFn fun j : Fin (2 ^ k) => truthTable (g j)).flatten := by
  rw [truthTable_eq_ofFn]
  have hR : (List.ofFn fun j : Fin (2 ^ k) => truthTable (g j)).flatten
      = List.ofFn (fun q : Fin (2 ^ k * 2 ^ n) =>
          g ⟨q.val / 2 ^ n, div_two_pow_lt q.val q.isLt⟩
            (fun r : Fin n => Nat.testBit (q.val % 2 ^ n) r.val)) := by
    simp only [truthTable_eq_ofFn]
    conv_rhs => rw [List.ofFn_mul (f := fun q : Fin (2 ^ k * 2 ^ n) =>
      g ⟨q.val / 2 ^ n, div_two_pow_lt q.val q.isLt⟩
        (fun r : Fin n => Nat.testBit (q.val % 2 ^ n) r.val))]
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    apply List.ofFn_inj.mpr
    funext r
    have hdiv : ((i : ℕ) * 2 ^ n + (r : ℕ)) / 2 ^ n = (i : ℕ) := by
      rw [Nat.mul_comm (i : ℕ) (2 ^ n), Nat.mul_add_div (Nat.two_pow_pos n),
        Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hmod : ((i : ℕ) * 2 ^ n + (r : ℕ)) % 2 ^ n = (r : ℕ) := by
      rw [Nat.mul_comm (i : ℕ) (2 ^ n), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hbound : (i : ℕ) * 2 ^ n + (r : ℕ) < 2 ^ k * 2 ^ n := by
      have h1 : ((i : ℕ) + 1) * 2 ^ n ≤ 2 ^ k * 2 ^ n :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
      have h2 : (i : ℕ) * 2 ^ n + (r : ℕ) < ((i : ℕ) + 1) * 2 ^ n := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left r.isLt _
      exact lt_of_lt_of_le h2 h1
    have hidx : (⟨((i : ℕ) * 2 ^ n + (r : ℕ)) / 2 ^ n,
        div_two_pow_lt ((i : ℕ) * 2 ^ n + (r : ℕ)) hbound⟩ : Fin (2 ^ k)) = i := by
      apply Fin.ext
      simp only [hdiv]
    simp only [hidx, hmod]
  rw [hR]
  conv_rhs => rw [List.ofFn_congr (m := 2 ^ k * 2 ^ n) (n := 2 ^ (k + n)) (by rw [pow_add])]
  apply List.ofFn_inj.mpr
  funext q
  simp only [Fin.val_cast]
  exact concatFnSplit_bits g q.val q.isLt

/-! ## 5b. 可选：换成乘积下标（`finProdFinEquiv`）后同一恒等式 -/

theorem truthTable_concatFn_prod (g : Fin (2 ^ k) → BoolFn n) :
    truthTable (concatFnSplit g)
      = List.ofFn (fun q : Fin (2 ^ k * 2 ^ n) => concatFn g (finProdFinEquiv.symm q)) := by
  rw [truthTable_eq_ofFn]
  conv_rhs => rw [List.ofFn_congr (m := 2 ^ k * 2 ^ n) (n := 2 ^ (k + n)) (by rw [pow_add])]
  apply List.ofFn_inj.mpr
  funext q
  rw [concatFnSplit_bits g q.val q.isLt]
  simp only [concatFn, finProdFinEquiv_symm_apply]
  congr 1

end Concat

/-! ## 6. 小例核对（`k = 1, n = 2`，手工列出 8 位表）与公理检查 -/

/-- 具体例子：第 0 块取 `x 0`，第 1 块取 `!x 1`。 -/
def demoG : Fin 2 → BoolFn 2 := fun j =>
  match j with
  | 0 => fun x => x 0
  | 1 => fun x => !(x 1)

/-- `k = 1, n = 2` 的真值表：`[0,1,0,1] ++ [1,1,0,0]`，与块拼接一致。 -/
example : truthTable (concatFnSplit (k := 1) (n := 2) demoG)
    = [false, true, false, true, true, true, false, false] := by
  decide

example : truthTable (concatFnSplit (k := 1) (n := 2) demoG)
    = (List.ofFn fun j : Fin 2 => truthTable (demoG j)).flatten :=
  truthTable_concatFn (k := 1) (n := 2) demoG

#print axioms truthTable_length
#print axioms truthTable_injective
#print axioms card_boolFn
#print axioms truthTable_concatFn
#print axioms truthTable_concatFn_prod

end PvsNP.Natural
