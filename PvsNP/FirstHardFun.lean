/-
  PvsNP/FirstHardFun.lean — M2q：给计数法一个**规范见证**（canonical witness）

  `CountingBound.exists_hard_function`（commit `6a434c0`）只说「**存在**某个布尔函数
  算不出来」——证明是鸽笼，指不出是哪一个。这份文件把它变成**可指名**的对象：
  按固定枚举的**第一个**（`Nat.find`）。

  ## 做了什么（任务书 1–7）

  1. `funBits`：真值表 ↔ n 元布尔函数的**双向编码**
     `((Fin n → Bool) → Bool) ≃ (Fin (2^n) → Bool)`，由 `finFunctionFinEquiv`
     （`(Fin n → Fin 2) ≃ Fin (2^n)`）+ `finTwoEquiv` 拼成，往返由 `Equiv` 定律给出。
  2. `hardPred n s f`：`f` 算不出来（`∀ 电路 c, eval c ≠ f`）。
  3. `ttEquivFin`：真值表空间 `Fin (2^n) → Bool` 编号成 `Fin (2^(2^n))`
     （`Fintype.equivFin` + `card_bool_funs` 对齐基数）；`nthFun n k` 是反向枚举。
  4. `firstIndex` / `firstHardFun`：`Nat.find` 取**编号最小**的硬函数。
  5. 性质：`firstHardFun_hard`（`Nat.find_spec`）、`firstHardFun_not_computable`、
     `firstHardFun_canonical`（`Nat.find_min`：更小号的**都能**算出来）、
     `firstHardFun_code`（见证的编号**就是** `firstIndex`）。
  6. `FirstHardFunNotConstructive`：**判断，不是定理**（§6）。
  7. `#eval`：n = 2 的 `funBits` 往返抽样。

  ## 诚实边界（必读）

  * **「第一个」的含义**：本文件的序 = `Fintype.equivFin` 的**编号序**。固定枚举下
    「第一个」良定义、规范；但它**不是**真值表的二进制字典序——后者要对
    `Nat.testBit` 的和做位提取（`(∑ g i · 2^i).testBit j = g j`），本轮没做。
    升级只需把 `ttEquivFin` 换成显式二进制编号，§4 定理原样成立。
  * **非构造性**：`firstHardFun` 是 `noncomputable`（`Fintype.equivFin` 与 `Nat.find`
    都用 `Classical.choice`），`#print axioms` 可见（§7）。「不存在任何算法」这半句
    **没有**形式化（需计算模型），见 §6 的占位 `Prop`。
  * **建模差异（不是弱化）**：电路沿用 `CountingBound.CircuitCode n s`——**恰好 `s`
    个门**（可补常数门，覆盖 `size ≤ s`），**无深度参数**。任务书的
    `Circuit n d` + `size c ≤ s` 在本模型里就是 `CircuitCode n s`；
    `exists_hard_function` 本来就在这个模型上证（深度另有 `DepthCounting`：无关）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.CountingBound
import PvsNP.DepthCounting
import PvsNP.WellFormed

set_option linter.unusedVariables false

namespace PvsNP
namespace FirstHardFun

open PvsNP.CountingBound

/-! ## §1 双向编码 `funBits`

`(Fin n → Bool) → Bool` ↔ `Fin (2^n) → Bool`，基数都是 `2^(2^n)`；用 `finFunctionFinEquiv`
+ `finTwoEquiv` 拼（Lean 不自动对齐）。 -/

/-- `n` 位输入空间 ↔ 二进制编号：`(Fin n → Bool) ≃ Fin (2^n)`。 -/
def nFunEquivFin (n : Nat) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.piCongrRight (fun _ : Fin n => finTwoEquiv.symm)).trans
    (finFunctionFinEquiv (m := 2) (n := n))

/-- **主编码**：n 元布尔函数 ↔ 长度 `2^n` 的真值表。 -/
def funBits (n : Nat) : ((Fin n → Bool) → Bool) ≃ (Fin (2 ^ n) → Bool) :=
  Equiv.arrowCongr (nFunEquivFin n) (Equiv.refl Bool)

/-- 「真值表 → n 元函数」方向（`funBits.symm` 的具名版本）。 -/
def funOf (n : Nat) (g : Fin (2 ^ n) → Bool) : (Fin n → Bool) → Bool :=
  (funBits n).symm g

/-- 点式展开：第 `i` 个真值表项 = 在第 `i` 个二进制输入上的取值。 -/
@[simp] theorem funBits_apply {n : Nat} (f : (Fin n → Bool) → Bool)
    (i : Fin (2 ^ n)) : funBits n f i = f ((nFunEquivFin n).symm i) := rfl

/-- 反方向的点式展开。 -/
@[simp] theorem funBits_symm_apply {n : Nat} (g : Fin (2 ^ n) → Bool)
    (x : Fin n → Bool) : (funBits n).symm g x = g (nFunEquivFin n x) := rfl

/-- **往返 1**：先编码再解码，回到原函数。 -/
theorem funBits_roundtrip_left {n : Nat} (f : (Fin n → Bool) → Bool) :
    (funBits n).symm (funBits n f) = f :=
  Equiv.symm_apply_apply (funBits n) f

/-- **往返 2**：先解码再编码，回到原真值表。 -/
theorem funBits_roundtrip_right {n : Nat} (g : Fin (2 ^ n) → Bool) :
    funBits n ((funBits n).symm g) = g :=
  Equiv.apply_symm_apply (funBits n) g

/-! ## §2 谓词 `hardPred`

任务书写成 `P f := ∀ c : Circuit n d, size c ≤ s → eval c ≠ f`；本模型用 `CircuitCode n s`
（**恰好 `s` 门**，可补常数门 ⇒ 覆盖 `size ≤ s`），无深度参数。 -/

/-- 「`f` 算不出来」：任何 `CircuitCode n s` 求值都不等于 `f`。 -/
def hardPred (n s : Nat) (f : Fin (2 ^ n) → Bool) : Prop :=
  ∀ c : CircuitCode n s, codeToFun n s c ≠ f

/-- `hardPred` 就是 `CountingBound.Computable` 的否定（注意等式方向）。 -/
theorem hardPred_iff_not_computable {n s : Nat} {f : Fin (2 ^ n) → Bool} :
    hardPred n s f ↔ ¬ Computable n s f := by
  constructor
  · rintro h ⟨c, rfl⟩
    exact h c rfl
  · intro h c hc
    exact h ⟨c, hc.symm⟩

/-- `hardPred` 可判定：有限多电路 + 有限函数空间上的相等（`infer_instance`）。
    注意：`#print axioms` 显示这个实例也依赖 `Classical.choice`（§7），
    所以它只是「逻辑上可判定」，不是可执行判定。 -/
instance decidableHardPred (n s : Nat) : DecidablePred (hardPred n s) := fun f => by
  unfold hardPred
  infer_instance

/-! ## §3 真值表的编号与满射枚举

`Nat.find` 要 `Nat → Prop`：编号成 `Fin (2^(2^n))` 再延拓到 `Nat`（取模），`nthFun n k`
= 第 `k` 号真值表。编号序就是本文件「第一个」的序。 -/

/-- 真值表空间编号：`(Fin (2^n) → Bool) ≃ Fin (2^(2^n))`（`card_bool_funs` 对齐基数）。 -/
noncomputable def ttEquivFin (n : Nat) : (Fin (2 ^ n) → Bool) ≃ Fin (2 ^ 2 ^ n) :=
  (Fintype.equivFin (Fin (2 ^ n) → Bool)).trans (finCongr (card_bool_funs n))

/-- 第 `k` 号真值表（`Nat` 取模后查编号表）。 -/
noncomputable def nthFun (n : Nat) (k : Nat) : Fin (2 ^ n) → Bool :=
  (ttEquivFin n).symm ⟨k % 2 ^ 2 ^ n, Nat.mod_lt _ (by
    show 0 < 2 ^ 2 ^ n
    exact Nat.pow_pos (by norm_num))⟩

/-- 编号的反方向：编号再解码，回到原真值表（枚举满）。 -/
theorem nthFun_equiv {n : Nat} (g : Fin (2 ^ n) → Bool) :
    nthFun n ((ttEquivFin n) g) = g := by
  have hlt : ((ttEquivFin n) g).val < 2 ^ 2 ^ n := Fin.isLt _
  simp only [nthFun, Nat.mod_eq_of_lt hlt]
  exact Equiv.symm_apply_apply (ttEquivFin n) g

/-- 编号取模不改变枚举值（编号循环，最小代表元落在 `[0, 2^(2^n))`）。 -/
theorem nthFun_mod (n k : Nat) : nthFun n (k % 2 ^ 2 ^ n) = nthFun n k := by
  simp only [nthFun, Nat.mod_mod]

/-- **存在某个编号是硬的**：`exists_hard_function` + 枚举满射。 -/
theorem exists_code_hard (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) :
    ∃ k : Nat, hardPred n s (nthFun n k) := by
  obtain ⟨f, hf⟩ := exists_hard_function n s h
  refine ⟨((ttEquivFin n) f).val, ?_⟩
  rw [nthFun_equiv]
  exact (hardPred_iff_not_computable).2 hf

/-! ## §4 规范见证：`Nat.find` 取第一个

`Nat.find` 的两条定律正好给出任务书要的两件事：`Nat.find_spec`（见证满足谓词）与
`Nat.find_min'`（没有更小的）。 -/

/-- 规范见证的**编号**：编号最小的硬函数。 -/
noncomputable def firstIndex (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) : Nat :=
  Nat.find (exists_code_hard n s h)

/-- 规范见证（真值表形式）。 -/
noncomputable def firstHardFunTT (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) : Fin (2 ^ n) → Bool :=
  nthFun n (firstIndex n s h)

/-- 规范见证（n 元布尔函数形式，走 `funBits` 的解码方向）。 -/
noncomputable def firstHardFun (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) : (Fin n → Bool) → Bool :=
  funOf n (firstHardFunTT n s h)

/-- **硬**：见证确实算不出来（`Nat.find_spec`）。 -/
theorem firstHardFunTT_hard (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) :
    hardPred n s (firstHardFunTT n s h) :=
  Nat.find_spec (exists_code_hard n s h)

/-- 硬（`funBits` 不改变函数，`Equiv.apply_symm_apply`）。 -/
theorem firstHardFun_hard (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) :
    hardPred n s (funBits n (firstHardFun n s h)) := by
  have hh := firstHardFunTT_hard n s h
  unfold firstHardFun funOf
  rwa [Equiv.apply_symm_apply]

/-- **算不出来**（`Computable` 的否定形式）。 -/
theorem firstHardFun_not_computable (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) :
    ¬ Computable n s (funBits n (firstHardFun n s h)) :=
  (hardPred_iff_not_computable).1 (firstHardFun_hard n s h)

/-- **极小性**：任何硬函数的编号都 ≥ `firstIndex`（`Nat.find_min'`）。 -/
theorem firstIndex_le (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) {k : Nat}
    (hk : hardPred n s (nthFun n k)) : firstIndex n s h ≤ k :=
  Nat.find_min' (exists_code_hard n s h) hk

/-- **规范性**：编号严格小于 `firstIndex` 的函数**全部算得出来**（`Nat.find_min`）。 -/
theorem firstHardFun_canonical (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) {k : Nat}
    (hk : k < firstIndex n s h) : Computable n s (nthFun n k) := by
  by_contra hc
  exact absurd ((hardPred_iff_not_computable).2 hc)
    (Nat.find_min (exists_code_hard n s h) hk)

/-- 规范性（函数语言版）：编号小于 `firstIndex` 的 `g : Fin (2^n) → Bool` 都可算。 -/
theorem firstHardFun_canonical_fun (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) {g : Fin (2 ^ n) → Bool}
    (hg : ((ttEquivFin n) g).val < firstIndex n s h) : Computable n s g := by
  have := firstHardFun_canonical n s h hg
  rwa [nthFun_equiv] at this

/-- **编号有界**：`firstIndex` 落在编号空间内（编号循环 ⇒ 最小解不超过一个周期）。 -/
theorem firstIndex_lt (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) : firstIndex n s h < 2 ^ 2 ^ n := by
  have hex := exists_code_hard n s h
  have hp : hardPred n s (nthFun n (firstIndex n s h % 2 ^ 2 ^ n)) := by
    rw [nthFun_mod]
    exact Nat.find_spec hex
  have hle : firstIndex n s h ≤ firstIndex n s h % 2 ^ 2 ^ n := Nat.find_min' hex hp
  have hmod : firstIndex n s h % 2 ^ 2 ^ n < 2 ^ 2 ^ n :=
    Nat.mod_lt _ (by
      show 0 < 2 ^ 2 ^ n
      exact Nat.pow_pos (by norm_num))
  omega

/-- **见证的编号就是 `firstIndex`**：`Nat.find` 的 spec 在编号层的精确陈述。 -/
theorem firstHardFun_code (n s : Nat)
    (h : GK n s ^ s * (n + s + 1) < 2 ^ (2 ^ n)) :
    (ttEquivFin n) (funBits n (firstHardFun n s h)) =
      ⟨firstIndex n s h, firstIndex_lt n s h⟩ := by
  simp only [firstHardFun, funOf, firstHardFunTT, nthFun,
    Equiv.apply_symm_apply, Nat.mod_eq_of_lt (firstIndex_lt n s h)]

/-! ## §5 具体实例 `(n, s) = (5, 3)`

`729³ · 9 = 3 486 784 401 < 2^32` ⇒ `firstHardFun 5 3` 是**一个 5 变量、任何 3 门电路
都算不出来**的具体函数（本编号序第一个）。没有闭式，但名字得出来。 -/

/-- `(5,3)` 的计数不等式（与 `CountingBound.hard_5_3` 同一条）。 -/
theorem hard_ineq_5_3 : GK 5 3 ^ 3 * (5 + 3 + 1) < 2 ^ (2 ^ 5) := by
  norm_num [GK]

/-- **具体规范见证**：`firstHardFun 5 3` 是硬的（`¬ Computable` 由
    `hardPred_iff_not_computable` 立即得到）。 -/
theorem firstHardFun_5_3_hard :
    hardPred 5 3 (funBits 5 (firstHardFun 5 3 hard_ineq_5_3)) :=
  firstHardFun_hard 5 3 hard_ineq_5_3

/-! ## §6 诚实条款：`FirstHardFunNotConstructive`

**判断，不是定理。** 能证的只有「存在 + 规范（最小号）+ 硬」。「**没有可执行算法**能算出它」
在类型论里**写不成定理**：形式化「可执行」需要计算模型（图灵机 / λ / `Mathlib.Computability`），
而 import 白名单只有 `CountingBound` / `DepthCounting` / `WellFormed`。Lean 里每个 `def` 都是
函数，「不可计算」是**元数学判断**。可**证明**的痕迹是 `#print axioms` 里的 `Classical.choice`
（`Fintype.equivFin` 与 `Nat.find` 的实现，§7）。按任务书要求，把这个判断登记为**具名占位
`Prop`**：**故意**只含 `True`——不是公理（`opaque`/`axiom` 禁止），也不是假命题（不能写
`False` 骗人）。**请勿当非平凡结论引用。** -/

/-- **判断，不是定理**（占位，内容为 `True`，不要引用）：
    「规范见证 `firstHardFun` 存在，但没有可执行算法能算出它。」
    可证部分：`firstHardFun_hard` / `firstHardFun_canonical` / `firstHardFun_code`；
    不可证部分（本占位所指）：没有算法 —— 原因见 §6 注释。 -/
def FirstHardFunNotConstructive (n s : Nat) : Prop := True

/-! ## §7 `#eval`：n = 2 的往返抽样与编码对照

`funBits` 求值路径能跑（下面输出正确），但往返**证明**依赖 `Classical.choice`
（`Equiv` 里的证明项），`#print axioms` 会看到。`firstHardFun` 是 `noncomputable`，
**不能** `#eval` ——这本身就是 §6 判断的侧证。 -/

/-- 样例：`AND`（n = 2）。 -/
def andFun : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1

/-- 样例：`XOR`（n = 2）。 -/
def xorFun : (Fin 2 → Bool) → Bool := fun x => x 0 != x 1

-- 1) 编号对照：`i : Fin 4` → 两位二进制输入（`(x0, x1)`）
#eval (List.finRange 4).map (fun i =>
  let x := (nFunEquivFin 2).symm i
  (i.val, x 0, x 1))

-- 2) `AND` 的真值表：应为 [false, false, false, true]
#eval (List.finRange 4).map (fun i => funBits 2 andFun i)

-- 3) `XOR` 的真值表：应为 [false, true, true, false]
#eval (List.finRange 4).map (fun i => funBits 2 xorFun i)

-- 4) 往返 1（函数 → 真值表 → 函数）：逐点应全 true
#eval (List.finRange 4).map (fun i =>
  let x := (nFunEquivFin 2).symm i
  funOf 2 (funBits 2 andFun) x == andFun x)

-- 5) 往返 2（真值表 → 函数 → 真值表）：逐点应全 true
#eval (List.finRange 4).map (fun i =>
  funBits 2 (funOf 2 (fun i : Fin 4 => i.val % 2 == 1)) i
    == ((fun i : Fin 4 => i.val % 2 == 1) i))

-- 6) 非构造性侧证：`firstHardFun` 与 `funBits` 的 axiom 依赖
#print axioms firstHardFun
#print axioms funBits

end FirstHardFun
end PvsNP
