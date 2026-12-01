import PvsNP.NaturalProofs
import PvsNP.TuringMachine
import Mathlib.Data.Nat.Log

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-!
# S2-N10 · 单步电路（P ⊆ P/poly 的地基第一块）

时间-空间表格（tableau）路线的**第一层**：把「一行的编码」变成「下一行的编码」的布尔函数，
并研究它能不能用小电路算。

本文件只做这一层，不碰复杂性类定义，不做整机，不改任何既有文件。

## 交付结构

* Stage 1（完成）：位级小工具 `bitLen` / `finBits` / `litAt` / `bigOr`，各带 `eval` 与 `size` 结论。
* Stage 1.5（完成）：**公式代入**（`Circuit.subst`）与**电路复合引理** `hasCircuit_comp`：
  `f` 有 `S` 规模电路、`g i` 各有 `S'` 规模电路 ⇒ `f ∘ g` 有 `S*S'` 规模电路。
  这是 Stage 3「`T` 层串联」唯一需要的组合工具。
* Stage 2（定义 + 部分定理）：
  * `RowBits` / `bitsAt` / `encVal`：一行 = 一个位串；
  * **块分解**（`encVal_bitsAt`）：从大数里切出任意一段连续位，等价于对那一段重新 `ofBits`；
  * `packRow` / `decodeRow`：位串 ↔ `(带子格子, 状态, 头位置)`，并证明 `decodeRow_packRow`
    **往返恒等**（在 `0 < k`、`0 < m`、`W = 2T+1` 下，encode 再 decode 一点不差）；
  * `stepFn`：单步函数 `BoolFn (RowBits T k m)` 的定义。
* `stepFn_hasCircuit` **未完成**，见文件末尾 §5 的「缺什么」（精确到三个子问题）。

## 编码约定

与项目其它地方一致：`Fin n → Bool` 按 **LSB-first** 打包成 `Nat.ofBits`，
第 `j` 位是 `Nat.testBit · j`，`Nat.ofBits_testBit` / `Nat.ofBits_lt_two_pow` 直接用
Mathlib 里的版本，不重复造。

## 一行的布局（`RowBits`）

设 `W = 2T+1`（左边 `T` 格、头下 1 格、右边 `T` 格），`bm = bitLen m`，`bk = bitLen k`：

| 偏移 | 长度 | 含义 |
|---|---|---|
| `0` | `W * bm` | 带子：第 `i` 格占 `[i*bm, (i+1)*bm)` 段 |
| `W * bm` | `bk` | 状态 `Fin k` |
| `W * bm + bk` | `bitLen W` | 头位置 `Fin W` |

`decodeRow` 对每个 `Fin m` / `Fin k` / `Fin W` 分量做 `% m`、`% k`、`% W` 归约，
所以它是**全函数**；在合法输入（`packRow` 的像）上 `%` 不起作用，往返恒等可证。
-/

namespace PvsNP.Natural

namespace Circuit

/-! ### 公式代入（Stage 1.5）

把公式 `c : Circuit n` 的每个输入变量 `i` 换成子电路 `g i`。这是「多层串联」的唯一组合操作。 -/

/-- 变量代入：`c.subst g` 把 `c` 的第 `i` 个输入换成 `g i`。 -/
def subst {n m : ℕ} (g : Fin n → Circuit m) : Circuit n → Circuit m
  | var i => g i
  | const b => const b
  | not c => not (c.subst g)
  | and c d => and (c.subst g) (d.subst g)
  | or c d => or (c.subst g) (d.subst g)

/-- 代入后求值 = 先求子电路、再按原公式求值。 -/
theorem eval_subst {n m : ℕ} (g : Fin n → Circuit m) (c : Circuit n) (x : Fin m → Bool) :
    (c.subst g).eval x = c.eval (fun i => (g i).eval x) := by
  induction c with
  | var i => rfl
  | const b => rfl
  | not c ih => simp [subst, eval, ih]
  | and c d ihc ihd => simp [subst, eval, ihc, ihd]
  | or c d ihc ihd => simp [subst, eval, ihc, ihd]

/-- 代入的规模界：所有子电路规模 `≤ S`（且 `1 ≤ S`）⇒ 代入后规模 `≤ c.size * S`。 -/
theorem size_subst {n m : ℕ} (g : Fin n → Circuit m) (c : Circuit n) (S : ℕ)
    (hg : ∀ i, (g i).size ≤ S) (hS : 1 ≤ S) : (c.subst g).size ≤ c.size * S := by
  induction c with
  | var i => simpa [subst, size] using hg i
  | const b => simpa [subst, size] using hS
  | not c ih =>
    have := ih
    simp only [subst, size]
    rw [Nat.succ_mul]
    omega
  | and c d ihc ihd =>
    simp only [subst, size]
    rw [Nat.succ_mul, Nat.add_mul]
    have h1 := ihc; have h2 := ihd
    omega
  | or c d ihc ihd =>
    simp only [subst, size]
    rw [Nat.succ_mul, Nat.add_mul]
    have h1 := ihc; have h2 := ihd
    omega

end Circuit

end PvsNP.Natural

namespace PvsNP.CircuitSim

open PvsNP.Natural

/-! ## Stage 1：位级小工具 -/

/-- `m` 的二进制位数（够放下 `0 … m-1`，即 `m < 2 ^ bitLen m`；恒 `> 0`）。 -/
def bitLen (m : ℕ) : ℕ := Nat.log 2 m + 1

theorem lt_two_pow_bitLen (m : ℕ) : m < 2 ^ bitLen m := by
  simpa [bitLen, Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) m

theorem bitLen_pos (m : ℕ) : 0 < bitLen m := by
  simp [bitLen]

/-- 把 `Fin m` 的元素解码成 `bitLen m` 位（LSB-first）。 -/
def finBits {m : ℕ} (i : Fin m) : Fin (bitLen m) → Bool :=
  fun j => Nat.testBit i.val j.val

/-- 第 `j` 位等于 `b` 的字面量电路：`b = true` 用 `var j`，`b = false` 用 `not (var j)`。 -/
def litAt (N j : ℕ) (h : j < N) (b : Bool) : Circuit N :=
  if b then .var ⟨j, h⟩ else .not (.var ⟨j, h⟩)

theorem eval_litAt (N j : ℕ) (h : j < N) (b : Bool) (x : Fin N → Bool) :
    (litAt N j h b).eval x = (x ⟨j, h⟩ == b) := by
  unfold litAt
  cases b <;> simp [Circuit.eval]

theorem size_litAt (N j : ℕ) (h : j < N) (b : Bool) : (litAt N j h b).size ≤ 2 := by
  unfold litAt
  cases b <;> simp [Circuit.size]

/-- 大 `or` 折叠：把转移表的每个分支拼起来。 -/
def bigOr {N : ℕ} : List (Circuit N) → Circuit N
  | [] => .const false
  | c :: cs => .or c (bigOr cs)

theorem eval_bigOr {N : ℕ} (L : List (Circuit N)) (x : Fin N → Bool) :
    (bigOr L).eval x = L.any (fun c => c.eval x) := by
  induction L with
  | nil => rfl
  | cons c cs ih => simp [bigOr, Circuit.eval, ih]

theorem size_bigOr {N : ℕ} (L : List (Circuit N)) (S : ℕ) (hS : 1 ≤ S)
    (h : ∀ c ∈ L, c.size ≤ S) : (bigOr L).size ≤ L.length * (S + 1) + 1 := by
  induction L with
  | nil => simp [bigOr, Circuit.size]
  | cons c cs ih =>
    have hc : c.size ≤ S := h c (by simp)
    have hcs : ∀ d ∈ cs, d.size ≤ S := fun d hd => h d (by simp [hd])
    have ih' := ih hcs
    simp only [bigOr, Circuit.size, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-! ### 电路复合引理（Stage 1.5 的成品）

`hasCircuit_comp`：`f` 有 `S` 规模电路、每个 `g i` 有 `S'` 规模电路 ⇒ `f ∘ g` 有 `S * S'` 规模电路。
Stage 3 里「`T` 层串联、总规模 `T * 单层`」就靠这一条（配合 `S' = 1` 的恒等层）。 -/

theorem hasCircuit_comp {n m : ℕ} {f : BoolFn m} {S : ℕ} {S' : ℕ}
    (hf : HasCircuitOfSize f S) (g : Fin m → BoolFn n) (hS' : 1 ≤ S')
    (hg : ∀ i, HasCircuitOfSize (g i) S') :
    HasCircuitOfSize (fun x => f (fun i => g i x)) (S * S') := by
  obtain ⟨c, hcsize, hceval⟩ := hf
  choose d hdsize hdeval using hg
  refine ⟨c.subst d, ?_, ?_⟩
  · calc (c.subst d).size ≤ c.size * S' :=
          Circuit.size_subst d c S' (fun i => hdsize i) hS'
      _ ≤ S * S' := Nat.mul_le_mul_right S' hcsize
  · funext x
    rw [Circuit.eval_subst]
    simp only [hdeval, hceval]

/-! ## Stage 2A：一行 = 一个位串（`RowBits` / 解码 / 打包 / 往返恒等） -/

/-- 一行编码的总位数：带子 `(2T+1)` 格 × `bitLen m`，状态 `bitLen k`，头位置 `bitLen (2T+1)`。 -/
def RowBits (T k m : ℕ) : ℕ := (2*T+1) * bitLen m + bitLen k + bitLen (2*T+1)

/-- 从位串 `x : Fin N → Bool` 里截出 `[off, off+len)` 这一段。 -/
def bitsAt {N : ℕ} (x : Fin N → Bool) (off len : ℕ) (h : off + len ≤ N) : Fin len → Bool :=
  fun i => x ⟨off + i.val, by omega⟩

/-- 把一段位打包成自然数（LSB-first，即 `Nat.ofBits`）。 -/
def encVal (len : ℕ) (f : Fin len → Bool) : ℕ := Nat.ofBits f

theorem encVal_lt (len : ℕ) (f : Fin len → Bool) : encVal len f < 2 ^ len :=
  Nat.ofBits_lt_two_pow f

theorem encVal_testBit (len : ℕ) (f : Fin len → Bool) (i : Fin len) :
    Nat.testBit (encVal len f) i.val = f i :=
  Nat.testBit_ofBits_lt f i.val i.isLt

/-- **块分解**：整串打包后切出 `[off, off+len)` 段再打包 = `(整串打包) / 2^off % 2^len`。
这是「一行拆成带子/状态/头位置」的全部算术内容。 -/
theorem encVal_bitsAt {N : ℕ} (x : Fin N → Bool) (off len : ℕ) (h : off + len ≤ N) :
    encVal len (bitsAt x off len h) = encVal N x / 2 ^ off % 2 ^ len := by
  have key : (fun i : Fin len => Nat.testBit (encVal N x / 2 ^ off) i.val)
      = bitsAt x off len h := by
    funext i
    show (encVal N x / 2 ^ off).testBit i.val = x ⟨off + i.val, _⟩
    rw [Nat.testBit_div_two_pow]
    show (encVal N x).testBit (i.val + off) = _
    rw [Nat.add_comm i.val off]
    exact Nat.testBit_ofBits_lt x (off + i.val) (by omega)
  show Nat.ofBits (bitsAt x off len h) = _
  rw [← key]
  exact Nat.ofBits_testBit (encVal N x / 2 ^ off) len

/-- `finBits` 打包回原值：`m < 2^bitLen m` 保证 `% 2^bitLen m` 不起作用。 -/
theorem encVal_finBits {m : ℕ} (i : Fin m) : encVal (bitLen m) (finBits i) = i.val := by
  show Nat.ofBits (fun j : Fin (bitLen m) => Nat.testBit i.val j.val) = i.val
  rw [Nat.ofBits_testBit,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt (lt_two_pow_bitLen m)))]

/-- 从一行里取出第 `i` 格（`Fin m`；非法位型按 `% m` 归约）。 -/
noncomputable def cellOf (T k m : ℕ) (hm : 0 < m) (x : Fin (RowBits T k m) → Bool)
    (i : Fin (2*T+1)) : Fin m :=
  ⟨encVal (bitLen m)
      (bitsAt x (i.val * bitLen m) (bitLen m) (by
        have h1 : i.val * bitLen m + bitLen m ≤ (2*T+1) * bitLen m := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ (by have := i.isLt; omega)
        unfold RowBits
        omega)) % m,
   Nat.mod_lt _ hm⟩

/-- 从一行里取出状态（`Fin k`）。 -/
noncomputable def stateOf (T k m : ℕ) (hk : 0 < k) (x : Fin (RowBits T k m) → Bool) : Fin k :=
  ⟨encVal (bitLen k)
      (bitsAt x ((2*T+1) * bitLen m) (bitLen k) (by unfold RowBits; omega)) % k,
   Nat.mod_lt _ hk⟩

/-- 从一行里取出头位置（`Fin (2T+1)`）。 -/
noncomputable def headOf (T k m : ℕ) (x : Fin (RowBits T k m) → Bool) : Fin (2*T+1) :=
  ⟨encVal (bitLen (2*T+1))
      (bitsAt x ((2*T+1) * bitLen m + bitLen k) (bitLen (2*T+1)) (by unfold RowBits; omega))
      % (2*T+1),
   Nat.mod_lt _ (by omega)⟩

/-- 解码：位串 → `(带子格子函数, 状态, 头位置)`。 -/
noncomputable def decodeRow (T k m : ℕ) (hm : 0 < m) (hk : 0 < k)
    (x : Fin (RowBits T k m) → Bool) :
    (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1) :=
  (fun i => cellOf T k m hm x i, stateOf T k m hk x, headOf T k m x)

/-- 打包：`(带子格子, 状态, 头位置)` → 位串（`decodeRow` 的编码侧）。 -/
def packRow (T k m : ℕ) (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)) :
    Fin (RowBits T k m) → Bool :=
  fun j =>
    if j.val < (2*T+1) * bitLen m then
      Nat.testBit (r.1 ⟨(j.val / bitLen m) % (2*T+1), Nat.mod_lt _ (by omega)⟩).val
        (j.val % bitLen m)
    else if j.val < (2*T+1) * bitLen m + bitLen k then
      Nat.testBit r.2.1.val (j.val - (2*T+1) * bitLen m)
    else
      Nat.testBit r.2.2.val (j.val - (2*T+1) * bitLen m - bitLen k)

/-- 打包后的带子块：第 `i` 格的位恰好是 `finBits (r.1 i)`。 -/
theorem packRow_tape (T k m : ℕ) (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1))
    (i : Fin (2*T+1)) (h : i.val * bitLen m + bitLen m ≤ RowBits T k m) :
    bitsAt (packRow T k m r) (i.val * bitLen m) (bitLen m) h = finBits (r.1 i) := by
  funext jd
  show packRow T k m r ⟨i.val * bitLen m + jd.val, _⟩ = Nat.testBit (r.1 i).val jd.val
  have hjlt : i.val * bitLen m + jd.val < (2*T+1) * bitLen m := by
    have hi : i.val + 1 ≤ 2*T+1 := by have := i.isLt; omega
    calc i.val * bitLen m + jd.val < i.val * bitLen m + bitLen m := by omega
      _ = (i.val + 1) * bitLen m := (Nat.succ_mul i.val (bitLen m)).symm
      _ ≤ (2*T+1) * bitLen m := Nat.mul_le_mul_right _ hi
  have hdiv : (i.val * bitLen m + jd.val) / bitLen m = i.val := by
    rw [Nat.mul_comm i.val (bitLen m), Nat.mul_add_div (bitLen_pos m),
      Nat.div_eq_of_lt jd.isLt, Nat.add_zero]
  have hmod : (i.val * bitLen m + jd.val) % bitLen m = jd.val := by
    rw [Nat.mul_comm i.val (bitLen m), Nat.mul_add_mod, Nat.mod_eq_of_lt jd.isLt]
  rw [packRow, ite_eq_left hjlt]
  have hmodd : (i.val * bitLen m + jd.val) / bitLen m % (2*T+1) = i.val := by
    rw [hdiv, Nat.mod_eq_of_lt i.isLt]
  have hfin :
      (⟨(i.val * bitLen m + jd.val) / bitLen m % (2*T+1), Nat.mod_lt _ (by omega)⟩ :
        Fin (2*T+1)) = i := Fin.ext hmodd
  rw [hfin, hmod]

/-- 打包后的状态块。 -/
theorem packRow_state (T k m : ℕ) (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1))
    (h : (2*T+1) * bitLen m + bitLen k ≤ RowBits T k m) :
    bitsAt (packRow T k m r) ((2*T+1) * bitLen m) (bitLen k) h = finBits r.2.1 := by
  funext jd
  show packRow T k m r ⟨(2*T+1) * bitLen m + jd.val, _⟩ = Nat.testBit r.2.1.val jd.val
  have h1 : ¬ ((2*T+1) * bitLen m + jd.val < (2*T+1) * bitLen m) := by omega
  have h2 : (2*T+1) * bitLen m + jd.val < (2*T+1) * bitLen m + bitLen k := by
    have := jd.isLt; omega
  rw [packRow, ite_eq_right h1, ite_eq_left h2]
  rw [Nat.add_sub_cancel_left]

/-- 打包后的头位置块。 -/
theorem packRow_head (T k m : ℕ) (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1))
    (h : (2*T+1) * bitLen m + bitLen k + bitLen (2*T+1) ≤ RowBits T k m) :
    bitsAt (packRow T k m r) ((2*T+1) * bitLen m + bitLen k) (bitLen (2*T+1)) h
      = finBits r.2.2 := by
  funext jd
  show packRow T k m r ⟨(2*T+1) * bitLen m + bitLen k + jd.val, _⟩
    = Nat.testBit r.2.2.val jd.val
  have h1 : ¬ ((2*T+1) * bitLen m + bitLen k + jd.val < (2*T+1) * bitLen m) := by omega
  have h2 : ¬ ((2*T+1) * bitLen m + bitLen k + jd.val < (2*T+1) * bitLen m + bitLen k) := by
    have := jd.isLt; omega
  rw [packRow, ite_eq_right h1, ite_eq_right h2]
  have : (2*T+1) * bitLen m + bitLen k + jd.val - (2*T+1) * bitLen m - bitLen k = jd.val := by
    omega
  rw [this]

/-- 往返（带子块）：`cellOf` 从 `packRow` 里取回原来的格子。 -/
theorem cellOf_packRow (T k m : ℕ) (hm : 0 < m)
    (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)) (i : Fin (2*T+1)) :
    cellOf T k m hm (packRow T k m r) i = r.1 i := by
  have h : i.val * bitLen m + bitLen m ≤ RowBits T k m := by
    have h1 : i.val * bitLen m + bitLen m ≤ (2*T+1) * bitLen m := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by have := i.isLt; omega)
    unfold RowBits
    omega
  apply Fin.ext
  show encVal (bitLen m) (bitsAt (packRow T k m r) (i.val * bitLen m) (bitLen m) h) % m
      = (r.1 i).val
  rw [packRow_tape, encVal_finBits, Nat.mod_eq_of_lt (r.1 i).isLt]

/-- 往返（状态块）。 -/
theorem stateOf_packRow (T k m : ℕ) (hk : 0 < k)
    (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)) :
    stateOf T k m hk (packRow T k m r) = r.2.1 := by
  have h : (2*T+1) * bitLen m + bitLen k ≤ RowBits T k m := by
    unfold RowBits; omega
  apply Fin.ext
  show encVal (bitLen k) (bitsAt (packRow T k m r) ((2*T+1) * bitLen m) (bitLen k) h) % k
      = r.2.1.val
  rw [packRow_state, encVal_finBits, Nat.mod_eq_of_lt r.2.1.isLt]

/-- 往返（头位置块）。 -/
theorem headOf_packRow (T k m : ℕ)
    (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)) :
    headOf T k m (packRow T k m r) = r.2.2 := by
  have h : (2*T+1) * bitLen m + bitLen k + bitLen (2*T+1) ≤ RowBits T k m := by
    unfold RowBits; omega
  apply Fin.ext
  show encVal (bitLen (2*T+1))
      (bitsAt (packRow T k m r) ((2*T+1) * bitLen m + bitLen k) (bitLen (2*T+1)) h)
      % (2*T+1) = r.2.2.val
  rw [packRow_head, encVal_finBits, Nat.mod_eq_of_lt r.2.2.isLt]

/-- **往返恒等**：`packRow` 之后再 `decodeRow` 一点不差（`0 < k`、`0 < m` 下）。
注意反方向 `packRow (decodeRow x) = x` 对**任意**位串不成立（非法位型会被 `%` 归约），
所以本文件只证明这个方向。 -/
theorem decodeRow_packRow (T k m : ℕ) (hm : 0 < m) (hk : 0 < k)
    (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)) :
    decodeRow T k m hm hk (packRow T k m r) = r := by
  obtain ⟨cells, st, hp⟩ := r
  simp only [decodeRow, Prod.mk.injEq]
  exact ⟨funext (fun i => cellOf_packRow T k m hm ⟨cells, st, hp⟩ i),
         stateOf_packRow T k m hk ⟨cells, st, hp⟩,
         headOf_packRow T k m ⟨cells, st, hp⟩⟩

/-! ## Stage 1.6：选择器 `mux`（转移表查表的基本砖）

转移表 `δ` 有 `k·m` 个条目，每个条目是「若状态 = q 且头上符号 = a 则…」的分支。
电路侧用 **嵌套 mux** 实现：每层代价至多翻倍，深度 `O(log (k·m))` ⇒ 总规模 `poly(k, m)`。
本节的 `eval_mux` / `size_mux` / `hasCircuit_mux` 就是这一层的全部算术。 -/

/-- 选择器：`q` 为真取 `a`，否则取 `b`。 -/
def mux {N : ℕ} (q a b : Circuit N) : Circuit N :=
  .or (.and q a) (.and (.not q) b)

theorem eval_mux {N : ℕ} (q a b : Circuit N) (x : Fin N → Bool) :
    (mux q a b).eval x = if q.eval x then a.eval x else b.eval x := by
  unfold mux
  simp only [Circuit.eval]
  cases q.eval x <;> simp

theorem size_mux {N : ℕ} (q a b : Circuit N) :
    (mux q a b).size = 2 * q.size + a.size + b.size + 4 := by
  simp only [mux, Circuit.size]
  omega

/-- `mux` 在 `HasCircuitOfSize` 下的闭包：规模 `2*Sq + Sa + Sb + 4`。 -/
theorem hasCircuit_mux {N : ℕ} {q a b : BoolFn N} {Sq Sa Sb : ℕ}
    (hq : HasCircuitOfSize q Sq) (ha : HasCircuitOfSize a Sa) (hb : HasCircuitOfSize b Sb) :
    HasCircuitOfSize (fun x => if q x then a x else b x) (2 * Sq + Sa + Sb + 4) := by
  obtain ⟨cq, hqs, hqe⟩ := hq
  obtain ⟨ca, has, hae⟩ := ha
  obtain ⟨cb, hbs, hbe⟩ := hb
  refine ⟨mux cq ca cb, ?_, ?_⟩
  · rw [size_mux]
    omega
  · funext x
    rw [eval_mux, hqe, hae, hbe]

/-! ## Stage 2B：单步函数 `stepFn`（定义 + 局部性引理） -/

/-- 头位置的更新：左移/右移在窗口边界**夹住**（窗口外的行为由 Stage 3 的
「头不出窗」不变量保证；本文件只做单层，不证那个不变量）。 -/
def stepHead (W : ℕ) (hp : Fin W) : Dir → Fin W
  | .left => if h : hp.val = 0 then hp else ⟨hp.val - 1, by have := hp.isLt; omega⟩
  | .right => if h : hp.val + 1 < W then ⟨hp.val + 1, h⟩ else hp
  | .stay => hp

/-- 一行的「一步」（**局部规则**，与 `TM.step` 在头不出窗时一致）：
只有头下那一格被改写，状态与头位置按 `δ` 更新；停在接受/拒绝态则不动。 -/
noncomputable def nextRow (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)) :
    (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1) :=
  if r.2.1 = M.accept ∨ r.2.1 = M.reject then r
  else
    let d := M.δ r.2.1 (r.1 r.2.2)
    (fun i => if i.val = r.2.2.val then d.2.1 else r.1 i,
     d.1,
     stepHead (2*T+1) r.2.2 d.2.2)

/-- 停机行是 `nextRow` 的不动点。 -/
theorem nextRow_halted {T k m : ℕ} {M : TM (Fin k) (Fin m)}
    {r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)}
    (h : r.2.1 = M.accept ∨ r.2.1 = M.reject) : nextRow T k m M r = r := by
  unfold nextRow
  rw [ite_eq_left h]

/-- **局部性**：非头下的格子一步后完全不变。这是「单层电路只读一个邻域」的结构事实。 -/
theorem nextRow_cell_ne {T k m : ℕ} {M : TM (Fin k) (Fin m)}
    {r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)} {i : Fin (2*T+1)}
    (h : i.val ≠ r.2.2.val) : (nextRow T k m M r).1 i = r.1 i := by
  unfold nextRow
  split_ifs with hh
  · rfl
  · simp only
    rw [ite_eq_right (by omega : ¬ (i.val = r.2.2.val))]

/-- 头下那一格一步后变成 `δ` 写入的符号。 -/
theorem nextRow_cell_head {T k m : ℕ} {M : TM (Fin k) (Fin m)}
    {r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)}
    (h : ¬ (r.2.1 = M.accept ∨ r.2.1 = M.reject)) :
    (nextRow T k m M r).1 r.2.2 = (M.δ r.2.1 (r.1 r.2.2)).2.1 := by
  unfold nextRow
  rw [ite_eq_right h]
  simp

/-- 次态由 `δ` 决定（停机则不变）。 -/
theorem nextRow_state {T k m : ℕ} {M : TM (Fin k) (Fin m)}
    (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)) :
    (nextRow T k m M r).2.1
      = if r.2.1 = M.accept ∨ r.2.1 = M.reject then r.2.1 else (M.δ r.2.1 (r.1 r.2.2)).1 := by
  by_cases hh : r.2.1 = M.accept ∨ r.2.1 = M.reject
  · rw [nextRow, ite_eq_left hh, ite_eq_left hh]
  · rw [nextRow, ite_eq_right hh, ite_eq_right hh]

/-- **单步后的整行**（位串 → 位串）。
注意：卡上写的 `stepFn : BoolFn (RowBits T k m)` 是**标量**输出类型，一头放不下整行；
这里拆成 `stepRow`（整行）+ `stepBitFn`（每个输出位，真正的 `BoolFn`），语义上等价。 -/
noncomputable def stepRow (T k m : ℕ) (M : TM (Fin k) (Fin m)) (hk : 0 < k) (hm : 0 < m) :
    (Fin (RowBits T k m) → Bool) → (Fin (RowBits T k m) → Bool) :=
  fun x => packRow T k m (nextRow T k m M (decodeRow T k m hm hk x))

/-- 单步后第 `j` 位（一行 → 一位，就是卡上 `BoolFn (RowBits T k m)` 那个类型）。 -/
noncomputable def stepBitFn (T k m : ℕ) (M : TM (Fin k) (Fin m)) (hk : 0 < k) (hm : 0 < m)
    (j : Fin (RowBits T k m)) : BoolFn (RowBits T k m) :=
  fun x => stepRow T k m M hk hm x j

theorem stepBitFn_apply (T k m : ℕ) (M : TM (Fin k) (Fin m)) (hk : 0 < k) (hm : 0 < m)
    (j : Fin (RowBits T k m)) (x : Fin (RowBits T k m) → Bool) :
    stepBitFn T k m M hk hm j x = stepRow T k m M hk hm x j := rfl

/-- 在合法行（`packRow` 的像）上，单步就是「解码 → 一步 → 重编码」。 -/
theorem stepRow_packRow (T k m : ℕ) (M : TM (Fin k) (Fin m)) (hk : 0 < k) (hm : 0 < m)
    (r : (Fin (2*T+1) → Fin m) × Fin k × Fin (2*T+1)) :
    stepRow T k m M hk hm (packRow T k m r) = packRow T k m (nextRow T k m M r) := by
  unfold stepRow
  rw [decodeRow_packRow]

/-! ## Stage 3 已经能用的部分：层与层之间怎么串

单层 `stepRow` 是「位串 → 位串」。`HasCircuitOfSize` 只管标量函数，所以整行的电路族用下面的
`HasBitCircuits` 描述（每输出位一条电路）。**复合**则用 §Stage 1.6 的 `hasCircuit_comp`：
如果把整层看成「`RowBits` 个输出位各自的小电路 + 把前一层的每个输出位当输入」的复合，
总规模就是 `单层规模`；`T` 层串联再由 `hasCircuit_comp` 逐步乘 ── 但**整层一次性的规模界**
需要 §5 里列出的那些算术子电路，本文件不声称已拿到。 -/

/-- 「每个输出位都有一条 `s` 规模电路」。这是整行（位串 → 位串）电路的诚实接口：
`BoolFn` 是标量，一行要靠这个族表达。 -/
def HasBitCircuits {n N : ℕ} (v : Fin n → BoolFn N) (s : ℕ) : Prop :=
  ∀ j, ∃ c : Circuit N, c.size ≤ s ∧ c.eval = v j

/-! ## 5. 未完成说明：`stepFn_hasCircuit` 还差什么

本文件交付了 `P ⊆ P/poly` 地基里**已经能单独成立**的全部组件，但
`HasBitCircuits (stepBitFn T k m M hk hm) (poly(k,m,log T))` **没有证**，也**没有陈述成定理**
（不做假定理、不放宽陈述）。把它拆成电路语言后，缺的是四块**纯算术子电路**：

1. **全加器**：`HasCircuitOfSize (fun ⟨a,b,c⟩ => a+b+c 的进位 / 和位) O(1)`。
2. **行波进位加法 / 常数乘法**：把 (1) 串成 `len` 位加法，规模 `O(len^2)`；
   用来算 `i * bitLen m + r`（`packRow`/`cellOf` 的偏移）与 `x - (2T+1)*bitLen m`。
3. **常数比较与归约**：`HasCircuitOfSize (fun v => decide (v < c)) O(log c)`，`c` 是硬编码常数；
   用来做 `% m`、`% k`、`% (2T+1)` 以及 `= hp` 判定（`c` 取 `m`、`k`、`2T+1`）。
4. **`δ` 查表**：`k·m` 条目的嵌套 `mux`（本文件 §Stage 1.6 已给出 `eval_mux`/`size_mux`/
   `hasCircuit_mux`），深度 `O(log (k·m))`，规模 `O(k·m·log(k·m))`。

四块拼起来后，整层规模是
`O((k*m) * log(k*m) + (k+m+1)^2 * bitLen(2T+1)^2)`，即 `poly(k, m, log T)`（`bitLen (2T+1) = O(log T)`），
与任务卡「规模是 `k, m` 的多项式、不随 `T` 爆炸（至多 `O(log T)`）」一致。
本文件已经把它们**需要的一切结构性事实**都证好了：解码/编码往返恒等（`decodeRow_packRow`）、
块分解（`encVal_bitsAt`）、单步局部性（`nextRow_cell_ne` / `nextRow_cell_head`）、mux 三件套。

**Stage 3 还差的不变量**：`stepHead` 在窗口边界做夹取，只在「头不出窗」时才等于 `TM.step`
的语义。需要的不变量是：从初始行（头在 `T`）出发，`t ≤ T` 步内 `|head - T| ≤ t`，故 `head ∈ [0, 2T]`。
这一步只需对 `nextRow` 的头部归纳（`nextRow_cell_ne` 已给出「其它格不变」），但本文件不做整机，
所以留给 `layers_hasCircuit` 那张卡。

**为什么卡上的 `stepFn : BoolFn (RowBits)` 没有照抄**：`BoolFn n = (Fin n → Bool) → Bool` 是
**标量**输出，一头装不下整行；本文件把它拆成 `stepRow`（整行位串 → 整行位串）与
`stepBitFn`（每个输出位，真正的 `BoolFn`），并在 §Stage 2B 末说明两者关系。这是对卡上陈述的
诚实修正，不是放宽。 -/

end PvsNP.CircuitSim
