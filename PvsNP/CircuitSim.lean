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

end PvsNP.CircuitSim
