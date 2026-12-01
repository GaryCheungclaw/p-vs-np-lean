import PvsNP.CircuitSim
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-!
# S2-N12 · 单步电路（one-hot 路线）

`PvsNP/CircuitSim.lean`（S2-N10）走的是**二进制编码**：一格 `bitLen m` 位、状态 `bitLen k` 位、
头位置 `bitLen (2T+1)` 位。那条路线要交规模界，还差四块算术子电路（全加器、常数乘、
常数比较、查表树）。

本文件换成 **one-hot 编码**：一格 `m+1` 位（符号 `0…m-1` 加空白 `m`，恰一位是 1），
状态 `k` 位一热，头位置 `2T+1` 位一热。于是「下一格是什么」退化成**纯查找**：
大 `or` 套小 `and`，`bigOr` / `mux` / `litAt` / `hasCircuit_comp` 全是现成瓷砖，
算术电路一块都不需要。代价只是输入位变多（`O(T·m)` 而不是 `O(T·log m)`），
规模界照样是 `T` 的一次多项式——完全够用。

## 一行（`RowW`）的位段划分

设 `W = 2T+1`（左 `T` 格、头下 1 格、右 `T` 格），`Mc = m+1`：

| 偏移 | 长度 | 含义 |
|---|---|---|
| `0` | `W * Mc` | 带子：第 `p` 格占 `[p*Mc, (p+1)*Mc)` |
| `W * Mc` | `k` | 状态（一热） |
| `W * Mc + k` | `W` | 头位置（一热） |

三段**互不重叠**（§1 的 `cellAt_stateAt_headAt_injective_disjoint`）。

## 本文件的交付

* §0 位宽 `CellBits` / `RowW`、位址 `cellAt` / `stateAt` / `headAt`，三段不重叠；
* §1 读一格 `cellEq`、读「头下的符号」`headSymEq`；
* §2 三个输出段各自的位函数 `outStateBit` / `outCellBit` / `outHeadBit`；
* §3 每条输出位电路的**显式多项式规模界**（`T` 只出现一次）；
* §4 `eval_outStateBit`：在任意输入上，`outStateBit` 为真 ⟺ 「存在状态 `q`、头下符号 `a`、
  头在 `p`，且 `δ(q,a).1 = q'`」（`IsOneHotRow` 只是把这句话读成「电路真的算对了」）。

## 边界约定（诚实注明）

窗口只有 `W = 2T+1` 格，头若在窗口边缘继续外移，真实机器会走到空白格上。
本文件把这种「出窗」情形当**保守取值**：`outHeadBit` 的对应分支直接给 `false`
（即不承认任何移出窗口的头位置）。「头不出窗」的不变量是 `TapeWindow` 卡的活，本卡不证，
也不假装它成立——所以 §4 的语义定理不依赖任何「头在窗口内」的假设，
它只是把电路的求值精确地展开成「存在某个头位置 `p` 使得 …」。
-/

namespace PvsNP.CircuitOneHot

open PvsNP.Natural PvsNP.CircuitSim

/-! ## §0 位宽与位址 -/

/-- 窗口内格子的符号：`Fin m` 加上一个空白符号，一热写成 `m+1` 位。 -/
def CellBits (m : ℕ) : ℕ := m + 1

/-- 一格的第 `j` 位：`j = m` 是空白位（`j < m` 时是符号 `j` 的位）。
这个函数只描述空白那一格的**形状**（一热在 `m`），单步电路直接按下标取位。 -/
def cellBit (m : ℕ) : Fin (CellBits m) → Bool := fun j => j.val == m

/-- 整行的输入位宽：`2T+1` 个格子 × `m+1`，加状态一热 `k`，加头位置一热 `2T+1`。 -/
def RowW (T k m : ℕ) : ℕ := (2 * T + 1) * (m + 1) + k + (2 * T + 1)

/-- 符号 `a : Fin m` 在 `m+1` 位一热里的下标（就是它自己）。 -/
def symFin {m : ℕ} (a : Fin m) : Fin (m + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩

/-- 第 `p` 格的位址（一个 `m+1` 位的小段）。 -/
def cellAt (T k m : ℕ) (p : Fin (2 * T + 1)) (j : Fin (m + 1)) : Fin (RowW T k m) :=
  ⟨p.val * (m + 1) + j.val, by
    have hp := p.isLt
    have hj := j.isLt
    have h1 : p.val * (m + 1) + j.val < (p.val + 1) * (m + 1) := by
      have hstep : (p.val + 1) * (m + 1) = p.val * (m + 1) + (m + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hstep]; omega
    have h2 : (p.val + 1) * (m + 1) ≤ (2 * T + 1) * (m + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold RowW
    omega⟩

/-- 状态一热段第 `q` 位的位址。 -/
def stateAt (T k m : ℕ) (q : Fin k) : Fin (RowW T k m) :=
  ⟨(2 * T + 1) * (m + 1) + q.val, by
    unfold RowW; have := q.isLt; omega⟩

/-- 头位置一热段第 `p` 位的位址。 -/
def headAt (T k m : ℕ) (p : Fin (2 * T + 1)) : Fin (RowW T k m) :=
  ⟨(2 * T + 1) * (m + 1) + k + p.val, by
    unfold RowW; have := p.isLt; omega⟩

@[simp] theorem cellAt_val (T k m : ℕ) (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    (cellAt T k m p j).val = p.val * (m + 1) + j.val := rfl

@[simp] theorem stateAt_val (T k m : ℕ) (q : Fin k) :
    (stateAt T k m q).val = (2 * T + 1) * (m + 1) + q.val := rfl

@[simp] theorem headAt_val (T k m : ℕ) (p : Fin (2 * T + 1)) :
    (headAt T k m p).val = (2 * T + 1) * (m + 1) + k + p.val := rfl

/-- 格子区的所有位址都落在 `[0, (2T+1)(m+1))`。 -/
theorem cellAt_lt (T k m : ℕ) (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    (cellAt T k m p j).val < (2 * T + 1) * (m + 1) := by
  have h1 : p.val * (m + 1) + j.val < (p.val + 1) * (m + 1) := by
    have hstep : (p.val + 1) * (m + 1) = p.val * (m + 1) + (m + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hstep]; omega
  have h2 : (p.val + 1) * (m + 1) ≤ (2 * T + 1) * (m + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  show p.val * (m + 1) + j.val < (2 * T + 1) * (m + 1)
  omega

/-- 格子位址的注入性：`cellAt` 分得清 `(p, j)`。 -/
theorem cellAt_inj {T k m : ℕ} {p p' : Fin (2 * T + 1)} {j j' : Fin (m + 1)}
    (h : cellAt T k m p j = cellAt T k m p' j') : p = p' ∧ j = j' := by
  have hv : p.val * (m + 1) + j.val = p'.val * (m + 1) + j'.val := by
    simpa [cellAt] using congrArg Fin.val h
  have h0 : 0 < m + 1 := by omega
  have hp : p.val = p'.val := by
    have h1 : (p.val * (m + 1) + j.val) / (m + 1) = p.val := by
      rw [Nat.mul_comm p.val (m + 1), Nat.mul_add_div h0, Nat.div_eq_of_lt j.isLt]
      omega
    have h2 : (p'.val * (m + 1) + j'.val) / (m + 1) = p'.val := by
      rw [Nat.mul_comm p'.val (m + 1), Nat.mul_add_div h0, Nat.div_eq_of_lt j'.isLt]
      omega
    rw [← h1, hv, h2]
  refine ⟨Fin.ext hp, Fin.ext ?_⟩
  rw [hp] at hv
  omega

/-- 状态位址的注入性。 -/
theorem stateAt_inj {T k m : ℕ} {q q' : Fin k} (h : stateAt T k m q = stateAt T k m q') :
    q = q' := by
  have hv : (2 * T + 1) * (m + 1) + q.val = (2 * T + 1) * (m + 1) + q'.val := by
    simpa [stateAt] using congrArg Fin.val h
  exact Fin.ext (by omega)

/-- 头位置位址的注入性。 -/
theorem headAt_inj {T k m : ℕ} {p p' : Fin (2 * T + 1)}
    (h : headAt T k m p = headAt T k m p') : p = p' := by
  have hv : (2 * T + 1) * (m + 1) + k + p.val = (2 * T + 1) * (m + 1) + k + p'.val := by
    simpa [headAt] using congrArg Fin.val h
  exact Fin.ext (by omega)

/-- 格子段与状态段不重叠。 -/
theorem cellAt_ne_stateAt (T k m : ℕ) (p : Fin (2 * T + 1)) (j : Fin (m + 1))
    (q : Fin k) : cellAt T k m p j ≠ stateAt T k m q := by
  intro h
  have hv : p.val * (m + 1) + j.val = (2 * T + 1) * (m + 1) + q.val := by
    simpa [cellAt, stateAt] using congrArg Fin.val h
  have hlt : p.val * (m + 1) + j.val < (2 * T + 1) * (m + 1) := cellAt_lt T k m p j
  omega

/-- 格子段与头位置段不重叠。 -/
theorem cellAt_ne_headAt (T k m : ℕ) (p : Fin (2 * T + 1)) (j : Fin (m + 1))
    (p' : Fin (2 * T + 1)) : cellAt T k m p j ≠ headAt T k m p' := by
  intro h
  have hv : p.val * (m + 1) + j.val = (2 * T + 1) * (m + 1) + k + p'.val := by
    simpa [cellAt, headAt] using congrArg Fin.val h
  have hlt : p.val * (m + 1) + j.val < (2 * T + 1) * (m + 1) := cellAt_lt T k m p j
  omega

/-- 状态段与头位置段不重叠。 -/
theorem stateAt_ne_headAt (T k m : ℕ) (q : Fin k) (p : Fin (2 * T + 1)) :
    stateAt T k m q ≠ headAt T k m p := by
  intro h
  have hv : (2 * T + 1) * (m + 1) + q.val
      = (2 * T + 1) * (m + 1) + k + p.val := by
    simpa [stateAt, headAt] using congrArg Fin.val h
  have hq := q.isLt
  omega

/-- **三段不重叠**：注入性 + 两两不交，一次交齐。 -/
theorem cellAt_stateAt_headAt_injective_disjoint (T k m : ℕ) :
    (∀ (p p' : Fin (2 * T + 1)) (j j' : Fin (m + 1)),
        cellAt T k m p j = cellAt T k m p' j' → p = p' ∧ j = j') ∧
    (∀ (q q' : Fin k), stateAt T k m q = stateAt T k m q' → q = q') ∧
    (∀ (p p' : Fin (2 * T + 1)), headAt T k m p = headAt T k m p' → p = p') ∧
    (∀ (p : Fin (2 * T + 1)) (j : Fin (m + 1)) (q : Fin k),
        cellAt T k m p j ≠ stateAt T k m q) ∧
    (∀ (p : Fin (2 * T + 1)) (j : Fin (m + 1)) (p' : Fin (2 * T + 1)),
        cellAt T k m p j ≠ headAt T k m p') ∧
    (∀ (q : Fin k) (p : Fin (2 * T + 1)), stateAt T k m q ≠ headAt T k m p) :=
  ⟨fun _ _ _ _ h => cellAt_inj h, fun _ _ h => stateAt_inj h, fun _ _ h => headAt_inj h,
   fun p j q => cellAt_ne_stateAt T k m p j q, fun p j p' => cellAt_ne_headAt T k m p j p',
   fun q p => stateAt_ne_headAt T k m q p⟩

/-! ## §0.5 大 `and`（`bigOr` 的对偶）与双下标列表

`CircuitSim` 给了 `bigOr`。读「一格等于某符号」要**所有位都对**，所以这里补一个 `bigAnd`。 -/

/-- 大 `and` 折叠。 -/
def bigAnd {N : ℕ} : List (Circuit N) → Circuit N
  | [] => .const true
  | c :: cs => .and c (bigAnd cs)

theorem eval_bigAnd {N : ℕ} (L : List (Circuit N)) (x : Fin N → Bool) :
    (bigAnd L).eval x = L.all (fun c => c.eval x) := by
  induction L with
  | nil => rfl
  | cons c cs ih => simp [bigAnd, Circuit.eval, ih]

theorem size_bigAnd {N : ℕ} (L : List (Circuit N)) (S : ℕ) (hS : 1 ≤ S)
    (h : ∀ c ∈ L, c.size ≤ S) : (bigAnd L).size ≤ L.length * (S + 1) + 1 := by
  induction L with
  | nil => simp [bigAnd, Circuit.size]
  | cons c cs ih =>
    have hc : c.size ≤ S := h c (by simp)
    have hcs : ∀ d ∈ cs, d.size ≤ S := fun d hd => h d (by simp [hd])
    have ih' := ih hcs
    simp only [bigAnd, Circuit.size, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- 元素是 `Fin n` 上的函数时的大 `and` 规模界。 -/
theorem size_bigAnd_ofFn {N n : ℕ} (f : Fin n → Circuit N) (S : ℕ) (hS : 1 ≤ S)
    (h : ∀ i, (f i).size ≤ S) : (bigAnd (List.ofFn f)).size ≤ n * (S + 1) + 1 := by
  have h' := size_bigAnd (List.ofFn f) S hS (fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact h i)
  simpa [List.length_ofFn] using h'

/-- 元素是 `Fin n` 上的函数时的大 `or` 规模界。 -/
theorem size_bigOr_ofFn {N n : ℕ} (f : Fin n → Circuit N) (S : ℕ) (hS : 1 ≤ S)
    (h : ∀ i, (f i).size ≤ S) : (bigOr (List.ofFn f)).size ≤ n * (S + 1) + 1 := by
  have h' := size_bigOr (List.ofFn f) S hS (fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact h i)
  simpa [List.length_ofFn] using h'

theorem eval_bigAnd_ofFn_eq_true {N n : ℕ} (f : Fin n → Circuit N) (x : Fin N → Bool) :
    (bigAnd (List.ofFn f)).eval x = true ↔ ∀ i, (f i).eval x = true := by
  rw [eval_bigAnd, List.all_eq_true]
  exact List.forall_mem_ofFn_iff

theorem eval_bigOr_ofFn_eq_true {N n : ℕ} (f : Fin n → Circuit N) (x : Fin N → Bool) :
    (bigOr (List.ofFn f)).eval x = true ↔ ∃ i, (f i).eval x = true := by
  rw [eval_bigOr, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hce⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨i, hce⟩
  · rintro ⟨i, hi⟩
    exact ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩

/-- 双下标枚举：`k × m` 个转移表条目。 -/
def pairIdx (k m : ℕ) : List (Fin k × Fin m) := List.finRange k ×ˢ List.finRange m

theorem length_pairIdx (k m : ℕ) : (pairIdx k m).length = k * m := by
  simp [pairIdx, List.length_product, List.length_finRange]

theorem mem_pairIdx (k m : ℕ) (x : Fin k × Fin m) : x ∈ pairIdx k m := by
  obtain ⟨a, b⟩ := x
  rw [pairIdx, List.mem_product]
  exact ⟨List.mem_finRange a, List.mem_finRange b⟩

/-- 双下标列表上的大 `or` 规模界。 -/
theorem size_bigOr_pairIdx {N k m : ℕ} (f : Fin k × Fin m → Circuit N) (S : ℕ)
    (hS : 1 ≤ S) (h : ∀ t, (f t).size ≤ S) :
    (bigOr ((pairIdx k m).map f)).size ≤ k * m * (S + 1) + 1 := by
  have h' := size_bigOr ((pairIdx k m).map f) S hS (fun c hc => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
    exact h t)
  have hlen : ((pairIdx k m).map f).length ≤ k * m := by
    simp [List.length_map, length_pairIdx]
  have := Nat.mul_le_mul_right (S + 1) hlen
  omega

/-- 双下标列表上的大 `or` 求值。 -/
theorem eval_bigOr_pairIdx_eq_true {N k m : ℕ} (f : Fin k × Fin m → Circuit N)
    (x : Fin N → Bool) :
    (bigOr ((pairIdx k m).map f)).eval x = true ↔ ∃ t, (f t).eval x = true := by
  rw [eval_bigOr, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hce⟩
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨t, hce⟩
  · rintro ⟨t, ht⟩
    exact ⟨f t, List.mem_map.mpr ⟨t, mem_pairIdx k m t, rfl⟩, ht⟩

/-! ## §1 读一格 / 读「头下的符号」 -/

/-- 「第 `p` 格等于符号 `a`」：`m+1` 个位全部对上（第 `j` 位要求等于 `j == a`）。
在 one-hot 行上这就是「那唯一的一个 1 落在 `a` 上」。 -/
def cellEq (T k m : ℕ) (p : Fin (2 * T + 1)) (a : Fin (m + 1)) : Circuit (RowW T k m) :=
  bigAnd (List.ofFn (fun j : Fin (m + 1) =>
    litAt (RowW T k m) (cellAt T k m p j).val (cellAt T k m p j).2 (j.val == a.val)))

/-- `cellEq` 的语义：逐位都对上。 -/
theorem eval_cellEq (T k m : ℕ) (p : Fin (2 * T + 1)) (a : Fin (m + 1))
    (x : Fin (RowW T k m) → Bool) :
    (cellEq T k m p a).eval x = true ↔
      ∀ j : Fin (m + 1), x (cellAt T k m p j) = (j.val == a.val) := by
  unfold cellEq
  rw [eval_bigAnd_ofFn_eq_true]
  constructor
  · intro h j
    have h1 := h j
    rw [eval_litAt] at h1
    exact beq_iff_eq.mp h1
  · intro h j
    rw [eval_litAt]
    exact beq_iff_eq.mpr (h j)

/-- `cellEq` 的规模：`m+1` 个 `≤ 2` 的字面量挤在一起。 -/
theorem size_cellEq (T k m : ℕ) (p : Fin (2 * T + 1)) (a : Fin (m + 1)) :
    (cellEq T k m p a).size ≤ 3 * (m + 1) + 1 := by
  unfold cellEq
  have h : ∀ j : Fin (m + 1),
      (litAt (RowW T k m) (cellAt T k m p j).val (cellAt T k m p j).2
        (j.val == a.val)).size ≤ 2 :=
    fun j => size_litAt _ _ _ _
  have hmain := size_bigAnd_ofFn
    (fun j : Fin (m + 1) =>
      litAt (RowW T k m) (cellAt T k m p j).val (cellAt T k m p j).2 (j.val == a.val))
    2 (by omega) h
  omega

/-- 「头下的符号是 `a`」= `OR_c (head_c ∧ cellEq c a)`。 -/
def headSymEq (T k m : ℕ) (a : Fin (m + 1)) : Circuit (RowW T k m) :=
  bigOr (List.ofFn (fun c : Fin (2 * T + 1) =>
    .and (.var (headAt T k m c)) (cellEq T k m c a)))

/-- `headSymEq` 的语义：存在一个头位置 `c`，头位是 1 且第 `c` 格等于 `a`。 -/
theorem eval_headSymEq (T k m : ℕ) (a : Fin (m + 1)) (x : Fin (RowW T k m) → Bool) :
    (headSymEq T k m a).eval x = true ↔
      ∃ c : Fin (2 * T + 1), x (headAt T k m c) = true ∧
        ∀ j : Fin (m + 1), x (cellAt T k m c j) = (j.val == a.val) := by
  unfold headSymEq
  rw [eval_bigOr_ofFn_eq_true]
  constructor
  · rintro ⟨c, hc⟩
    simp only [Circuit.eval, Bool.and_eq_true] at hc
    exact ⟨c, hc.1, (eval_cellEq T k m c a x).mp hc.2⟩
  · rintro ⟨c, hh, hcell⟩
    refine ⟨c, ?_⟩
    simp only [Circuit.eval, Bool.and_eq_true]
    exact ⟨hh, (eval_cellEq T k m c a x).mpr hcell⟩

/-- `headSymEq` 的规模：`2T+1` 个 `≤ 3(m+1)+3` 的合取项。 -/
theorem size_headSymEq (T k m : ℕ) (a : Fin (m + 1)) :
    (headSymEq T k m a).size ≤ 20 * (T + 1) * (m + 1) := by
  unfold headSymEq
  have h : ∀ c : Fin (2 * T + 1),
      ((.and (.var (headAt T k m c)) (cellEq T k m c a)) : Circuit (RowW T k m)).size
        ≤ 3 * (m + 1) + 3 := by
    intro c
    have hc := size_cellEq T k m c a
    simp only [Circuit.size]
    omega
  have hmain := size_bigOr_ofFn
    (fun c : Fin (2 * T + 1) =>
      ((.and (.var (headAt T k m c)) (cellEq T k m c a)) : Circuit (RowW T k m)))
    (3 * (m + 1) + 3) (by omega) h
  have hstep : (3 * (m + 1) + 3 + 1) ≤ 7 * (m + 1) := by omega
  have hmul : (2 * T + 1) * (3 * (m + 1) + 3 + 1) ≤ (2 * (T + 1)) * (7 * (m + 1)) :=
    Nat.mul_le_mul (by omega) hstep
  have hrw : (2 * (T + 1)) * (7 * (m + 1)) = 14 * ((T + 1) * (m + 1)) := by ring
  have hrw2 : 20 * (T + 1) * (m + 1) = 20 * ((T + 1) * (m + 1)) := by ring
  have hpos : 0 < (T + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
  rw [hrw2]
  omega

/-! ## §2 三个输出段各自的位函数 -/

/-- 新状态第 `q'` 位：`OR_{(q,a) : δ(q,a).1 = q'} (state_q ∧ headSymEq a)`。
头在空白格上时 `δ` 没定义 → 所有分支取 `false`（保守取值）。 -/
def outStateBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) (q' : Fin k) : Circuit (RowW T k m) :=
  bigOr ((pairIdx k m).map (fun t =>
    if (M.δ t.1 t.2).1 = q' then
      ((.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2))) : Circuit (RowW T k m))
    else .const false))

/-- 新格子第 `p` 格第 `j` 位：头在 `p` 时取写入符号的一热位，否则保持原值。 -/
def outCellBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) (p : Fin (2 * T + 1))
    (j : Fin (m + 1)) : Circuit (RowW T k m) :=
  mux (.var (headAt T k m p))
    (bigOr ((pairIdx k m).map (fun t =>
      if ((M.δ t.1 t.2).2.1.val == j.val) then
        ((.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2))) : Circuit (RowW T k m))
      else .const false)))
    (.var (cellAt T k m p j))

/-- 旧头位置：新头在 `p`、方向 `d` 时旧头必须在哪里。
`.right` ⇒ 旧头 `p-1`；`.left` ⇒ 旧头 `p+1`；`.stay` ⇒ 旧头 `p`。
超出窗口 ⇒ `none`（保守：这一支不承认任何移出窗口的头）。 -/
def prevHead (T : ℕ) (p : Fin (2 * T + 1)) : Dir → Option (Fin (2 * T + 1))
  | .stay => some p
  | .left => if h : p.val + 1 < 2 * T + 1 then some ⟨p.val + 1, h⟩ else none
  | .right => if h : p.val = 0 then none else some ⟨p.val - 1, by omega⟩

/-- 新头位置第 `p` 位：`OR_{(q,a)} (state_q ∧ headSymEq a ∧ head_{p-d})`。 -/
def outHeadBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    Circuit (RowW T k m) :=
  bigOr ((pairIdx k m).map (fun t =>
    match prevHead T p (M.δ t.1 t.2).2.2 with
    | none => .const false
    | some h =>
      ((.and (.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2)))
        (.var (headAt T k m h))) : Circuit (RowW T k m))))

/-! ## §3 规模界（核心交付：`T` 只出现一次） -/

/-- 组合用的算术：`(T+1)(k+1)(m+1)(m+1) > 0`。 -/
theorem four_pos (a b c : ℕ) : 0 < (a + 1) * (b + 1) * (c + 1) * (c + 1) :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)

/-- `(T+1) * (m+1) ≥ 1`。 -/
theorem one_le_T1_m1 (T m : ℕ) : 1 ≤ (T + 1) * (m + 1) :=
  Nat.mul_pos (show 0 < T + 1 by omega) (show 0 < m + 1 by omega)

theorem size_outStateBit_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) (q' : Fin k) :
    (outStateBit T k m M q').size ≤ 40 * (T + 1) * (k + 1) * (m + 1) * (m + 1) := by
  unfold outStateBit
  have hH : ∀ a : Fin (m + 1), (headSymEq T k m a).size ≤ 20 * ((T + 1) * (m + 1)) := by
    intro a
    have h := size_headSymEq T k m a
    have hrw : 20 * (T + 1) * (m + 1) = 20 * ((T + 1) * (m + 1)) := by ring
    omega
  have hX := one_le_T1_m1 T m
  have hb : ∀ t : Fin k × Fin m,
      (if (M.δ t.1 t.2).1 = q' then
        ((.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2))) : Circuit (RowW T k m))
       else .const false).size ≤ 24 * ((T + 1) * (m + 1)) := by
    intro t
    split_ifs with hδ
    · simp only [Circuit.size]
      have h1 := hH (symFin t.2)
      omega
    · simp only [Circuit.size]
      omega
  have hmain := size_bigOr_pairIdx
    (fun t : Fin k × Fin m =>
      if (M.δ t.1 t.2).1 = q' then
        ((.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2))) : Circuit (RowW T k m))
      else .const false) (24 * ((T + 1) * (m + 1))) (by omega) hb
  have hsp : 24 * ((T + 1) * (m + 1)) + 1 ≤ 25 * ((T + 1) * (m + 1)) := by omega
  have hkm : k * m ≤ (k + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : k * m * (24 * ((T + 1) * (m + 1)) + 1)
      ≤ ((k + 1) * (m + 1)) * (25 * ((T + 1) * (m + 1))) := Nat.mul_le_mul hkm hsp
  have h3 : ((k + 1) * (m + 1)) * (25 * ((T + 1) * (m + 1)))
      = 25 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by ring
  have h2' : k * m * (24 * ((T + 1) * (m + 1)) + 1)
      ≤ 25 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by
    rw [← h3]; exact h2
  have hrw : 40 * (T + 1) * (k + 1) * (m + 1) * (m + 1)
      = 40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by ring
  have hposA : 0 < (T + 1) * (k + 1) * (m + 1) * (m + 1) := four_pos T k m
  rw [hrw]
  omega

theorem size_outHeadBit_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    (outHeadBit T k m M p).size ≤ 40 * (T + 1) * (k + 1) * (m + 1) * (m + 1) := by
  unfold outHeadBit
  have hH : ∀ a : Fin (m + 1), (headSymEq T k m a).size ≤ 20 * ((T + 1) * (m + 1)) := by
    intro a
    have h := size_headSymEq T k m a
    have hrw : 20 * (T + 1) * (m + 1) = 20 * ((T + 1) * (m + 1)) := by ring
    omega
  have hX := one_le_T1_m1 T m
  have hb : ∀ t : Fin k × Fin m,
      (match prevHead T p (M.δ t.1 t.2).2.2 with
        | none => (.const false : Circuit (RowW T k m))
        | some h =>
          ((.and (.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2)))
            (.var (headAt T k m h))) : Circuit (RowW T k m))).size
        ≤ 24 * ((T + 1) * (m + 1)) := by
    intro t
    have h1 := hH (symFin t.2)
    cases hph : prevHead T p (M.δ t.1 t.2).2.2 with
    | none =>
      simp only [Circuit.size]
      omega
    | some h =>
      simp only [Circuit.size]
      omega
  have hmain := size_bigOr_pairIdx
    (fun t : Fin k × Fin m =>
      match prevHead T p (M.δ t.1 t.2).2.2 with
      | none => (.const false : Circuit (RowW T k m))
      | some h =>
        ((.and (.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2)))
          (.var (headAt T k m h))) : Circuit (RowW T k m)))
    (24 * ((T + 1) * (m + 1))) (by omega) hb
  have hsp : 24 * ((T + 1) * (m + 1)) + 1 ≤ 25 * ((T + 1) * (m + 1)) := by omega
  have hkm : k * m ≤ (k + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : k * m * (24 * ((T + 1) * (m + 1)) + 1)
      ≤ ((k + 1) * (m + 1)) * (25 * ((T + 1) * (m + 1))) := Nat.mul_le_mul hkm hsp
  have h3 : ((k + 1) * (m + 1)) * (25 * ((T + 1) * (m + 1)))
      = 25 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by ring
  have h2' : k * m * (24 * ((T + 1) * (m + 1)) + 1)
      ≤ 25 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by
    rw [← h3]; exact h2
  have hrw : 40 * (T + 1) * (k + 1) * (m + 1) * (m + 1)
      = 40 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by ring
  have hposA : 0 < (T + 1) * (k + 1) * (m + 1) * (m + 1) := four_pos T k m
  rw [hrw]
  omega

theorem size_outCellBit_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) (p : Fin (2 * T + 1))
    (j : Fin (m + 1)) :
    (outCellBit T k m M p j).size ≤ 60 * (T + 1) * (k + 1) * (m + 1) * (m + 1) := by
  unfold outCellBit
  have hH : ∀ a : Fin (m + 1), (headSymEq T k m a).size ≤ 20 * ((T + 1) * (m + 1)) := by
    intro a
    have h := size_headSymEq T k m a
    have hrw : 20 * (T + 1) * (m + 1) = 20 * ((T + 1) * (m + 1)) := by ring
    omega
  have hX := one_le_T1_m1 T m
  have hb : ∀ t : Fin k × Fin m,
      (if ((M.δ t.1 t.2).2.1.val == j.val) then
        ((.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2))) : Circuit (RowW T k m))
       else .const false).size ≤ 24 * ((T + 1) * (m + 1)) := by
    intro t
    split_ifs with hδ
    · simp only [Circuit.size]
      have h1 := hH (symFin t.2)
      omega
    · simp only [Circuit.size]
      omega
  have hA := size_bigOr_pairIdx
    (fun t : Fin k × Fin m =>
      if ((M.δ t.1 t.2).2.1.val == j.val) then
        ((.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2))) : Circuit (RowW T k m))
      else .const false) (24 * ((T + 1) * (m + 1))) (by omega) hb
  have hsp : 24 * ((T + 1) * (m + 1)) + 1 ≤ 25 * ((T + 1) * (m + 1)) := by omega
  have hkm : k * m ≤ (k + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : k * m * (24 * ((T + 1) * (m + 1)) + 1)
      ≤ ((k + 1) * (m + 1)) * (25 * ((T + 1) * (m + 1))) := Nat.mul_le_mul hkm hsp
  have h3 : ((k + 1) * (m + 1)) * (25 * ((T + 1) * (m + 1)))
      = 25 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by ring
  have h2' : k * m * (24 * ((T + 1) * (m + 1)) + 1)
      ≤ 25 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by
    rw [← h3]; exact h2
  have hA' : (bigOr ((pairIdx k m).map (fun t : Fin k × Fin m =>
      if ((M.δ t.1 t.2).2.1.val == j.val) then
        ((.and (.var (stateAt T k m t.1)) (headSymEq T k m (symFin t.2))) : Circuit (RowW T k m))
      else .const false))).size ≤ 25 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) + 1 := by
    omega
  have hrw : 60 * (T + 1) * (k + 1) * (m + 1) * (m + 1)
      = 60 * ((T + 1) * (k + 1) * (m + 1) * (m + 1)) := by ring
  have hposA : 0 < (T + 1) * (k + 1) * (m + 1) * (m + 1) := four_pos T k m
  rw [hrw]
  simp only [mux, Circuit.size]
  omega

/-! ## §4 语义正确 -/

/-- one-hot 假设：整行输入每段恰好一个 `1`。 -/
def IsOneHotRow (T k m : ℕ) (x : Fin (RowW T k m) → Bool) : Prop :=
  (∀ p : Fin (2 * T + 1), ∃! j : Fin (m + 1), x (cellAt T k m p j) = true) ∧
  (∃! q : Fin k, x (stateAt T k m q) = true) ∧
  (∃! p : Fin (2 * T + 1), x (headAt T k m p) = true)

/-- 「头在 `p`、头下符号是 `a`」。 -/
def headSymbolAt (T k m : ℕ) (x : Fin (RowW T k m) → Bool) (p : Fin (2 * T + 1))
    (a : Fin m) : Prop :=
  x (headAt T k m p) = true ∧ ∀ j : Fin (m + 1), x (cellAt T k m p j) = (j.val == a.val)

/-- 一步之后的状态确实可以是 `q'`：存在状态 `q`、头下符号 `a`、头位置 `p`，
`δ(q,a).1 = q'`。（`q`/`a`/`p` 在 one-hot 行上是唯一的。） -/
def NextStateIs (T k m : ℕ) (M : TM (Fin k) (Fin m)) (x : Fin (RowW T k m) → Bool)
    (q' : Fin k) : Prop :=
  ∃ (q : Fin k) (a : Fin m) (p : Fin (2 * T + 1)),
    x (stateAt T k m q) = true ∧ headSymbolAt T k m x p a ∧ (M.δ q a).1 = q'

/-- **`outStateBit` 在任意输入上都算对**：为真 ⟺ 「一步后状态是 `q'`」这个存在命题。
（在 one-hot 行上，`∃` 的 `q` 与 `a` 都是唯一的，所以这就是「电路真的算对了状态」。） -/
theorem eval_outStateBit (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (q' : Fin k) :
    (outStateBit T k m M q').eval x = true ↔ NextStateIs T k m M x q' := by
  unfold outStateBit NextStateIs headSymbolAt
  rw [eval_bigOr_pairIdx_eq_true]
  constructor
  · rintro ⟨t, ht⟩
    split_ifs at ht with hδ
    · simp only [Circuit.eval, Bool.and_eq_true] at ht
      obtain ⟨p, hhp, hcell⟩ := (eval_headSymEq T k m (symFin t.2) x).mp ht.2
      exact ⟨t.1, t.2, p, ht.1, ⟨hhp, fun j => by simpa [symFin] using hcell j⟩, hδ⟩
    · simp only [Circuit.eval] at ht
      exact absurd ht (by simp)
  · rintro ⟨q, a, p, hst, ⟨hhp, hcell⟩, hδ⟩
    refine ⟨(q, a), ?_⟩
    split_ifs with h
    · simp only [Circuit.eval, Bool.and_eq_true]
      exact ⟨hst, (eval_headSymEq T k m (symFin a) x).mpr ⟨p, hhp, fun j => by
        simpa [symFin] using hcell j⟩⟩
    · exact absurd hδ h

/-- **`outCellBit` 也算对**：为真 ⟺ 「头在 `p` 且某个 `(q,a)` 分支把第 `j` 位置成 1」
或者「头不在 `p` 且这一格的原值第 `j` 位是 1」（`mux` 的两支）。 -/
theorem eval_outCellBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) (p : Fin (2 * T + 1))
    (j : Fin (m + 1)) (x : Fin (RowW T k m) → Bool) :
    (outCellBit T k m M p j).eval x = true ↔
      (x (headAt T k m p) = true ∧
        ∃ (q : Fin k) (a : Fin m) (c : Fin (2 * T + 1)),
          x (stateAt T k m q) = true ∧ headSymbolAt T k m x c a ∧
          ((M.δ q a).2.1.val == j.val) = true)
      ∨ (x (headAt T k m p) = false ∧ x (cellAt T k m p j) = true) := by
  unfold outCellBit
  rw [eval_mux]
  split_ifs with hh
  · have hhv : x (headAt T k m p) = true := by simpa [Circuit.eval] using hh
    rw [eval_bigOr_pairIdx_eq_true]
    unfold headSymbolAt
    constructor
    · rintro ⟨t, ht⟩
      split_ifs at ht with hw
      · simp only [Circuit.eval, Bool.and_eq_true] at ht
        obtain ⟨c, hhp, hcell⟩ := (eval_headSymEq T k m (symFin t.2) x).mp ht.2
        exact Or.inl ⟨hhv, t.1, t.2, c, ht.1, ⟨hhp, fun jj => by simpa [symFin] using hcell jj⟩, hw⟩
      · simp only [Circuit.eval] at ht
        exact absurd ht (by simp)
    · rintro (⟨_, q, a, c, hst, hsym, hw⟩ | ⟨hfalse, _⟩)
      · refine ⟨(q, a), ?_⟩
        split_ifs with h
        · simp only [Circuit.eval, Bool.and_eq_true]
          exact ⟨hst, (eval_headSymEq T k m (symFin a) x).mpr ⟨c, hsym.1, fun jj => by
            simpa [symFin] using hsym.2 jj⟩⟩
        · exact absurd hw h
      · exact absurd hhv (by rw [hfalse]; simp)
  · have hhv : x (headAt T k m p) = false := by simpa [Circuit.eval] using hh
    constructor
    · intro hc
      exact Or.inr ⟨hhv, by simpa [Circuit.eval] using hc⟩
    · rintro (⟨htrue, _⟩ | ⟨_, hc⟩)
      · exact absurd htrue (by rw [hhv]; simp)
      · simpa [Circuit.eval] using hc

/-- **在 one-hot 行上「一步后的状态」是唯一的**：`NextStateIs` 至多对一个 `q'` 成立。
（靠三段的一热性：状态唯一、头位置唯一、头下符号唯一。） -/
theorem NextStateIs_unique (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (hx : IsOneHotRow T k m x) {q₁ q₂ : Fin k}
    (h₁ : NextStateIs T k m M x q₁) (h₂ : NextStateIs T k m M x q₂) : q₁ = q₂ := by
  obtain ⟨b₁, a₁, p₁, hst₁, ⟨hh₁, hc₁⟩, hδ₁⟩ := h₁
  obtain ⟨b₂, a₂, p₂, hst₂, ⟨hh₂, hc₂⟩, hδ₂⟩ := h₂
  obtain ⟨qs, _, huniqS⟩ := hx.2.1
  obtain ⟨ps, _, huniqP⟩ := hx.2.2
  have hb : b₁ = b₂ := (huniqS b₁ hst₁).trans (huniqS b₂ hst₂).symm
  have hp : p₁ = p₂ := (huniqP p₁ hh₁).trans (huniqP p₂ hh₂).symm
  have ha : a₁ = a₂ := by
    obtain ⟨cs, _, huniqC⟩ := hx.1 p₁
    have h1 : x (cellAt T k m p₁ (symFin a₁)) = true := by
      have := hc₁ (symFin a₁)
      simpa [symFin] using this
    have h2 : x (cellAt T k m p₁ (symFin a₂)) = true := by
      have := hc₂ (symFin a₂)
      rw [← hp] at this
      simpa [symFin] using this
    have e1 := huniqC (symFin a₁) h1
    have e2 := huniqC (symFin a₂) h2
    have hval : (symFin a₁).val = (symFin a₂).val := by rw [e1, e2]
    exact Fin.ext (by simpa [symFin] using hval)
  rw [hb, ha] at hδ₁
  exact hδ₁.symm.trans hδ₂

/-- 推论：在 one-hot 行上，`outStateBit` 为真的 `q'` 至多只有一个
（电路算出来的确实是一个**函数值**，不是一堆散点）。 -/
theorem eval_outStateBit_atMostOne (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (hx : IsOneHotRow T k m x) {q' q'' : Fin k}
    (h₁ : (outStateBit T k m M q').eval x = true)
    (h₂ : (outStateBit T k m M q'').eval x = true) : q' = q'' :=
  NextStateIs_unique T k m M x hx ((eval_outStateBit T k m M x q').mp h₁)
    ((eval_outStateBit T k m M x q'').mp h₂)

end PvsNP.CircuitOneHot
