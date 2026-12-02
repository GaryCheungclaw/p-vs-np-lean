import PvsNP.TapeV3
import PvsNP.TableOnTape

/-!
# L7f · V3 原生键匹配机 `matchScanTM`（V3 原生重写，进行中）

交接卡：`CARD_L7f_匹配机V3版.md`。依赖 `PvsNP.TapeV3`（`V3Sym` / `cell` / `bits`）与
`PvsNP.TableOnTape`（`entTape`）。

## 为什么重做

`MatchKeyTM.matchKeyTM (k q a)` 把键 `(q,a)` 烘进 `δ`（编译期常量），真实运行时键是带上的
数据 ⇒ 进不了流水线。本机把键放进**状态**：`n < 4^k` 编码键 `(q = n / 2^k, a = n % 2^k)`，
`4^k = accept`、`4^k + 1 = reject`。

## 状态空间

`Q k = Fin (4^k + 2 + 4^k · 2^(k+1))`：

* `n < 4^k`：键 `(q,a)`；
* `4^k`：accept；`4^k + 1`：reject；
* `4^k + 2 + key·2^(k+1) + m`（`key < 4^k`，`m = ph·2^k + acc < 2^(k+1)`）：扫描态。
  `key` 是键（扫描期间必须一直带着，否则遇 `sep` 无处比对），`ph ∈ {0,1}` 是已比块数、
  `acc < 2^k` 是本块已读前缀值。

⚠️ **卡面的 `Fin (4^k + 2)` 不够**：键是 `4^k` 个值，扫描相位+累加器要 `2^(k+1)` 个，且键必须
全程在场（信息论上：要在 `sep` 处比对就得留住参考值）⇒ 状态数至少 `4^k · 2^(k+1)`。
本机取 `4^k + 2 + 4^k·2^(k+1)`，accept/reject 仍在 `4^k` / `4^k+1`（对外语义不变）。

## 位序与方向

`cell k n = [b₀, …, b_{k-1}, sep]`（低位在前）。左走读块时按 `b_{k-1}, …, b₀` 读到高位在前，
Horner `q ← 2q + b` 给出原值 ⇒ 本机**向左走**，`acc ← 2acc + b`。

左带（nearest-first）读序：`sep · bh(q) · sep · bh(a) · rest`，
`bh(x) = (bits k x).reverse.map b`。这是 L7b 表项带面 `entTape k (a,q,0,0,0) = cell a ++ cell q`
取反后的左带视图。

行为：键态吃首 `sep` 进扫描；每块读 `k` 位（Horner）；遇 `sep` 比该块值（块 1 比 `q`、
块 2 比 `a`）；不中即 reject（终止），全中在第 2 个 `sep` 上 accept。带子一字不改。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace MatchScanTM

open PvsNP.TapeV3

abbrev Γ : Type := Option V3Sym

/-- `4^k`。 -/
abbrev A (k : ℕ) : ℕ := 2 ^ (2 * k)

abbrev Q (k : ℕ) := Fin (A k + 2 + A k * 2 ^ (k + 1))

theorem lt_pow_succ (k : ℕ) : 2 ^ k < 2 ^ (k + 1) :=
  Nat.pow_lt_pow_right (by decide) (by omega)

def acceptS (k : ℕ) : Q k := ⟨A k, by have := lt_pow_succ k; omega⟩

def rejectS (k : ℕ) : Q k := ⟨A k + 1, by have := lt_pow_succ k; omega⟩

/-- 扫描态：`m = ph·2^k + acc`（`m < 2^(k+1)`），键 `key < A k` 一并带着。
`s = (A k + 2) + key·2^(k+1) + m`，超过 `A k · 2^(k+1)` 时夹住（不可达）。 -/
def scanS (k key m : ℕ) : Q k :=
  ⟨A k + 2 + min (key * 2 ^ (k + 1) + m) (A k * 2 ^ (k + 1) - 1), by
    have hpos : 1 ≤ A k * 2 ^ (k + 1) := by
      have h1 : 1 ≤ A k := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega⟩

@[simp] theorem acceptS_val (k : ℕ) : (acceptS k).val = A k := rfl
@[simp] theorem rejectS_val (k : ℕ) : (rejectS k).val = A k + 1 := rfl
@[simp] theorem scanS_val (k key m : ℕ) :
    (scanS k key m).val = A k + 2 + min (key * 2 ^ (k + 1) + m) (A k * 2 ^ (k + 1) - 1) := rfl

theorem scanS_val_of_lt {k key m : ℕ} (hm : m < 2 ^ (k + 1)) (hk : key < A k) :
    (scanS k key m).val = A k + 2 + key * 2 ^ (k + 1) + m := by
  have hpos : 1 ≤ A k * 2 ^ (k + 1) := by
    have h1 : 1 ≤ A k := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hle : key * 2 ^ (k + 1) + m ≤ A k * 2 ^ (k + 1) - 1 := by
    have hT : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
    have h1 : key * 2 ^ (k + 1) + m < (key + 1) * 2 ^ (k + 1) := by
      have := hm
      rw [add_mul, one_mul]
      omega
    have h2 : (key + 1) * 2 ^ (k + 1) ≤ A k * 2 ^ (k + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hX : key * 2 ^ (k + 1) + m < A k * 2 ^ (k + 1) := lt_of_lt_of_le h1 h2
    omega
  simp only [scanS_val, Nat.min_eq_left hle]
  omega

def bitSym (x : ℕ) : Γ := some (V3Sym.b x)

/-- 扫描相位的主体：给定 `m = ph·2^k + acc`，看当前符号。 -/
def scanAux (k key m acc ph : ℕ) (a : Γ) : Q k × Dir :=
  match a with
  | some (V3Sym.b x) =>
      if acc + acc + x < 2 ^ k then
        (scanS k key (m - acc + (acc + acc + x)), Dir.left)
      else (rejectS k, Dir.stay)
  | some V3Sym.sep =>
      if ph = 0 then
        (if m = key / 2 ^ k then (scanS k key (2 ^ k), Dir.left) else (rejectS k, Dir.left))
      else
        (if acc = key % 2 ^ k then (acceptS k, Dir.left) else (rejectS k, Dir.left))
  | _ => (rejectS k, Dir.stay)

/-- 转移。见文件头。 -/
def matchScanδ (k : ℕ) (q : Q k) (a : Γ) : Q k × Γ × Dir :=
  if q.val < A k then
    let r := if a = some V3Sym.sep then (scanS k q.val 0, Dir.left) else (rejectS k, Dir.stay)
    (r.1, a, r.2)
  else if q.val < A k + 2 then
    (q, a, Dir.stay)
  else
    let j := q.val - (A k + 2)
    let key := j / 2 ^ (k + 1)
    let m := j % 2 ^ (k + 1)
    let r := scanAux k key m (m % 2 ^ k) (m / 2 ^ k) a
    (r.1, a, r.2)

/-- **V3 原生键匹配机**：键在状态，左扫一块表项的两块（`q`、`a`）。 -/
def matchScanTM (k : ℕ) (n0 : Q k) : TM (Q k) Γ where
  start := n0
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := matchScanδ k

theorem matchScanTM_δ (k : ℕ) (n0 : Q k) : (matchScanTM k n0).δ = matchScanδ k := rfl

/-! ## 1. `δ` 写回原符号、方向只有左/停 -/

theorem δ_snd (k : ℕ) (q : Q k) (a : Γ) : (matchScanδ k q a).2.1 = a := by
  unfold matchScanδ
  split
  · rfl
  · split <;> rfl

theorem scanAux_dir (k key m acc ph : ℕ) (a : Γ) :
    (scanAux k key m acc ph a).2 ≠ Dir.right := by
  unfold scanAux
  split
  · split <;> simp
  · split
    · split <;> simp
    · split <;> simp
  · simp

theorem δ_dir (k : ℕ) (q : Q k) (a : Γ) : (matchScanδ k q a).2.2 ≠ Dir.right := by
  unfold matchScanδ
  split
  · by_cases h : a = some V3Sym.sep <;> simp [h]
  · split
    · simp
    · exact scanAux_dir k _ _ _ _ a

/-! ## 2. 配置工具 -/

def headOpt : List Γ → Γ
  | [] => none
  | a :: _ => a

def zc (k : ℕ) (q : Q k) (ys acc : List Γ) : Cfg (Q k) Γ :=
  ⟨q, ys.tail, headOpt ys, acc⟩

@[simp] theorem zc_state (k : ℕ) (q : Q k) (ys acc : List Γ) : (zc k q ys acc).state = q := rfl
@[simp] theorem zc_left (k : ℕ) (q : Q k) (ys acc : List Γ) : (zc k q ys acc).left = ys.tail := rfl
@[simp] theorem zc_head (k : ℕ) (q : Q k) (ys acc : List Γ) : (zc k q ys acc).head = headOpt ys := rfl
@[simp] theorem zc_right (k : ℕ) (q : Q k) (ys acc : List Γ) : (zc k q ys acc).right = acc := rfl

/-- 展平带面（左带已反序存放，展平即原带序）。 -/
def flat {k : ℕ} (c : Cfg (Q k) Γ) : List Γ := c.left.reverse ++ c.head :: c.right

theorem flat_zc (k : ℕ) (q : Q k) (ys acc : List Γ) (h : ys ≠ []) :
    flat (zc k q ys acc) = ys.reverse ++ acc := by
  cases ys with
  | nil => exact absurd rfl h
  | cons a ys => simp [flat, zc, headOpt]

theorem move_left_eq {Q' : Type} (M : TM Q' Γ) (hb : M.blank = none) (s : Q')
    (l : List Γ) (a : Γ) (r : List Γ) :
    M.move s l a r Dir.left = ⟨s, l.tail, headOpt l, a :: r⟩ := by
  cases l with
  | nil => simp [TM.move, hb, headOpt]
  | cons b l => rfl

theorem not_halted_key {k : ℕ} {n0 : Q k} {q : Q k} (h0 : q.val < A k)
    (l : List Γ) (a : Γ) (r : List Γ) : ¬ (matchScanTM k n0).halted ⟨q, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hv : q.val = A k := by
      have := congrArg Fin.val h
      simpa [show (matchScanTM k n0).accept = acceptS k from rfl] using this
    omega
  · have hv : q.val = A k + 1 := by
      have := congrArg Fin.val h
      simpa [show (matchScanTM k n0).reject = rejectS k from rfl] using this
    omega

theorem not_halted_scan {k : ℕ} {n0 : Q k} {q : Q k} (h0 : A k + 2 ≤ q.val)
    (l : List Γ) (a : Γ) (r : List Γ) : ¬ (matchScanTM k n0).halted ⟨q, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hv : q.val = A k := by
      have := congrArg Fin.val h
      simpa [show (matchScanTM k n0).accept = acceptS k from rfl] using this
    omega
  · have hv : q.val = A k + 1 := by
      have := congrArg Fin.val h
      simpa [show (matchScanTM k n0).reject = rejectS k from rfl] using this
    omega

/-! ## 3. 单步（键态吃 `sep`、扫描态读位 / 遇 `sep` 比对） -/

/-! ## 4. `decide` 小测（k=2, q=1, a=2，都非回文） -/

/-- 键态：`n = q·2^k + a`。 -/
def keyS (k q a : ℕ) (h : q * 2 ^ k + a < A k) : Q k :=
  ⟨q * 2 ^ k + a, by have := lt_pow_succ k; omega⟩

/-- 高位在前的块（读序）。 -/
def bitsHi (k v : ℕ) : List Γ := (bits k v).reverse.map bitSym

/-- 标准入口：`sep · bh(q) · sep · bh(a) · sep`（`2k+3` 枚符号）。 -/
def entry (k q a : ℕ) : List Γ :=
  some V3Sym.sep :: (bitsHi k q ++ (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep])))

/-- 命中：`k=2,q=1,a=2` ⇒ `7 = 2·2+3` 步后 accept。 -/
theorem matchScan_decide_accept :
    ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 7
        (zc 2 (keyS 2 1 2 (by decide)) (entry 2 1 2) [])).state = acceptS 2 := by
  decide

/-- 第二块改一位（`a=3`）⇒ 同一入口、7 步后 reject。 -/
theorem matchScan_decide_reject_a :
    ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 7
        (zc 2 (keyS 2 1 2 (by decide)) (entry 2 1 3) [])).state = rejectS 2 := by
  decide

/-- 第一块不符（带上 `q=2`，键 `q=1`）⇒ `k+2 = 4` 步后 reject。 -/
theorem matchScan_decide_reject_q :
    ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 4
        (zc 2 (keyS 2 1 2 (by decide)) (entry 2 2 2) [])).state = rejectS 2 := by
  decide

/-- 同一条测试也验证「带子一字不改」：展平前后相等（`decide` 精确验证）。 -/
theorem matchScan_decide_tape_eq :
    flat ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 6
        (zc 2 (keyS 2 1 2 (by decide)) (entry 2 1 2) []))
      = flat (zc 2 (keyS 2 1 2 (by decide)) (entry 2 1 2) []) := by
  decide

end MatchScanTM
end PvsNP
