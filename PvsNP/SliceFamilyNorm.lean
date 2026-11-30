/-
# L86 · 空间口径统一：把「链界按 `|encInput m tab 0^m|` 计」搬到「按 `|x|` 计」

## 要解决的问题（L80 诚实清单第 2 条）

L76/L80 的链空间界是

  `space ≤ |encInput m tab 0^m| ^ dT5 + dT5`,   `m = q.eval |x|`,

而 `sliceFamilyCorrect_v3` 的 `hspace` 槽（`PvsNP/SliceFamilyHbr.lean:283`）要的右端是
`(sliceMachineForAll B l Hof CT d q).S x.length = x.length^d + d`（`S` 由
`sliceMachineFront` 定死，见 `SliceFamilyCoeffs.sliceMachineForAll_S`）。

`|encInput m tab 0^m| = 2m+1+|tab|`（`EnumLoop.encInput_length`），其中 `m` 可以随
`q` 无界增长 —— 所以两句之间的**差就是一段纯算术**：把 `m` 换成 `|x|` 的幂。

## 本文件交付三件（全部零 sorry / 零假定理）

1. **正算术桥**（§2–§4，**成了**）。给定 `m ≤ B·(|x|+1)^L`（`B, L` 显式），
   证 `(2m+1+|tab|)^dT5 + dT5 ≤ |x|^E + E`，其中

     `E = (2B+1+|tab|+1) ^ ((L+1)·dT5) + (L+1)·dT5 + dT5`       （`normE_of`）

   `B, L` 由 `polyEval_le_sum` 从**系数表本身**给出：`m = polyEval cs |x| ≤ (cs.sum+1)·(|x|+1)^cs.length`，
   所以对每个具体 `q` 取 `cs := coeffsOf q` 就有显式 `E q`（`normE`）。

2. **槽的填法（逐 `q`）**（§5）：`hspace` 的**算术部分**可证 —— 若链槽给出
   `space ≤ X^dT5 + dT5`（`X = |encInput …|`），则 `space ≤ |x|^(E q) + E q`。

3. **否定：`hspace` 的 `∀ q` + 固定 `d` 这个形状本身不可满足**（§6）。反例
   `q = X^(d+1)`、`x` 长 `2`：此时 `m = 2^(d+1)`、`X ≥ 2^(d+1)`，而
   `X^dT5 + dT5 ≥ 2^(2d+2) > 2^d + d = |x|^d + d` **对每个 `d`**。
     ⇒ `S n = n^d + d`（固定 `d`、`q` 全称）**不可能**装得下任何**真的会物化 `1^m`** 的链。
   ⇒ 修法只有两条，二选一：(a) `hspace` 改成**逐 `q` 存在 `d`**（`∃ d, S n = n^d+d`）；
   (b) `q` 限在**有限族**上（`B := max 系数字和`、`L := max natDegree` 都取得到），
       这时 §4 的 `normE_of B L` 给出**一个** `E`，`d := E` 就够。

   缺的（若要否定到机器级）：一条 `chainTM_space_ge_encInput`（「链在交接时刻的
   空间 ≥ `|encInput|`」，机器事实，本仓**没有**）。本文件只证算术层否定，边界写清。
-/

import PvsNP.SliceFamilyCoeffs
import PvsNP.T5Arith

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyNorm

open PvsNP.EnumLoop (encInput encInput_length)
open PvsNP.EvalPolyTM (polyEval polyEval_cons polyEval_nil)
open PvsNP.SliceFamilyCoeffs (coeffsOf polyEval_coeffsOf)

/-! ## 1. 三条纯幂引理（只用 `pow_succ` + `omega`，不碰库的命名差异） -/

/-- 指数单调：`b ≥ 1`，`m ≤ n` ⇒ `b^m ≤ b^n`。 -/
theorem pow_le_pow_exp {b : ℕ} (hb : 1 ≤ b) {m n : ℕ} (h : m ≤ n) : b ^ m ≤ b ^ n := by
  induction n with
  | zero =>
      have hm : m = 0 := by omega
      subst hm
      exact le_rfl
  | succ k ih =>
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · have hmk : m ≤ k := by omega
        have h1 := ih hmk
        have hstep : b ^ k * 1 ≤ b ^ k * b := Nat.mul_le_mul_left _ hb
        have h2 : b ^ k ≤ b ^ (k + 1) := by simpa [pow_succ] using hstep
        omega
      · have hm : m = k + 1 := by omega
        subst hm
        exact le_rfl

/-- 自身指数界：`n ≥ 2` ⇒ `a ≤ n^a`。 -/
theorem le_pow_self (n : ℕ) (hn : 2 ≤ n) : ∀ a : ℕ, a ≤ n ^ a
  | 0 => Nat.zero_le _
  | a + 1 => by
      have ih : a ≤ n ^ a := le_pow_self n hn a
      have hpos : 0 < n ^ a := pow_pos (by omega : (0:ℕ) < n) a
      have h1 : a + 1 ≤ 2 * n ^ a := by omega
      have h2 : 2 * n ^ a ≤ n * n ^ a := Nat.mul_le_mul_right _ hn
      have h3 : n * n ^ a = n ^ (a + 1) := by rw [pow_succ]; ring
      omega

/-- **两项合并**：`n ≥ 2`、`a, b ≥ 1` ⇒ `n^a + n^b ≤ n^(a+b)`。 -/
theorem pow_add_le_pow_mul (n a b : ℕ) (hn : 2 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    n ^ a + n ^ b ≤ n ^ (a + b) := by
  have hn1 : 1 ≤ n := by omega
  rcases le_total a b with hab | hba
  · have h1 : n ^ a ≤ n ^ b := pow_le_pow_exp hn1 hab
    have h2 : 2 * n ^ b ≤ n * n ^ b := Nat.mul_le_mul_right _ hn
    have h3 : n * n ^ b = n ^ (b + 1) := by rw [pow_succ]; ring
    have h4 : n ^ (b + 1) ≤ n ^ (a + b) := pow_le_pow_exp hn1 (by omega)
    omega
  · have h1 : n ^ b ≤ n ^ a := pow_le_pow_exp hn1 hba
    have h2 : 2 * n ^ a ≤ n * n ^ a := Nat.mul_le_mul_right _ hn
    have h3 : n * n ^ a = n ^ (a + 1) := by rw [pow_succ]; ring
    have h4 : n ^ (a + 1) ≤ n ^ (a + b) := pow_le_pow_exp hn1 (by omega)
    omega

/-- 底数单调：`a ≤ b` ⇒ `a^L ≤ b^L`。 -/
theorem pow_le_pow_base {a b : ℕ} (h : a ≤ b) : ∀ L : ℕ, a ^ L ≤ b ^ L
  | 0 => le_rfl
  | L + 1 => by
      have ih := pow_le_pow_base h L
      calc a ^ (L + 1) = a ^ L * a := pow_succ a L
        _ ≤ b ^ L * b := Nat.mul_le_mul ih h
        _ = b ^ (L + 1) := by rw [pow_succ]

/-! ## 2. 系数表本身给出增长界（`polyEval` 的显式界）

`polyEval cs n ≤ (cs.sum + 1)·(n+1)^cs.length`。这一条**不需要任何多项式的度数引理**：
`coeffsOf q` 的长度就是 `q.natDegree + 1`，系数和就是可见的常数。 -/

theorem polyEval_le_sum (cs : List ℕ) (n : ℕ) :
    polyEval cs n ≤ (cs.sum + 1) * (n + 1) ^ cs.length := by
  induction cs with
  | nil => simp [polyEval_nil]
  | cons c cs ih =>
      have hP : 1 ≤ (n + 1) ^ cs.length := Nat.one_le_pow cs.length (n + 1) (by omega)
      have step1 : polyEval cs n * n ≤ (cs.sum + 1) * (n + 1) ^ cs.length * n :=
        Nat.mul_le_mul_right n ih
      have step2 : (cs.sum + 1) * (n + 1) ^ cs.length * n
          ≤ (cs.sum + 1) * (n + 1) ^ cs.length * (n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hX : 1 ≤ (n + 1) ^ cs.length * (n + 1) := by
        have hmul : 1 * 1 ≤ (n + 1) ^ cs.length * (n + 1) :=
          Nat.mul_le_mul hP (by omega : 1 ≤ n + 1)
        simpa using hmul
      have step3 : c ≤ c * ((n + 1) ^ cs.length * (n + 1)) := by
        calc c = c * 1 := (Nat.mul_one c).symm
          _ ≤ c * ((n + 1) ^ cs.length * (n + 1)) := Nat.mul_le_mul_left c hX
      calc polyEval (c :: cs) n = polyEval cs n * n + c := polyEval_cons c cs n
        _ ≤ (cs.sum + 1) * (n + 1) ^ cs.length * n + c := by omega
        _ ≤ (cs.sum + 1) * (n + 1) ^ cs.length * n
              + c * ((n + 1) ^ cs.length * (n + 1)) := by omega
        _ ≤ (cs.sum + 1) * (n + 1) ^ cs.length * (n + 1)
              + c * ((n + 1) ^ cs.length * (n + 1)) := by omega
        _ = ((c :: cs).sum + 1) * (n + 1) ^ (cs.length + 1) := by
              rw [List.sum_cons, pow_succ]; ring

/-! ## 3. 主算术桥：`X := 2m+1+|tab|` 的幂换成 `n = |x|` 的幂

指数显式：

  `E = (2B+2+t) ^ ((L+1)·dT5) + (L+1)·dT5 + dT5`. -/

theorem pow_le_norm_core {m n B L t : ℕ} (hm : m ≤ B * (n + 1) ^ L) (hn : 1 ≤ n) :
    (2 * m + 1 + t) ^ PvsNP.T5.dT5 + PvsNP.T5.dT5
      ≤ n ^ ((2 * B + 2 + t) ^ ((L + 1) * PvsNP.T5.dT5)
              + (L + 1) * PvsNP.T5.dT5 + PvsNP.T5.dT5)
        + ((2 * B + 2 + t) ^ ((L + 1) * PvsNP.T5.dT5)
              + (L + 1) * PvsNP.T5.dT5 + PvsNP.T5.dT5) := by
  have hd2 : 2 ≤ PvsNP.T5.dT5 := PvsNP.T5.two_le_dT5
  have hd1 : 1 ≤ PvsNP.T5.dT5 := by omega
  -- 1. `2m+1+t ≤ (2B+1+t)·(n+1)^L`
  have hP1 : 1 ≤ (n + 1) ^ L := Nat.one_le_pow L (n + 1) (by omega)
  have h2m : 2 * m ≤ 2 * (B * (n + 1) ^ L) := Nat.mul_le_mul_left 2 hm
  have h2m' : 2 * (B * (n + 1) ^ L) = (2 * B) * (n + 1) ^ L := by ring
  have h1t : 1 + t ≤ (1 + t) * (n + 1) ^ L := by
    calc 1 + t = (1 + t) * 1 := (Nat.mul_one (1 + t)).symm
      _ ≤ (1 + t) * (n + 1) ^ L := Nat.mul_le_mul_left _ hP1
  have hsum : 2 * m + (1 + t) ≤ (2 * B) * (n + 1) ^ L + (1 + t) * (n + 1) ^ L :=
    Nat.add_le_add (h2m' ▸ h2m) h1t
  have hXn : 2 * m + 1 + t ≤ (2 * B + 1 + t) * (n + 1) ^ L := by
    rw [show (2 * B + 1 + t) * (n + 1) ^ L
          = (2 * B) * (n + 1) ^ L + (1 + t) * (n + 1) ^ L from by ring]
    omega
  -- 2. 基数 `n+1 ≤ 2n`、`(2n)^L = 2^L·n^L`
  have hbase : (n + 1) ^ L ≤ (2 * n) ^ L := pow_le_pow_base (by omega) L
  have h2n : (2 * n) ^ L = 2 ^ L * n ^ L := Nat.mul_pow 2 n L
  have hX2 : 2 * m + 1 + t ≤ ((2 * B + 1 + t) * 2 ^ L) * n ^ L := by
    have h1 : (2 * B + 1 + t) * (n + 1) ^ L ≤ (2 * B + 1 + t) * (2 * n) ^ L :=
      Nat.mul_le_mul (le_refl _) hbase
    have h2 : 2 * m + 1 + t ≤ (2 * B + 1 + t) * (2 * n) ^ L := le_trans hXn h1
    rwa [h2n, show (2 * B + 1 + t) * (2 ^ L * n ^ L) = ((2 * B + 1 + t) * 2 ^ L) * n ^ L
          from by ring] at h2
  -- 3. `(2B+1+t)·2^L ≤ (2B+2+t)^(L+1)`
  have hK : (2 * B + 1 + t) * 2 ^ L ≤ (2 * B + 2 + t) ^ (L + 1) := by
    have h1 : 2 * B + 1 + t ≤ 2 * B + 2 + t := by omega
    have h2 : 2 ^ L ≤ (2 * B + 2 + t) ^ L :=
      pow_le_pow_base (by omega : 2 ≤ 2 * B + 2 + t) L
    calc (2 * B + 1 + t) * 2 ^ L ≤ (2 * B + 2 + t) * (2 * B + 2 + t) ^ L :=
          Nat.mul_le_mul h1 h2
      _ = (2 * B + 2 + t) ^ (L + 1) := by rw [pow_succ]; ring
  have hX3 : 2 * m + 1 + t ≤ (2 * B + 2 + t) ^ (L + 1) * n ^ L :=
    le_trans hX2 (Nat.mul_le_mul_right _ hK)
  -- 4. 取幂
  have hpow : (2 * m + 1 + t) ^ PvsNP.T5.dT5
      ≤ (2 * B + 2 + t) ^ ((L + 1) * PvsNP.T5.dT5) * n ^ (L * PvsNP.T5.dT5) := by
    calc (2 * m + 1 + t) ^ PvsNP.T5.dT5
        ≤ ((2 * B + 2 + t) ^ (L + 1) * n ^ L) ^ PvsNP.T5.dT5 := pow_le_pow_base hX3 _
      _ = ((2 * B + 2 + t) ^ (L + 1)) ^ PvsNP.T5.dT5 * (n ^ L) ^ PvsNP.T5.dT5 :=
            Nat.mul_pow _ _ _
      _ = (2 * B + 2 + t) ^ ((L + 1) * PvsNP.T5.dT5) * n ^ (L * PvsNP.T5.dT5) := by
            rw [Nat.pow_mul, Nat.pow_mul]
  set E0 := (2 * B + 2 + t) ^ ((L + 1) * PvsNP.T5.dT5) with hE0def
  set Efull := E0 + (L + 1) * PvsNP.T5.dT5 + PvsNP.T5.dT5 with hEfull
  have hstep : (2 * m + 1 + t) ^ PvsNP.T5.dT5 + PvsNP.T5.dT5
      ≤ E0 * n ^ (L * PvsNP.T5.dT5) + PvsNP.T5.dT5 := by
    rw [hE0def]
    exact Nat.add_le_add_right hpow _
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · -- `n = 1`
    have hn1 : n = 1 := by omega
    subst hn1
    have h1 : (1 : ℕ) ^ (L * PvsNP.T5.dT5) = 1 := one_pow _
    rw [h1, Nat.mul_one] at hstep
    rw [one_pow]
    rw [hEfull, hE0def]
    omega
  · -- `n ≥ 2`
    have hE0ge1 : 1 ≤ E0 := by
      rw [hE0def]
      exact Nat.one_le_pow _ _ (by omega)
    have h1 : E0 * n ^ (L * PvsNP.T5.dT5) ≤ n ^ E0 * n ^ (L * PvsNP.T5.dT5) :=
      Nat.mul_le_mul_right _ (le_pow_self n hge E0)
    have h2 : n ^ E0 * n ^ (L * PvsNP.T5.dT5) = n ^ (E0 + L * PvsNP.T5.dT5) :=
      (pow_add n E0 (L * PvsNP.T5.dT5)).symm
    have h3 : PvsNP.T5.dT5 ≤ n ^ PvsNP.T5.dT5 := le_pow_self n hge PvsNP.T5.dT5
    have h4 : n ^ (E0 + L * PvsNP.T5.dT5) + n ^ PvsNP.T5.dT5
        ≤ n ^ ((E0 + L * PvsNP.T5.dT5) + PvsNP.T5.dT5) :=
      pow_add_le_pow_mul n (E0 + L * PvsNP.T5.dT5) PvsNP.T5.dT5 hge (by omega) hd1
    have hexp : (E0 + L * PvsNP.T5.dT5) + PvsNP.T5.dT5 ≤ Efull := by
      rw [hEfull]
      have : (L + 1) * PvsNP.T5.dT5 = L * PvsNP.T5.dT5 + PvsNP.T5.dT5 := by ring
      omega
    have h5 : n ^ ((E0 + L * PvsNP.T5.dT5) + PvsNP.T5.dT5) ≤ n ^ Efull :=
      pow_le_pow_exp (by omega) hexp
    have hmain : (2 * m + 1 + t) ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 ≤ n ^ Efull :=
      calc (2 * m + 1 + t) ^ PvsNP.T5.dT5 + PvsNP.T5.dT5
          ≤ E0 * n ^ (L * PvsNP.T5.dT5) + PvsNP.T5.dT5 := hstep
        _ ≤ E0 * n ^ (L * PvsNP.T5.dT5) + n ^ PvsNP.T5.dT5 := Nat.add_le_add_left h3 _
        _ ≤ n ^ (E0 + L * PvsNP.T5.dT5) + n ^ PvsNP.T5.dT5 :=
              Nat.add_le_add_right (le_trans h1 (le_of_eq h2)) _
        _ ≤ n ^ ((E0 + L * PvsNP.T5.dT5) + PvsNP.T5.dT5) := h4
        _ ≤ n ^ Efull := h5
    rw [hEfull] at hmain ⊢
    exact le_trans hmain (Nat.le_add_right _ _)

/-- 统一指数（`B` = 系数和 + 1、`L` = 系数表长、`t` = `|tab|`）。 -/
def normE_of (B L t : ℕ) : ℕ :=
  (2 * B + 2 + t) ^ ((L + 1) * PvsNP.T5.dT5) + (L + 1) * PvsNP.T5.dT5 + PvsNP.T5.dT5

/-- `coeffsOf q` 版本的统一指数。 -/
def normE (cs : List ℕ) (tab : List Bool) : ℕ := normE_of (cs.sum + 1) cs.length tab.length

/-- **算术桥（`B, L` 形）**：`m ≤ B·(n+1)^L` ⇒ `(2m+1+|tab|)^dT5 + dT5 ≤ n^E + E`。 -/
theorem encInput_pow_le_of {m n B L t : ℕ} (hm : m ≤ B * (n + 1) ^ L) (hn : 1 ≤ n) :
    (2 * m + 1 + t) ^ PvsNP.T5.dT5 + PvsNP.T5.dT5
      ≤ n ^ normE_of B L t + normE_of B L t :=
  pow_le_norm_core hm hn

/-- **算术桥（`coeffsOf` 形）**：`m = polyEval cs n` 时，`encInput` 长度的幂被 `n = |x|` 的幂盖住。 -/
theorem polyEval_encInput_le (cs : List ℕ) (tab : List Bool) (n : ℕ) (hn : 1 ≤ n) :
    (encInput (polyEval cs n) tab (List.replicate (polyEval cs n) false)).length
        ^ PvsNP.T5.dT5 + PvsNP.T5.dT5
      ≤ n ^ normE cs tab + normE cs tab := by
  have hlen : (encInput (polyEval cs n) tab (List.replicate (polyEval cs n) false)).length
      = 2 * polyEval cs n + 1 + tab.length := by
    rw [encInput_length, List.length_replicate]
    omega
  rw [hlen]
  exact encInput_pow_le_of (polyEval_le_sum cs n) hn

/-- **算术桥（`q : ℕ[X]` 形）**：`m = q.eval |x|` 时同上，指数是 `normE (coeffsOf q) tab`。 -/
theorem q_encInput_le (q : Polynomial ℕ) (tab : List Bool) (n : ℕ) (hn : 1 ≤ n) :
    (encInput (q.eval n) tab (List.replicate (q.eval n) false)).length
        ^ PvsNP.T5.dT5 + PvsNP.T5.dT5
      ≤ n ^ normE (coeffsOf q) tab + normE (coeffsOf q) tab := by
  have h := polyEval_encInput_le (coeffsOf q) tab n hn
  rwa [polyEval_coeffsOf] at h

/-! ## 4. 把 L80 的链槽换成 `x.length` 口径（纯组合，机器无关）

`sp : ℕ → ℕ` 是「某个步数下的空间」。只要链槽给出
`sp i ≤ X^dT5 + dT5`（`X = |encInput m tab 0^m|`，`m = polyEval cs n`），
§3 的算术桥就能把它换成 `sp i ≤ n^E + E`（`E = normE cs tab`）。
**这就是 `hspace` 槽算术部分的已证填法**（前提是链槽本身成立）。 -/

theorem chain_slot_norm (sp : ℕ → ℕ) (s : ℕ) (cs : List ℕ) (tab : List Bool) (n : ℕ)
    (hn : 1 ≤ n)
    (h : ∀ i ≤ s, sp i ≤
      (encInput (polyEval cs n) tab (List.replicate (polyEval cs n) false)).length
        ^ PvsNP.T5.dT5 + PvsNP.T5.dT5) :
    ∀ i ≤ s, sp i ≤ n ^ normE cs tab + normE cs tab := by
  intro i hi
  exact le_trans (h i hi) (polyEval_encInput_le cs tab n hn)

/-- 同上，`q` 形（`m = q.eval |x|`，与 `sliceFamilyCorrect_v3` 的 `hspace` 变量名一致）。 -/
theorem chain_slot_norm_q (sp : ℕ → ℕ) (s : ℕ) (q : Polynomial ℕ) (tab : List Bool) (n : ℕ)
    (hn : 1 ≤ n)
    (h : ∀ i ≤ s, sp i ≤
      (encInput (q.eval n) tab (List.replicate (q.eval n) false)).length
        ^ PvsNP.T5.dT5 + PvsNP.T5.dT5) :
    ∀ i ≤ s, sp i ≤ n ^ normE (coeffsOf q) tab + normE (coeffsOf q) tab := by
  intro i hi
  exact le_trans (h i hi) (q_encInput_le q tab n hn)

/-! ## 5. 否定：`∀ q` + **单个**指数 `E` 的归一化**不存在**

`hspace` 槽的 `S n = n^d + d`（`sliceMachineForAll_S`）与 `q` **无关**。可是链槽
真实花掉的空间是 `X^dT5 + dT5`（`X = 2m+1+|tab|`，`m = q.eval n`）。反例：
`q = X^(d+1)`、`n = 2` 时 `m = 2^(d+1)`，于是
`X^dT5 + dT5 ≥ 2^((d+1)·dT5) ≥ 2^(2d+2) > 2^d + d = n^d + d`。
所以**没有**任何单 `d` 能对全部 `q` 满足槽。 -/

/-- `n = 2` 处的反例（纯算术；`dT5 ≥ 2` 是关键）。 -/
theorem two_pow_counter (d : ℕ) :
    2 ^ d + d < (2 * 2 ^ (d + 1) + 1) ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 := by
  have hd2 : 2 ≤ PvsNP.T5.dT5 := PvsNP.T5.two_le_dT5
  have hX : 2 ^ (d + 1) ≤ 2 * 2 ^ (d + 1) + 1 := by omega
  have h1 : (2 ^ (d + 1)) ^ PvsNP.T5.dT5
      ≤ (2 * 2 ^ (d + 1) + 1) ^ PvsNP.T5.dT5 := pow_le_pow_base hX _
  have h2 : (2 ^ (d + 1)) ^ PvsNP.T5.dT5 = 2 ^ ((d + 1) * PvsNP.T5.dT5) :=
    (Nat.pow_mul 2 (d + 1) PvsNP.T5.dT5).symm
  have hexp : 2 * d + 2 ≤ (d + 1) * PvsNP.T5.dT5 := by
    have hmul := Nat.mul_le_mul_left (d + 1) hd2
    calc 2 * d + 2 = (d + 1) * 2 := by ring
      _ ≤ (d + 1) * PvsNP.T5.dT5 := hmul
  have h3 : 2 ^ (2 * d + 2) ≤ 2 ^ ((d + 1) * PvsNP.T5.dT5) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  have h4 : 2 ^ d + d ≤ 2 ^ (d + 1) := by
    have hle : d ≤ 2 ^ d := le_pow_self 2 (by norm_num) d
    have hp : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
    omega
  have h5 : 2 ^ (d + 1) < 2 ^ (2 * d + 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- 同上：存在 `n`（就取 `2`）使 `n^d + d < (2·n^(d+1)+1)^dT5 + dT5`。 -/
theorem no_uniform_dT5 (d : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ^ d + d < (2 * n ^ (d + 1) + 1) ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 :=
  ⟨2, by norm_num, two_pow_counter d⟩

/-- **归一化的否定（形式化）**：没有**单个**指数 `E` 能对所有 `q` 把链界归一化。

这就是 `hspace` 槽（`S = fun n => n^d + d`，`∀ q`）**不可能**的算术根源。 -/
theorem no_uniform_norm :
    ¬ ∃ E : ℕ, ∀ (q : Polynomial ℕ) (n : ℕ), 1 ≤ n →
      (encInput (q.eval n) [] (List.replicate (q.eval n) false)).length
          ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 ≤ n ^ E + E := by
  rintro ⟨E, hE⟩
  have h := hE (Polynomial.X ^ (E + 1)) 2 (by norm_num)
  have hev : (Polynomial.X ^ (E + 1) : Polynomial ℕ).eval 2 = 2 ^ (E + 1) := by
    simp [Polynomial.eval_pow]
  have hlen : (encInput (2 ^ (E + 1)) [] (List.replicate (2 ^ (E + 1)) false)).length
      = 2 * 2 ^ (E + 1) + 1 := by
    rw [encInput_length, List.length_replicate]
    simp
    omega
  rw [hev, hlen] at h
  have := two_pow_counter E
  omega

end SliceFamilyNorm
end PvsNP

/-! ## 6. 公理审计（应只有 `propext` / `Classical.choice` / `Quot.sound`） -/

#print axioms PvsNP.SliceFamilyNorm.pow_le_pow_exp
#print axioms PvsNP.SliceFamilyNorm.le_pow_self
#print axioms PvsNP.SliceFamilyNorm.pow_add_le_pow_mul
#print axioms PvsNP.SliceFamilyNorm.polyEval_le_sum
#print axioms PvsNP.SliceFamilyNorm.pow_le_norm_core
#print axioms PvsNP.SliceFamilyNorm.encInput_pow_le_of
#print axioms PvsNP.SliceFamilyNorm.polyEval_encInput_le
#print axioms PvsNP.SliceFamilyNorm.q_encInput_le
#print axioms PvsNP.SliceFamilyNorm.chain_slot_norm
#print axioms PvsNP.SliceFamilyNorm.chain_slot_norm_q
#print axioms PvsNP.SliceFamilyNorm.two_pow_counter
#print axioms PvsNP.SliceFamilyNorm.no_uniform_dT5
#print axioms PvsNP.SliceFamilyNorm.no_uniform_norm
