/-
# S2-N125 · 空间账算术：`log₂(encCfg)` 的上界与 `doublingSpace` 的桥

## 诚实登记（先看这里）

- **本文件只做算术**。不含机器、不含语义、不含任何「Savitch 模拟存在」的声称，
  更不含 `NP ⊆ PSPACE`。
- 全部常数都是 `SavitchCore.doublingSpace`、`CfgCode.encCfg` 的**显式定义**算出来的，
  没有「存在某个常数」的手挥。
- 缺口（N117 留下的）：`CfgCode.encCfg_bound` 证了
  `encCfg c < 2 ^ (nQ * ((2*(nΓ+1))^nS + 1))`，但那是指数级式子，**不是** `log₂` 的界。
  这里补的是：`log₂(encCfg c) ≤ nQ + nS·logCell nΓ + 2`（`logCell nΓ = log₂(2(nΓ+1))+1`），
  再把 `doublingSpace_log_sq` 接上，得到「Savitch 空间 `= O(k·log²(编码长度))`」的
  可机检算术版本。

## 关于形状

交接卡建议的目标形状是 `nQ * (nS * log nΓ + …)`（乘法形）。**那个形状是错的**：
`nQ = 1`、`nS·(log₂ nΓ + 1) = 1` 时乘法形给出 `3`，而真实上界是 `4`。
真正的账是**加法**形：`log₂` 把编码里的乘积变成加、把幂变成乘，所以

  `log₂(encCfg) ≤ log₂ nQ + nS·(log₂(cellBase)+1) + 2`，

`nQ` 只会以 `log₂ nQ`（进而以 `nQ`）出现，不会乘 `nS`。按卡里「按实际能证的写」。

## 用到的东西（全是已有定义，未改任何文件）

- `Cfg.space`：**已存在**于 `PvsNP/SpaceSim.lean`（`c.left.length + 1 + c.right.length`），
  按要求复用，不新造。
- `CfgCode.encCfg_lt_nS`（N117）：`encCfg c < nQ * (cellBase Γ ^ nS + 1)`。
- `doublingSpace_log_sq`（N111）：`doublingSpace (log₂ n + 1) n ≤ 4 (log₂ n + 2)²`。

## 边界

`nS = 0`：`Cfg.space c ≥ 1`，前提不可满足，定理真空成立（§7 用 `example` 钉住）。
`nΓ = 0`：`2*(0+1) = 2`，`log₂ 2 = 1`，式子正常。
`nQ = 0`：`Cfg (Fin 0) Γ` 为空，`hQ : |Q| ≤ 0` 也不可满足。
`encCfg c = 0`：**不可能**（`§3` 证 `1 ≤ encCfg c`）；`log₂ 0 = 0` 的行为另在 §7 钉住。

零 `sorry`/`admit`/新 `axiom`；公理只有 `propext`/`Classical.choice`/`Quot.sound`（文末自证）。
-/

import PvsNP.CfgCode
import PvsNP.SavitchCore
import PvsNP.SpaceSim
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace PvsNP
namespace SpaceAccounting

variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

/-! ## §1 带子用量（复用 `SpaceSim.Cfg.space`） -/

omit [Fintype Q] [Fintype Γ] in
/-- `Cfg.space` 的展开式（`SpaceSim` 里是 `left.length + 1 + right.length`）。 -/
theorem space_eq (c : Cfg Q Γ) : Cfg.space c = c.left.length + c.right.length + 1 := by
  simp [Cfg.space]; omega

omit [Fintype Q] [Fintype Γ] in
/-- 带子至少 1 格（头所在那格），所以 `Cfg.space ≥ 1`；这也是 `nS = 0` 不可满足的原因。 -/
theorem space_pos (c : Cfg Q Γ) : 1 ≤ Cfg.space c := by
  rw [space_eq]; omega

/-! ## §2 `log₂` 工具箱

Mathlib 里 `Nat.log2` 只有 `log2_zero`、`log2_le_self` 和 `log2_eq_log_two`；
乘、幂、加一的界都得自己证。全部先归约到 `Nat.log 2`。 -/

/-- `log₂` 单调。 -/
theorem log2_mono {m n : ℕ} (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-- `log₂(a·b) ≤ log₂a + log₂b + 1`：`a,b` 各多占一位。 -/
theorem log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two (n := a), Nat.log2_eq_log_two (n := b)]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have ha' : a ≠ 0 := by omega
  have hb' : b ≠ 0 := by omega
  have ha2 : a < 2 ^ (Nat.log 2 a + 1) :=
    (Nat.log_lt_iff_lt_pow (b := 2) (by norm_num) (x := Nat.log 2 a + 1) ha').mp
      (Nat.lt_succ_self _)
  have hb2 : b < 2 ^ (Nat.log 2 b + 1) :=
    (Nat.log_lt_iff_lt_pow (b := 2) (by norm_num) (x := Nat.log 2 b + 1) hb').mp
      (Nat.lt_succ_self _)
  have hprod : a * b < 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) := by
    calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' ha2 hb2
      _ = 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) := by rw [← Nat.pow_add]
  have hne : a * b ≠ 0 := Nat.mul_ne_zero ha' hb'
  have := Nat.log_lt_of_lt_pow (b := 2)
    (x := Nat.log 2 a + 1 + (Nat.log 2 b + 1)) hne hprod
  omega

/-- `log₂(a^n) ≤ n·(log₂a + 1)`：幂把 `n` 提到前面，每位多留 1。 -/
theorem log2_pow_le (a n : ℕ) : Nat.log2 (a ^ n) ≤ n * (Nat.log2 a + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc Nat.log2 (a ^ n * a) ≤ Nat.log2 (a ^ n) + Nat.log2 a + 1 := log2_mul_le _ _
        _ ≤ n * (Nat.log2 a + 1) + Nat.log2 a + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right ih (Nat.log2 a)) 1
        _ = (n + 1) * (Nat.log2 a + 1) := by ring

/-- `x ≥ 1` 时 `log₂(2x) = log₂x + 1`（`Nat.log_mul_base` 的 `log₂` 版）。 -/
theorem log2_mul_two (x : ℕ) (hx : x ≠ 0) : Nat.log2 (x * 2) = Nat.log2 x + 1 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two (n := x)]
  exact Nat.log_mul_base (b := 2) (by norm_num) hx

/-- `x ≥ 1` 时 `log₂(x+1) ≤ log₂x + 1`（`x+1 ≤ 2x`）。 -/
theorem log2_add_one_le (x : ℕ) (hx : 1 ≤ x) : Nat.log2 (x + 1) ≤ Nat.log2 x + 1 := by
  have hx' : x ≠ 0 := by omega
  calc Nat.log2 (x + 1) ≤ Nat.log2 (x * 2) := log2_mono (by omega)
    _ = Nat.log2 x + 1 := log2_mul_two x hx'

/-- 每格编码位数的显式上界：`log₂(2(nΓ+1)) + 1`。 -/
def logCell (nΓ : ℕ) : ℕ := Nat.log2 (2 * (nΓ + 1)) + 1

/-! ## §3 `encCfg` 恒正（`encCfg c = 0` 不可能） -/

omit [Fintype Q] in
/-- 带子词非空（头格必在），每格数字 ≥ 1，故整条带子的编码 ≥ 1。 -/
theorem one_le_encCells_tapeWord (c : Cfg Q Γ) : 1 ≤ CfgCode.encCells (CfgCode.tapeWord c) := by
  have hne : CfgCode.tapeWord c ≠ [] := by simp [CfgCode.tapeWord]
  match hl : CfgCode.tapeWord c with
  | [] => exact absurd hl hne
  | p :: l =>
      have hp := CfgCode.encDigit_pos p
      simp [CfgCode.encCells]
      omega

/-- **`1 ≤ encCfg c`**：编码永远不是 0。 -/
theorem one_le_encCfg (c : Cfg Q Γ) : 1 ≤ CfgCode.encCfg c := by
  have hQpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨c.state⟩
  have h1 := one_le_encCells_tapeWord c
  unfold CfgCode.encCfg
  calc 1 = 1 * 1 := by norm_num
    _ ≤ Fintype.card Q * CfgCode.encCells (CfgCode.tapeWord c) := Nat.mul_le_mul (by omega) h1
    _ ≤ CfgCode.stateCode c.state + Fintype.card Q * CfgCode.encCells (CfgCode.tapeWord c) :=
        Nat.le_add_left _ _

theorem encCfg_ne_zero (c : Cfg Q Γ) : CfgCode.encCfg c ≠ 0 := by
  have := one_le_encCfg c; omega

/-! ## §4 主界：`log₂(encCfg) ≤ log₂ nQ + nS·logCell nΓ + 2` -/

/-- **编码位数上界（保留 `log₂ nQ`）**。

账：`encCfg < nQ·(cellBase^nS + 1)`（N117 的 `encCfg_lt_nS`）
⇒ `log₂ ≤ log₂ nQ + log₂(cellBase^nS+1) + 1`
⇒ `≤ log₂ nQ + (nS·(log₂ cellBase + 1) + 1) + 1`
⇒ `≤ log₂ nQ + nS·logCell nΓ + 2`。 -/
theorem log2_encCfg_le {nQ nΓ nS : ℕ} (c : Cfg Q Γ)
    (hQ : Fintype.card Q ≤ nQ) (hΓ : Fintype.card Γ ≤ nΓ) (hS : Cfg.space c ≤ nS) :
    Nat.log2 (CfgCode.encCfg c) ≤ Nat.log2 nQ + nS * logCell nΓ + 2 := by
  have hlt : CfgCode.encCfg c < nQ * (CfgCode.cellBase Γ ^ nS + 1) :=
    CfgCode.encCfg_lt_nS c hQ (by rw [space_eq] at hS; omega)
  calc Nat.log2 (CfgCode.encCfg c)
      ≤ Nat.log2 (nQ * (CfgCode.cellBase Γ ^ nS + 1)) := log2_mono (le_of_lt hlt)
    _ ≤ Nat.log2 nQ + Nat.log2 (CfgCode.cellBase Γ ^ nS + 1) + 1 := log2_mul_le _ _
    _ ≤ Nat.log2 nQ + (Nat.log2 (CfgCode.cellBase Γ ^ nS) + 1) + 1 := by
        have hbase : 1 ≤ CfgCode.cellBase Γ ^ nS :=
          Nat.one_le_pow nS _ (by have := CfgCode.two_le_cellBase (Γ := Γ); omega)
        have h := log2_add_one_le (CfgCode.cellBase Γ ^ nS) hbase
        omega
    _ ≤ Nat.log2 nQ + (nS * (Nat.log2 (CfgCode.cellBase Γ) + 1) + 1) + 1 := by
        have hp := log2_pow_le (CfgCode.cellBase Γ) nS
        omega
    _ ≤ Nat.log2 nQ + (nS * logCell nΓ + 1) + 1 := by
        have hcb : CfgCode.cellBase Γ ≤ 2 * (nΓ + 1) := by
          simp [CfgCode.cellBase]; omega
        have hL : Nat.log2 (CfgCode.cellBase Γ) ≤ Nat.log2 (2 * (nΓ + 1)) := log2_mono hcb
        have hmul : nS * (Nat.log2 (CfgCode.cellBase Γ) + 1) ≤ nS * logCell nΓ := by
          unfold logCell
          exact Nat.mul_le_mul_left nS (Nat.add_le_add_right hL 1)
        omega
    _ = Nat.log2 nQ + nS * logCell nΓ + 2 := by ring

/-- **编码位数上界（纯 `nQ` 形）**：`log₂ nQ ≤ nQ`，给出不再含 `log₂` 的右端。 -/
theorem log2_encCfg_bound {nQ nΓ nS : ℕ} (c : Cfg Q Γ)
    (hQ : Fintype.card Q ≤ nQ) (hΓ : Fintype.card Γ ≤ nΓ) (hS : Cfg.space c ≤ nS) :
    Nat.log2 (CfgCode.encCfg c) ≤ nQ + nS * logCell nΓ + 2 := by
  have h := log2_encCfg_le c hQ hΓ hS
  have h2 := Nat.log2_le_self nQ
  omega

/-- 以「编码长度 `n = encCfg c + 1`」的位数计：`log₂ n ≤ nQ + nS·logCell nΓ + 3`。 -/
theorem log2_succ_encCfg_bound {nQ nΓ nS : ℕ} (c : Cfg Q Γ)
    (hQ : Fintype.card Q ≤ nQ) (hΓ : Fintype.card Γ ≤ nΓ) (hS : Cfg.space c ≤ nS) :
    Nat.log2 (CfgCode.encCfg c + 1) ≤ nQ + nS * logCell nΓ + 3 := by
  have hpos := one_le_encCfg c
  have hstep := log2_add_one_le (CfgCode.encCfg c) hpos
  have hb := log2_encCfg_bound c hQ hΓ hS
  omega

/-! ## §5 接 `doublingSpace`：`O(k·log²(编码长度))` 的算术版 -/

/-- **主定理**：取 `k = log₂ n + 1`、`n = encCfg c + 1` 时，
`doublingSpace k n ≤ 4·(nQ + nS·logCell nΓ + 5)²`。

这就是「Savitch 的空间 `= O(k·log² n)`」在本仓库显式定义下的算术版本：
`4` 与 `+5` 都是算出来的，不是手挥。 -/
theorem doublingSpace_le_of_enc {nQ nΓ nS : ℕ} (c : Cfg Q Γ)
    (hQ : Fintype.card Q ≤ nQ) (hΓ : Fintype.card Γ ≤ nΓ) (hS : Cfg.space c ≤ nS) :
    doublingSpace (doublingDepth (CfgCode.encCfg c + 1)) (CfgCode.encCfg c + 1)
      ≤ 4 * (nQ + nS * logCell nΓ + 5) * (nQ + nS * logCell nΓ + 5) := by
  have hsq := doublingSpace_log_sq (CfgCode.encCfg c + 1)
  have hx : Nat.log2 (CfgCode.encCfg c + 1) + 2 ≤ nQ + nS * logCell nΓ + 5 := by
    have := log2_succ_encCfg_bound c hQ hΓ hS
    omega
  calc doublingSpace (doublingDepth (CfgCode.encCfg c + 1)) (CfgCode.encCfg c + 1)
      ≤ 4 * (Nat.log2 (CfgCode.encCfg c + 1) + 2) * (Nat.log2 (CfgCode.encCfg c + 1) + 2) :=
        hsq
    _ = 4 * ((Nat.log2 (CfgCode.encCfg c + 1) + 2) * (Nat.log2 (CfgCode.encCfg c + 1) + 2)) :=
        by ring
    _ ≤ 4 * ((nQ + nS * logCell nΓ + 5) * (nQ + nS * logCell nΓ + 5)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul hx hx)
    _ = 4 * (nQ + nS * logCell nΓ + 5) * (nQ + nS * logCell nΓ + 5) := by ring

/-- 带任意层数 `k` 的版本：`doublingSpace k n ≤ 4(k+1)(log₂ n + 2)`，
再代入上面的 `log₂ n` 界。 -/
theorem doublingSpace_le_of_enc_any_k {k nQ nΓ nS : ℕ} (c : Cfg Q Γ)
    (hQ : Fintype.card Q ≤ nQ) (hΓ : Fintype.card Γ ≤ nΓ) (hS : Cfg.space c ≤ nS) :
    doublingSpace k (CfgCode.encCfg c + 1)
      ≤ 4 * (k + 1) * (nQ + nS * logCell nΓ + 5) := by
  have h := doublingSpace_bound k (CfgCode.encCfg c + 1)
  have hx : Nat.log2 (CfgCode.encCfg c + 1) + 2 ≤ nQ + nS * logCell nΓ + 5 := by
    have := log2_succ_encCfg_bound c hQ hΓ hS
    omega
  calc doublingSpace k (CfgCode.encCfg c + 1)
      ≤ 4 * (k + 1) * (Nat.log2 (CfgCode.encCfg c + 1) + 2) := h
    _ ≤ 4 * (k + 1) * (nQ + nS * logCell nΓ + 5) :=
        Nat.mul_le_mul_left _ hx

/-! ## §6 常数有多显式

`logCell nΓ = log₂(2(nΓ+1)) + 1 ≤ nΓ + 2`（下面机检），所以它确实是 `O(nΓ)`；
精确的 `log` 形状就是 `log₂ nΓ + 3`。主定理常数：`4`（来自 `doublingSpace_log_sq`）
与 `+5`（`+2` 的 `log₂` 松弛 + `doublingSpace` 里 `log₂n+2` 偏移 + `encCfg+1` 的 `+1`）。 -/

/-- `n + 1 ≤ 2 ^ n`（`Nat.lt_two_pow_self` 的直接改写）。 -/
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self

/-- `logCell nΓ ≤ nΓ + 2`：`2(nΓ+1) ≤ 2^(nΓ+1)`，再取 `log₂`。 -/
theorem logCell_le (nΓ : ℕ) : logCell nΓ ≤ nΓ + 2 := by
  unfold logCell
  have hle : 2 * (nΓ + 1) ≤ 2 ^ (nΓ + 1) := by
    calc 2 * (nΓ + 1) ≤ 2 * 2 ^ nΓ := by
          have := succ_le_two_pow nΓ
          omega
      _ = 2 ^ (nΓ + 1) := by rw [pow_succ]; ring
  have h2 : Nat.log2 (2 ^ (nΓ + 1)) = nΓ + 1 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_pow (b := 2) (by norm_num) (nΓ + 1)
  have := log2_mono hle
  omega

/-! ## §7 边界自检（`nS=0` / `nΓ=0` / `nQ=0` / `encCfg=0` / 极端带子） -/

/-- 空带子（只有头一格）：`space = 1`。 -/
example : Cfg.space (⟨0, [], 0, []⟩ : Cfg (Fin 1) (Fin 2)) = 1 := rfl

/-- 左带、右带都非空：`space = 左 + 右 + 1`。 -/
example : Cfg.space (⟨0, [1, 0], 1, [0]⟩ : Cfg (Fin 1) (Fin 2)) = 4 := by
  rw [space_eq]; rfl

/-- `nS = 0`：前提 `Cfg.space c ≤ 0` 不可满足（定理真空成立）。 -/
example (c : Cfg (Fin 1) (Fin 2)) (h : Cfg.space c ≤ 0) : False := by
  have := space_pos c; omega

/-- `nQ = 0`：不存在格局。 -/
example : IsEmpty (Cfg (Fin 0) (Fin 2)) := ⟨fun c => Fin.elim0 c.state⟩

/-- `nQ = 0` 时假设 `|Q| ≤ 0` 直接矛盾（主定理的前提不可满足）。 -/
example (c : Cfg (Fin 0) (Fin 2)) : Fintype.card (Fin 0) ≤ 0 → False := by
  intro h
  have : 0 < Fintype.card (Fin 0) := Fintype.card_pos_iff.mpr ⟨c.state⟩
  omega

/-- `nΓ = 0`：`2*(0+1) = 2`，`logCell 0 = log₂ 2 + 1 = 2`。 -/
example : logCell 0 = 2 := by
  unfold logCell
  have : Nat.log2 (2 * (0 + 1)) = 1 := by
    rw [Nat.log2_eq_log_two, Nat.log_eq_one_iff']
    norm_num
  omega

/-- `log₂ 0 = 0`（`Nat.log2_zero`），`encCfg` 取不到 0，但解码器/边界仍要这条。 -/
example : Nat.log2 0 = 0 := Nat.log2_zero

/-- `encCfg c = 0` 不可能：编码恒 ≥ 1。 -/
example (c : Cfg (Fin 2) (Fin 2)) : CfgCode.encCfg c ≠ 0 := encCfg_ne_zero c

/-- `nΓ = 0`（空字母表）时不存在格局，故主定理前提同样真空。 -/
example : IsEmpty (Cfg (Fin 1) (Fin 0)) := ⟨fun c => Fin.elim0 c.head⟩

/-- 单状态、双符号、空带子上的主定理实例（真跑一遍形状，不真算数）。 -/
example : doublingSpace (doublingDepth (CfgCode.encCfg
      (⟨0, [], 0, []⟩ : Cfg (Fin 1) (Fin 2)) + 1))
      (CfgCode.encCfg (⟨0, [], 0, []⟩ : Cfg (Fin 1) (Fin 2)) + 1)
    ≤ 4 * (1 + 1 * logCell 2 + 5) * (1 + 1 * logCell 2 + 5) :=
  doublingSpace_le_of_enc _ le_rfl le_rfl (le_of_eq (by rw [space_eq]; rfl))

/-! ## §8 公理自证 -/

#print axioms log2_mul_le
#print axioms log2_pow_le
#print axioms log2_encCfg_bound
#print axioms doublingSpace_le_of_enc

end SpaceAccounting
end PvsNP
