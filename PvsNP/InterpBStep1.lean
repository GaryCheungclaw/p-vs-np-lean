import PvsNP.SpaceSim

/-!
# L168 · `hInterpB` 开工第一块：步数预算的「字母表膨胀吸收」

判定见 `NOTES_L168_HINTERPB.md`。本文件只交付**路线里最小、最独立的一段**：
把「外层机 `T` 步 × 每步成本 `C`」的总步数，吸收进**一台新机**的
`configCount K M S` 里（`K, M` 由外层/内层机的状态数与字母表数**常数倍**给出，
与空间界 `S` 无关）。

这是内联模拟路线里**最容易被忽略、也最容易假**的一环：空间账有 `interp_space_le`
兜底，而**时间账**（`acceptsInSpace` 只跑 `configCount k m S` 步）此前没人在 Lean 里
核过。结论：**成立**，代价是字母表按 `4·(m₁+1)·(m₂+1)`、状态数按 `(k₁+1)(k₂+1)` 膨胀。
-/

namespace PvsNP

/-! ## §1 两个纯算术预备：`S+1 ≤ 2^S` 及其幂形式 -/

/-- `S + 1 ≤ 2 ^ S`（对所有 `S`，含 `S = 0`）。 -/
theorem succ_le_two_pow (S : ℕ) : S + 1 ≤ 2 ^ S := by
  induction S with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- 幂形式：`(S+1)^h ≤ (2^h)^S`（用来把多项式开销塞进指数的底数）。 -/
theorem pow_succ_le_two_pow_pow (h S : ℕ) : (S + 1) ^ h ≤ (2 ^ h) ^ S := by
  calc (S + 1) ^ h ≤ (2 ^ S) ^ h := Nat.pow_le_pow_left (succ_le_two_pow S) h
    _ = 2 ^ (S * h) := (pow_mul 2 S h).symm
    _ = 2 ^ (h * S) := by rw [Nat.mul_comm]
    _ = (2 ^ h) ^ S := pow_mul 2 h S

/-! ## §2 `configCount` 的线性上界：去掉 `+ 1` -/

/-- 通用一击：`k·X + 1 ≤ (k+1)·X`（`X ≥ 1`）。 -/
theorem mul_add_one_le_succ_mul {k X : ℕ} (hX : 1 ≤ X) : k * X + 1 ≤ (k + 1) * X := by
  have h : k * X + 1 ≤ k * X + X := Nat.add_le_add_left hX (k * X)
  calc k * X + 1 ≤ k * X + X := h
    _ = (k + 1) * X := by rw [Nat.succ_mul]

/-- `configCount k m S = k(S+1)(m+1)^S + 1 ≤ (k+1)·(S+1)·(m+1)^S`。
好处：右侧对 `k` 是**线性**的，方便相乘吸收。 -/
theorem configCount_le (k m S : ℕ) :
    configCount k m S ≤ (k + 1) * ((S + 1) * (m + 1) ^ S) := by
  have hX : 1 ≤ (S + 1) * (m + 1) ^ S :=
    Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos S) (pow_pos (Nat.succ_pos m) S))
  calc configCount k m S = k * ((S + 1) * (m + 1) ^ S) + 1 := by
        unfold configCount; ring
    _ ≤ (k + 1) * ((S + 1) * (m + 1) ^ S) := mul_add_one_le_succ_mul hX

/-- 反向的廉价一击：`K·(M+1)^S ≤ configCount K M S`（`K ≥ 1`）。
用途：把「吸收后的纯指数项」落回 `configCount`。 -/
theorem mul_pow_le_configCount (K M S : ℕ) :
    K * M ^ S ≤ configCount K M S := by
  have hle : K ≤ K * (S + 1) := by
    calc K = K * 1 := (Nat.mul_one K).symm
      _ ≤ K * (S + 1) := Nat.mul_le_mul_left K (by omega)
  have hpow : M ^ S ≤ (M + 1) ^ S := Nat.pow_le_pow_left (Nat.le_succ M) S
  have h1 : K * M ^ S ≤ K * (S + 1) * (M + 1) ^ S := by
    calc K * M ^ S ≤ (K * (S + 1)) * M ^ S := Nat.mul_le_mul_right _ hle
      _ ≤ (K * (S + 1)) * (M + 1) ^ S := Nat.mul_le_mul_left _ hpow
      _ = K * (S + 1) * (M + 1) ^ S := by ring
  unfold configCount
  omega

/-! ## §3 主引理：两台机的步预算之积被一台新机吸收 -/

/-- **步数预算吸收**：若 `S₁, S₂ ≤ S`，则
`configCount k₁ m₁ S₁ · configCount k₂ m₂ S₂ ≤ configCount ((k₁+1)(k₂+1)) (4(m₁+1)(m₂+1)) S`。

读法：外层机跑满 `configCount k₁ m₁ S₁` 步，每步都可能触发一次内层机
（最多 `configCount k₂ m₂ S₂` 步），总步数被**一台状态/字母表只放大常数倍**的新机
在同一空间界 `S` 下的步预算吸收。空间界**不放大**，这正是内联模拟要的。 -/
theorem configCount_mul_le {k₁ m₁ S₁ k₂ m₂ S₂ S : ℕ} (h₁ : S₁ ≤ S) (h₂ : S₂ ≤ S) :
    configCount k₁ m₁ S₁ * configCount k₂ m₂ S₂
      ≤ configCount ((k₁ + 1) * (k₂ + 1)) (4 * (m₁ + 1) * (m₂ + 1)) S := by
  -- ① 两边各自线性化
  have hA : configCount k₁ m₁ S₁ ≤ (k₁ + 1) * ((S₁ + 1) * (m₁ + 1) ^ S₁) :=
    configCount_le k₁ m₁ S₁
  have hB : configCount k₂ m₂ S₂ ≤ (k₂ + 1) * ((S₂ + 1) * (m₂ + 1) ^ S₂) :=
    configCount_le k₂ m₂ S₂
  have hprod := Nat.mul_le_mul hA hB
  -- ② 单调：`Sᵢ ≤ S` 抬指数
  have e₁ : (m₁ + 1) ^ S₁ ≤ (m₁ + 1) ^ S :=
    Nat.pow_le_pow_right (Nat.succ_pos m₁) h₁
  have e₂ : (m₂ + 1) ^ S₂ ≤ (m₂ + 1) ^ S :=
    Nat.pow_le_pow_right (Nat.succ_pos m₂) h₂
  have e₀ : S₁ + 1 ≤ S + 1 := by omega
  have e₀' : S₂ + 1 ≤ S + 1 := by omega
  -- ③ 内层乘积：`(S+1)² ≤ 4^S` 与指数合并
  have hsq : (S + 1) * (S + 1) ≤ 4 ^ S := by
    have h := pow_succ_le_two_pow_pow 2 S
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    calc (S + 1) * (S + 1) = (S + 1) ^ 2 := by ring
      _ ≤ (2 ^ 2) ^ S := h
      _ = 4 ^ S := by rw [h4]
  have hinner : (S₁ + 1) * (m₁ + 1) ^ S₁ * ((S₂ + 1) * (m₂ + 1) ^ S₂)
      ≤ (4 * (m₁ + 1) * (m₂ + 1)) ^ S := by
    have h1 : (S₁ + 1) * (m₁ + 1) ^ S₁ ≤ (S + 1) * (m₁ + 1) ^ S :=
      Nat.mul_le_mul e₀ e₁
    have h2 : (S₂ + 1) * (m₂ + 1) ^ S₂ ≤ (S + 1) * (m₂ + 1) ^ S :=
      Nat.mul_le_mul e₀' e₂
    have hstep : (S₁ + 1) * (m₁ + 1) ^ S₁ * ((S₂ + 1) * (m₂ + 1) ^ S₂)
        ≤ ((S + 1) * (S + 1)) * ((m₁ + 1) ^ S * (m₂ + 1) ^ S) := by
      calc (S₁ + 1) * (m₁ + 1) ^ S₁ * ((S₂ + 1) * (m₂ + 1) ^ S₂)
          ≤ ((S + 1) * (m₁ + 1) ^ S) * ((S + 1) * (m₂ + 1) ^ S) := Nat.mul_le_mul h1 h2
        _ = ((S + 1) * (S + 1)) * ((m₁ + 1) ^ S * (m₂ + 1) ^ S) := by ring
    have hfin : ((S + 1) * (S + 1)) * ((m₁ + 1) ^ S * (m₂ + 1) ^ S)
        ≤ (4 * (m₁ + 1) * (m₂ + 1)) ^ S := by
      have hmul : (m₁ + 1) ^ S * (m₂ + 1) ^ S = ((m₁ + 1) * (m₂ + 1)) ^ S :=
        (mul_pow (m₁ + 1) (m₂ + 1) S).symm
      have h4 : (4 : ℕ) ^ S * (((m₁ + 1) * (m₂ + 1)) ^ S)
          = (4 * ((m₁ + 1) * (m₂ + 1))) ^ S := (mul_pow 4 ((m₁ + 1) * (m₂ + 1)) S).symm
      calc ((S + 1) * (S + 1)) * ((m₁ + 1) ^ S * (m₂ + 1) ^ S)
          = ((S + 1) * (S + 1)) * (((m₁ + 1) * (m₂ + 1)) ^ S) := by rw [hmul]
        _ ≤ (4 ^ S) * (((m₁ + 1) * (m₂ + 1)) ^ S) := Nat.mul_le_mul_right _ hsq
        _ = (4 * ((m₁ + 1) * (m₂ + 1))) ^ S := h4
        _ = (4 * (m₁ + 1) * (m₂ + 1)) ^ S := by ring_nf
    exact Nat.le_trans hstep hfin
  -- ④ 乘上状态数因子并落回 `configCount`
  have hupper : (k₁ + 1) * ((S₁ + 1) * (m₁ + 1) ^ S₁)
        * ((k₂ + 1) * ((S₂ + 1) * (m₂ + 1) ^ S₂))
      ≤ ((k₁ + 1) * (k₂ + 1)) * (4 * (m₁ + 1) * (m₂ + 1)) ^ S := by
    have hfac : (k₁ + 1) * ((S₁ + 1) * (m₁ + 1) ^ S₁)
          * ((k₂ + 1) * ((S₂ + 1) * (m₂ + 1) ^ S₂))
        = ((k₁ + 1) * (k₂ + 1))
          * ((S₁ + 1) * (m₁ + 1) ^ S₁ * ((S₂ + 1) * (m₂ + 1) ^ S₂)) := by ring
    rw [hfac]
    exact Nat.mul_le_mul_left _ hinner
  exact Nat.le_trans (Nat.le_trans hprod hupper)
    (mul_pow_le_configCount ((k₁ + 1) * (k₂ + 1)) (4 * (m₁ + 1) * (m₂ + 1)) S)

/-! ## §4 应用形态：`T 步 × 每步成本` 的总账 -/

/-- **总步数吸收（内联模拟要用的逐字形态）**：外层至多 `T ≤ configCount k m S` 步，
每步（含一次查询应答）成本 `≤ C` 且 `C + 1 ≤ configCount kA mA S`，
则总步数 `≤ configCount K M S`，其中 `K, M` 只放大常数倍、`S` 不变。 -/
theorem budget_absorb {k m kA mA S T C : ℕ}
    (hT : T ≤ configCount k m S) (hC : C + 1 ≤ configCount kA mA S) :
    T * (C + 1)
      ≤ configCount ((k + 1) * (kA + 1)) (4 * (m + 1) * (mA + 1)) S :=
  Nat.le_trans (Nat.mul_le_mul hT hC) (configCount_mul_le (le_refl S) (le_refl S))

end PvsNP
