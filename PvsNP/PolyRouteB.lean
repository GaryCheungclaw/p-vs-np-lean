import PvsNP.PolyInterface

/-!
# G4：路线 B 的纯算术（`2^m` 塞进 `configCount`）

`PvsNP/PolyInterface.lean` 的两条路里，路线 A 对枚举循环失效
（`routeA_unavailable_for_enum_loop`：`2^m · poly(m)` 不是多项式）。
路线 B 只需要**空间**是多项式，时间只要求塞进

```
configCount k K S = k * (S + 1) * (K + 1) ^ S + 1
```

本文件把「塞进去」这件纯算术做完，不含机器、不含布局：

1. **核心不等式**：`2 ^ m ≤ (M + 1) ^ S`，只需 `1 ≤ M` 与 `2 * m ≤ S`。
   证明走 `2 ≤ (M+1)^2` ⇒ `2^m ≤ ((M+1)^2)^m = (M+1)^(2m) ≤ (M+1)^S`，
   不用 native_decide，对任意 `m`、`S` 成立。
2. **多项式因子被 `S` 吸收**：`C * (n+1)^D ≤ n^d + d`（`d` 取足够大的显式数）。
   于是「每趟步数 `perRound`」那一项不需要额外的系数假设，直接被 `S` 吞掉。
3. **合并**：`2^m · P ≤ configCount k K S`，只要 `1 ≤ k`、`1 ≤ K`、`2*m ≤ S`、`P ≤ S`。
4. **显式指数**：`routeBd Cs Ds C1 D1` 是一个只用四个系数就算得出来的数，
   使 `S = n ^ routeBd … + routeBd …` 同时压住空间多项式 `Cs*(n+1)^Ds`
   和每趟步数多项式 `C1*(n+1)^D1`，进而压住 `2^m · perRound`。
5. **收口**：`spaceDecider_d_of_enumSteps`——内层机每步空间 ≤ 多项式、枚举趟数 `2^m`
   （`m ≤ n`）、每趟步数 ≤ 多项式 ⇒ `acceptsInSpace` 在预算 `n^d + d` 上给出真实答案，
   `d` 就是 `routeBd` 的数值。

**一句要注意的话**：`configCount k K S` 里的 `(K+1)^S` 用的是**字母表大小** `K`
（不是候选数 `m`），所以 `K ≥ 1` 这条前提不能去（`K = 0` 时 `(K+1)^S = 1`，
预算只剩 `k(S+1)`，指数级步数塞不进去）。真实的 TM 字母表非空，这条不苛刻。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP

/-! ## 1. 核心不等式：`2^m ≤ (M+1)^S`（`2m ≤ S`） -/

/-- **G4 第一块**：`2 ^ m ≤ (M + 1) ^ S`，前提只有 `1 ≤ M` 和 `2 * m ≤ S`。

思路：`2 ≤ (M+1)^2`，于是 `2^m ≤ ((M+1)^2)^m = (M+1)^(2m) ≤ (M+1)^S`。
一般性问题，没有任何具体数值验证。 -/
theorem two_pow_le_pow_of_two_mul_le {M m S : ℕ} (hM : 1 ≤ M) (hS : 2 * m ≤ S) :
    2 ^ m ≤ (M + 1) ^ S := by
  have h2 : 2 ≤ M + 1 := by omega
  have hsq : 2 ≤ (M + 1) ^ 2 := by
    have h : 2 ^ 2 ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left h2 2
    norm_num at h ⊢
    omega
  calc 2 ^ m ≤ ((M + 1) ^ 2) ^ m := Nat.pow_le_pow_left hsq m
    _ = (M + 1) ^ (2 * m) := by rw [← Nat.pow_mul]
    _ ≤ (M + 1) ^ S := Nat.pow_le_pow_right (by omega) hS

/-- `C ≤ 2^C`（Mathlib 的 Nat.lt_two_pow_self 的 `≤` 版，下面吸收系数时反复用）。 -/
theorem self_le_two_pow (C : ℕ) : C ≤ 2 ^ C := le_of_lt Nat.lt_two_pow_self

/-! ## 2. 多项式因子被 `S = n^d + d` 吸收 -/

/-- **多项式因子吸收**：`C * (n+1)^D ≤ n^d + d`，只要
`2*(C+D) ≤ d` 且 `2^(C+D) ≤ d`（这两个条件都被 §4 的 `routeBd` 直接满足）。

三段：`n = 0` 靠 `C ≤ 2^(C+D) ≤ d`；`n = 1` 靠 `C * 2^D ≤ 2^(C+D) ≤ d`；
`n ≥ 2` 靠 `(n+1)^D ≤ (2n)^D ≤ n^(2D)` 与 `C ≤ n^C`，合起来 `≤ n^(C+2D) ≤ n^d`。 -/
theorem mul_pow_le_pow_add {C D d : ℕ} (hD : 2 * (C + D) ≤ d) (hP : 2 ^ (C + D) ≤ d) :
    ∀ n : ℕ, C * (n + 1) ^ D ≤ n ^ d + d := by
  intro n
  rcases n with _ | _ | n
  · -- n = 0：只需 C ≤ d
    have hd1 : 1 ≤ d := le_trans Nat.one_le_two_pow hP
    have h0 : (0 : ℕ) ^ d = 0 := Nat.zero_pow (by omega)
    have hC : C ≤ d := by
      have h1 : C ≤ 2 ^ C := self_le_two_pow C
      have h2 : 2 ^ C ≤ 2 ^ (C + D) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc C * (0 + 1) ^ D = C := by simp
      _ ≤ d := hC
      _ = 0 ^ d + d := by rw [h0, Nat.zero_add]
  · -- n = 1：C * 2^D ≤ 2^(C+D) ≤ d ≤ 1 + d
    have hCD : C * 2 ^ D ≤ 2 ^ (C + D) := by
      calc C * 2 ^ D ≤ 2 ^ C * 2 ^ D := Nat.mul_le_mul_right _ (self_le_two_pow C)
        _ = 2 ^ (C + D) := by rw [Nat.pow_add]
    have hone : (1 : ℕ) ^ d = 1 := Nat.one_pow d
    calc C * (1 + 1) ^ D = C * 2 ^ D := by norm_num
      _ ≤ 2 ^ (C + D) := hCD
      _ ≤ d := hP
      _ ≤ 1 ^ d + d := by rw [hone]; omega
  · -- n ≥ 2（此处变量 n 代表 n+2）
    have hn2 : 2 ≤ n + 2 := by omega
    have h1 : C ≤ (n + 2) ^ C :=
      le_trans (self_le_two_pow C) (Nat.pow_le_pow_left hn2 C)
    have h2 : ((n + 2) + 1) ^ D ≤ (n + 2) ^ (2 * D) := by
      have hA : (n + 2) + 1 ≤ 2 * (n + 2) := by omega
      have hb : 2 ^ D ≤ (n + 2) ^ D := Nat.pow_le_pow_left hn2 D
      calc ((n + 2) + 1) ^ D ≤ (2 * (n + 2)) ^ D := Nat.pow_le_pow_left hA D
        _ = 2 ^ D * (n + 2) ^ D := Nat.mul_pow 2 (n + 2) D
        _ ≤ (n + 2) ^ D * (n + 2) ^ D := Nat.mul_le_mul_right _ hb
        _ = (n + 2) ^ (D + D) := by rw [← Nat.pow_add]
        _ = (n + 2) ^ (2 * D) := by rw [show D + D = 2 * D by omega]
    have hCd : C + 2 * D ≤ d := by omega
    calc C * ((n + 2) + 1) ^ D ≤ (n + 2) ^ C * (n + 2) ^ (2 * D) := Nat.mul_le_mul h1 h2
      _ = (n + 2) ^ (C + 2 * D) := by rw [← Nat.pow_add]
      _ ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) hCd
      _ ≤ (n + 2) ^ d + d := Nat.le_add_right _ _

/-- `2 * n ≤ n^d + d`（`d ≥ 2`）。这是「趟数指数 `2^m` 的前提」`2m ≤ S` 的来源：
`m ≤ n` ⇒ `2m ≤ 2n ≤ n^d + d = S`。 -/
theorem two_mul_le_pow_add {d n : ℕ} (hd : 2 ≤ d) : 2 * n ≤ n ^ d + d := by
  rcases n with _ | _ | n
  · simp
  · have hone : (1 : ℕ) ^ d = 1 := Nat.one_pow d
    rw [hone]; omega
  · have hn2 : 2 ≤ n + 2 := by omega
    calc 2 * (n + 2) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_right _ hn2
      _ = (n + 2) ^ 2 := (pow_two _).symm
      _ ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) hd
      _ ≤ (n + 2) ^ d + d := Nat.le_add_right _ _

/-! ## 3. 合并：`2^m · P ≤ configCount k K S` -/

/-- **G4 第二块（合并）**：`1 ≤ k`、`1 ≤ K`、`2*m ≤ S`、`P ≤ S`
⇒ `2^m * P ≤ configCount k K S`。

证明：核心不等式给 `2^m ≤ (K+1)^S`，于是 `2^m * P ≤ (K+1)^S * S ≤ k*(S+1)*(K+1)^S`，
最后一项正是 `configCount` 减去那个 `+1`。**没有任何「系数要小于状态数」的额外假设**。 -/
theorem two_pow_mul_le_configCount {k K m P S : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hS : 2 * m ≤ S) (hP : P ≤ S) : 2 ^ m * P ≤ configCount k K S := by
  have h2 : 2 ^ m ≤ (K + 1) ^ S := two_pow_le_pow_of_two_mul_le hK hS
  have h3 : 2 ^ m * P ≤ (K + 1) ^ S * S := Nat.mul_le_mul h2 hP
  have h4 : (K + 1) ^ S * S ≤ k * (S + 1) * (K + 1) ^ S := by
    have h5 : (K + 1) ^ S * S ≤ (K + 1) ^ S * (S + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h6 : (K + 1) ^ S * (S + 1) ≤ (K + 1) ^ S * (k * (S + 1)) := by
      refine Nat.mul_le_mul_left _ ?_
      calc S + 1 = 1 * (S + 1) := (Nat.one_mul _).symm
        _ ≤ k * (S + 1) := Nat.mul_le_mul_right _ hk
    calc (K + 1) ^ S * S ≤ (K + 1) ^ S * (S + 1) := h5
      _ ≤ (K + 1) ^ S * (k * (S + 1)) := h6
      _ = k * (S + 1) * (K + 1) ^ S := by
          rw [Nat.mul_comm ((K + 1) ^ S) (k * (S + 1)), Nat.mul_assoc]
  calc 2 ^ m * P ≤ (K + 1) ^ S * S := h3
    _ ≤ k * (S + 1) * (K + 1) ^ S := h4
    _ ≤ configCount k K S := by unfold configCount; omega

/-- **整块（具体 `S = n^d + d`）**：趟数 `2^m`（`m ≤ n`）、每趟步数 `P ≤ C1*(n+1)^D1`
⇒ 总步数塞得进 `configCount k K (n^d + d)`。条件只剩 `d` 够大（见 §4 的 `routeBd`）。 -/
theorem enumSteps_le_configCount_pow {k K C1 D1 d n m P : ℕ}
    (hk : 1 ≤ k) (hK : 1 ≤ K) (hmn : m ≤ n) (hd : 2 ≤ d)
    (hD1 : 2 * (C1 + D1) ≤ d) (hP1 : 2 ^ (C1 + D1) ≤ d)
    (hpr : P ≤ C1 * (n + 1) ^ D1) :
    2 ^ m * P ≤ configCount k K (n ^ d + d) := by
  have hpoly : C1 * (n + 1) ^ D1 ≤ n ^ d + d := mul_pow_le_pow_add hD1 hP1 n
  have hPS : P ≤ n ^ d + d := le_trans hpr hpoly
  have h2m : 2 * m ≤ n ^ d + d :=
    le_trans (Nat.mul_le_mul_left 2 hmn) (two_mul_le_pow_add hd)
  exact two_pow_mul_le_configCount hk hK h2m hPS

/-! ## 4. 显式指数 `routeBd` 与 `S` 的多项式性 -/

/-- **路线 B 的显式指数**：只由四个系数决定 ——
空间多项式 `Cs * (n+1)^Ds`、每趟步数多项式 `C1 * (n+1)^D1`。

数值：`2^(Cs+Ds) + 2*(Cs+Ds) + 2^(C1+D1) + 2*(C1+D1) + 4`。
其中 `2^(…)` 那两项是为了让 `2^(C+D) ≤ d`（吸收系数），`2*(C+D)` 那两项是为了
`2*(C+D) ≤ d`（吸收次数），最后的 `+4` 保证 `2 ≤ d`。 -/
def routeBd (Cs Ds C1 D1 : ℕ) : ℕ :=
  2 ^ (Cs + Ds) + 2 * (Cs + Ds) + (2 ^ (C1 + D1) + 2 * (C1 + D1) + 4)

theorem two_le_routeBd (Cs Ds C1 D1 : ℕ) : 2 ≤ routeBd Cs Ds C1 D1 := by
  unfold routeBd
  calc (2 : ℕ) ≤ 4 := by norm_num
    _ ≤ 2 ^ (C1 + D1) + 2 * (C1 + D1) + 4 := Nat.le_add_left 4 _
    _ ≤ 2 ^ (Cs + Ds) + 2 * (Cs + Ds) + (2 ^ (C1 + D1) + 2 * (C1 + D1) + 4) :=
        Nat.le_add_left _ _

theorem two_mul_le_routeBd_left (Cs Ds C1 D1 : ℕ) :
    2 * (Cs + Ds) ≤ routeBd Cs Ds C1 D1 := by
  unfold routeBd
  calc 2 * (Cs + Ds) ≤ 2 ^ (Cs + Ds) + 2 * (Cs + Ds) := Nat.le_add_left _ _
    _ ≤ 2 ^ (Cs + Ds) + 2 * (Cs + Ds) + (2 ^ (C1 + D1) + 2 * (C1 + D1) + 4) :=
        Nat.le_add_right _ _

theorem two_mul_le_routeBd_right (Cs Ds C1 D1 : ℕ) :
    2 * (C1 + D1) ≤ routeBd Cs Ds C1 D1 := by
  unfold routeBd
  calc 2 * (C1 + D1) ≤ 2 ^ (C1 + D1) + 2 * (C1 + D1) := Nat.le_add_left _ _
    _ ≤ 2 ^ (C1 + D1) + 2 * (C1 + D1) + 4 := Nat.le_add_right _ _
    _ ≤ 2 ^ (Cs + Ds) + 2 * (Cs + Ds) + (2 ^ (C1 + D1) + 2 * (C1 + D1) + 4) :=
        Nat.le_add_left _ _

theorem two_pow_le_routeBd_left (Cs Ds C1 D1 : ℕ) :
    2 ^ (Cs + Ds) ≤ routeBd Cs Ds C1 D1 := by
  unfold routeBd
  calc 2 ^ (Cs + Ds) ≤ 2 ^ (Cs + Ds) + 2 * (Cs + Ds) := Nat.le_add_right _ _
    _ ≤ 2 ^ (Cs + Ds) + 2 * (Cs + Ds) + (2 ^ (C1 + D1) + 2 * (C1 + D1) + 4) :=
        Nat.le_add_right _ _

theorem two_pow_le_routeBd_right (Cs Ds C1 D1 : ℕ) :
    2 ^ (C1 + D1) ≤ routeBd Cs Ds C1 D1 := by
  unfold routeBd
  calc 2 ^ (C1 + D1) ≤ 2 ^ (C1 + D1) + 2 * (C1 + D1) := Nat.le_add_right _ _
    _ ≤ 2 ^ (C1 + D1) + 2 * (C1 + D1) + 4 := Nat.le_add_right _ _
    _ ≤ 2 ^ (Cs + Ds) + 2 * (Cs + Ds) + (2 ^ (C1 + D1) + 2 * (C1 + D1) + 4) :=
        Nat.le_add_left _ _

/-- `S := fun n => 2 * m n`（任务书点名的那个取法）是多项式：`m` 是多项式即可。 -/
theorem polyStep_two_mul {m : ℕ → ℕ} (hm : PolyStep m) : PolyStep (fun n => 2 * m n) :=
  PolyStep.mul (PolyStep.const 2) hm

/-- `S := fun n => n^d + d`（路线 B 真正用的那个取法）是多项式，常数系数 `d+1`、次数 `d`。 -/
theorem polyStep_pow_add (d : ℕ) : PolyStep (fun n => n ^ d + d) := by
  refine ⟨d + 1, d, fun n => ?_⟩
  have h1 : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ n) d
  have h3 : d ≤ d * (n + 1) ^ d :=
    Nat.le_mul_of_pos_right d (Nat.pow_pos (Nat.succ_pos n))
  calc n ^ d + d ≤ (n + 1) ^ d + d * (n + 1) ^ d := Nat.add_le_add h1 h3
    _ = (d + 1) * (n + 1) ^ d := by ring

/-- **整趟塞进 `configCount`（`∃ d` 版）**：`m ≤ n`、每趟步数多项式 ⇒ 有一个显式 `d`
使 `2^m · perRound` 不超 `configCount k K (n^d + d)`。这条就是「路线 B 的算术缺口已填」。 -/
theorem exists_d_enumSteps_fit {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (m perRound : ℕ → ℕ) (hm : ∀ n, m n ≤ n) (hpr : PolyStep perRound) :
    ∃ d, ∀ n, 2 ^ (m n) * perRound n ≤ configCount k K (n ^ d + d) := by
  obtain ⟨C1, D1, hC⟩ := hpr
  refine ⟨routeBd 0 0 C1 D1, fun n => ?_⟩
  exact enumSteps_le_configCount_pow hk hK (hm n) (two_le_routeBd 0 0 C1 D1)
    (two_mul_le_routeBd_right 0 0 C1 D1) (two_pow_le_routeBd_right 0 0 C1 D1) (hC n)

/-! ## 5. 收口：`d` 显式填进 `acceptsInSpace` -/

/-- **`hfit` 义务的解法**：`PolyInterface.spaceDecider_d_of_configFit` 吃的那个假设是
`∀ x, steps x.length ≤ configCount k K (x.length^d + d)`。下面这条说明：
它是 `d ≥ routeBd Cs Ds C1 D1` 时的**无条件事实**（只要空间/每趟步数被那两个多项式压住）。 -/
theorem enumSteps_fit_of_le_routeBd {k K Cs Ds C1 D1 : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n) (perRound : ℕ → ℕ)
    (hpr : ∀ n, perRound n ≤ C1 * (n + 1) ^ D1) {d : ℕ}
    (hd : routeBd Cs Ds C1 D1 ≤ d) :
    ∀ x : List Bool, 2 ^ (m x.length) * perRound x.length ≤ configCount k K (x.length ^ d + d) := by
  intro x
  have h2 : 2 ≤ d := le_trans (two_le_routeBd Cs Ds C1 D1) hd
  have hD1 : 2 * (C1 + D1) ≤ d := le_trans (two_mul_le_routeBd_right Cs Ds C1 D1) hd
  have hP1 : 2 ^ (C1 + D1) ≤ d := le_trans (two_pow_le_routeBd_right Cs Ds C1 D1) hd
  exact enumSteps_le_configCount_pow hk hK (hm _) h2 hD1 hP1 (hpr _)

/-- **主定理（参数化 `d` 版）**：内层机每步空间 `≤ Cs*(n+1)^Ds`、每趟步数
`≤ C1*(n+1)^D1`、枚举 `2^m` 趟且 `m ≤ n`。则只要 `d` 满足 `routeBd` 的四条吸收条件，
`acceptsInSpace M x (n^d + d)` 就等于真跑结果。

这是路线 B 的全部内容：**时间不必是多项式**，只要塞进 `configCount`。 -/
theorem spaceDecider_d_of_enumSteps_aux {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (M : TM (Fin k) (Fin K)) (space perRound : ℕ → ℕ) (m : ℕ → ℕ)
    {Cs Ds C1 D1 d : ℕ}
    (hsp : ∀ n, space n ≤ Cs * (n + 1) ^ Ds)
    (hpr : ∀ n, perRound n ≤ C1 * (n + 1) ^ D1)
    (hm : ∀ n, m n ≤ n)
    (hd : 2 ≤ d) (hD1 : 2 * (C1 + D1) ≤ d) (hP1 : 2 ^ (C1 + D1) ≤ d)
    (hDs : 2 * (Cs + Ds) ≤ d) (hPs : 2 ^ (Cs + Ds) ≤ d) :
    ∀ x : List Bool,
      (∀ i ≤ 2 ^ (m x.length) * perRound x.length,
        (M.run i (M.init x)).space ≤ space x.length) →
      M.halted (M.run (2 ^ (m x.length) * perRound x.length) (M.init x)) →
      acceptsInSpace M x (x.length ^ d + d)
        = decide ((M.run (2 ^ (m x.length) * perRound x.length) (M.init x)).state
            = M.accept) := by
  intro x hspace hhalt
  have hbS : space x.length ≤ x.length ^ d + d :=
    le_trans (hsp x.length) (mul_pow_le_pow_add hDs hPs x.length)
  have ht : 2 ^ (m x.length) * perRound x.length ≤ configCount k K (x.length ^ d + d) :=
    enumSteps_le_configCount_pow hk hK (hm x.length) hd hD1 hP1 (hpr x.length)
  exact TM.acceptsInSpace_of_run M x hbS hspace rfl hhalt ht

/-- **主定理（`d` 显式 = `routeBd`）**：同上，但把 `d` 插上：
`d = 2^(Cs+Ds) + 2*(Cs+Ds) + 2^(C1+D1) + 2*(C1+D1) + 4`。

也就是说 `SpaceDecider.d` 这一格**可以填了**：只要内层机每步空间是多项式、
每趟步数是多项式、枚举趟数是 `2^m` 且 `m ≤ n`（`m` 是候选个数，§G1 已证 `m ≤ |x|`）。 -/
theorem spaceDecider_d_of_enumSteps {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (M : TM (Fin k) (Fin K)) (space perRound : ℕ → ℕ) (m : ℕ → ℕ)
    {Cs Ds C1 D1 : ℕ}
    (hsp : ∀ n, space n ≤ Cs * (n + 1) ^ Ds)
    (hpr : ∀ n, perRound n ≤ C1 * (n + 1) ^ D1)
    (hm : ∀ n, m n ≤ n) :
    ∀ x : List Bool,
      (∀ i ≤ 2 ^ (m x.length) * perRound x.length,
        (M.run i (M.init x)).space ≤ space x.length) →
      M.halted (M.run (2 ^ (m x.length) * perRound x.length) (M.init x)) →
      acceptsInSpace M x (x.length ^ routeBd Cs Ds C1 D1 + routeBd Cs Ds C1 D1)
        = decide ((M.run (2 ^ (m x.length) * perRound x.length) (M.init x)).state
            = M.accept) :=
  spaceDecider_d_of_enumSteps_aux hk hK M space perRound m hsp hpr hm
    (two_le_routeBd Cs Ds C1 D1)
    (two_mul_le_routeBd_right Cs Ds C1 D1) (two_pow_le_routeBd_right Cs Ds C1 D1)
    (two_mul_le_routeBd_left Cs Ds C1 D1) (two_pow_le_routeBd_left Cs Ds C1 D1)

/-- **`PolyStep` 版收口**：把两个多项式界改成 `PolyStep`（`d` 由给出的 `(C, D)` 现算）。 -/
theorem spaceDecider_d_of_enumSteps_polyStep {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (M : TM (Fin k) (Fin K)) (space perRound : ℕ → ℕ) (m : ℕ → ℕ)
    (hsp : PolyStep space) (hpr : PolyStep perRound) (hm : ∀ n, m n ≤ n) :
    ∃ d, ∀ x : List Bool,
      (∀ i ≤ 2 ^ (m x.length) * perRound x.length,
        (M.run i (M.init x)).space ≤ space x.length) →
      M.halted (M.run (2 ^ (m x.length) * perRound x.length) (M.init x)) →
      acceptsInSpace M x (x.length ^ d + d)
        = decide ((M.run (2 ^ (m x.length) * perRound x.length) (M.init x)).state
            = M.accept) := by
  obtain ⟨Cs, Ds, hCs⟩ := hsp
  obtain ⟨C1, D1, hC1⟩ := hpr
  exact ⟨routeBd Cs Ds C1 D1,
    spaceDecider_d_of_enumSteps hk hK M space perRound m hCs hC1 hm⟩

end PvsNP

#print axioms PvsNP.two_pow_le_pow_of_two_mul_le
#print axioms PvsNP.mul_pow_le_pow_add
#print axioms PvsNP.two_mul_le_pow_add
#print axioms PvsNP.two_pow_mul_le_configCount
#print axioms PvsNP.enumSteps_le_configCount_pow
#print axioms PvsNP.polyStep_pow_add
#print axioms PvsNP.exists_d_enumSteps_fit
#print axioms PvsNP.enumSteps_fit_of_le_routeBd
#print axioms PvsNP.spaceDecider_d_of_enumSteps_aux
#print axioms PvsNP.spaceDecider_d_of_enumSteps
#print axioms PvsNP.spaceDecider_d_of_enumSteps_polyStep
