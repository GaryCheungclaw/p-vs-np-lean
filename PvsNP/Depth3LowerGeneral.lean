/-
  PvsNP/Depth3LowerGeneral.lean — §T1：深度 3 项数下界：n=4 手法推广到一般 n

  ## ⚠️ 诚实条款（第一行，读前必看）
  1. **`capacity_le` 在一般 n 上「未证」**。本文件把「单个宽≤2 term 的奇点覆盖数
     ≤ 2^⌈n/2⌉」当作**显式前提**（`hcap`），因此 `depth3_lower_general` 是**条件定理**。
     我们只在 n=4 给了无条证明（复用 `TermCapacity.capacity_le_four`）。
  2. **为什么一般 n 卡住（诚实说清，不许含糊）**：把「term 真值集」看成 2-CNF 的解集，
     它对逐位多数封闭。朴素归纳（对最后一个变量拆分：`#S = #S₀ + #S₁`）只能证到
     `2^⌈(n+1)/2⌉`，**对偶 n 差常数因子 2**（这正是本卡判死条件所在）。要证到
     `2^⌈n/2⌉` 需要「2-CNF 解集在连通分量上分解 + 奇偶分量恰好无自由度」的精细组合
     论证（`RESULT_AC.md` §T1 记录了障碍），本轮未完成。**不冒充已证。**
  3. 本文件**真正无条件、且一般 n 成立**的新定理是 `oddCount`：奇点个数恰为 `2^(n-1)`。

  ## 本文件内容（零 sorry / admit / 新 axiom）
  - `oddCount`：`#{x : Fin n → Bool | 奇校验} = 2^(n-1)`（n≥1）——**无条件、一般 n**。
  - `count_lower_bound`：若每个 term 的奇点覆盖 ≤ C，且偶覆盖全部奇点，
    则 `#{奇点} ≤ D.length * C`（一般 n，无条件）。
  - `depth3_lower_general`：**条件定理**。给定 `hcap : 每 term ≤ 2^⌈n/2⌉`，则
    项数 ≥ `2^(n-1)/2^⌈n/2⌉ = 2^(⌊n/2⌋-1)`。
  - `n4_instance`：**无条件** n=4，用 `capacity_le_four` 重推 `2 ≤ D.length`
    （与 `TermCapacity.terms_ge_two` 交叉验证：两条不同路线得同一结论）。
  - `#eval` 对照表 n=2..8：下界 `2^(⌊n/2⌋-1)` vs 已证上界 `2^(⌈n/2⌉-1)`。
-/
import PvsNP.TermCapacity

open PvsNP.ShortClause
open PvsNP.TermCapacity (odd wsum)

namespace PvsNP.Depth3LowerGeneral

/-! ## §0 翻一位（坐标 0）会翻转校验位 ⇒ 奇点恰占一半 -/

/-- 翻转坐标 0 的取值。 -/
def flip0 {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x ⟨0, hn⟩ (!(x ⟨0, hn⟩))

/-- `flip0` 是对合。 -/
lemma flip0_involutive {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    flip0 hn (flip0 hn x) = x := by
  funext i
  unfold flip0
  by_cases h : i = ⟨0, hn⟩
  · subst h; simp [Function.update]
  · simp [Function.update, h]

/-- 翻一位后的权重：若原坐标 0 为真则减一，否则加一。 -/
lemma wsum_flip0 {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    wsum (flip0 hn x) = if x ⟨0, hn⟩ = true then wsum x - 1 else wsum x + 1 := by
  unfold wsum flip0
  have hset :
      (Finset.univ.filter (fun i => Function.update x ⟨0, hn⟩ (!(x ⟨0, hn⟩)) i = true))
        = (if x ⟨0, hn⟩ = true then
             (Finset.univ.filter (fun i => x i = true)).erase ⟨0, hn⟩
           else insert ⟨0, hn⟩ (Finset.univ.filter (fun i => x i = true))) := by
    ext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      cases hx : x ⟨0, hn⟩ <;> simp [Function.update, hx]
    · cases hx : x ⟨0, hn⟩ <;> simp [Function.update, hi, hx]
  rw [hset]
  by_cases hxa : x ⟨0, hn⟩ = true
  · simp only [if_pos hxa]
    have hmem : ⟨0, hn⟩ ∈ (Finset.univ.filter (fun i => x i = true)) := by simp [hxa]
    have := Finset.card_erase_add_one hmem
    omega
  · simp only [if_neg hxa]
    have hnot : ⟨0, hn⟩ ∉ (Finset.univ.filter (fun i => x i = true)) := by simp [hxa]
    rw [Finset.card_insert_of_notMem hnot]

/-- 翻一位翻转奇偶校验。 -/
lemma odd_flip0 {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    odd (flip0 hn x) = !(odd x) := by
  unfold odd
  rw [wsum_flip0]
  by_cases hxa : x ⟨0, hn⟩ = true
  · rw [if_pos hxa]
    have hge : 1 ≤ wsum x := by
      unfold wsum
      have : ⟨0, hn⟩ ∈ (Finset.univ.filter (fun i => x i = true)) := by simp [hxa]
      exact Finset.card_pos.mpr ⟨_, this⟩
    have hpar : (wsum x - 1) % 2 = 1 - wsum x % 2 := by omega
    rw [hpar]
    have hb2 : wsum x % 2 = 0 ∨ wsum x % 2 = 1 := by
      have := Nat.mod_lt (wsum x) (by norm_num : 0 < 2); omega
    rcases hb2 with h | h <;> rw [h] <;> rfl
  · rw [if_neg hxa]
    have hpar : (wsum x + 1) % 2 = 1 - wsum x % 2 := by omega
    rw [hpar]
    have hb2 : wsum x % 2 = 0 ∨ wsum x % 2 = 1 := by
      have := Nat.mod_lt (wsum x) (by norm_num : 0 < 2); omega
    rcases hb2 with h | h <;> rw [h] <;> rfl

/-- **无条件、一般 n**：奇校验输入的个数恰为 `2^(n-1)`。 -/
theorem oddCount (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin n → Bool => odd x = true)).card = 2 ^ (n - 1) := by
  have hpart :
      (Finset.univ.filter (fun x : Fin n → Bool => odd x = true)).card
        + (Finset.univ.filter (fun x : Fin n → Bool => ¬(odd x = true))).card
        = 2 ^ n := by
    rw [Finset.card_filter_add_card_filter_not]
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hbij :
      (Finset.univ.filter (fun x : Fin n → Bool => odd x = true)).card
        = (Finset.univ.filter (fun x : Fin n → Bool => ¬(odd x = true))).card := by
    apply Finset.card_bij (fun x _ => flip0 hn x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [odd_flip0, hx]; simp
    · intro x1 _ x2 _ heq
      rw [← flip0_involutive hn x1, heq, flip0_involutive hn x2]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨flip0 hn y, ?_, flip0_involutive hn y⟩
      rw [odd_flip0]
      cases hyb : odd y <;> simp_all
  have h2 : 2 * (Finset.univ.filter (fun x : Fin n → Bool => odd x = true)).card = 2 ^ n := by
    omega
  have hpow : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ']
  rw [hpow] at h2
  exact Nat.mul_left_cancel (by norm_num : 0 < 2) h2

/-! ## §1 覆盖计数：奇点总数 ≤ 项数 × 单 term 容量 -/

/-- 一般 n、无条件：若每个 term 覆盖 ≤ C 个点，且所有奇点被某个 term 覆盖，
    则奇点总数 ≤ `D.length * C`。 -/
theorem count_lower_bound {n C : ℕ} {D : DNF3 n}
    (hcap : ∀ T ∈ D, (Finset.univ.filter (fun x => term3Eval x T = true)).card ≤ C)
    (hcov : ∀ x : Fin n → Bool, odd x = true → ∃ T ∈ D, term3Eval x T = true) :
    (Finset.univ.filter (fun x : Fin n → Bool => odd x = true)).card ≤ D.length * C := by
  have hsub : (Finset.univ.filter (fun x : Fin n → Bool => odd x = true)) ⊆
      D.toFinset.biUnion (fun T => Finset.univ.filter (fun x => term3Eval x T = true)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨T, hTD, hTx⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨T, by simpa using hTD, by simp [hTx]⟩
  calc (Finset.univ.filter (fun x : Fin n → Bool => odd x = true)).card
      ≤ (D.toFinset.biUnion (fun T => Finset.univ.filter (fun x => term3Eval x T = true))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ T ∈ D.toFinset, (Finset.univ.filter (fun x => term3Eval x T = true)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ T ∈ D.toFinset, C :=
        Finset.sum_le_sum (fun T hT => hcap T (by simpa using hT))
    _ = D.toFinset.card * C := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ D.length * C := Nat.mul_le_mul_right C (List.toFinset_card_le D)

/-! ## §2 条件主定理：一般 n 的项数下界 -/

/-- **条件定理**（`hcap` = `capacity_le` 前提：单 term ≤ `2^⌈n/2⌉`）：
    算 PARITY_n 的宽≤2 DNF 深度 3，项数 ≥ `2^(n-1)/2^⌈n/2⌉ = 2^(⌊n/2⌋-1)`。 -/
theorem depth3_lower_general {n : ℕ} (hn : 2 ≤ n) {D : DNF3 n}
    (hcov : ∀ x : Fin n → Bool, odd x = true → ∃ T ∈ D, term3Eval x T = true)
    (hcap : ∀ T ∈ D,
      (Finset.univ.filter (fun x => term3Eval x T = true)).card ≤ 2 ^ ((n + 1) / 2)) :
    2 ^ (n / 2 - 1) ≤ D.length := by
  have hcount := count_lower_bound (C := 2 ^ ((n + 1) / 2)) hcap hcov
  have hodd := oddCount n (by omega)
  rw [hodd] at hcount
  have hbpos : 0 < (2 : ℕ) ^ ((n + 1) / 2) := Nat.pow_pos (by norm_num)
  have hsplit : (2 : ℕ) ^ (n - 1) = 2 ^ (n - 1 - (n + 1) / 2) * 2 ^ ((n + 1) / 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit] at hcount
  have hle : (2 : ℕ) ^ (n - 1 - (n + 1) / 2) ≤ D.length :=
    Nat.le_of_mul_le_mul_right hcount hbpos
  have hexp : n - 1 - (n + 1) / 2 = n / 2 - 1 := by omega
  rwa [hexp] at hle

/-- 下界公式与 `2^(n-1)/2^⌈n/2⌉` 的一致性（算术恒等式）。 -/
theorem lower_formula (n : ℕ) (hn : 2 ≤ n) :
    n - 1 - (n + 1) / 2 = n / 2 - 1 := by omega

/-- **偶 n：下界指数 = 已证上界指数** `2^(n/2-1)`。
    故若 `capacity_le` 成立，偶 n 的项数被**完整定死**（下界=上界=真值）。 -/
theorem matches_upper_even (n : ℕ) (hn : Even n) :
    (2 : ℕ) ^ (n / 2 - 1) = 2 ^ ((n + 1) / 2 - 1) := by
  have h : n / 2 - 1 = (n + 1) / 2 - 1 := by
    obtain ⟨k, rfl⟩ := hn
    omega
  rw [h]

/-! ## §3 n = 4 无条件实例（与 `terms_ge_two` 交叉验证） -/

/-- **无条件 n=4**：用 `TermCapacity.capacity_le_four`（每 term ≤ 4 = 2^⌈4/2⌉）
    重推 `2 ≤ D.length`。结论与 `TermCapacity.terms_ge_two` 完全一致，
    但走的是「容量 × 覆盖计数」这条一般化路线——两条独立路线互证。 -/
theorem n4_instance {D : DNF3 4}
    (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2)
    (hval : ∀ T ∈ D, ∀ x : Fin 4 → Bool, term3Eval x T = true → odd x = true)
    (hcov : ∀ x : Fin 4 → Bool, odd x = true → ∃ T ∈ D, term3Eval x T = true) :
    2 ≤ D.length := by
  have hcap : ∀ T ∈ D,
      (Finset.univ.filter (fun x => term3Eval x T = true)).card ≤ 2 ^ ((4 + 1) / 2) := by
    intro T hT
    have h := PvsNP.TermCapacity.capacity_le_four (hwidth T hT) (hval T hT)
    simpa using h
  have hcount := count_lower_bound (C := 2 ^ ((4 + 1) / 2)) hcap hcov
  have hodd : (Finset.univ.filter (fun x : Fin 4 → Bool => odd x = true)).card = 8 := by decide
  rw [hodd] at hcount
  omega

/-! ## §4 `#eval`：n=2..8 下界 vs 已证上界 对照表

  - 下界列 = `2^(⌊n/2⌋-1)`（本文件 §2，**条件**于 capacity_le）
  - 上界列 = `2^(⌈n/2⌉-1)`（`Parity6Search` 构造，n≤7 已验证，n=6 已形式化）
  - 偶 n：两列**相等** ⇒ 若 capacity_le 成立，偶 n 的项数被完整定死；
  - 奇 n：下界是上界的一半（capacity_le 在奇 n 松了一倍，是常数因子，不是 4 倍以上）。
-/
#eval (List.range 7).map (fun k =>
  let n := k + 2
  (n, 2 ^ (n / 2 - 1), 2 ^ ((n + 1) / 2 - 1)))

-- 交叉证据：n=2..6 的奇点实际个数（`decide`/native 计算）= 2,4,8,16,32。
#eval [2,3,4,5,6].map (fun n => (n,
  (Finset.univ.filter (fun x : Fin n → Bool => odd x)).card))

end PvsNP.Depth3LowerGeneral
