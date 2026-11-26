import PvsNP.T5Arith

/-!
# T5' 收尾：把停机时刻 `K` 从存在量化变成显式上界

`T5Arith.lean` 的结论还是 `∃ K ≤ n^d + d, ∀ i ≤ 常数 + K, …`。本文件消掉这个存在
量化，把它换成 `∀ i ≤ 常数 + n^d + d, …`（时间上界完全不出现 `K`）。

三块：

1. **停机后冻结（`TM.run_of_halted` 的入口）**：只要知道「第 `K` 步确实处于停机态」，
   就有「`K` 之后每一步格局不变」（`run_eq_of_halted_run`）与「空间上界沿时间外推」
   （`space_le_of_halted_run_of_final`）。这两条是**纯机器层**的，与具体机器无关。
2. **`K` 显式化**：`Bpar` 整链接受侧给出 `∀ i ≤ 常数 + (n^dT5 + dT5)` 的空间界
   （不出现 `K`）。停机时刻由 `loop_found_blanks_rounds` 供给（它给的是 `halted`，
   不是「假设停机」），再沿 `Padded` 搬到整机的真实入口带上。
3. **`configCount` 接到整机实数**：`chainTM` 的状态数 = `l.length + 23`、符号数 = `3`
   （`Option Bool` 三个元素），于是预算 = `configCount (l.length+23) 3 (n^dT5+dT5)`。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace HaltBound

open PvsNP.EnumLoop PvsNP.EnumChain PvsNP.Count

variable {Q Γ : Type} [DecidableEq Q]

/-! ## 1. 停机后冻结：`TM.run_of_halted` 的入口 -/

/-- **停机后格局冻结**：第 `K` 步就停在停机态 ⇒ 任何 `N ≥ K` 步的格局与第 `K` 步一字不差。

这是把「存在一个停机时刻」变成「从此以后都是它」的那一步：`run_add` 把 `N` 劈成
`K + d`，剩下的 `d` 步全是空转（`TM.run_of_halted`）。 -/
theorem run_eq_of_halted_run (M : TM Q Γ) {c : Cfg Q Γ} {K : ℕ}
    (hh : M.halted (M.run K c)) {N : ℕ} (hN : K ≤ N) :
    M.run N c = M.run K c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [TM.run_add]
  exact TM.run_of_halted M hh d

/-- 停机是吸收态：第 `K` 步停着 ⇒ 第 `N ≥ K` 步也停着。 -/
theorem halted_run (M : TM Q Γ) {c : Cfg Q Γ} {K : ℕ}
    (hh : M.halted (M.run K c)) {N : ℕ} (hN : K ≤ N) :
    M.halted (M.run N c) := by
  rw [run_eq_of_halted_run M hh hN]
  exact hh

/-- **空间上界外推**：第 `K` 步停着且装得进 `B` ⇒ `K` 之后每一步都装得进 `B`。

`i ≤ K` 用单调性（`run_space_le_run`），`i > K` 用冻结（`run_eq_of_halted_run`）。 -/
theorem space_le_of_halted_run (M : TM Q Γ) {c : Cfg Q Γ} {K N B : ℕ}
    (hh : M.halted (M.run K c)) (hfin : (M.run K c).space ≤ B) :
    ∀ i ≤ N, (M.run i c).space ≤ B := by
  intro i hi
  by_cases hik : i ≤ K
  · exact le_trans (run_space_le_run M c hik) hfin
  · obtain ⟨d, hd⟩ : ∃ d, i = K + d := ⟨i - K, by omega⟩
    subst hd
    rw [TM.run_add, TM.run_of_halted M hh]
    exact hfin

/-- **只差停机前提的那一步**：终点 `T` 步装得进 `B`、且 `K ≤ T` 上确实停着 ⇒
`0..T` 全程装得进 `B`。把「终点空间」搬成「`K` 时刻空间」只需要冻结，不需要重算。 -/
theorem space_le_of_halted_run_of_final (M : TM Q Γ) {c : Cfg Q Γ} {K T B : ℕ}
    (hh : M.halted (M.run K c)) (hT : (M.run T c).space ≤ B) (hK : K ≤ T) :
    ∀ i ≤ T, (M.run i c).space ≤ B := by
  have hfin : (M.run K c).space ≤ B := by
    rw [← run_eq_of_halted_run M hh hK]
    exact hT
  exact space_le_of_halted_run (N := T) M hh hfin

/-! ## 2. `K` 显式化（`Bpar` 整链接受侧） -/

/-- **`closeTM Bpar` 从全零候选跑到接受**：停机时刻 `≤ 8m+15`、停下那一刻空间 `≤ m+2`。

停机这条是**证出来的**（`loop_found_blanks_rounds` 给 `halted`、给不出停机当假设），
只用到「第 1 个候选（`1` 的位和是奇数 ⇒ `Bpar` 拒）」。 -/
theorem closeTM_Bpar_run_accept (m : ℕ) (hm : 1 ≤ m) :
    ∃ K, K ≤ 8 * m + 15 ∧
      (closeTM Bpar).halted ((closeTM Bpar).run K ((closeTM Bpar).init (List.replicate m false))) ∧
      ((closeTM Bpar).run K ((closeTM Bpar).init (List.replicate m false))).state
        = (closeTM Bpar).accept ∧
      ((closeTM Bpar).run K ((closeTM Bpar).init (List.replicate m false))).space ≤ m + 2 := by
  have hlen0 : (List.replicate m false).length = m := by simp
  have hne0 : (List.replicate m false) ≠ [] := by
    intro h0
    have h := congrArg List.length h0
    simp at h
    omega
  have hlen1 : (true :: List.replicate (m - 1) false).length = m := by
    simp only [List.length_cons, List.length_replicate]
    omega
  have hne1 : (true :: List.replicate (m - 1) false) ≠ [] := by simp
  have hp0 : parFrom false (List.replicate m false) = false := by
    rw [T5.parFrom_false_eq_popPar, b2n_replicate_false, T5.popPar_zero]
  have h1 := T5.incN_one_replicate (m := m) hm
  have hp1 : parFrom false (true :: List.replicate (m - 1) false) = true := by
    rw [T5.parFrom_cand h1, T5.popPar_one]
  -- 第 `j < 1` 轮（只有 `j = 0`）被 `Bpar` 接受
  have hacc : ∀ (j : ℕ), j < 1 → ∀ sj, incN j (List.replicate m false) = some sj →
      AcceptRound Bpar (2 * m + 2) 1 sj := by
    intro j hj sj hjinc
    have hj0 : j = 0 := by omega
    subst hj0
    have hsj : some (List.replicate m false) = some sj := by simpa [incN] using hjinc
    have hsj' : List.replicate m false = sj := Option.some.inj hsj
    subst hsj'
    exact Bpar_acceptRound hlen0 hne0 hp0
  -- 第 `1` 个候选被拒（`popPar 1 = true`）
  have hrej : RejectRound Bpar (2 * m + 2) 1 (true :: List.replicate (m - 1) false) :=
    Bpar_rejectRound hlen1 hne1 hp1
  have hne : Bpar.reject ≠ Bpar.accept := by
    rw [Bpar_reject, Bpar_accept]; exact (by decide : (6 : Fin 7) ≠ 5)
  have hsA : Bpar.start ≠ Bpar.accept := by
    rw [Bpar_start, Bpar_accept]; exact (by decide : (0 : Fin 7) ≠ 5)
  have hsR : Bpar.start ≠ Bpar.reject := by
    rw [Bpar_start, Bpar_reject]; exact (by decide : (0 : Fin 7) ≠ 6)
  obtain ⟨K, hK, hKhalt, hKrun, hKnh⟩ :=
    loop_found_blanks_rounds Bpar Bpar_blank hne hsA hsR h1 hacc hrej
  -- 枚举段不落拒绝 ⇒ 整条 `补空白 ▸ 枚举` 的终点是 `seqWrap` 的那个接受态
  have hnr : ∀ i < K, ((loopTM Bpar).run i
      (homeBlanks (Sum.inl Bpar.start) (List.replicate m false) 1)).state ≠ (loopTM Bpar).reject :=
    fun i hi h => hKnh i hi (Or.inr h)
  have hclose := closeTM_run_from_handoff Bpar hm
    (homeBlanks (Sum.inr 4) (true :: List.replicate (m - 1) false) 1) hKrun hnr
  refine ⟨(2 * m + 2) + 1 + K, by omega, ?_, ?_, ?_⟩
  · rw [hclose, ← hKrun]
    exact (seq_halted_seqWrap padBlankTM (loopTM Bpar)
      ((loopTM Bpar).run K (homeBlanks (Sum.inl Bpar.start) (List.replicate m false) 1))).2 hKhalt
  · rw [hclose]
    rfl
  · rw [hclose, seqWrap_space, homeBlanks_space_any (Sum.inr 4) hne1 1, hlen1]

/-- **显式时刻版**：只要允许的步数 `N ≥ 8m+15`（足够 `closeTM Bpar` 跑到接受），
整链在 `0..常数+N` 全程 `≤ 2·(|x|+1)` 格。**结论里没有停机时刻 `K`。** -/
theorem chainTM_space_le_accept_Bpar_of_N (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) {N : ℕ} (hN : 8 * m + 15 ≤ N) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + N,
      ((chainTM Bpar l.length).run i ((chainTM Bpar l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  obtain ⟨Kc, hKc, hhalt, -, hsp⟩ := closeTM_Bpar_run_accept m hm
  have hKcN : Kc ≤ N := le_trans hKc hN
  -- ### 机器层：`closeTM` 的空白是 `none`；剥段交出的带子 = 理想入口 + 远端空白
  have hbl : (closeTM Bpar).blank = none := by simp [closeTM, TM.seq, padBlankTM]
  have hrep : List.replicate m false = false :: List.replicate (m - 1) false :=
    replicate_false_cons hm
  have hpad : Padded ((closeTM Bpar).init (List.replicate m false))
      (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
        pack (List.replicate (m - 1) false)⟩ :
          Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool)) := by
    rw [hrep]
    exact strip_handoff_padded Bpar m l false (List.replicate (m - 1) false)
  -- ### 停机前提沿 `Padded` 搬到真实入口带上（只多远端空白，判定不受影响）
  have hhaltP : (closeTM Bpar).halted ((closeTM Bpar).run Kc
      (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
        pack (List.replicate (m - 1) false)⟩ :
          Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool))) :=
    (padded_halted_iff (closeTM Bpar) hbl hpad Kc).2 hhalt
  -- ### 终点时刻的格局 = `closeTM` 从 padded 入口跑 `N` 步（`space` 只看左右文）
  have hxeq : encInput m (l.flatMap CodeBits.unary) (List.replicate m false)
      = encInput m (l.flatMap CodeBits.unary) (false :: List.replicate (m - 1) false) := by
    rw [hrep]
  have hspace_eq : ((chainTM Bpar l.length).run ((m + 1) + (l.sum + l.length) + 1 + N)
      ((chainTM Bpar l.length).init
        (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
      = ((closeTM Bpar).run N
          (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
            pack (List.replicate (m - 1) false)⟩ :
              Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool))).space := by
    rw [hxeq, stripClose_run Bpar m hm l hl a as false (List.replicate (m - 1) false) htab N]
    rfl
  -- ### 终点账：冻结到 `Kc` + `Padded` 松弛 + 理想入口的终点账
  have hxlen : (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
      = ((m + 1) + (l.sum + l.length)) + m := by
    rw [encInput_length]
    have htab' : (l.flatMap CodeBits.unary).length = l.sum + l.length := by
      rw [← encNats_eq_flatMap]
      exact encNats_length l
    rw [htab']
    simp only [List.length_replicate]
  have hfin : ((chainTM Bpar l.length).run ((m + 1) + (l.sum + l.length) + 1 + N)
      ((chainTM Bpar l.length).init
        (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
      ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
    rw [hspace_eq]
    have hfr : (closeTM Bpar).run N
        (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
          pack (List.replicate (m - 1) false)⟩ :
            Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool))
        = (closeTM Bpar).run Kc
        (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
          pack (List.replicate (m - 1) false)⟩ :
            Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool)) :=
      run_eq_of_halted_run _ hhaltP hKcN
    rw [hfr]
    have hfrI : (closeTM Bpar).run N ((closeTM Bpar).init (List.replicate m false))
        = (closeTM Bpar).run Kc ((closeTM Bpar).init (List.replicate m false)) :=
      run_eq_of_halted_run _ hhalt hKcN
    have hslack := padded_space_run (closeTM Bpar) hbl hpad N
    have hpe : (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none,
        some false, pack (List.replicate (m - 1) false)⟩ :
          Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool)).space
        = ((m + 1) + (l.sum + l.length)) + 1 + (m - 1) := by
      simp [Cfg.space, pack_length]
    have hie : ((closeTM Bpar).init (List.replicate m false)).space = m := by
      rw [hrep, close_init_space]
      simp only [List.length_cons, List.length_replicate]
      omega
    rw [hpe, hie, hfrI, hfr] at hslack
    rw [pow_one]
    omega
  intro i hi
  exact le_trans (run_space_le_run (chainTM Bpar l.length)
    ((chainTM Bpar l.length).init
      (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))) hi) hfin

/-! ## 3. 把 `N` 换成 `n^dT5 + dT5`：结论里只剩输入长度 -/

/-- `8m+15 ≤ n^dT5 + dT5`（`m ≤ n`）：停机预算的尾部常数也进显式多项式。 -/
theorem eight_m_add_fifteen_le_pow {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    8 * m + 15 ≤ n ^ T5.dT5 + T5.dT5 := by
  have h1 : 8 * m + 15 ≤ 13 * (n + 1) := by
    have : 13 * (n + 1) = 13 * n + 13 := by ring
    omega
  calc 8 * m + 15 ≤ 13 * (n + 1) := h1
    _ = 13 * (n + 1) ^ 1 := by ring
    _ ≤ n ^ T5.dT5 + T5.dT5 := T5.thirteen_le_pow n

/-- **`K` 显式化（最终形状）**：`Bpar` 整链接受侧，空间界对
`∀ i ≤ 常数 + (|x|^dT5 + dT5)` 成立 —— 不但没有 `K`，连「允许多少步」也是输入长度的
多项式。这是 `T5.chainTM_space_le_accept_Bpar_poly` 的 `∀` 版。 -/
theorem chainTM_space_le_accept_Bpar_poly_all (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 +
        ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
          + T5.dT5)),
      ((chainTM Bpar l.length).run i ((chainTM Bpar l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  have hmlen : m ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length := by
    rw [encInput_length]
    omega
  refine chainTM_space_le_accept_Bpar_of_N m hm l hl a as htab (N := (2 * m + 2) + 1 +
    ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
      + T5.dT5)) ?_
  have h1 := eight_m_add_fifteen_le_pow (m := m) hm hmlen
  omega

/-! ## 4. `configCount` 接到整机实数 -/

/-- `chainTM Bpar T` 的状态数：`(T+6) + (4 + (7 + 6)) = T + 23`。 -/
theorem chainTM_state_card (T : ℕ) :
    Fintype.card (Fin (T + 6) ⊕ (Fin 4 ⊕ (Fin 7 ⊕ Fin 6))) = T + 23 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  simp only [Fintype.card_fin]

/-- 符号数：`Option Bool` 三个元素（`none` / `some true` / `some false`）。 -/
theorem option_bool_card : Fintype.card (Option Bool) = 3 := by
  rw [Fintype.card_option]
  rfl

/-- `S ≤ configCount k m S`（`k, m ≥ 1`）：构型数总是比步数本身大。 -/
theorem le_configCount_self {k m S : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) : S ≤ configCount k m S := by
  unfold configCount
  have h3 : 1 ≤ k * (m + 1) ^ S := by
    have hp : 0 < (m + 1 : ℕ) ^ S := pow_pos (by omega) _
    have : 0 < k * (m + 1) ^ S := Nat.mul_pos (by omega) hp
    omega
  calc S ≤ S + 1 := Nat.le_succ S
    _ = 1 * (S + 1) := (Nat.one_mul _).symm
    _ ≤ (k * (m + 1) ^ S) * (S + 1) := Nat.mul_le_mul_right _ h3
    _ = k * (S + 1) * (m + 1) ^ S := by ring
    _ ≤ k * (S + 1) * (m + 1) ^ S + 1 := Nat.le_add_right _ 1

/-- **`configCount` 版接到整机实数**：`chainTM Bpar (l.length)` 的状态数 `l.length+23`、
符号数 `3`，所以步数允许跑到 `configCount (l.length+23) 3 (|x|^dT5+dT5)`（T9 的口径），
空间界仍然是 `2(|x|+1)`。 -/
theorem chainTM_space_le_accept_Bpar_configCount (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 +
        configCount (l.length + 23) 3
          ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5),
      ((chainTM Bpar l.length).run i ((chainTM Bpar l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  have hmlen : m ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length := by
    rw [encInput_length]
    omega
  refine chainTM_space_le_accept_Bpar_of_N m hm l hl a as htab
    (N := configCount (l.length + 23) 3
      ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
        + T5.dT5)) ?_
  have h1 := eight_m_add_fifteen_le_pow (m := m) hm hmlen
  have h2 := le_configCount_self (k := l.length + 23) (m := 3)
    (S := (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
      + T5.dT5) (by omega) (by norm_num)
  omega

/-- **跑到 `configCount` 步就落在接受态**（T9 `acceptsInSpace` 要的形状）。
`k = l.length + 23`、`m = 3` 都是整机真实值；停机是证出来的，靠 `Padded` 搬到真实入口带。 -/
theorem chainTM_run_accept_Bpar_configCount (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ((chainTM Bpar l.length).run ((m + 1) + (l.sum + l.length) + 1 +
        configCount (l.length + 23) 3
          ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5))
      ((chainTM Bpar l.length).init
        (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
      = (chainTM Bpar l.length).accept := by
  obtain ⟨Kc, hKc, hhalt, hacc, -⟩ := closeTM_Bpar_run_accept m hm
  have hmlen : m ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length := by
    rw [encInput_length]
    omega
  have hKcBig : Kc ≤ configCount (l.length + 23) 3
      ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5) := by
    have h1 := eight_m_add_fifteen_le_pow (m := m) hm hmlen
    have h2 := le_configCount_self (k := l.length + 23) (m := 3)
      (S := (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
        + T5.dT5) (by omega) (by norm_num)
    omega
  have hbl : (closeTM Bpar).blank = none := by simp [closeTM, TM.seq, padBlankTM]
  have hrep : List.replicate m false = false :: List.replicate (m - 1) false :=
    replicate_false_cons hm
  have hpad : Padded ((closeTM Bpar).init (List.replicate m false))
      (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
        pack (List.replicate (m - 1) false)⟩ :
          Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool)) := by
    rw [hrep]
    exact strip_handoff_padded Bpar m l false (List.replicate (m - 1) false)
  have hhaltP : (closeTM Bpar).halted ((closeTM Bpar).run Kc
      (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
        pack (List.replicate (m - 1) false)⟩ :
          Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool))) :=
    (padded_halted_iff (closeTM Bpar) hbl hpad Kc).2 hhalt
  have hxeq : encInput m (l.flatMap CodeBits.unary) (List.replicate m false)
      = encInput m (l.flatMap CodeBits.unary) (false :: List.replicate (m - 1) false) := by
    rw [hrep]
  have hstate_eq : ((chainTM Bpar l.length).run ((m + 1) + (l.sum + l.length) + 1 +
      configCount (l.length + 23) 3
        ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5))
      ((chainTM Bpar l.length).init
        (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
      = Sum.inr ((closeTM Bpar).run (configCount (l.length + 23) 3
          ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5))
        (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
          pack (List.replicate (m - 1) false)⟩ :
            Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool))).state := by
    rw [show (chainTM Bpar l.length).init
        (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))
        = (chainTM Bpar l.length).init
          (encInput m (l.flatMap CodeBits.unary) (false :: List.replicate (m - 1) false)) from by
      rw [hxeq]]
    rw [stripClose_run Bpar m hm l hl a as false (List.replicate (m - 1) false) htab
      (configCount (l.length + 23) 3
        ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5))]
  rw [hstate_eq, run_eq_of_halted_run (closeTM Bpar) hhaltP hKcBig,
    padded_run_state (closeTM Bpar) hbl hpad Kc, hacc, closeTM_accept_eq, chainTM_accept]

/-- 同一条界，但把右端换成 T9 的 `S = n^dT5 + dT5`（`2(n+1) ≤ 13(n+1) ≤ n^d+d`）：
可直接喂给 `acceptsInSpace`（它要求“每一步 ≤ S”）。 -/
theorem chainTM_space_le_accept_Bpar_configCount_S (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 +
        configCount (l.length + 23) 3
          ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5),
      ((chainTM Bpar l.length).run i ((chainTM Bpar l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5 := by
  intro i hi
  have h := chainTM_space_le_accept_Bpar_configCount m hm l hl a as htab i hi
  have h2 : 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1
      ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5 := by
    rw [pow_one]
    have h13 := T5.thirteen_le_pow (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
    rw [pow_one] at h13
    omega
  exact le_trans h h2

end HaltBound
end PvsNP
