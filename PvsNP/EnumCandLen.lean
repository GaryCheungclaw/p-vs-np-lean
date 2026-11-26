import PvsNP.EnumChainTM

/-!
# 缺口 #1 收尾：接受侧两条前提的自动推导（行长账 + 抵达前不停机）

`EnumChainTM` 的 `chainTM_space_le_accept` 吃两条**枚举段 run 级**前提：

* `hloop`：`loopTM B` 从 `homeBlanks` 入口跑时全程 `≤ m + 3`；
* `hnoHalt`：接受之前不停机。

本文件把这两条换成**关于内层机 `B` 的语义前提**（哪一轮被拒 + 内层机自己干净停机），
即从 `B` 那侧**证出来**：

| 名字 | 内容 |
|---|---|
| `loop_accept_cand_len` | **行长账**：本机停在接受态时，留下的候选串 `s'` 必有 `|s'| = m` |
| `loop_found_blanks_nonhalt` | **抵达前不停机**：`EnumLoop.loop_found`（`homeAt` 入口）搬到 `homeBlanks … 1` 入口 |
| `loop_accept_budget` | 合成：一个 `K` 同时满足「全程 `≤ m + 3`」和「`K` 之前不停机」 |
| `chainTM_space_le_accept_found` | 整链接受侧：前提里**不再有** `hloop` / `hnoHalt` |

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EnumChain

open PvsNP.EnumLoop
open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 行长账：接受态留下的候选串长度 = `m`

`loop_accepts_onlyPT` 的反向不变量里第三个分支已经写着 `bs.length = m`；
接受态只可能落在那个分支（其余分支的机器态是 `Sum.inl _` / `Sum.inr 1` / `Sum.inr 2`），
`homeBlanks` 对位串单射（`homeBlanks_inj`）把 `s'` 与那个 `bs` 认成同一个串。 -/

/-- **行长账**：`loopTM B` 停在接受态（`Sum.inr 4`）且留下候选串 `s'` 时，`|s'| = m`。 -/
theorem loop_accept_cand_len (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b tail) {K : ℕ} {s' : List Bool}
    (hK : (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
      = homeBlanks (Sum.inr 4) s' tail) :
    s'.length = m := by
  have hinv := revInv_allPT B hblank hne hsA hsR hm h K
  rw [hK] at hinv
  rcases hinv with ⟨bs, t, i, hlen, hstop, hsafe, hit, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · have hh := congrArg Cfg.state heq
    simp [wrapInl, homeBlanks_state_self] at hh
  · have hstate4 : ((loopTM B).run j (homeBlanks (Sum.inr 1) bs tail)).state = Sum.inr 4 := by
      rw [← heq, homeBlanks_state_self]
    have hfrozen : (loopTM B).run k₁ (homeBlanks (Sum.inr 1) bs tail)
        = (loopTM B).run j (homeBlanks (Sum.inr 1) bs tail) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
      rw [hd, TM.run_add]
      exact TM.run_of_halted (loopTM B) (Or.inl hstate4) d
    rcases hend with ⟨bs₂, hlen₂, hk₁⟩ | hst2
    · have hh : (loopTM B).run j (homeBlanks (Sum.inr 1) bs tail)
          = homeBlanks (Sum.inl B.start) bs₂ tail := by
        rw [← hfrozen]; exact hk₁
      have := congrArg Cfg.state hh
      rw [hstate4, homeBlanks_state_self] at this
      simp at this
    · rw [hfrozen, hstate4] at hst2
      simp at hst2
  · have hs : s' = bs := (homeBlanks_inj heq).2
    rw [hs]; exact hlen
  · simp [homeBlanks_state_self] at hstate

/-! ## 2. 抵达（接受）之前不停机：从 `homeAt` 入口搬到 `homeBlanks … 1` 入口

`EnumLoop.loop_found` 已经对 `homeAt` 入口证过「`K` 之前不停机」。两个入口只差一格
**远端**空白（`homeAt_padded_homeBlanks_rep`），而 `padded_run` + `padded_halted_iff`
说「多出来的远端空白不改变任何一步之后是否停机」，于是停机时刻逐位相同。 -/

/-- **抵达前不停机（`homeBlanks` 入口版）**：第 `k₀` 个候选被内层机拒绝时，
枚举段在接受之前不停机；`K` 仍是 `EnumLoop.loop_found` 那个停机时刻。 -/
theorem loop_found_blanks_nonhalt (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (b m : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} {s₀ : List Bool} (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopTM B).halted
        ((loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) := by
  obtain ⟨K, hK, hrun, hsafeH⟩ :=
    PvsNP.EnumLoop.loop_found B hblank hne b m hacc hs₀ ht hbody hsafe
  have hpad : Padded (homeAt (Sum.inl B.start) (List.replicate m false) :
      Cfg (Qb ⊕ Fin 6) (Option Bool))
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) :=
    homeAt_padded_homeBlanks_rep (Sum.inl B.start) m
  have hhaltAt : (loopTM B).halted
      ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))) := by
    rw [hrun]
    exact Or.inl (homeAt_state_self _ _)
  refine ⟨K, hK, ?_, fun i hi => ?_⟩
  · exact (padded_halted_iff (loopTM B) (loopTM_blank B) hpad K).2 hhaltAt
  · have hiff := padded_halted_iff (loopTM B) (loopTM_blank B) hpad i
    exact fun hh => hsafeH i hi (hiff.1 hh)

/-! ## 3. 合成：一个 `K` 同时给「全程 `≤ m+3`」与「`K` 之前不停机」

两条都从内层机的语义前提证出来：空间那条是 `loop_homeBlanks_found_space`（已有），
不停机那条是上面的 `loop_found_blanks_nonhalt`。两个 `K` 不需要相等 —— 只是要证
「不停机那个 `K` ≤ 空间账那个 `K`」，于是空间账被截到前者即可
（`run_space_le_of_final` 让空间沿步数单调）。 -/

/-- **接受侧预算（合成）**：内层机在第 `k₀` 个候选上拒绝 ⇒ 存在 `K`，
枚举段从 `homeBlanks` 入口跑时**全程** `≤ m + 3` 格（直到并越过接受时刻 —— 停后冻结），
且 `K` 之前不停机、`K` 上停机。 -/
theorem loop_accept_budget (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (b m C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).halted
        ((loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) ∧
      (∀ i ≤ 2 ^ m * (C * m ^ D),
        ((loopTM B).run i
          (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3) ∧
      (∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) := by
  obtain ⟨K₁, hK₁, hhalt₁, hnh⟩ :=
    loop_found_blanks_nonhalt B hblank hne b m hacc hs₀ ht hbody hsafe
  obtain ⟨K₂, -, hhalt₂, hsp₂⟩ :=
    loop_homeBlanks_found_space B hblank hne b m C D hb hacc hk₀ hs₀ ht hbody hsafe
  -- 不停机那个时刻不超过空间账那个时刻
  have hK₁K₂ : K₁ ≤ K₂ :=
    if h : K₁ ≤ K₂ then h else absurd hhalt₂ (hnh K₂ (Nat.lt_of_not_le h))
  refine ⟨K₁, ?_, hhalt₁, ?_, hnh⟩
  · -- `K₁ ≤ (k₀+1)·(b+2m+7) ≤ 2^m·(C·m^D)`
    have h1 : K₁ ≤ k₀ * (b + 2 * m + 7) + (b + 2 * m + 7) := by omega
    have hstep : k₀ * (b + 2 * m + 7) + (b + 2 * m + 7)
        = (k₀ + 1) * (b + 2 * m + 7) := by ring
    have h2 : k₀ + 1 ≤ 2 ^ m := by
      have := Nat.one_le_two_pow (n := m)
      omega
    have h3 : (k₀ + 1) * (b + 2 * m + 7) ≤ 2 ^ m * (b + 2 * m + 7) :=
      Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ m * (b + 2 * m + 7) ≤ 2 ^ m * (C * m ^ D) :=
      Nat.mul_le_mul_left _ hb
    omega
  · intro i hi
    by_cases hik : i ≤ K₁
    · exact hsp₂ i (by omega)
    · -- 停后冻结：`i > K₁` 时格局还是 `K₁` 那个
      obtain ⟨d, hd⟩ : ∃ d, i = K₁ + d := ⟨i - K₁, by omega⟩
      subst hd
      rw [TM.run_add, TM.run_of_halted (loopTM B) hhalt₁ d]
      exact hsp₂ K₁ (by omega)

/-! ## 4. 整链接受侧：不再吃 `hloop` / `hnoHalt` -/

/-- **整链空间界（接受侧，前提全在内层机那侧）**：`B` 干净停机、第 `k₀` 个候选被 `B` 拒绝
⇒ 整条 `剥段 ▸ 补空白 ▸ 枚举` 从 `TM.init (encInput …)` 跑到接受为止，全程
`≤ 2·(|x|+1)^1` 格。`hloop` / `hnoHalt` 由 `loop_accept_budget` 自动给出。 -/
theorem chainTM_space_le_accept_found (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (b C D : ℕ) (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + K),
        ((chainTM B l.length).run i ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
          ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  obtain ⟨K, hK, -, hsp, hnoHalt⟩ := loop_accept_budget B hblank hne b m C D hb hacc
    hk₀ hs₀ ht hbody hsafe
  refine ⟨K, hK, ?_⟩
  exact chainTM_space_le_accept B m hm l hl a as htab
    (K := K) (fun i hi => hsp i (le_trans hi hK)) hnoHalt

/-! ## 4. 每轮受限版：只要求「被走过的那几轮」接受（真验证器口径）

上面两条用的是 `hacc`（「每个候选都被内层机接受」）—— 对真验证器不成立（真验证器
只对一部分候选接受，对见证那个拒绝）。接受侧真正需要的只是：

* 第 `k < k₀` 轮（走过的轮）内层机**接受**（干净停机、≤ `b` 步）；
* 第 `k₀` 轮内层机**拒绝**（找到见证）。

下面把这两组数据直接当作前提（定义成 `AcceptRound` / `RejectRound`），
用一个按轮递推的 walk 把「抵达前不停机」与「终点格局」一并拿出来。 -/

/-- 「第某个候选被内层机干净接受」（`tail` 格尾随空白形）。 -/
def AcceptRound (B : TM Qb (Option Bool)) (b tail : ℕ) (s : List Bool) : Prop :=
  ∃ t, t ≤ b ∧ B.run t (homeBlanks B.start s tail) = homeBlanks B.accept s tail ∧
    ∀ i < t, (B.run i (homeBlanks B.start s tail)).state ≠ B.accept ∧
             (B.run i (homeBlanks B.start s tail)).state ≠ B.reject

/-- 「第某个候选被内层机干净拒绝」（`tail` 格尾随空白形）。 -/
def RejectRound (B : TM Qb (Option Bool)) (b tail : ℕ) (s : List Bool) : Prop :=
  ∃ t, t ≤ b ∧ B.run t (homeBlanks B.start s tail) = homeBlanks B.reject s tail ∧
    ∀ i < t, (B.run i (homeBlanks B.start s tail)).state ≠ B.accept ∧
             (B.run i (homeBlanks B.start s tail)).state ≠ B.reject

/-- **走 `k` 轮（全接受版，重述）**：每轮都接受时，要么停在**第 `k` 个候选**的起点，
全程不停机。前 `k` 轮的接受数据只需逐轮给（不需「所有候选都接受」）。 -/
theorem loop_walk_accepts (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} :
    ∀ (k : ℕ) (sk : List Bool), incN k (List.replicate m false) = some sk →
      (∀ (j : ℕ), j < k → ∀ sj, incN j (List.replicate m false) = some sj →
        AcceptRound B b tail sj) →
      ∃ K, K ≤ k * (b + 2 * m + 7) ∧
        (∀ i < K, ¬(loopTM B).halted
          ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) tail))) ∧
        (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
          = homeBlanks (Sum.inl B.start) sk tail
  | 0, sk, hinc => by
    simp only [incN, Option.some.injEq] at hinc
    subst hinc
    exact fun _ => ⟨0, by simp, by simp, rfl⟩
  | k + 1, sk, hinc => by
    simp only [incN] at hinc
    cases hprev : incN k (List.replicate m false) with
    | none => simp [hprev] at hinc
    | some mid =>
      simp only [hprev, Option.bind_some] at hinc
      intro hacc
      obtain ⟨K₁, hK₁, hnh₁, hrun₁⟩ :=
        loop_walk_accepts B hblank hne hsA hsR k mid hprev
          (fun j hj => hacc j (by omega))
      obtain ⟨t, ht, hbody, hsafe⟩ := hacc k (by omega) mid hprev
      have hlen : mid.length = m := by
        have := incN_length k (List.replicate m false) mid hprev
        simpa using this
      obtain ⟨k₁, hk₁, hround⟩ := loop_roundPT B mid sk hinc tail
      have hk₁' : k₁ ≤ 2 * m + 6 := by rw [hlen] at hk₁; exact hk₁
      have hfull := loop_round_fullPT B hblank mid sk t k₁ tail hbody hsafe hround
      refine ⟨K₁ + (t + 1 + k₁), ?_, ?_, ?_⟩
      · have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7)
            = (k + 1) * (b + 2 * m + 7) := by ring
        omega
      · refine not_halted_run_add (loopTM B) hnh₁ ?_
        intro i hi
        rw [hrun₁]
        by_cases hit : i < t + 1
        · exact loop_head_nonhaltPT B hblank mid t tail hbody hsafe i hit
        · obtain ⟨j₂, rfl⟩ : ∃ j₂, i = (t + 1) + j₂ := ⟨i - (t + 1), by omega⟩
          have hj₂ : j₂ < k₁ := by omega
          rw [TM.run_add, loop_head_runPT B hblank mid t tail hbody hsafe]
          have hend : ¬(loopTM B).halted
              ((loopTM B).run k₁ (homeBlanks (Sum.inr 1) mid tail)) := by
            rw [hround]
            exact homeBlanks_nonhalt_inl B B.start sk tail
          exact TM.not_halted_run_le (loopTM B) (by omega) hend
      · rw [TM.run_add, hrun₁]
        exact hfull

/-- **找到见证（逐轮版）：接受停下且之前不停机**。前 `k₀` 轮接受、第 `k₀` 轮拒绝
⇒ 存在 `K`，`K` 上停机且留下候选 `s₀`，`K` 之前不停机。 -/
theorem loop_found_blanks_rounds (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} {k₀ : ℕ} {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    (hacc : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      AcceptRound B b tail sj)
    (hrej : RejectRound B b tail s₀) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopTM B).halted
        ((loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)) ∧
      (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
        = homeBlanks (Sum.inr 4) s₀ tail ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)) := by
  obtain ⟨t, ht, hbody, hsafe⟩ := hrej
  obtain ⟨K₁, hK₁, hnh₁, hrun₁⟩ := loop_walk_accepts B hblank hne hsA hsR k₀ s₀ hs₀ hacc
  have hfull := loop_round_full_rejectPT B hblank hne s₀ t tail hbody hsafe
  refine ⟨K₁ + (t + 1), by omega, ?_, ?_, ?_⟩
  · rw [TM.run_add, hrun₁, hfull]
    exact Or.inl (homeBlanks_state_self (Sum.inr 4) s₀ tail)
  · rw [TM.run_add, hrun₁]
    exact hfull
  · refine not_halted_run_add (loopTM B) hnh₁ ?_
    intro i hi
    rw [hrun₁]
    exact loop_head_nonhalt_rejectPT B hblank s₀ t tail hbody hsafe i hi

/-- 「在家 + `k` 格尾随空白」的格数：`|候选| + k + 1`（**候选非空**时；空串时头那格
不是真位，格数要 `+2`）。 -/
theorem homeBlanks_space_any {Q : Type} (q : Q) {bs : List Bool} (hne : bs ≠ []) (k : ℕ) :
    (homeBlanks q bs k).space = bs.length + k + 1 := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest => rw [homeBlanks_space_cons]

/-- **行长账的用处：终点格局的格数就是 `m + tail + 1`**，于是全程（停前）
都 `≤ m + tail + 1`（空间沿步数单调，`run_space_le_of_final`）。`tail = 1` 时即 `≤ m + 2`。 -/
theorem loop_accept_space_of_rounds (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (hm : 1 ≤ m) {k₀ : ℕ} {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    (hacc : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      AcceptRound B b tail sj)
    (hrej : RejectRound B b tail s₀) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) tail))) ∧
      (∀ i ≤ K, ((loopTM B).run i
        (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)).space ≤ m + tail + 1) := by
  obtain ⟨K, hK, -, hrun, hnh⟩ :=
    loop_found_blanks_rounds B hblank hne hsA hsR hs₀ hacc hrej
  have hlen : s₀.length = m := by
    have := incN_length k₀ (List.replicate m false) s₀ hs₀
    simpa using this
  have hsne : s₀ ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp at hlen
    omega
  refine ⟨K, hK, hnh, ?_⟩
  have hfin : ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)).space ≤ m + tail + 1 := by
    rw [hrun, homeBlanks_space_any _ hsne, hlen]
  exact run_space_le_of_final (loopTM B) _ hfin

/-- **整链接受侧（逐轮版，零 run 级前提）**：前 `k₀` 轮被内层机接受、第 `k₀` 轮被拒绝
⇒ 整链跑到接受为止全程 `≤ 2·(|x|+1)^1` 格。前提全是**内层机自己**的逐轮数据，
`hloop` / `hnoHalt` 已由 `loop_accept_space_of_rounds` 自动给出。 -/
theorem chainTM_space_le_accept_rounds (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {b : ℕ} {k₀ : ℕ} {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    (hacc : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      AcceptRound B b 1 sj)
    (hrej : RejectRound B b 1 s₀) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + K),
        ((chainTM B l.length).run i ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
          ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  obtain ⟨K, hK, hnh, hsp⟩ :=
    loop_accept_space_of_rounds B hblank hne hsA hsR hm hs₀ hacc hrej
  refine ⟨K, hK, ?_⟩
  exact chainTM_space_le_accept B m hm l hl a as htab (K := K)
    (fun i hi => by have := hsp i hi; omega) hnh

/-! ## 5b. 落地到真内层机 `Bpar`（奇偶校验机）：只差一条奇偶 premise -/

/-- `Bpar` 在奇候（`parFrom = true`）上的**拒绝轮**数据（`b = 2m+2`，`tail = 1`）。 -/
theorem Bpar_rejectRound {m : ℕ} {s : List Bool} (hlen : s.length = m) (hne : s ≠ [])
    (hp : parFrom false s = true) : RejectRound Bpar (2 * m + 2) 1 s := by
  refine ⟨2 * s.length + 2, by omega, Bpar_reject_of_parFrom s hne hp, fun i hi => ?_⟩
  exact Bpar_safe_blanksOne s hne i hi

/-- `Bpar` 在偶候（`parFrom = false`）上的**接受轮**数据。 -/
theorem Bpar_acceptRound {m : ℕ} {s : List Bool} (hlen : s.length = m) (hne : s ≠ [])
    (hp : parFrom false s = false) : AcceptRound Bpar (2 * m + 2) 1 s := by
  refine ⟨2 * s.length + 2, by omega, Bpar_accept_of_parFrom s hne hp, fun i hi => ?_⟩
  exact Bpar_safe_blanksOne s hne i hi

/-- **整链接受侧，真机 `Bpar` 落地**：第 `k₀` 个候选是奇候（被 `Bpar` 拒绝）、它前面的
候选都是偶候（被 `Bpar` 接受）⇒ 整链接受那趟全程 `≤ 2·(|x|+1)^1` 格。
剩下的一条 premise 是**奇偶账**（第 `j` 个候选的奇偶性），与空间无关。 -/
theorem chainTM_space_le_accept_Bpar (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    {k₀ : ℕ} {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    (hp₀ : parFrom false s₀ = true)
    (hprev : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      parFrom false sj = false) :
    ∃ K, K ≤ k₀ * ((2 * m + 2) + 2 * m + 7) + (2 * m + 2) + 1 ∧
      ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + K),
        ((chainTM Bpar l.length).run i ((chainTM Bpar l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
          ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  have hlen₀ : s₀.length = m := by
    have := incN_length k₀ (List.replicate m false) s₀ hs₀
    simpa using this
  have hne₀ : s₀ ≠ [] := by
    intro h0; rw [h0] at hlen₀; simp at hlen₀; omega
  have hacc : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      AcceptRound Bpar (2 * m + 2) 1 sj := by
    intro j _ sj hj
    have hlenj : sj.length = m := by
      have := incN_length j (List.replicate m false) sj hj
      simpa using this
    have hnej : sj ≠ [] := by
      intro h0; rw [h0] at hlenj; simp at hlenj; omega
    exact Bpar_acceptRound hlenj hnej (hprev j ‹_› sj hj)
  have hne : Bpar.reject ≠ Bpar.accept := by
    rw [Bpar_reject, Bpar_accept]; exact (by decide : (6 : Fin 7) ≠ 5)
  have hsA : Bpar.start ≠ Bpar.accept := by
    rw [Bpar_start, Bpar_accept]; exact (by decide : (0 : Fin 7) ≠ 5)
  have hsR : Bpar.start ≠ Bpar.reject := by
    rw [Bpar_start, Bpar_reject]; exact (by decide : (0 : Fin 7) ≠ 6)
  exact chainTM_space_le_accept_rounds Bpar m hm l hl a as htab Bpar_blank hne
    hsA hsR hs₀ hacc (Bpar_rejectRound hlen₀ hne₀ hp₀)

/-! ## 6. 公理审计 -/

#print axioms Bpar_rejectRound
#print axioms Bpar_acceptRound
#print axioms chainTM_space_le_accept_Bpar

#print axioms chainTM_space_le_accept_rounds

#print axioms loop_accept_cand_len
#print axioms loop_found_blanks_nonhalt
#print axioms loop_accept_budget
#print axioms chainTM_space_le_accept_found
#print axioms loop_walk_accepts
#print axioms loop_found_blanks_rounds
#print axioms loop_accept_space_of_rounds

end EnumChain
end PvsNP
