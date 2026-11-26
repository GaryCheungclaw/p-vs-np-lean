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

/-! ## 5. 公理审计 -/

#print axioms loop_accept_cand_len
#print axioms loop_found_blanks_nonhalt
#print axioms loop_accept_budget
#print axioms chainTM_space_le_accept_found

end EnumChain
end PvsNP
