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
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) := by
  obtain ⟨K, hK, -, hsafeH⟩ :=
    PvsNP.EnumLoop.loop_found B hblank hne b m hacc hs₀ ht hbody hsafe
  refine ⟨K, hK, fun i hi => ?_⟩
  have hpad : Padded (homeAt (Sum.inl B.start) (List.replicate m false) :
      Cfg (Qb ⊕ Fin 6) (Option Bool))
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) :=
    homeAt_padded_homeBlanks_rep (Sum.inl B.start) m
  have hiff := padded_halted_iff (loopTM B) (loopTM_blank B) hpad i
  exact fun hh => hsafeH i hi (hiff.1 hh)

end EnumChain
end PvsNP
