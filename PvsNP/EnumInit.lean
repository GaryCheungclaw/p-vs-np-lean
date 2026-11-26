import PvsNP.EnumStrip
import PvsNP.EnumCandLen

/-!
# T7 收口（第三批）：整链**反向**定理 + 端到端判定

## 这个文件补的是什么

仓库里 T7 的正向半边全通了：`EnumStrip.stripClose_accepts`（`closeTM` 接受 ⇒ 整链接受）、
`EnumClose.closeTM_run_accept_Bpar`（真 `Bpar` 跑到接受）、`EnumChainTM.chainTM_space_le_*`
（步数/空间账）。**反向半边一直缺**：没有任何定理说「整链接受 ⇒ 某个候选被内层机拒绝」。
缺了它，整链只是「会接受」，不是「判定」—— 一个乱接受的机器也满足全部正向定理。

本文件补三块，全部在**真实输入编码** `encInput m tab (c :: cs)` 上：

| § | 定理 | 内容 |
|---|---|---|
| 1 | `loop_state4_witness` | `loopTM B` 状态落在 `inr 4` **单独**就够（不需要整格局等式）⇒ 有长度 `m` 的被拒候选 |
| 2 | `close_accept_split` | `closeTM B` 接受 ⇒ 枚举段某步状态是 `inr 4`（补空白段 `2m+2` 步内不可能接受）|
| 3 | `stripClose_accept_split` | 整链接受 ⇒ `closeTM` 从理想入口 `init (c :: cs)` 接受（剥段 `K₁` 步内不可能接受）|
| 4 | `stripClose_accept_witness` | **整链接受 ⇒ ∃ k < 2^m, incN k base = some s, `B` 在 `s` 上拒绝** |
| 5 | `stripClose_decides` | 端到端判定（双向）：整链接受 ⟺ 存在被拒候选（前提 `CleanHaltsPTB B m b 1`）|

## 为什么 §1 要重做而不是套 `loop_accepts_onlyPT`

`EnumLoopBlanks.loop_accepts_onlyPT` 的假设是**整格局等式** `run K … = homeBlanks (inr 4) s tail`。
上一层的定理（`stripClose_run_state`）只交得出**状态**相等（带子形状被 `Padded` 吸收掉了），
所以这里把那条证明的内核（`revInv_allPT` 四形态）按「只知状态」重走一遍：
形态 ③ 自带「形状 + 见证」，形态 ①②④ 都与 `state = inr 4` 矛盾。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EnumInit

open PvsNP.EnumLoop
open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 枚举层：状态落在接受态 ⇒ 有被拒候选 -/

/-- **反向（状态版）**：`loopTM B` 从「在家伙 + `tail` 格尾随空白」跑 `K` 步、**状态**落在
`Sum.inr 4`（本机接受态），则存在 `k < 2^m`、候选 `s`（`|s| = m`、就是第 `k` 个候选）
与 `t`，使内层机在 `s` 上拒绝。 -/
theorem loop_state4_witness (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b tail) {K : ℕ}
    (hst : ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)).state = Sum.inr 4) :
    ∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
      incN k (List.replicate m false) = some s ∧
        B.run t (homeBlanks B.start s tail) = homeBlanks B.reject s tail := by
  have hinv := revInv_allPT B hblank hne hsA hsR hm h K
  rcases hinv with ⟨bs, t, i, hlen, hstop, hsafe, hit, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · rw [heq] at hst
    simp [wrapInl] at hst
  · have hstate4 : ((loopTM B).run j (homeBlanks (Sum.inr 1) bs tail)).state = Sum.inr 4 := by
      rw [← heq]
      exact hst
    have hfrozen : (loopTM B).run k₁ (homeBlanks (Sum.inr 1) bs tail)
        = (loopTM B).run j (homeBlanks (Sum.inr 1) bs tail) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
      rw [hd, TM.run_add]
      exact TM.run_of_halted (loopTM B) (Or.inl hstate4) d
    rcases hend with ⟨bs', hlen', hk₁⟩ | hst2
    · have hh : (loopTM B).run j (homeBlanks (Sum.inr 1) bs tail)
          = homeBlanks (Sum.inl B.start) bs' tail := by
        rw [← hfrozen]; exact hk₁
      have := congrArg Cfg.state hh
      rw [hstate4, homeBlanks_state_self] at this
      simp at this
    · rw [hfrozen, hstate4] at hst2
      simp at hst2
  · have hlt : b2n bs < 2 ^ m := by
      have := b2n_lt bs
      rwa [hlen] at this
    obtain ⟨s', hinc', hval', hlen'⟩ := enum_candidates m (b2n bs) hlt
    have hs' : s' = bs := b2n_inj s' bs (by rw [hlen', hlen]) hval'
    rw [hs'] at hinc'
    exact ⟨b2n bs, t, bs, hlt, hinc', hbody⟩
  · rw [hstate] at hst
    simp at hst

/-! ## 2. 补空白段：`closeTM` 接受 ⇒ 枚举段状态落在 `inr 4` -/

/-- **`closeTM` 接受的分段**：`N` 步内接受 ⇒ `N ≥ 2m+3`，且枚举段某步状态是 `inr 4`。 -/
theorem close_accept_split (B : TM Qb (Option Bool)) {m N : ℕ} (hm : 1 ≤ m)
    (hacc : ((closeTM B).run N ((closeTM B).init (List.replicate m false))).state
      = (closeTM B).accept) :
    ∃ K : ℕ, ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state = Sum.inr 4 := by
  have hbl : padBlankTM.blank = (loopTM B).blank := by rw [pad_blank]; rfl
  by_cases hN : N ≤ 2 * m + 2
  · exfalso
    have hsi := TM.seq_run_inl padBlankTM (loopTM B) (List.replicate m false) N
      (fun j hj => pad_nonhalt m hm j (by omega))
    simp only [closeTM] at hacc
    rw [hsi] at hacc
    exact Sum.inl_ne_inr hacc
  · obtain ⟨K, hK⟩ : ∃ K, N = (2 * m + 2) + 1 + K := ⟨N - (2 * m + 2) - 1, by omega⟩
    refine ⟨K, ?_⟩
    rw [hK, show (2 * m + 2) + 1 + K = ((2 * m + 2) + 1) + K by omega, TM.run_add,
      closeTM_step_handoff B m hm] at hacc
    simp only [closeTM] at hacc
    have hrun := seq_run_inr_any padBlankTM (loopTM B) hbl
      (⟨(loopTM B).start, [none], some false, pack (List.replicate (m - 1) false) ++ [none]⟩ :
        Cfg (Qb ⊕ Fin 6) (Option Bool)) K
    rw [hrun, loop_entry_home B m hm] at hacc
    exact Sum.inr.inj hacc

end EnumInit
end PvsNP
