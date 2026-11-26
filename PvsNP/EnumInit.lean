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

/-! ## 1. 枚举层：状态落在接受态 ⇒ 有被拒候选（任意起点候选） -/

/-- 不变量初值（任意起点候选 `bs₀`，长度 `m`）：`revInvPT` 的形态 ①，`i = 0`。 -/
theorem revInv_zeroPT_gen (B : TM Qb (Option Bool)) {m b tail : ℕ}
    (h : CleanHaltsPTB B m b tail) {bs₀ : List Bool} (hlen₀ : bs₀.length = m) :
    revInvPT B m tail (homeBlanks (Sum.inl B.start) bs₀ tail) := by
  obtain ⟨t, htb, hstop, hsafe⟩ := h bs₀ hlen₀
  refine Or.inl ⟨bs₀, t, 0, hlen₀, hstop, hsafe, Nat.zero_le t, ?_⟩
  rw [show B.run 0 (homeBlanks B.start bs₀ tail) = homeBlanks B.start bs₀ tail from rfl,
    wrapInl_homeBlanks]

/-- 不变量归纳（任意起点候选 `bs₀`）。 -/
theorem revInv_allPT_gen (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b tail) {bs₀ : List Bool}
    (hlen₀ : bs₀.length = m) :
    ∀ K : ℕ, revInvPT B m tail ((loopTM B).run K (homeBlanks (Sum.inl B.start) bs₀ tail))
  | 0 => revInv_zeroPT_gen B h hlen₀
  | K + 1 => by
    rw [TM.run_succ]
    exact revInv_stepPT B hblank hne hsA hsR hm h
      (revInv_allPT_gen B hblank hne hsA hsR hm h hlen₀ K)

/-- **反向（状态版，任意起点候选）**：`loopTM B` 从「在家伙 + `tail` 格尾随空白」跑 `K` 步、
**状态**落在 `Sum.inr 4`（本机接受态）⇒ 存在长度 `m` 的候选 `s` 与 `t`，使内层机在 `s` 上拒绝。

（只给「存在被拒候选」，不给「第几个」：`revInvPT` 不追踪计数器数值，所以起点候选非 0 时
没有 `k` 的窗口信息 —— 这是接口的真实边界，见文件头 §备注。） -/
theorem loop_state4_witness (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b tail) {bs₀ : List Bool}
    (hlen₀ : bs₀.length = m) {K : ℕ}
    (hst : ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) bs₀ tail)).state = Sum.inr 4) :
    ∃ (t : ℕ) (s : List Bool), s.length = m ∧
      B.run t (homeBlanks B.start s tail) = homeBlanks B.reject s tail := by
  have hinv := revInv_allPT_gen B hblank hne hsA hsR hm h hlen₀ K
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
  · exact ⟨t, bs, hlen, hbody⟩
  · rw [hstate] at hst
    simp at hst

/-! ## 2. 补空白段的**任意输入**版（`c :: cs`）与 `closeTM` 接受的分段 -/

/-- 补空白，任意非空输入：`2|y|+2` 步 → 接受态上的「在家 + 一格空白」。 -/
theorem pad_run_gen (c : Bool) (cs : List Bool) :
    padBlankTM.run (2 * (c :: cs).length + 2) (padBlankTM.init (c :: cs)) =
      (⟨2, [none], some c, pack cs ++ [none]⟩ : Cfg (Fin 4) (Option Bool)) := by
  have hx : (c :: cs) ≠ [] := List.cons_ne_nil c cs
  have hinit : padBlankTM.init (c :: cs) = ⟨0, [], some c, pack cs⟩ := rfl
  have h1 : padBlankTM.run (cs.length + 1) ⟨0, [], some c, pack cs⟩ =
      ⟨0, pack ((c :: cs).reverse), none, []⟩ := by
    rw [pad_walkR cs [] c, pack_reverse, List.append_nil]
  have h2 := pad_step_turn (c :: cs) hx
  have h3 := pad_walkL ((c :: cs).dropLast).reverse ((c :: cs).getLast hx) [none]
  have h4 := pad_step_home (c :: cs) hx
  have hlen1 : cs.length + 1 = (c :: cs).length := by simp
  have hlen2 : (((c :: cs).dropLast).reverse).length + 1 = (c :: cs).length := by
    simp only [List.length_reverse, List.length_dropLast, List.length_cons]; omega
  have hpack := pad_pack_home (c :: cs) hx
  rw [hinit]
  rw [show 2 * (c :: cs).length + 2
      = (cs.length + 1) + (1 + (((((c :: cs).dropLast).reverse).length + 1) + 1)) by
    rw [hlen1, hlen2]; ring]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3]
  rw [hpack, h4]
  rfl

/-- 补空白「回家前一刻」，任意非空输入：`2|y|+1` 步时状态 `1`、头在左边的空白上。 -/
theorem pad_pre_gen (c : Bool) (cs : List Bool) :
    padBlankTM.run (2 * (c :: cs).length + 1) (padBlankTM.init (c :: cs)) =
      (⟨1, [], none, pack (c :: cs) ++ [none]⟩ : Cfg (Fin 4) (Option Bool)) := by
  have hne : (c :: cs) ≠ [] := List.cons_ne_nil c cs
  have hinit : padBlankTM.init (c :: cs) = ⟨0, [], some c, pack cs⟩ := rfl
  have h1 : padBlankTM.run (cs.length + 1) ⟨0, [], some c, pack cs⟩ =
      ⟨0, pack ((c :: cs).reverse), none, []⟩ := by
    rw [pad_walkR cs [] c, pack_reverse, List.append_nil]
  have h2 := pad_step_turn (c :: cs) hne
  have h3 := pad_walkL ((c :: cs).dropLast).reverse ((c :: cs).getLast hne) [none]
  have hlen1 : cs.length + 1 = (c :: cs).length := by simp
  have hlen2 : (((c :: cs).dropLast).reverse).length + 1 = (c :: cs).length := by
    simp only [List.length_reverse, List.length_dropLast, List.length_cons]; omega
  have hpack := pad_pack_home (c :: cs) hne
  have htot : 2 * (c :: cs).length + 1
      = (cs.length + 1) + (1 + ((((c :: cs).dropLast).reverse).length + 1)) := by
    rw [hlen1, hlen2]; ring
  rw [hinit, htot, TM.run_add, h1, TM.run_add, h2]
  exact h3.trans (by rw [hpack])

/-- 补空白机的安全半句（任意非空输入）：`2|y|+2` 步之前不停机。 -/
theorem pad_nonhalt_gen (c : Bool) (cs : List Bool) :
    ∀ i < 2 * (c :: cs).length + 2,
      (padBlankTM.run i (padBlankTM.init (c :: cs))).state ≠ padBlankTM.accept ∧
      (padBlankTM.run i (padBlankTM.init (c :: cs))).state ≠ padBlankTM.reject := by
  have hnh : ¬padBlankTM.halted
      (padBlankTM.run (2 * (c :: cs).length + 1) (padBlankTM.init (c :: cs))) := by
    rw [pad_pre_gen]
    simp [padBlankTM, TM.halted]
  intro i hi
  have hh := TM.not_halted_run_le padBlankTM (c := padBlankTM.init (c :: cs))
    (by omega : i ≤ 2 * (c :: cs).length + 1) hnh
  exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩

/-- **交接（任意输入）**：`closeTM` 跑 `2|y|+3` 步把带子交给 `loopTM B`，落到
「在家 + 一格空白」的入口（状态是 `loopTM B` 的起点）。 -/
theorem close_handoff_gen (B : TM Qb (Option Bool)) (c : Bool) (cs : List Bool) :
    ((closeTM B).run (2 * (c :: cs).length + 2 + 1)) ((closeTM B).init (c :: cs)) =
      (⟨Sum.inr (Sum.inl B.start), [none], some c, pack cs ++ [none]⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) := by
  simp only [closeTM]
  rw [show 2 * (c :: cs).length + 2 + 1 = (2 * (c :: cs).length + 2) + 1 by omega,
    TM.run_add,
    TM.seq_run_inl padBlankTM (loopTM B) (c :: cs) (2 * (c :: cs).length + 2)
      (fun i hi => pad_nonhalt_gen c cs i hi),
    pad_run_gen]
  exact TM.seq_step_accept padBlankTM (loopTM B) _ _ _

/-- 补空白段交棒之后，复合机状态 = `Sum.inr` 包住 `loopTM B` 从「在家 + 一格空白」入口跑的状态。 -/
theorem close_phase_state (B : TM Qb (Option Bool)) (c : Bool) (cs : List Bool) (K : ℕ) :
    ((closeTM B).run K
      (⟨Sum.inr (Sum.inl B.start), [none], some c, pack cs ++ [none]⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))).state
      = Sum.inr ((loopTM B).run K (homeBlanks (Sum.inl B.start) (c :: cs) 1)).state := by
  have hbl : padBlankTM.blank = (loopTM B).blank := by rw [pad_blank]; rfl
  simp only [closeTM]
  exact congrArg Cfg.state (seq_run_inr_any padBlankTM (loopTM B) hbl
    (⟨(loopTM B).start, [none], some c, pack cs ++ [none]⟩ :
      Cfg (Qb ⊕ Fin 6) (Option Bool)) K)

/-- 整台 `closeTM` 跑到枚举段第 `K` 步时的状态（补空白 + 交接各已结算）。 -/
theorem close_state_after (B : TM Qb (Option Bool)) (c : Bool) (cs : List Bool) (K : ℕ) :
    ((closeTM B).run ((2 * (c :: cs).length + 2 + 1) + K)
      ((closeTM B).init (c :: cs))).state
      = Sum.inr ((loopTM B).run K (homeBlanks (Sum.inl B.start) (c :: cs) 1)).state := by
  rw [TM.run_add, close_handoff_gen]
  exact close_phase_state B c cs K

/-- **`closeTM` 接受的分段**：`N` 步内接受 ⇒ `N ≥ 2m+3`，且枚举段某步状态是 `inr 4`。 -/
theorem close_accept_split (B : TM Qb (Option Bool)) {m N : ℕ} (_hm : 1 ≤ m)
    {c : Bool} {cs : List Bool} (hlen : (c :: cs).length = m)
    (hacc : ((closeTM B).run N ((closeTM B).init (c :: cs))).state = (closeTM B).accept) :
    ∃ K : ℕ, ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (c :: cs) 1)).state = Sum.inr 4 := by
  by_cases hN : N ≤ 2 * m + 2
  · exfalso
    have hst : ((closeTM B).run N ((closeTM B).init (c :: cs))).state
        = Sum.inl (padBlankTM.run N (padBlankTM.init (c :: cs))).state :=
      congrArg Cfg.state (TM.seq_run_inl padBlankTM (loopTM B) (c :: cs) N
        (fun j hj => pad_nonhalt_gen c cs j (by omega)))
    exact Sum.inl_ne_inr (hst.symm.trans hacc)
  · obtain ⟨K, hK⟩ : ∃ K, N = (2 * m + 2) + 1 + K := ⟨N - (2 * m + 2) - 1, by omega⟩
    refine ⟨K, ?_⟩
    rw [hK, show (2 * m + 2) + 1 + K = (2 * (c :: cs).length + 2 + 1) + K by
      rw [hlen], close_state_after] at hacc
    have hacc' : (Sum.inr ((loopTM B).run K
        (homeBlanks (Sum.inl B.start) (c :: cs) 1)).state : Fin 4 ⊕ (Qb ⊕ Fin 6))
        = (Sum.inr (Sum.inr 4) : Fin 4 ⊕ (Qb ⊕ Fin 6)) := hacc
    exact Sum.inr.inj hacc'

/-! ## 3. 剥段：整链接受 ⇒ `closeTM` 从理想入口接受 -/

/-- **整链接受的分段**：`stripTM ▸ closeTM` 在 `T` 步接受 ⇒ 剥段 `K₁` 步之内不可能
（那段时间状态一直在左半边）；故 `T = K₁ + 1 + N`，且 `closeTM` 从**理想入口**
`init (c :: cs)` 跑 `N` 步后接受。 -/
theorem stripClose_accept_split (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (hlen : (c :: cs).length = m) {T : ℕ}
    (hacc : ((stripCloseTM B l.length).run T
      ((stripCloseTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).state
      = (stripCloseTM B l.length).accept) :
    ∃ N : ℕ,
      ((closeTM B).run N ((closeTM B).init (c :: cs))).state = (closeTM B).accept := by
  by_cases hT : T ≤ (m + 1) + (l.sum + l.length)
  · exfalso
    exact stripClose_safe_le B m hm l hl a as c cs htab T hT (Or.inl hacc)
  · obtain ⟨N, hN⟩ : ∃ N, T = ((m + 1) + (l.sum + l.length)) + 1 + N :=
      ⟨T - ((m + 1) + (l.sum + l.length)) - 1, by omega⟩
    refine ⟨N, ?_⟩
    rw [hN, stripClose_run_state B m hm l hl a as c cs htab N] at hacc
    exact Sum.inr.inj hacc

/-! ## 4. 主定理：整链接受 ⇒ 存在被拒候选 -/

/-- **T7 反向定理（端到端）**：整链 `stripTM ▸ closeTM B` 从**真实输入编码**
`encInput m tab (c :: cs)` 跑到接受态 ⇒ 存在 `k < 2^m`、候选 `s`（长度 `m`，就是第 `k` 个候选）
与 `t`，使内层机 `B` 在 `s` 上**拒绝**。这是「不会乱接受」的严格版本。 -/
theorem stripClose_accept_witness (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b 1)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (hlen : (c :: cs).length = m) {T : ℕ}
    (hacc : ((stripCloseTM B l.length).run T
      ((stripCloseTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).state
      = (stripCloseTM B l.length).accept) :
    ∃ (t : ℕ) (s : List Bool), s.length = m ∧
      B.run t (homeBlanks B.start s 1) = homeBlanks B.reject s 1 := by
  obtain ⟨N, hN⟩ := stripClose_accept_split B m hm l hl a as c cs htab hlen hacc
  obtain ⟨K, hK⟩ := close_accept_split B hm hlen hN
  exact loop_state4_witness B hblank hne hsA hsR hm h hlen hK

/-! ## 5. 正向（补齐判定）：被拒候选 ⇒ 整链接受（规范输入 = 全 0 候选） -/

/-- **T7 正向定理（端到端）**：若存在长度 `m` 的候选 `s` 被内层机拒绝，则整链从
**规范输入** `encInput m tab (replicate m false)`（候选段 = 第 0 个候选）出发，某一步到达接受态。

候选区取全 0 是必要的：`loopTM` 的枚举从带上的值开始往上加，若候选段是 `y`，它只枚举
`[b2n y, 2^m)`。所以「∃ 被拒候选」只有在 `y = 0` 时才保证会被走到。 -/
theorem stripClose_accepts_of_reject (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b 1)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) {t₀ : ℕ} {s : List Bool}
    (hlen : s.length = m)
    (hbody : B.run t₀ (homeBlanks B.start s 1) = homeBlanks B.reject s 1) :
    ∃ T : ℕ,
      ((stripCloseTM B l.length).run T
        ((stripCloseTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
        = (stripCloseTM B l.length).accept := by
  -- 把 `s` 认成第 `b2n s` 个候选
  have hlt : b2n s < 2 ^ m := by
    have := b2n_lt s
    rwa [hlen] at this
  obtain ⟨s', hinc', hval', hlen'⟩ := enum_candidates m (b2n s) hlt
  have hs' : s' = s := b2n_inj s' s (by rw [hlen', hlen]) hval'
  rw [hs'] at hinc'
  -- 枚举层：被拒 ⇒ 接受（`loop_decidesPT` 正向）
  obtain ⟨K, s'', hK⟩ := (loop_decidesPT B hblank hne hsA hsR hm h).2
    ⟨b2n s, t₀, s, hlt, hinc', hbody⟩
  have hnr := loop_noReject_of_run B hK
  have hclose := closeTM_run_from_handoff B hm (homeBlanks (Sum.inr 4) s'' 1) hK
    (fun i hi => hnr i (by omega))
  have hstate : ((closeTM B).run ((2 * m + 2) + 1 + K)
      ((closeTM B).init (List.replicate m false))).state = (closeTM B).accept := by
    rw [hclose, seqWrap_homeBlanks, closeTM_accept_eq]
    rfl
  -- 规范输入改写成 `c :: cs` 形（剥段的入口）
  have hstate' : ((closeTM B).run ((2 * m + 2) + 1 + K)
      ((closeTM B).init (false :: List.replicate (m - 1) false))).state
      = (closeTM B).accept := by
    rw [← replicate_false_cons hm]
    exact hstate
  have hT := stripClose_accepts B m hm l hl a as false (List.replicate (m - 1) false) htab
    ((2 * m + 2) + 1 + K) hstate'
  rw [replicate_false_cons hm]
  exact ⟨_, hT⟩

/-! ## 6. 端到端判定（双向，规范输入） -/

/-- **T7 判定定理（真输入编码，双向，规范输入）**：

整链 `stripTM ▸ closeTM B` 从 `encInput m tab (replicate m false)` 出发**能到接受态**
⟺ 存在长度 `m` 的候选，被内层机 `B` 拒绝。

前提只有接口束 `CleanHaltsPTB B m b 1`（真验证器 `Bpar` 满足：`Bpar_cleanHaltsPTB`）。
反向（安全，`stripClose_accept_witness`）对**任意**候选段都成立；正向（完备）需要候选段
取第 0 个（枚举窗口 `[0, 2^m)` 才覆盖全部候选）。 -/
theorem stripClose_decides (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b 1)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    (∃ T : ℕ,
        ((stripCloseTM B l.length).run T
          ((stripCloseTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
          = (stripCloseTM B l.length).accept)
      ↔ (∃ (t : ℕ) (s : List Bool), s.length = m ∧
            B.run t (homeBlanks B.start s 1) = homeBlanks B.reject s 1) := by
  constructor
  · rintro ⟨T, hT⟩
    rw [show List.replicate m false = false :: List.replicate (m - 1) false from
      replicate_false_cons hm] at hT
    exact stripClose_accept_witness B hblank hne hsA hsR hm h l hl a as false
      (List.replicate (m - 1) false) htab
      (by simp only [List.length_cons, List.length_replicate]; omega) hT
  · rintro ⟨t₀, s, hlen, hbody⟩
    exact stripClose_accepts_of_reject B hblank hne hsA hsR hm h l hl a as htab hlen hbody

/-! ## 8. 接口对齐：逐轮数据（T3 交得出来的东西）⇒ `CleanHaltsPTB`

`EnumCandLen` 把「内层机对某个候选的行为」写成 `AcceptRound` / `RejectRound`（逐轮数据，
T3 那侧交得出来的形状）。这里证：这组**逐轮数据**与 `stripClose_decides` 吃的接口束
`CleanHaltsPTB` 是同一个东西 —— 两者只差一次打包，没有信息损失。 -/

/-- **逐轮数据 ⇒ 接口束**：每个长度 `m` 的候选要么被干净接受、要么被干净拒绝（`≤ b` 步）
⇒ `CleanHaltsPTB B m b tail`。 -/
theorem cleanHaltsPTB_of_rounds (B : TM Qb (Option Bool)) {m b tail : ℕ}
    (h : ∀ (bs : List Bool), bs.length = m →
      EnumChain.AcceptRound B b tail bs ∨ EnumChain.RejectRound B b tail bs) :
    CleanHaltsPTB B m b tail := by
  intro bs hlen
  rcases h bs hlen with ⟨t, htb, hacc, hsafe⟩ | ⟨t, htb, hrej, hsafe⟩
  · exact ⟨t, htb, Or.inl hacc, hsafe⟩
  · exact ⟨t, htb, Or.inr hrej, hsafe⟩

/-- **端到端判定（逐轮数据版）**：把 `stripClose_decides` 的接口束换成 `EnumCandLen` 的
逐轮数据 —— 这就是 T3 验证器那侧真要交的东西（不需要逐字回原位那条假接口）。 -/
theorem stripClose_decides_rounds (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b : ℕ} (hm : 1 ≤ m)
    (hr : ∀ (bs : List Bool), bs.length = m →
      EnumChain.AcceptRound B b 1 bs ∨ EnumChain.RejectRound B b 1 bs)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    (∃ T : ℕ,
        ((stripCloseTM B l.length).run T
          ((stripCloseTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
          = (stripCloseTM B l.length).accept)
      ↔ (∃ (t : ℕ) (s : List Bool), s.length = m ∧
            B.run t (homeBlanks B.start s 1) = homeBlanks B.reject s 1) :=
  stripClose_decides B hblank hne hsA hsR hm (cleanHaltsPTB_of_rounds B hr) l hl a as htab

/-! ## 7. `#eval` 实测（真机真跑）

用真验证器 `Bpar`（偶候接受 / 奇候拒绝）、`m = 2`、表 `l = [1]`（`T = 1` 段一元），
候选段取第 0 个候选 `[false, false]`。按 §5 的公式终点应是

`(m+1) + (l.sum + l.length) + 1 + ((2m+2) + 1 + K)` = `3 + 2 + 1 + (7 + 18)` = **31** 步。

跑出来：31 步、状态 `Sum.inr (Sum.inr 4)`（整链接受）。 -/

#eval (let r := EnumLoop.untilHalt (stripCloseTM Bpar 1) (encInput 2 (CodeBits.unary 1) [false, false])
       s!"chain Bpar m=2 T=1: {r.1} 步 | {EnumLoop.showCfg r.2}")

end EnumInit
end PvsNP
