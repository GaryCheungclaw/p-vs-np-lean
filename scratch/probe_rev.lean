import PvsNP.EnumLoop

/-! 反向定理草稿：本机接受 ⇒ 某一轮内层机拒绝 -/

set_option maxRecDepth 100000

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 打包：内层机格局 ↔ 左半边 -/

/-- 把内层机（任意字母表 `Option Bool`）的格局打包进 `Qb ⊕ Fin 6` 的左半边。 -/
def wrapInl {Q : Type} (c : Cfg Q (Option Bool)) : Cfg (Q ⊕ Fin 6) (Option Bool) :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

theorem wrapInl_homeAt {Q : Type} (q : Q) (bs : List Bool) :
    wrapInl (homeAt q bs) = homeAt (Sum.inl q) bs := (homeAt_inl q bs).symm

theorem wrapInl_state {Q : Type} (c : Cfg Q (Option Bool)) :
    (wrapInl c).state = Sum.inl c.state := rfl

/-- 包装后单步 = 内层机单步再包装（内层机没停时）。 -/
theorem loop_step_wrap (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    {c : Cfg Qb (Option Bool)} (hacc : c.state ≠ B.accept) (hrej : c.state ≠ B.reject) :
    (loopTM B).step (wrapInl c) = wrapInl (B.step c) := by
  obtain ⟨q, l, a, r⟩ := c
  exact loop_step_inl B hblank hacc hrej l a r

/-- 「在家」形状下的两个交接（单步版）。 -/
theorem loop_step_home_accept (B : TM Qb (Option Bool)) (bs : List Bool) :
    (loopTM B).step (homeAt (Sum.inl B.accept) bs) = homeAt (Sum.inr 1) bs := by
  cases bs <;> simp [homeAt, homeT, TM.step, TM.halted, loopTM, TM.move]

theorem loop_step_home_reject (B : TM Qb (Option Bool)) (hne : B.reject ≠ B.accept)
    (bs : List Bool) :
    (loopTM B).step (homeAt (Sum.inl B.reject) bs) = homeAt (Sum.inr 4) bs := by
  cases bs <;> simp [homeAt, homeT, TM.step, TM.halted, loopTM, TM.move, hne]

/-- 「在家」起点走一步 = 内层机走一步（包装形）。 -/
theorem loop_step_home_start (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (bs : List Bool) :
    (loopTM B).step (homeAt (Sum.inl B.start) bs) = wrapInl (B.run 1 (homeAt B.start bs)) := by
  have hA : (homeAt B.start bs).state ≠ B.accept := by simpa [homeAt_state_self] using hsA
  have hR : (homeAt B.start bs).state ≠ B.reject := by simpa [homeAt_state_self] using hsR
  rw [← wrapInl_homeAt, loop_step_wrap B hblank hA hR]
  rfl

/-! ## 位串 ↔ 「在家」形状的单射 -/

theorem pack_inj : ∀ (bs cs : List Bool), pack bs = pack cs → bs = cs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [pack] at h
  | _ :: _, [], h => by simp [pack] at h
  | b :: bs, c :: cs, h => by
    simp only [pack_cons, List.cons.injEq, Option.some.injEq] at h
    obtain ⟨hb, hrest⟩ := h
    subst hb
    rw [pack_inj bs cs hrest]

theorem homeAt_inj {Q : Type} {q q' : Q} {bs bs' : List Bool}
    (h : homeAt q bs = homeAt q' bs') : q = q' ∧ bs = bs' := by
  have hq : q = q' := by
    have := congrArg Cfg.state h
    simpa [homeAt_state_self] using this
  refine ⟨hq, ?_⟩
  cases bs with
  | nil =>
    cases bs' with
    | nil => rfl
    | cons c cs =>
      have hh := congrArg Cfg.head h
      simp [homeAt, homeT] at hh
  | cons b bs =>
    cases bs' with
    | nil =>
      have hh := congrArg Cfg.head h
      simp [homeAt, homeT] at hh
    | cons c cs =>
      have hr := congrArg Cfg.right h
      simp only [homeAt, homeT] at hr
      have hb : b = c := by
        have hh := congrArg Cfg.head h
        simp only [homeAt, homeT] at hh
        simpa using hh
      subst hb
      rw [pack_inj bs cs hr]

theorem homeAt_state_inj {Q : Type} {q q' : Q} {bs : List Bool}
    (h : homeAt q bs = homeAt q' bs) : q = q' := (homeAt_inj h).1

/-! ## 内层机接口 -/

/-- **内层机「干净停机」**：每个长度 `m` 的候选，从「在家」出发，在某个首次时刻
停在接受态或拒绝态，且**带子逐字回原位**（`homeAt q bs`），之前不停机。 -/
def CleanHalts (B : TM Qb (Option Bool)) (m : ℕ) : Prop :=
  ∀ (bs : List Bool), bs.length = m →
    ∃ t, (B.run t (homeAt B.start bs) = homeAt B.accept bs ∨
          B.run t (homeAt B.start bs) = homeAt B.reject bs) ∧
      ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
               (B.run i (homeAt B.start bs)).state ≠ B.reject

/-- 干净停机 ⇒ 停机时刻 ≥ 1（起点本身不是停机态）。 -/
theorem one_le_haltTime {B : TM Qb (Option Bool)} {bs : List Bool}
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) {t : ℕ}
    (h : B.run t (homeAt B.start bs) = homeAt B.accept bs ∨
         B.run t (homeAt B.start bs) = homeAt B.reject bs) : 1 ≤ t := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rw [h0] at h
    simp only [TM.run] at h
    rcases h with h | h
    · exact absurd (homeAt_state_inj h) hsA
    · exact absurd (homeAt_state_inj h) hsR
  · exact hpos

/-- `inc bs = none` 且长度 `m` ⇒ 全 1。 -/
theorem inc_none_eq_replicate {m : ℕ} {bs : List Bool} (hlen : bs.length = m)
    (h : inc bs = none) : bs = List.replicate m true := by
  have h1 : b2n bs = 2 ^ bs.length - 1 := (inc_none_iff bs).mp h
  apply b2n_inj
  · rw [hlen]; simp
  · rw [h1, hlen, b2n_true]

/-! ## 反向不变量 -/

/-- 反向分析的中间不变量（四种形态）：

1. 内层机那半边正在跑某个候选（`wrapInl (B.run i …)`，`i ≤ t`，`t` 是首次停机时刻）；
2. 计数器那半边正在自增（跑自 `homeAt (inr 1) bs` 的第 `j` 步，`j ≤ k₁`，
   `k₁` 处或是回到下一轮起点、或是溢出）；
3. 本机已接受（`homeAt (inr 4) bs`，且**带着见证**：内层机在这个候选上拒绝）；
4. 本机已拒绝（`inr 2`，溢出）。 -/
def revInv (B : TM Qb (Option Bool)) (m : ℕ) (c : Cfg (Qb ⊕ Fin 6) (Option Bool)) : Prop :=
  (∃ (bs : List Bool) (t i : ℕ), bs.length = m ∧
      (B.run t (homeAt B.start bs) = homeAt B.accept bs ∨
       B.run t (homeAt B.start bs) = homeAt B.reject bs) ∧
      (∀ j < t, (B.run j (homeAt B.start bs)).state ≠ B.accept ∧
                (B.run j (homeAt B.start bs)).state ≠ B.reject) ∧
      i ≤ t ∧ c = wrapInl (B.run i (homeAt B.start bs)))
  ∨ (∃ (bs : List Bool) (j k₁ : ℕ), bs.length = m ∧ j ≤ k₁ ∧
      c = (loopTM B).run j (homeAt (Sum.inr 1) bs) ∧
      ((∃ bs', bs'.length = m ∧
          (loopTM B).run k₁ (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) bs')
       ∨ ((loopTM B).run k₁ (homeAt (Sum.inr 1) bs)).state = Sum.inr 2))
  ∨ (∃ (bs : List Bool) (t : ℕ), bs.length = m ∧
      c = homeAt (Sum.inr 4) bs ∧ B.run t (homeAt B.start bs) = homeAt B.reject bs)
  ∨ c.state = (Sum.inr 2 : Qb ⊕ Fin 6)

theorem revInv_zero (B : TM Qb (Option Bool)) (m : ℕ) (hc : CleanHalts B m) :
    revInv B m (homeAt (Sum.inl B.start) (List.replicate m false)) := by
  obtain ⟨t, hstop, hsafe⟩ := hc (List.replicate m false) (by simp)
  refine Or.inl ⟨List.replicate m false, t, 0, by simp, hstop, hsafe, Nat.zero_le t, ?_⟩
  show homeAt (Sum.inl B.start) (List.replicate m false) =
    wrapInl (B.run 0 (homeAt B.start (List.replicate m false)))
  rw [show B.run 0 (homeAt B.start (List.replicate m false))
    = homeAt B.start (List.replicate m false) from rfl]
  exact (wrapInl_homeAt B.start _).symm

/-- **不变量一步保持**。 -/
theorem revInv_step (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (m : ℕ) (hc : CleanHalts B m) {c : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hinv : revInv B m c) : revInv B m ((loopTM B).step c) := by
  rcases hinv with ⟨bs, t, i, hlen, hstop, hsafe, hit, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · -- 形态 1：内层机那半边
    by_cases hlt : i < t
    · -- 还在跑：跟着 `B` 走一步
      have hA : (B.run i (homeAt B.start bs)).state ≠ B.accept := (hsafe i hlt).1
      have hR : (B.run i (homeAt B.start bs)).state ≠ B.reject := (hsafe i hlt).2
      refine Or.inl ⟨bs, t, i + 1, hlen, hstop, hsafe, by omega, ?_⟩
      rw [heq, TM.run_succ]
      exact loop_step_wrap B hblank hA hR
    · -- `i = t`：交接
      have hit' : i = t := by omega
      subst hit'
      rcases hstop with hacc | hrej
      · -- 内层机接受 ⇒ 进计数器
        have hstep : (loopTM B).step c = homeAt (Sum.inr 1) bs := by
          rw [heq, hacc, wrapInl_homeAt]
          exact loop_step_home_accept B bs
        rcases hinc : inc bs with _ | bs'
        · -- 全 1：计数器溢出（终点 `inr 2`）
          have hrep : bs = List.replicate m true := inc_none_eq_replicate hlen hinc
          subst hrep
          refine Or.inr (Or.inl ⟨List.replicate m true, 0, m + 1, by simp, Nat.zero_le _,
            ?_, Or.inr ?_⟩)
          · rw [hstep]; rfl
          · rw [loop_overflow B m]
        · -- 进位：交回下一轮起点
          obtain ⟨k₁, -, hrun⟩ := loop_round B bs bs' hinc
          have hlen' : bs'.length = m := by
            rw [← hlen]; exact inc_length bs bs' hinc
          refine Or.inr (Or.inl ⟨bs, 0, k₁, hlen, Nat.zero_le _, ?_,
            Or.inl ⟨bs', hlen', by simpa using hrun⟩⟩)
          rw [hstep]; rfl
      · -- 内层机拒绝 ⇒ 本机接受（带见证）
        refine Or.inr (Or.inr (Or.inl ⟨bs, i, hlen, ?_, hrej⟩))
        rw [heq, hrej, wrapInl_homeAt]
        exact loop_step_home_reject B hne bs
  · -- 形态 2：计数器那半边
    by_cases hlt : j < k₁
    · -- 还在自增：沿轨迹再走一步（终点不变）
      refine Or.inr (Or.inl ⟨bs, j + 1, k₁, hlen, by omega, ?_, hend⟩)
      rw [heq, TM.run_succ]
    · -- `j = k₁`：到达终点
      have hjeq : j = k₁ := by omega
      subst hjeq
      rcases hend with ⟨bs', hlen', hk₁⟩ | hst2
      · -- 终点是下一轮起点 ⇒ 转入内层机形态（`i = 1`）
        have hstep : (loopTM B).step c = wrapInl (B.run 1 (homeAt B.start bs')) := by
          rw [heq, hk₁]
          exact loop_step_home_start B hblank hsA hsR bs'
        obtain ⟨t, hstop, hsafe⟩ := hc bs' hlen'
        exact Or.inl ⟨bs', t, 1, hlen', hstop, hsafe, one_le_haltTime hsA hsR hstop, hstep⟩
      · -- 终点是溢出（`inr 2`）⇒ 已停机，转入形态 4
        have hstate2 : c.state = (Sum.inr 2 : Qb ⊕ Fin 6) := by
          rw [heq]; exact hst2
        have hhalt : (loopTM B).halted c := Or.inr hstate2
        refine Or.inr (Or.inr (Or.inr ?_))
        rw [TM.step_of_halted (M := loopTM B) hhalt]
        exact hstate2
  · -- 形态 3：已接受，停机态是永驻点
    have hhalt : (loopTM B).halted c := by
      rw [heq]
      exact Or.inl (homeAt_state_self (Sum.inr 4) bs)
    refine Or.inr (Or.inr (Or.inl ⟨bs, t, hlen, ?_, hbody⟩))
    rw [TM.step_of_halted (M := loopTM B) hhalt]
    exact heq
  · -- 形态 4：已拒绝（溢出），同样是永驻点
    have hhalt : (loopTM B).halted c := Or.inr hstate
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [TM.step_of_halted (M := loopTM B) hhalt]
    exact hstate

/-- **不变量沿轨迹不变**。 -/
theorem revInv_all (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (m : ℕ) (hc : CleanHalts B m) (K : ℕ) :
    revInv B m ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  induction K with
  | zero => exact revInv_zero B m hc
  | succ K ih =>
    rw [TM.run_succ]
    exact revInv_step B hblank hne hsA hsR m hc ih

/-- **反向定理：本机停在接受态 ⇒ 某个候选上内层机拒绝**（不是「对所有」，是「存在」）。

`CleanHalts` 是内层机的接口假设：每个长度 `m` 的候选从「在家」出发都能在某个首次时刻
停在接受/拒绝态且**带子逐字回原位**。没有这条，本机可能在带子被弄乱的格局上接受，
反向结论就不成立。 -/
theorem loop_accepts_only_on_reject (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (m : ℕ) (hc : CleanHalts B m) {K : ℕ} {s : List Bool}
    (hK : (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
      = homeAt (Sum.inr 4) s) :
    ∃ (k t : ℕ), k < 2 ^ m ∧ incN k (List.replicate m false) = some s ∧
      B.run t (homeAt B.start s) = homeAt B.reject s := by
  have hinv := revInv_all B hblank hne hsA hsR m hc K
  rw [hK] at hinv
  rcases hinv with ⟨bs, t, i, hlen, hstop, hsafe, hit, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · -- 形态 1：状态在 `inl` 半边，与终点 `inr 4` 冲突
    have h := congrArg Cfg.state heq
    simp [wrapInl, homeAt_state_self] at h
  · -- 形态 2：计数器段永远不会出现接受态（接受态是永驻点，而段末不是）
    have hstate4 : ((loopTM B).run j (homeAt (Sum.inr 1) bs)).state = Sum.inr 4 := by
      rw [← heq, homeAt_state_self]
    have hfrozen : (loopTM B).run k₁ (homeAt (Sum.inr 1) bs)
        = (loopTM B).run j (homeAt (Sum.inr 1) bs) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
      rw [hd, TM.run_add]
      exact TM.run_of_halted (loopTM B) (Or.inl hstate4) d
    rcases hend with ⟨bs', hlen', hk₁⟩ | hst2
    · have hh : (loopTM B).run j (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) bs' := by
        rw [← hfrozen]; exact hk₁
      have := congrArg Cfg.state hh
      rw [hstate4, homeAt_state_self] at this
      simp at this
    · rw [hfrozen, hstate4] at hst2
      simp at hst2
  · -- 形态 3：本机接受，见证就在手边
    have hs : s = bs := (homeAt_inj heq).2
    have hlt : b2n bs < 2 ^ m := by
      have := b2n_lt bs
      rwa [hlen] at this
    obtain ⟨s', hinc', hval', hlen'⟩ := enum_candidates m (b2n bs) hlt
    have hs' : s' = bs := b2n_inj s' bs (by rw [hlen', hlen]) hval'
    rw [hs'] at hinc'
    rw [hs]
    exact ⟨b2n bs, t, hlt, hinc', hbody⟩
  · -- 形态 4：状态是 `inr 2`，与 `inr 4` 冲突
    simp [homeAt_state_self] at hstate

end EnumLoop
end PvsNP