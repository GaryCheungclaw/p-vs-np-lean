import PvsNP.EnumInner

/-!
# T7 · 甲路线：枚举循环的接口重述到「在家伙 + `tail` 格尾随空白」

入口形状 `homeBlanks q bs tail`（定义在 `EnumInner`），出口同形状；`tail` 是显式参数，
真验证器 `Bpar` 那台取 `tail = 1`（`Bpar_run_blanksOne`）。旧文件 `EnumLoop.lean`
一行未动：本文件所有定理新名带 `PT` 后缀。

多出来的尾随空白只在「全 1 溢出」那一步被计数器读到；读到的是 `none`，行为仍是
「写 `0`、落本机拒绝态」，只是溢出后还剩 `tail-1` 格空白 —— 引理 `loop_overflow_step_b`
/ `loop_overflow_chain_b`，这是重述里唯一有语义内容的地方。

步数一律看定理陈述（文件头不抄数字）。
-/

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. `homeBlanks` 的形状与投影 -/

@[simp] theorem homeBlanks_nil {Q : Type} (q : Q) (k : ℕ) :
    homeBlanks q ([] : List Bool) k = ⟨q, [none], none, List.replicate k none⟩ := rfl

@[simp] theorem homeBlanks_cons {Q : Type} (q : Q) (b : Bool) (rest : List Bool) (k : ℕ) :
    homeBlanks q (b :: rest) k =
      ⟨q, [none], some b, pack rest ++ List.replicate k none⟩ := rfl

/-- `homeBlanks` 的状态投影。 -/
theorem homeBlanks_state_self {Q : Type} (q : Q) (bs : List Bool) (k : ℕ) :
    (homeBlanks q bs k).state = q := by
  cases bs <;> rfl

/-- 打包进 `Q ⊕ Fin 6` 左半边 = 先在 `Q` 里取「在家 + 空白」再包装。 -/
theorem wrapInl_homeBlanks {Q : Type} (q : Q) (bs : List Bool) (k : ℕ) :
    wrapInl (homeBlanks q bs k) = homeBlanks (Sum.inl q) bs k := by
  cases bs <;> rfl

/-- 「在家 + 空白」格局在 `inl` 半边永远不停机。 -/
theorem homeBlanks_nonhalt_inl (B : TM Qb (Option Bool)) (q : Qb) (bs : List Bool) (k : ℕ) :
    ¬(loopTM B).halted (homeBlanks (Sum.inl q) bs k) := by
  cases bs with
  | nil => simpa only [homeBlanks_nil] using loop_nonhalt_inl B q _ _ _
  | cons b rest => simpa only [homeBlanks_cons] using loop_nonhalt_inl B q _ _ _

/-- 「在家 + 空白」格局在计数器态 1 不停机。 -/
theorem homeBlanks_nonhalt_inr1 (B : TM Qb (Option Bool)) (bs : List Bool) (k : ℕ) :
    ¬(loopTM B).halted (homeBlanks (Sum.inr 1) bs k) := by
  cases bs with
  | nil =>
    simpa only [homeBlanks_nil] using loop_nonhalt_inr B 1 (by decide) (by decide) _ _ _
  | cons b rest =>
    simpa only [homeBlanks_cons] using loop_nonhalt_inr B 1 (by decide) (by decide) _ _ _

/-! ## 2. 溢出的语义内容：读到的是 `none`，仍落拒绝态，尾随空白剩 `tail-1` -/

/-- **多出的空白只在溢出这一步被读到**：计数器状态 1 带着最后的 `1` 向右，
右边有 `k` 格**实际存在**的空白（而不是「带子到头」）时，走的仍是同一步
（写 `0`、右移），再一步读到 `none` 落本机拒绝态；尾随空白剩 `k-1` 格
（`k = 0` 时与 `loop_overflow_step` 逐字相同）。 -/
theorem loop_overflow_step_b (B : TM Qb (Option Bool)) (L : List (Option Bool)) :
    ∀ k : ℕ,
      (loopTM B).run 2 ⟨Sum.inr 1, L, some true, List.replicate k none⟩ =
        ⟨Sum.inr 2, some false :: L, none, List.replicate (k - 1) none⟩
  | 0 => by simpa using loop_overflow_step B L
  | k + 1 => by
    rw [List.replicate_succ]
    simp [TM.run, TM.step, TM.halted, loopTM, TM.move]

/-- **溢出主链（带尾随空白）**：`j` 个 1 之后撞上 `k` 格实际空白 —— 仍写 `0` 出新格、
落本机拒绝态，尾随空白剩 `k-1` 格。 -/
theorem loop_overflow_chain_b (B : TM Qb (Option Bool)) (L : List (Option Bool)) :
    ∀ (j k : ℕ),
      (loopTM B).run (j + 2) ⟨Sum.inr 1, L, some true,
          List.replicate j (some true) ++ List.replicate k none⟩ =
        ⟨Sum.inr 2, List.replicate (j + 1) (some false) ++ L, none,
          List.replicate (k - 1) none⟩
  | 0, k => by simpa using loop_overflow_step_b B L k
  | j + 1, k => by
    have hstep : (loopTM B).run 1 ⟨Sum.inr 1, L, some true,
        List.replicate (j + 1) (some true) ++ List.replicate k none⟩ =
        ⟨Sum.inr 1, some false :: L, some true,
          List.replicate j (some true) ++ List.replicate k none⟩ := by
      rw [List.replicate_succ, List.cons_append]
      simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, hstep,
      loop_overflow_chain_b B (some false :: L) j k]
    simp [List.replicate_succ, List.cons_append, PvsNP.replicate_append_cons]

/-- **溢出（重述版）**：全 1 候选从「在家 + `tail` 格空白」跑满，落本机拒绝态；
带子上的 `0` 段与原来逐字相同，尾随空白剩 `tail-1` 格。 -/
theorem loop_overflowPT (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) (tail : ℕ) :
    (loopTM B).run (m + 1) (homeBlanks (Sum.inr 1) (List.replicate m true) tail) =
      ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none,
        List.replicate (tail - 1) none⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hcfg : homeBlanks (Sum.inr 1) (List.replicate (k + 1) true) tail =
      (⟨Sum.inr 1, [none], some true,
        List.replicate k (some true) ++ List.replicate tail none⟩ :
        Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
    rw [List.replicate_succ]
    simp [homeBlanks, homeAt, homeT, pack, List.map]
  rw [hcfg]
  exact loop_overflow_chain_b B [none] k tail

/-! ## 3. 一轮：自增 / 交接（全部在 `homeBlanks` 形上） -/

/-- **一轮自增（重述版）**：`inc bs = some s` 时（不是全 1，撞不到尾随空白），
从「在家 + `tail` 格空白」出发回到内层机起点，空白格数一格不少。 -/
theorem loop_roundPT (B : TM Qb (Option Bool)) (bs s : List Bool) (hinc : inc bs = some s)
    (tail : ℕ) :
    ∃ k, k ≤ 2 * bs.length + 6 ∧
      (loopTM B).run k (homeBlanks (Sum.inr 1) bs tail)
        = homeBlanks (Sum.inl B.start) s tail := by
  cases bs with
  | nil => simp [inc] at hinc
  | cons w rest =>
    cases w with
    | false =>
      simp only [inc, Option.some.injEq] at hinc
      subst hinc
      refine ⟨4, by simp only [List.length_cons]; omega, ?_⟩
      rw [homeBlanks_cons, homeBlanks_cons]
      exact loop_cycle_zero B (pack rest ++ List.replicate tail none)
    | true =>
      obtain ⟨j, R', hR, hs⟩ := inc_true_split rest s hinc
      refine ⟨2 * j + 6, ?_, ?_⟩
      · rw [hR]; simp [List.length_append, List.length_replicate]; omega
      · rw [hR, hs]
        show (loopTM B).run (2 * j + 6)
            ⟨Sum.inr 1, [none], some true,
              pack (List.replicate j true ++ false :: R') ++ List.replicate tail none⟩ =
          ⟨Sum.inl B.start, [none], some false,
            pack (List.replicate j false ++ true :: R') ++ List.replicate tail none⟩
        simpa [pack, List.map, homeT, pack_append, pack_replicate, List.replicate_succ,
          List.cons_append, List.append_assoc]
          using loop_cycle_carry B j (pack R' ++ List.replicate tail none)

/-- 交接：内层机接受态 → 计数器（开始自增），空白格数不变。 -/
theorem loop_handoffPT (B : TM Qb (Option Bool)) (bs : List Bool) (tail : ℕ) :
    (loopTM B).run 1 (homeBlanks (Sum.inl B.accept) bs tail)
      = homeBlanks (Sum.inr 1) bs tail := by
  cases bs <;> simp [homeBlanks, TM.run, TM.step, TM.halted, loopTM, TM.move]

/-- 交接：内层机拒绝态 → 本机接受态（带子原样，空白格数不变）。 -/
theorem loop_handoff_rejectPT (B : TM Qb (Option Bool)) (hne : B.reject ≠ B.accept)
    (bs : List Bool) (tail : ℕ) :
    (loopTM B).run 1 (homeBlanks (Sum.inl B.reject) bs tail)
      = homeBlanks (Sum.inr 4) bs tail := by
  cases bs <;> simp [homeBlanks, TM.run, TM.step, TM.halted, loopTM, TM.move, hne]

/-- 内层机那一段（`homeBlanks` 形）：与 `B` 自己的 run 逐步同步。 -/
theorem loop_run_inner_toPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs : List Bool) (t : ℕ) (q : Qb) (tail : ℕ)
    (hbody : B.run t (homeBlanks B.start bs tail) = homeBlanks q bs tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject) :
    (loopTM B).run t (homeBlanks (Sum.inl B.start) bs tail)
      = homeBlanks (Sum.inl q) bs tail := by
  cases bs with
  | nil =>
    rw [homeBlanks_nil, homeBlanks_nil]
    refine (loop_run_inl B hblank (homeBlanks B.start [] tail) t hsafe).trans ?_
    rw [hbody]
    rfl
  | cons b rest =>
    rw [homeBlanks_cons, homeBlanks_cons]
    refine (loop_run_inl B hblank (homeBlanks B.start (b :: rest) tail) t hsafe).trans ?_
    rw [hbody]
    rfl

/-- 一轮的前半段（内层机接受）：`t` 步 + 交接 1 步，落在计数器态 1。 -/
theorem loop_head_runPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs : List Bool) (t : ℕ) (tail : ℕ)
    (hbody : B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject) :
    (loopTM B).run (t + 1) (homeBlanks (Sum.inl B.start) bs tail)
      = homeBlanks (Sum.inr 1) bs tail := by
  rw [TM.run_add, loop_run_inner_toPT B hblank bs t B.accept tail hbody hsafe, loop_handoffPT]

/-- 一轮的前半段（内层机拒绝）：`t` 步 + 交接 1 步，落在本机接受态。 -/
theorem loop_head_run_rejectPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (bs : List Bool) (t : ℕ) (tail : ℕ)
    (hbody : B.run t (homeBlanks B.start bs tail) = homeBlanks B.reject bs tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject) :
    (loopTM B).run (t + 1) (homeBlanks (Sum.inl B.start) bs tail)
      = homeBlanks (Sum.inr 4) bs tail := by
  rw [TM.run_add, loop_run_inner_toPT B hblank bs t B.reject tail hbody hsafe,
    loop_handoff_rejectPT B hne]

/-- 一轮的前半段全程不停机（内层机接受那种）。 -/
theorem loop_head_nonhaltPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs : List Bool) (t : ℕ) (tail : ℕ)
    (hbody : B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject) :
    ∀ i < t + 1, ¬(loopTM B).halted ((loopTM B).run i (homeBlanks (Sum.inl B.start) bs tail)) := by
  have hmid := loop_head_runPT B hblank bs t tail hbody hsafe
  have h1 : ¬(loopTM B).halted ((loopTM B).run (t + 1) (homeBlanks (Sum.inl B.start) bs tail)) := by
    rw [hmid]
    exact homeBlanks_nonhalt_inr1 B bs tail
  intro i hi
  exact TM.not_halted_run_le (loopTM B) (by omega) h1

/-- 一轮的前半段全程不停机（内层机拒绝那种）。 -/
theorem loop_head_nonhalt_rejectPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs : List Bool) (t : ℕ) (tail : ℕ)
    (hbody : B.run t (homeBlanks B.start bs tail) = homeBlanks B.reject bs tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject) :
    ∀ i < t + 1, ¬(loopTM B).halted ((loopTM B).run i (homeBlanks (Sum.inl B.start) bs tail)) := by
  have hmid := loop_run_inner_toPT B hblank bs t B.reject tail hbody hsafe
  have h1 : ¬(loopTM B).halted ((loopTM B).run t (homeBlanks (Sum.inl B.start) bs tail)) := by
    rw [hmid]
    exact homeBlanks_nonhalt_inl B B.reject bs tail
  intro i hi
  exact TM.not_halted_run_le (loopTM B) (by omega) h1

/-- **一轮的 run（接受版，重述）**。 -/
theorem loop_round_fullPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs bs' : List Bool) (t k₁ : ℕ) (tail : ℕ)
    (hbody : B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject)
    (hround : (loopTM B).run k₁ (homeBlanks (Sum.inr 1) bs tail)
      = homeBlanks (Sum.inl B.start) bs' tail) :
    (loopTM B).run (t + 1 + k₁) (homeBlanks (Sum.inl B.start) bs tail)
      = homeBlanks (Sum.inl B.start) bs' tail := by
  rw [TM.run_add, loop_head_runPT B hblank bs t tail hbody hsafe, hround]

/-- **一轮的 run（拒绝版，重述）**。 -/
theorem loop_round_full_rejectPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (bs : List Bool) (t : ℕ) (tail : ℕ)
    (hbody : B.run t (homeBlanks B.start bs tail) = homeBlanks B.reject bs tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject) :
    (loopTM B).run (t + 1) (homeBlanks (Sum.inl B.start) bs tail)
      = homeBlanks (Sum.inr 4) bs tail :=
  loop_head_run_rejectPT B hblank hne bs t tail hbody hsafe

/-- **一轮的 run（溢出版，重述）**：内层机接受 → 交接 → 计数器溢出（本机拒绝）。 -/
theorem loop_round_overflowPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (m t : ℕ) (hm : 1 ≤ m) (tail : ℕ)
    (hbody : B.run t (homeBlanks B.start (List.replicate m true) tail)
      = homeBlanks B.accept (List.replicate m true) tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start (List.replicate m true) tail)).state
      ≠ B.accept ∧ (B.run i (homeBlanks B.start (List.replicate m true) tail)).state
      ≠ B.reject) :
    (loopTM B).run (t + 1 + (m + 1)) (homeBlanks (Sum.inl B.start) (List.replicate m true) tail) =
      ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none,
        List.replicate (tail - 1) none⟩ := by
  rw [TM.run_add, loop_head_runPT B hblank (List.replicate m true) t tail hbody hsafe,
    loop_overflowPT B m hm tail]

/-- **一轮全程不停机（重述版）**。 -/
theorem loop_round_nonhaltPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (bs hs : List Bool) (t k₁ : ℕ) (tail : ℕ)
    (hbody : B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject)
    (hrest : (loopTM B).run k₁ (homeBlanks (Sum.inr 1) bs tail)
      = homeBlanks (Sum.inl B.start) hs tail) :
    ∀ i < t + 1 + k₁, ¬(loopTM B).halted ((loopTM B).run i (homeBlanks (Sum.inl B.start) bs tail)) := by
  have hhead := loop_head_nonhaltPT B hblank bs t tail hbody hsafe
  have hmid := loop_head_runPT B hblank bs t tail hbody hsafe
  have hfin : ¬(loopTM B).halted ((loopTM B).run k₁ (homeBlanks (Sum.inr 1) bs tail)) := by
    rw [hrest]
    exact homeBlanks_nonhalt_inl B B.start hs tail
  refine not_halted_run_add (loopTM B) hhead ?_
  intro j hj
  rw [hmid]
  exact TM.not_halted_run_le (loopTM B) (by omega) hfin

/-! ## 4. 有界内层机接口（`homeBlanks` 形） -/

/-- 有界内层机接口：每个长度 `m` 的候选，从「在家 + `tail` 格空白」出发，在 `b` 步以内
干净停机（接受或拒绝都行），带子逐字回到同一形状（空白格数不变）。 -/
def CleanHaltsPTB (B : TM Qb (Option Bool)) (m b tail : ℕ) : Prop :=
  ∀ (bs : List Bool), bs.length = m →
    ∃ t, t ≤ b ∧ (B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail ∨
          B.run t (homeBlanks B.start bs tail) = homeBlanks B.reject bs tail) ∧
      ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
               (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject

/-- 干净停机 ⇒ 停机时刻 ≥ 1（起点本身不是停机态）。 -/
theorem one_le_haltTime_b {B : TM Qb (Option Bool)} {bs : List Bool} {tail : ℕ}
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) {t : ℕ}
    (h : B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail ∨
         B.run t (homeBlanks B.start bs tail) = homeBlanks B.reject bs tail) : 1 ≤ t := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rw [h0] at h
    simp only [TM.run] at h
    have hq : (homeBlanks B.start bs tail).state = B.start :=
      homeBlanks_state_self B.start bs tail
    rcases h with h | h
    · rw [h] at hq
      have hq' : B.start = B.accept :=
        hq.symm.trans (homeBlanks_state_self B.accept bs tail)
      exact absurd hq' hsA
    · rw [h] at hq
      have hq' : B.start = B.reject :=
        hq.symm.trans (homeBlanks_state_self B.reject bs tail)
      exact absurd hq' hsR
  · exact hpos

/-! ## 5. 走 `k` 轮（每轮要么继续、要么已接受） -/

/-- **走 `k` 轮（重述版）：要么回到第 `k` 个候选的起点，要么早就接受了**。 -/
theorem loop_walkPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (h : CleanHaltsPTB B m b tail) :
    ∀ (k : ℕ) (s : List Bool), incN k (List.replicate m false) = some s →
      ∃ (K : ℕ) (s' : List Bool), K ≤ k * (b + 2 * m + 7) ∧
        (((loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
            = homeBlanks (Sum.inl B.start) s' tail ∧ s' = s) ∨
         ((loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
            = homeBlanks (Sum.inr 4) s' tail))
  | 0, s, hinc => by
    simp only [incN, Option.some.injEq] at hinc
    subst hinc
    exact ⟨0, List.replicate m false, by simp, Or.inl ⟨rfl, rfl⟩⟩
  | k + 1, s, hinc => by
    simp only [incN] at hinc
    cases hprev : incN k (List.replicate m false) with
    | none => simp [hprev] at hinc
    | some mid =>
      simp only [hprev, Option.bind_some] at hinc
      obtain ⟨K₁, s', hK₁, hres⟩ := loop_walkPT B hblank hne hsA hsR h k mid hprev
      rcases hres with ⟨hrun, hs'⟩ | hacc
      · have hrun' : (loopTM B).run K₁ (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
            = homeBlanks (Sum.inl B.start) mid tail := by rw [hrun, hs']
        have hlen : mid.length = m := by
          have := incN_length k (List.replicate m false) mid hprev
          simpa using this
        obtain ⟨t, ht, hdisj, hsafe⟩ := h mid hlen
        rcases hdisj with haccmid | hrejmid
        · obtain ⟨k₁, hk₁, hround⟩ := loop_roundPT B mid s hinc tail
          have hk₁' : k₁ ≤ 2 * m + 6 := by rw [hlen] at hk₁; exact hk₁
          refine ⟨K₁ + (t + 1 + k₁), s, ?_, Or.inl ⟨?_, rfl⟩⟩
          · have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7) = (k + 1) * (b + 2 * m + 7) := by
              ring
            omega
          · rw [TM.run_add, hrun']
            exact loop_round_fullPT B hblank mid s t k₁ tail haccmid hsafe hround
        · refine ⟨K₁ + (t + 1), mid, ?_, Or.inr ?_⟩
          · have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7) = (k + 1) * (b + 2 * m + 7) := by
              ring
            omega
          · rw [TM.run_add, hrun']
            exact loop_round_full_rejectPT B hblank hne mid t tail hrejmid hsafe
      · refine ⟨K₁, s', ?_, Or.inr hacc⟩
        have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7) = (k + 1) * (b + 2 * m + 7) := by
          ring
        omega

/-- **存在被拒候选 ⇒ 本机接受（重述版）**。 -/
theorem loop_some_reject_acceptsPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (h : CleanHaltsPTB B m b tail)
    {k₀ : ℕ} {s : List Bool} (hinc : incN k₀ (List.replicate m false) = some s)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeBlanks B.start s tail) = homeBlanks B.reject s tail)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start s tail)).state ≠ B.accept ∧
                       (B.run i (homeBlanks B.start s tail)).state ≠ B.reject) :
    ∃ (K : ℕ) (s' : List Bool), K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
        = homeBlanks (Sum.inr 4) s' tail := by
  obtain ⟨K₁, s', hK₁, hres⟩ := loop_walkPT B hblank hne hsA hsR h k₀ s hinc
  rcases hres with ⟨hrun, hs'⟩ | hacc
  · have hrun' : (loopTM B).run K₁ (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
        = homeBlanks (Sum.inl B.start) s tail := by rw [hrun, hs']
    refine ⟨K₁ + (t + 1), s, by omega, ?_⟩
    rw [TM.run_add, hrun']
    exact loop_round_full_rejectPT B hblank hne s t tail hbody hsafe
  · exact ⟨K₁, s', by omega, hacc⟩

/-! ## 6. `k` 轮全接受 + 溢出前后不停机 -/

/-- **溢出前一刻（带尾随空白）**：从「全是 1 的最低位」出发，`j+1` 步后头读空白、状态仍是 1
（下一步才拒绝），尾随空白剩 `k-1` 格。 -/
theorem loop_overflow_prehalt_b (B : TM Qb (Option Bool)) (L : List (Option Bool)) :
    ∀ (j k : ℕ),
      (loopTM B).run (j + 1) ⟨Sum.inr 1, L, some true,
          List.replicate j (some true) ++ List.replicate k none⟩ =
        ⟨Sum.inr 1, List.replicate (j + 1) (some false) ++ L, none,
          List.replicate (k - 1) none⟩
  | 0, k => by
    cases k with
    | zero => simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
    | succ n =>
      rw [List.replicate_succ]
      simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
  | j + 1, k => by
    have hstep : (loopTM B).run 1 ⟨Sum.inr 1, L, some true,
        List.replicate (j + 1) (some true) ++ List.replicate k none⟩ =
        ⟨Sum.inr 1, some false :: L, some true,
          List.replicate j (some true) ++ List.replicate k none⟩ := by
      rw [List.replicate_succ, List.cons_append]
      simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
    rw [show j + 1 + 1 = 1 + (j + 1) by omega, TM.run_add, hstep,
      loop_overflow_prehalt_b B (some false :: L) j k]
    rw [show 1 + (j + 1) = (j + 1) + 1 by omega]
    simp [List.replicate_succ, List.cons_append, PvsNP.replicate_append_cons]

/-- **溢出段全程不停机（一般形状，带尾随空白）**。 -/
theorem loop_overflow_nonhalt_gen_b (B : TM Qb (Option Bool)) (L : List (Option Bool))
    (j k : ℕ) :
    ∀ i < j + 2, ¬(loopTM B).halted ((loopTM B).run i ⟨Sum.inr 1, L, some true,
      List.replicate j (some true) ++ List.replicate k none⟩) := by
  have hpre := loop_overflow_prehalt_b B L j k
  have hnh : ¬(loopTM B).halted ((loopTM B).run (j + 1) ⟨Sum.inr 1, L, some true,
      List.replicate j (some true) ++ List.replicate k none⟩) := by
    rw [hpre]
    exact loop_nonhalt_inr B 1 (by decide) (by decide) _ _ _
  intro i hi
  exact TM.not_halted_run_le (loopTM B) (by omega) hnh

/-- **溢出段全程不停机（「在家 + 空白」形状）**。 -/
theorem loop_overflow_nonhaltPT (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) (tail : ℕ) :
    ∀ i < m + 1, ¬(loopTM B).halted
      ((loopTM B).run i (homeBlanks (Sum.inr 1) (List.replicate m true) tail)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hcfg : homeBlanks (Sum.inr 1) (List.replicate (j + 1) true) tail =
      (⟨Sum.inr 1, [none], some true,
        List.replicate j (some true) ++ List.replicate tail none⟩ :
        Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
    rw [List.replicate_succ]
    simp [homeBlanks, homeAt, homeT, pack, List.map]
  intro i hi
  rw [hcfg]
  exact loop_overflow_nonhalt_gen_b B [none] j tail i (by omega)

/-- **`k` 轮（重述版）**：`k` 个候选都试过、每轮内层机接受，则回到内层机起点，
空白格数一格不少；终点之前不停机。 -/
theorem loop_roundsPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (b m tail : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail ∧
        ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
          (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject) :
    ∀ (k : ℕ) (s : List Bool), incN k (List.replicate m false) = some s →
      ∃ K, K ≤ k * (b + 2 * m + 7) ∧
        (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
          = homeBlanks (Sum.inl B.start) s tail ∧
        ∀ i < K, ¬(loopTM B).halted
          ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) tail))
  | 0, s, h => by
    simp only [incN, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, rfl, by intro i hi; omega⟩
  | k + 1, s, h => by
    simp only [incN] at h
    cases h' : incN k (List.replicate m false) with
    | none => simp [h'] at h
    | some mid =>
      simp only [h', Option.bind_some] at h
      obtain ⟨K1, hK1, hrun1, hsafe1⟩ := loop_roundsPT B hblank b m tail hacc k mid h'
      have hlen : mid.length = m := by
        have := incN_length k (List.replicate m false) mid h'
        simpa using this
      obtain ⟨t, ht, hbody, hsafe⟩ := hacc mid hlen
      obtain ⟨k₁, hk₁, hround⟩ := loop_roundPT B mid s h tail
      refine ⟨K1 + (t + 1 + k₁), ?_, ?_, ?_⟩
      · rw [hlen] at hk₁
        nlinarith
      · rw [TM.run_add, hrun1]
        exact loop_round_fullPT B hblank mid s t k₁ tail hbody hsafe hround
      · refine not_halted_run_add (loopTM B) hsafe1 ?_
        intro i hi
        rw [hrun1]
        exact loop_round_nonhaltPT B hblank mid s t k₁ tail hbody hsafe hround i hi

/-- **全部试完 ⇒ 本机拒绝（重述版）**：`2^m` 个候选上内层机都接受，则计数器溢出、本机拒绝；
溢出后尾随空白剩 `tail-1` 格。全程之前不停机。 -/
theorem loop_nonePT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (b m tail : ℕ) (hm : 1 ≤ m)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail ∧
        ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
          (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject) :
    ∃ K, K ≤ (2 ^ m - 1) * (b + 2 * m + 7) + b + 1 + (m + 1) ∧
      (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
        = ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none,
            List.replicate (tail - 1) none⟩ ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)) := by
  have hlt : 2 ^ m - 1 < 2 ^ m := by
    have : 0 < 2 ^ m := pow_pos (by decide) m
    omega
  obtain ⟨s, hinc, hval, hlen⟩ := enum_candidates m (2 ^ m - 1) hlt
  have hs : s = List.replicate m true := by
    apply b2n_inj s (List.replicate m true)
    · rw [hlen]; simp
    · rw [hval, b2n_true]
  subst hs
  obtain ⟨K1, hK1, hrun1, hsafe1⟩ := loop_roundsPT B hblank b m tail hacc (2 ^ m - 1)
    (List.replicate m true) hinc
  obtain ⟨t, _ht, hbody, hsafe⟩ := hacc (List.replicate m true) (by simp)
  refine ⟨K1 + (t + 1 + (m + 1)), by nlinarith, ?_, ?_⟩
  · rw [TM.run_add, hrun1]
    exact loop_round_overflowPT B hblank m t hm tail hbody hsafe
  · have hAB : ∀ i < K1 + (t + 1), ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)) := by
      refine not_halted_run_add (loopTM B) hsafe1 ?_
      intro i hi
      rw [hrun1]
      exact loop_head_nonhaltPT B hblank (List.replicate m true) t tail hbody hsafe i hi
    have hBC : ∀ i < m + 1, ¬(loopTM B).halted
        ((loopTM B).run i ((loopTM B).run (K1 + (t + 1))
          (homeBlanks (Sum.inl B.start) (List.replicate m false) tail))) := by
      intro j hj
      have heq : (loopTM B).run (K1 + (t + 1))
          (homeBlanks (Sum.inl B.start) (List.replicate m false) tail) =
          homeBlanks (Sum.inr 1) (List.replicate m true) tail := by
        rw [TM.run_add, hrun1,
          loop_head_runPT B hblank (List.replicate m true) t tail hbody hsafe]
      rw [heq]
      exact loop_overflow_nonhaltPT B m hm tail j hj
    have := not_halted_run_add (loopTM B) hAB hBC
    simpa only [show K1 + (t + 1) + (m + 1) = K1 + (t + 1 + (m + 1)) by omega] using this

/-- **`m = 0` 的溢出（重述版）**：空候选已在计数器上（状态 1、头读空白），
一步就落本机拒绝态，尾随空白一格不少（这一支与 `m ≥ 1` 的形状不同，单列）。 -/
theorem loop_overflowPT_zero (B : TM Qb (Option Bool)) (tail : ℕ) :
    (loopTM B).run 1 (homeBlanks (Sum.inr 1) ([] : List Bool) tail) =
      ⟨Sum.inr 2, [none], none, List.replicate tail none⟩ := by
  simp [homeBlanks, TM.run, TM.step, TM.halted, loopTM, TM.move]

/-- **全部试完 ⇒ 本机拒绝（`m = 0` 那一支）**：唯一候选（空串）被接受后计数器溢出。 -/
theorem loop_nonePT_zero (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (b tail : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = 0 →
      ∃ t, t ≤ b ∧ B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail ∧
        ∀ i < t, (B.run i (homeBlanks B.start bs tail)).state ≠ B.accept ∧
          (B.run i (homeBlanks B.start bs tail)).state ≠ B.reject) :
    ∃ K, K ≤ b + 1 + 1 ∧
      (loopTM B).run K (homeBlanks (Sum.inl B.start) ([] : List Bool) tail) =
        ⟨Sum.inr 2, [none], none, List.replicate tail none⟩ ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) ([] : List Bool) tail)) := by
  obtain ⟨t, ht, hbody, hsafe⟩ := hacc [] rfl
  refine ⟨t + 1 + 1, by omega, ?_, ?_⟩
  · rw [TM.run_add, loop_head_runPT B hblank [] t tail hbody hsafe, loop_overflowPT_zero]
  · have hAB : ∀ i < t + 1, ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) ([] : List Bool) tail)) :=
      loop_head_nonhaltPT B hblank [] t tail hbody hsafe
    have hBC : ∀ i < 1, ¬(loopTM B).halted
        ((loopTM B).run i ((loopTM B).run (t + 1)
          (homeBlanks (Sum.inl B.start) ([] : List Bool) tail))) := by
      intro j hj
      have heq : (loopTM B).run (t + 1) (homeBlanks (Sum.inl B.start) ([] : List Bool) tail) =
          homeBlanks (Sum.inr 1) ([] : List Bool) tail :=
        loop_head_runPT B hblank [] t tail hbody hsafe
      rw [heq]
      have hj0 : j = 0 := by omega
      subst hj0
      exact homeBlanks_nonhalt_inr1 B [] tail
    have := not_halted_run_add (loopTM B) hAB hBC
    simpa [Nat.add_assoc] using this

/-! ## 7. 真验证器 `Bpar` 落在 `homeBlanks` 接口上（`tail = 1`） -/

/-- `Bpar` 的起点就是扫描态 `sc false`（`Fin 7` 的 `0`）。 -/
theorem Bpar_start_sc : Bpar.start = sc false := rfl

/-- 扫描段（带一格尾随空白）：那一格是**真实存在**的格子，踩上去行为不变。 -/
theorem par_scan_gen_b1 (p : Bool) :
    ∀ (bs : List Bool) (L : List (Option Bool)) (b : Bool),
      Bpar.run (bs.length + 1) ⟨sc p, L, some b, pack bs ++ [none]⟩ =
        ⟨sc (parFrom p (b :: bs)), (pack (b :: bs)).reverse ++ L, none, []⟩
  | [], L, b => by simpa [parFrom_cons] using par_step_scan_cons p b L none []
  | c :: cs, L, b => by
    rw [parFrom_cons]
    have hstep : Bpar.run 1 (⟨sc p, L, some b, pack (c :: cs) ++ [none]⟩ :
        Cfg (Fin 7) (Option Bool)) =
        ⟨sc (xor p b), some b :: L, some c, pack cs ++ [none]⟩ := by
      simpa [pack_cons] using par_step_scan_cons p b L (some c) (pack cs ++ [none])
    have hlen : (c :: cs).length + 1 = 1 + (cs.length + 1) := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add, hstep, par_scan_gen_b1 (xor p b) cs (some b :: L) c]
    simp [pack_cons, List.reverse_cons, List.append_assoc]

/-- `Bpar` 扫描段（`homeBlanks` 形）：`|bs|` 步扫到候选右边那格空白（它是真实格子）。 -/
theorem Bpar_run_blanksOne (p : Bool) (bs : List Bool) (h : bs ≠ []) :
    Bpar.run bs.length (homeBlanks (sc p) bs 1) =
      ⟨sc (parFrom p bs), (pack bs).reverse ++ [none], none, []⟩ := by
  cases bs with
  | nil => exact absurd rfl h
  | cons c cs =>
    rw [homeBlanks_cons]
    simpa using par_scan_gen_b1 p cs [none] c

/-- **`Bpar` 是真内层机（`homeBlanks` 形，`tail = 1`）**：`2|bs|+2` 步跑完，
终点是「在家 + 一格空白」，停机态由奇偶决定。 -/
theorem Bpar_run_blanksOne_full (bs : List Bool) (h : bs ≠ []) :
    Bpar.run (2 * bs.length + 2) (homeBlanks Bpar.start bs 1) =
      homeBlanks (haltOf (parFrom false bs)) bs 1 := by
  cases bs with
  | nil => exact absurd rfl h
  | cons c cs =>
    have hne : (c :: cs) ≠ [] := by simp
    rw [Bpar_start_sc]
    rw [show 2 * (c :: cs).length + 2 = (c :: cs).length + ((c :: cs).length + 2) by
        simp only [List.length_cons]; omega, TM.run_add,
      Bpar_run_blanksOne false (c :: cs) hne,
      par_return (parFrom false (c :: cs)) (c :: cs) hne]

/-- 空候选那一支（`m = 0`）：`2` 步从「在家 + 一格空白」跑到接受态，空白仍是一格。 -/
theorem Bpar_run_blanksOne_nil :
    Bpar.run 2 (homeBlanks Bpar.start ([] : List Bool) 1) =
      homeBlanks Bpar.accept ([] : List Bool) 1 := by
  rw [Bpar_start_sc]
  simp [homeBlanks, Bpar, sc, TM.run, TM.step, TM.halted, TM.move]

/-- `Bpar` 的安全半句（`homeBlanks` 形）：`2|bs|+2` 步之前从不停机。 -/
theorem Bpar_safe_blanksOne (bs : List Bool) (h : bs ≠ []) :
    ∀ i < 2 * bs.length + 2,
      (Bpar.run i (homeBlanks Bpar.start bs 1)).state ≠ Bpar.accept ∧
        (Bpar.run i (homeBlanks Bpar.start bs 1)).state ≠ Bpar.reject := by
  cases bs with
  | nil => exact absurd rfl h
  | cons c cs =>
    have hne : (c :: cs) ≠ [] := by simp
    rw [Bpar_start_sc]
    have hscan : Bpar.run (c :: cs).length (homeBlanks (sc false) (c :: cs) 1) =
        (⟨sc (parFrom false (c :: cs)), (pack (c :: cs)).reverse ++ [none], none, []⟩ :
          Cfg (Fin 7) (Option Bool)) :=
      Bpar_run_blanksOne false (c :: cs) hne
    have hE1 : ¬Bpar.halted (Bpar.run (c :: cs).length (homeBlanks (sc false) (c :: cs) 1)) := by
      rw [hscan]
      exact Bpar_nonhalt_sc _ _ _ _
    have hsplit : (c :: cs).dropLast ++ [(c :: cs).getLast hne] = (c :: cs) :=
      List.dropLast_append_getLast hne
    have hpre : Bpar.run ((c :: cs).dropLast.length + 2)
        (⟨sc (parFrom false (c :: cs)), (pack (c :: cs)).reverse ++ [none], none, []⟩ :
          Cfg (Fin 7) (Option Bool)) =
        ⟨rw (parFrom false (c :: cs)), [], none, pack (c :: cs) ++ [none]⟩ := by
      have h0 := par_prehalt (parFrom false (c :: cs)) (c :: cs).dropLast ((c :: cs).getLast hne)
      rw [hsplit] at h0
      exact h0
    have hpre_nh : ¬Bpar.halted (Bpar.run ((c :: cs).dropLast.length + 2)
        (⟨sc (parFrom false (c :: cs)), (pack (c :: cs)).reverse ++ [none], none, []⟩ :
          Cfg (Fin 7) (Option Bool))) := by
      rw [hpre]
      exact Bpar_nonhalt_rw _ _ _ _
    have hdl : (c :: cs).dropLast.length = (c :: cs).length - 1 := by simp
    have hA : ∀ j < (c :: cs).length,
        ¬Bpar.halted (Bpar.run j (homeBlanks (sc false) (c :: cs) 1)) :=
      fun j _ => TM.not_halted_run_le Bpar (by omega) hE1
    have hB : ∀ j < (c :: cs).length + 2,
        ¬Bpar.halted (Bpar.run j (Bpar.run (c :: cs).length
          (homeBlanks (sc false) (c :: cs) 1))) := by
      intro j hj
      rw [hscan]
      exact TM.not_halted_run_le Bpar (by omega) hpre_nh
    have hjoin := not_halted_run_add Bpar hA hB
    intro i hi
    have hh := hjoin i (by simp only [List.length_cons] at hi ⊢; omega)
    exact ⟨fun hc => hh (Or.inl hc), fun hc => hh (Or.inr hc)⟩

/-- **`Bpar` 满足 `homeBlanks` 形有界接口（`tail = 1`，`b = 2m+2`）**。 -/
theorem Bpar_cleanHaltsPTB (m : ℕ) : CleanHaltsPTB Bpar m (2 * m + 2) 1 := by
  intro bs hlen
  cases bs with
  | nil =>
    refine ⟨2, by omega, Or.inl Bpar_run_blanksOne_nil, ?_⟩
    intro i hi
    interval_cases i
    · have h0 : (Bpar.run 0 (homeBlanks Bpar.start ([] : List Bool) 1)).state = (0 : Fin 7) :=
        rfl
      rw [h0]; simp [Bpar]
    · have h1 : (Bpar.run 1 (homeBlanks Bpar.start ([] : List Bool) 1)).state = (2 : Fin 7) := by
        rw [Bpar_start_sc]
        simp [homeBlanks, Bpar, sc, TM.run, TM.step, TM.halted, TM.move]
      rw [h1]; simp [Bpar]
  | cons c cs =>
    refine ⟨2 * (c :: cs).length + 2, ?_, ?_, ?_⟩
    · simp only [List.length_cons] at hlen ⊢; omega
    · have hfull := Bpar_run_blanksOne_full (c :: cs) (by simp)
      rcases homeBlanks_haltOf (c :: cs) with h' | h'
      · exact Or.inl (hfull.trans h')
      · exact Or.inr (hfull.trans h')
    · intro i hi
      exact Bpar_safe_blanksOne (c :: cs) (by simp) i
        (by simp only [List.length_cons] at hlen hi ⊢; omega)

/-- `Bpar` 在奇偶为 `true`（奇数个 `1`）的候选上：拒绝（`homeBlanks` 形，`tail = 1`）。 -/
theorem Bpar_reject_of_parFrom (bs : List Bool) (h : bs ≠ []) (hp : parFrom false bs = true) :
    Bpar.run (2 * bs.length + 2) (homeBlanks Bpar.start bs 1) = homeBlanks Bpar.reject bs 1 := by
  rw [Bpar_run_blanksOne_full bs h, hp]
  rfl

/-- `Bpar` 在奇偶为 `false`（偶数个 `1`）的候选上：接受（`homeBlanks` 形，`tail = 1`）。 -/
theorem Bpar_accept_of_parFrom (bs : List Bool) (h : bs ≠ []) (hp : parFrom false bs = false) :
    Bpar.run (2 * bs.length + 2) (homeBlanks Bpar.start bs 1) = homeBlanks Bpar.accept bs 1 := by
  rw [Bpar_run_blanksOne_full bs h, hp]
  rfl

/-- **真内层机落地**：`Bpar` 在某个候选上拒绝 ⇒ 枚举循环接受（`tail = 1`）。
接口束全部用本文件证的真东西，一个假设不留。 -/
theorem loop_accepts_of_Bpar_reject (m : ℕ) (_hm : 1 ≤ m) {k₀ : ℕ} {s : List Bool}
    (hinc : incN k₀ (List.replicate m false) = some s) (hlen : s.length = m)
    (hne : s ≠ []) (hp : parFrom false s = true) :
    ∃ (K : ℕ) (s' : List Bool),
      K ≤ k₀ * (2 * m + 2 + 2 * m + 7) + (2 * m + 2) + 1 ∧
      (loopTM Bpar).run K (homeBlanks (Sum.inl Bpar.start) (List.replicate m false) 1)
        = homeBlanks (Sum.inr 4) s' 1 := by
  refine loop_some_reject_acceptsPT Bpar rfl (by decide) (by decide) (by decide)
    (Bpar_cleanHaltsPTB m) hinc (by omega) (Bpar_reject_of_parFrom s hne hp) ?_
  intro i hi
  exact Bpar_safe_blanksOne s hne i (by omega)

/-! ## 8. 反向：本机接受 ⇒ 某轮内层机拒绝（`homeBlanks` 形） -/

/-- 尾部接空白的打包单射：`pack t ++ none^k` 里前段全是 `some`，后段全是 `none`。 -/
theorem pack_append_blanks_inj : ∀ (t t' : List Bool) (k k' : ℕ),
    pack t ++ List.replicate k none = pack t' ++ List.replicate k' none → t = t'
  | [], t', k, k', h => by
    cases t' with
    | nil => rfl
    | cons c cs =>
      cases k with
      | zero => simp at h
      | succ k => simp [List.replicate_succ] at h
  | b :: t, t', k, k', h => by
    cases t' with
    | nil =>
      cases k' with
      | zero => simp at h
      | succ k' => simp [List.replicate_succ] at h
    | cons c cs =>
      simp only [pack_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨hbc, hrest⟩ := h
      subst hbc
      rw [pack_append_blanks_inj t cs k k' hrest]

/-- 「在家 + 空白」格局对位串单射（空白格数不参与结论）。 -/
theorem homeBlanks_inj {Q : Type} {q q' : Q} {bs bs' : List Bool} {k k' : ℕ}
    (h : homeBlanks q bs k = homeBlanks q' bs' k') : q = q' ∧ bs = bs' := by
  have hq : q = q' := by
    have := congrArg Cfg.state h
    simpa [homeBlanks_state_self] using this
  refine ⟨hq, ?_⟩
  cases bs with
  | nil =>
    cases bs' with
    | nil => rfl
    | cons c cs =>
      have hh := congrArg Cfg.head h
      simp [homeBlanks] at hh
  | cons b bs =>
    cases bs' with
    | nil =>
      have hh := congrArg Cfg.head h
      simp [homeBlanks] at hh
    | cons c cs =>
      have hb : b = c := by
        have hh := congrArg Cfg.head h
        simp only [homeBlanks_cons] at hh
        simpa using hh
      subst hb
      have hr := congrArg Cfg.right h
      simp only [homeBlanks_cons] at hr
      rw [pack_append_blanks_inj bs cs k k' hr]

/-- 「在家 + 空白」的一个单步：交接（接受 → 计数器）。 -/
theorem loop_step_home_acceptPT (B : TM Qb (Option Bool)) (bs : List Bool) (tail : ℕ) :
    (loopTM B).step (homeBlanks (Sum.inl B.accept) bs tail) = homeBlanks (Sum.inr 1) bs tail := by
  cases bs <;> simp [homeBlanks, TM.step, TM.halted, loopTM, TM.move]

/-- 「在家 + 空白」的一个单步：交接（拒绝 → 本机接受）。 -/
theorem loop_step_home_rejectPT (B : TM Qb (Option Bool)) (hne : B.reject ≠ B.accept)
    (bs : List Bool) (tail : ℕ) :
    (loopTM B).step (homeBlanks (Sum.inl B.reject) bs tail) = homeBlanks (Sum.inr 4) bs tail := by
  cases bs <;> simp [homeBlanks, TM.step, TM.halted, loopTM, TM.move, hne]

/-- 「在家 + 空白」起点走一步 = 内层机走一步（包装形）。 -/
theorem loop_step_home_startPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (bs : List Bool) (tail : ℕ) :
    (loopTM B).step (homeBlanks (Sum.inl B.start) bs tail) =
      wrapInl (B.run 1 (homeBlanks B.start bs tail)) := by
  have hA : (homeBlanks B.start bs tail).state ≠ B.accept := by
    rw [homeBlanks_state_self]; exact hsA
  have hR : (homeBlanks B.start bs tail).state ≠ B.reject := by
    rw [homeBlanks_state_self]; exact hsR
  rw [← wrapInl_homeBlanks B.start bs tail, loop_step_wrap B hblank hA hR]
  rfl

/-- 反向不变量（四种形态，与 `revInv` 同构，全部长在 `homeBlanks` 形上）：

1. 内层机那半边正在跑某个候选；
2. 计数器那半边正在自增（终点或回起点、或已溢出）；
3. 本机已接受（带着见证：内层机在那个候选上拒绝）；
4. 本机已拒绝（溢出）。 -/
def revInvPT (B : TM Qb (Option Bool)) (m tail : ℕ) (c : Cfg (Qb ⊕ Fin 6) (Option Bool)) : Prop :=
  (∃ (bs : List Bool) (t i : ℕ), bs.length = m ∧
      (B.run t (homeBlanks B.start bs tail) = homeBlanks B.accept bs tail ∨
       B.run t (homeBlanks B.start bs tail) = homeBlanks B.reject bs tail) ∧
      (∀ j < t, (B.run j (homeBlanks B.start bs tail)).state ≠ B.accept ∧
                (B.run j (homeBlanks B.start bs tail)).state ≠ B.reject) ∧
      i ≤ t ∧ c = wrapInl (B.run i (homeBlanks B.start bs tail)))
  ∨ (∃ (bs : List Bool) (j k₁ : ℕ), bs.length = m ∧ j ≤ k₁ ∧
      c = (loopTM B).run j (homeBlanks (Sum.inr 1) bs tail) ∧
      ((∃ bs', bs'.length = m ∧
          (loopTM B).run k₁ (homeBlanks (Sum.inr 1) bs tail)
            = homeBlanks (Sum.inl B.start) bs' tail)
       ∨ ((loopTM B).run k₁ (homeBlanks (Sum.inr 1) bs tail)).state = Sum.inr 2))
  ∨ (∃ (bs : List Bool) (t : ℕ), bs.length = m ∧
      c = homeBlanks (Sum.inr 4) bs tail ∧
      B.run t (homeBlanks B.start bs tail) = homeBlanks B.reject bs tail)
  ∨ c.state = (Sum.inr 2 : Qb ⊕ Fin 6)

/-- 起点满足不变量。 -/
theorem revInv_zeroPT (B : TM Qb (Option Bool)) {m b tail : ℕ}
    (h : CleanHaltsPTB B m b tail) :
    revInvPT B m tail (homeBlanks (Sum.inl B.start) (List.replicate m false) tail) := by
  obtain ⟨t, _, hstop, hsafe⟩ := h (List.replicate m false) (by simp)
  refine Or.inl ⟨List.replicate m false, t, 0, by simp, hstop, hsafe, Nat.zero_le t, ?_⟩
  rw [show B.run 0 (homeBlanks B.start (List.replicate m false) tail)
      = homeBlanks B.start (List.replicate m false) tail from rfl, wrapInl_homeBlanks]

/-- **不变量一步保持（重述版）**。 -/
theorem revInv_stepPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b tail)
    {c : Cfg (Qb ⊕ Fin 6) (Option Bool)} (hinv : revInvPT B m tail c) :
    revInvPT B m tail ((loopTM B).step c) := by
  rcases hinv with ⟨bs, t, i, hlen, hstop, hsafe, hit, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · by_cases hlt : i < t
    · have hA := (hsafe i hlt).1
      have hR := (hsafe i hlt).2
      refine Or.inl ⟨bs, t, i + 1, hlen, hstop, hsafe, by omega, ?_⟩
      rw [heq, TM.run_succ]
      exact loop_step_wrap B hblank hA hR
    · have hit' : i = t := by omega
      subst hit'
      rcases hstop with hacc | hrej
      · have hstep : (loopTM B).step c = homeBlanks (Sum.inr 1) bs tail := by
          rw [heq, hacc, wrapInl_homeBlanks]
          exact loop_step_home_acceptPT B bs tail
        rcases hinc : inc bs with _ | bs'
        · have hrep : bs = List.replicate m true := inc_none_eq_replicate hlen hinc
          subst hrep
          refine Or.inr (Or.inl ⟨List.replicate m true, 0, m + 1, by simp, Nat.zero_le _,
            ?_, Or.inr ?_⟩)
          · rw [hstep]; rfl
          · rw [loop_overflowPT B m hm tail]
        · obtain ⟨k₁, -, hrun⟩ := loop_roundPT B bs bs' hinc tail
          have hlen' : bs'.length = m := by
            rw [← hlen]; exact inc_length bs bs' hinc
          refine Or.inr (Or.inl ⟨bs, 0, k₁, hlen, Nat.zero_le _, ?_,
            Or.inl ⟨bs', hlen', by simpa using hrun⟩⟩)
          rw [hstep]; rfl
      · refine Or.inr (Or.inr (Or.inl ⟨bs, i, hlen, ?_, hrej⟩))
        rw [heq, hrej, wrapInl_homeBlanks]
        exact loop_step_home_rejectPT B hne bs tail
  · by_cases hlt : j < k₁
    · refine Or.inr (Or.inl ⟨bs, j + 1, k₁, hlen, by omega, ?_, hend⟩)
      rw [heq, TM.run_succ]
    · have hjeq : j = k₁ := by omega
      subst hjeq
      rcases hend with ⟨bs', hlen', hk₁⟩ | hst2
      · have hstep : (loopTM B).step c = wrapInl (B.run 1 (homeBlanks B.start bs' tail)) := by
          rw [heq, hk₁]
          exact loop_step_home_startPT B hblank hsA hsR bs' tail
        obtain ⟨t, _, hstop, hsafe⟩ := h bs' hlen'
        exact Or.inl ⟨bs', t, 1, hlen', hstop, hsafe, one_le_haltTime_b hsA hsR hstop, hstep⟩
      · have hstate2 : c.state = (Sum.inr 2 : Qb ⊕ Fin 6) := by
          rw [heq]; exact hst2
        have hhalt : (loopTM B).halted c := Or.inr hstate2
        refine Or.inr (Or.inr (Or.inr ?_))
        rw [TM.step_of_halted (M := loopTM B) hhalt]
        exact hstate2
  · have hhalt : (loopTM B).halted c := by
      rw [heq]
      exact Or.inl (homeBlanks_state_self (Sum.inr 4) bs tail)
    refine Or.inr (Or.inr (Or.inl ⟨bs, t, hlen, ?_, hbody⟩))
    rw [TM.step_of_halted (M := loopTM B) hhalt]
    exact heq
  · have hhalt : (loopTM B).halted c := Or.inr hstate
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [TM.step_of_halted (M := loopTM B) hhalt]
    exact hstate

/-- **不变量沿轨迹不变（重述版）**。 -/
theorem revInv_allPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b tail) (K : ℕ) :
    revInvPT B m tail
      ((loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)) := by
  induction K with
  | zero => exact revInv_zeroPT B h
  | succ K ih =>
    rw [TM.run_succ]
    exact revInv_stepPT B hblank hne hsA hsR hm h ih

/-- **反向定理（重述版）：本机停在接受态 ⇒ 某个候选上内层机拒绝**。 -/
theorem loop_accepts_onlyPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b tail) {K : ℕ} {s : List Bool}
    (hK : (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
      = homeBlanks (Sum.inr 4) s tail) :
    ∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
      incN k (List.replicate m false) = some s ∧
        B.run t (homeBlanks B.start s tail) = homeBlanks B.reject s tail := by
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
    rcases hend with ⟨bs', hlen', hk₁⟩ | hst2
    · have hh : (loopTM B).run j (homeBlanks (Sum.inr 1) bs tail)
          = homeBlanks (Sum.inl B.start) bs' tail := by
        rw [← hfrozen]; exact hk₁
      have := congrArg Cfg.state hh
      rw [hstate4, homeBlanks_state_self] at this
      simp at this
    · rw [hfrozen, hstate4] at hst2
      simp at hst2
  · have hs : s = bs := (homeBlanks_inj heq).2
    have hlt : b2n bs < 2 ^ m := by
      have := b2n_lt bs
      rwa [hlen] at this
    obtain ⟨s', hinc', hval', hlen'⟩ := enum_candidates m (b2n bs) hlt
    have hs' : s' = bs := b2n_inj s' bs (by rw [hlen', hlen]) hval'
    rw [hs'] at hinc'
    exact ⟨b2n bs, t, bs, hlt, hinc', hbody⟩
  · simp [homeBlanks_state_self] at hstate

/-- **判定定理（重述版，甲路线收口）**：在 `homeBlanks` 形接口下，
本机接受 ⟺ 存在某个候选（`k < 2^m`）被内层机拒绝。入口与出口都是
「在家 + `tail` 格尾随空白」，真验证器 `Bpar` 取 `tail = 1`。 -/
theorem loop_decidesPT (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {m b tail : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b tail) :
    (∃ (K : ℕ) (s : List Bool), (loopTM B).run K
        (homeBlanks (Sum.inl B.start) (List.replicate m false) tail)
          = homeBlanks (Sum.inr 4) s tail)
    ↔ (∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
        incN k (List.replicate m false) = some s ∧
        B.run t (homeBlanks B.start s tail) = homeBlanks B.reject s tail) := by
  constructor
  · rintro ⟨K, s, hK⟩
    exact loop_accepts_onlyPT B hblank hne hsA hsR hm h hK
  · rintro ⟨k₀, t, s, hk₀, hinc, hbody⟩
    have hlen : s.length = m := by
      have := incN_length k₀ (List.replicate m false) s hinc
      simpa using this
    -- 停机时刻夹到 `b` 以内（接口的首次停机时刻就是它）
    obtain ⟨t', ht', hdisj, hsafe⟩ := h s hlen
    have ht'b : t' ≤ b := ht'
    obtain ⟨K, s', -, hK⟩ := loop_some_reject_acceptsPT B hblank hne hsA hsR h hinc ht'b
      (Or.elim hdisj (fun hacc => by
        -- 接口给的首次停机若落在接受态，与「拒绝时刻」矛盾（首次停机唯一）
        exfalso
        have hst' : (B.run t' (homeBlanks B.start s tail)).state = B.accept := by
          rw [hacc, homeBlanks_state_self]
        have hst : (B.run t (homeBlanks B.start s tail)).state = B.reject := by
          rw [hbody, homeBlanks_state_self]
        rcases le_total t' t with hle | hle
        · have hf : B.run t (homeBlanks B.start s tail)
              = B.run t' (homeBlanks B.start s tail) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
            rw [hd, TM.run_add]
            exact TM.run_of_halted B (Or.inl hst') d
          rw [hf, hst'] at hst
          exact hne hst.symm
        · have hf : B.run t' (homeBlanks B.start s tail)
              = B.run t (homeBlanks B.start s tail) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
            rw [hd, TM.run_add]
            exact TM.run_of_halted B (Or.inr hst) d
          rw [hf, hst] at hst'
          exact hne hst') (fun hrej => hrej)) hsafe
    exact ⟨K, s', hK⟩

/-! ## 9. 公理审计 -/

#print axioms loop_overflow_step_b
#print axioms loop_overflowPT
#print axioms loop_roundPT
#print axioms loop_roundsPT
#print axioms loop_walkPT
#print axioms loop_some_reject_acceptsPT
#print axioms loop_nonePT
#print axioms loop_nonePT_zero
#print axioms loop_accepts_onlyPT
#print axioms loop_decidesPT
#print axioms Bpar_cleanHaltsPTB
#print axioms loop_accepts_of_Bpar_reject

/-! ## 10. 实测（`scratch/probe_enumloop_blanks.lean` 的原样输出；内层机是真 `Bpar`，`tail = 1`）

```
run  4 ⟨C1⟩ [false]        → B0 | _ ⟨1⟩ _      -- loop_roundPT：候选 0 → 1，尾随空白仍在
run  4 ⟨C1⟩ [false,false]  → B0 | _ ⟨1⟩ 0_     -- 同上：候选 00 → 10（最低位在左）
run  9 ⟨B0⟩ [false]        → B0 | _ ⟨1⟩ _      -- 一轮跑完（扫描+交接+自增），回到内层机起点
run 13 ⟨B0⟩ [false]        → B6 | _ ⟨1⟩ _      -- 内层机拒绝（Bpar 的 6 号态），本机还没交接
run 14 ⟨B0⟩ [false]        → C4 | _ ⟨1⟩ _      -- 交接 → 本机接受态（inr 4）
run 11 ⟨B0⟩ [false,false]  → B0 | _ ⟨1⟩ 0_     -- m=2：走到第 1 个候选起点
run 17 ⟨B0⟩ [false,false]  → B6 | _ ⟨1⟩ 0_     -- 该候选上内层机拒绝
run 18 ⟨B0⟩ [false,false]  → C4 | _ ⟨1⟩ 0_     -- 本机接受
run  4 ⟨B0⟩ []             → C2 | _ ⟨_⟩ _      -- m=0：唯一候选被接受 → 溢出 → 拒绝
```
-/

end EnumLoop
end PvsNP
