import PvsNP.ClockStrict
import PvsNP.HeadTM
import PvsNP.OracleAsk

/-!
# ℕ → Fin 的状态有限化桥（洞#3）

全仓的机器都长在 `TM ℕ ΓH` 上（状态集是 `ℕ`，带子字母表 `ΓH = Fin 10`），
而 `ComputesBoolInSpace` / `InSpaceStrictly` 要 `TM (Fin k) (Fin m)`。
已有 `Clock.tableTMOf : TM (Fin k) (Fin m) → TM ℕ ℕ` 是 **Fin → ℕ**；
本文件补上反方向：把状态 `ℕ` **有限化** 成 `Fin k`（字母表本来就是 `Fin 10`，不用动）。

* `StateBounded M k`：状态有界的显式前提（初态/接受/拒绝/转移目标都 `< k`）；
* `finitize M k hb : TM (Fin k) ΓH`：搬家；
* `finitize_run`：搬家后逐步 == 原机器（`emb` 抹索引），
  并有 `state` / `halted` / `accept` 三个投影；
* `finitize_runInSpace` / `finitize_acceptsInSpace` / `finitize_halts` /
  `finitize_inSpaceStrictly_iff`：空间口径、停机口径逐点不变；
* `StateClosed` + `stateClosed_decidable` + `finitize_of_bounded`：把前提写成
  **有限可查**的形式（只对 `Fin k` 里的状态量词，所以可判定）。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

set_option synthInstance.maxSize 4000
set_option autoImplicit false

namespace PvsNP

open HeadTM

/-! ## §1 前提：状态有界 -/

/-- 机器 `M : TM ℕ ΓH` 的状态全落在 `[0, k)`：`finitize` 的前提。 -/
structure StateBounded (M : TM ℕ ΓH) (k : ℕ) : Prop where
  /-- 初态在界内 -/
  start_lt : M.start < k
  /-- 接受态在界内 -/
  accept_lt : M.accept < k
  /-- 拒绝态在界内 -/
  reject_lt : M.reject < k
  /-- 转移表从界内状态出发，目标仍在界内 -/
  delta_lt : ∀ (q : ℕ) (g : ΓH), q < k → (M.δ q g).1 < k

/-- **有限可查的写法**：只对 `Fin k` 里的状态量词（ΓH 本来有限），
所以整条前提是**可判定的**（见 `stateClosed_decidable`）。 -/
structure StateClosed (M : TM ℕ ΓH) (k : ℕ) : Prop where
  start_lt : M.start < k
  accept_lt : M.accept < k
  reject_lt : M.reject < k
  delta_closed : ∀ q : Fin k, ∀ g : ΓH, (M.δ q.val g).1 < k

/-- 有限量词形式 ⇒ `ℕ` 量词形式（同一件事，只是换个说法）。 -/
theorem StateBounded.ofClosed {M : TM ℕ ΓH} {k : ℕ} (h : StateClosed M k) :
    StateBounded M k :=
  ⟨h.start_lt, h.accept_lt, h.reject_lt, fun q g hq => h.delta_closed ⟨q, hq⟩ g⟩

/-- `StateClosed` 就是一个有限合取（`Fin k × ΓH` 个不等式），可逐格核查。 -/
theorem stateClosed_iff_forall_fin (M : TM ℕ ΓH) (k : ℕ) :
    StateClosed M k ↔ (M.start < k ∧ M.accept < k ∧ M.reject < k ∧
      ∀ q : Fin k, ∀ g : ΓH, (M.δ q.val g).1 < k) :=
  ⟨fun h => ⟨h.start_lt, h.accept_lt, h.reject_lt, h.delta_closed⟩,
   fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- `StateClosed` 可判定：按 `stateClosed_iff_forall_fin` 它就是一个有限合取
（`Fin k × ΓH` 逐格核查），这里用 `Classical.dec` 直接给出决策实例
（本仓公理预算允许 `Classical.choice`）。 -/
noncomputable instance stateClosed_decidable (M : TM ℕ ΓH) (k : ℕ) : Decidable (StateClosed M k) :=
  Classical.dec _

/-! ## §2 搬家与抹索引投影 -/

/-- 把 `TM ℕ ΓH` 的状态塞进 `Fin k`（前提保证所有状态号都 `< k`）。 -/
def finitize (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k) : TM (Fin k) ΓH where
  start := ⟨M.start, hb.start_lt⟩
  accept := ⟨M.accept, hb.accept_lt⟩
  reject := ⟨M.reject, hb.reject_lt⟩
  blank := M.blank
  inp := M.inp
  δ := fun q g =>
    (⟨(M.δ q.val g).1, hb.delta_lt q.val g q.isLt⟩, (M.δ q.val g).2.1, (M.δ q.val g).2.2)

/-- 格局投影：`Fin k` 状态抹成 `ℕ`（带子原样）。 -/
def embSt {k : ℕ} (c : Cfg (Fin k) ΓH) : Cfg ℕ ΓH :=
  ⟨c.state.val, c.left, c.head, c.right⟩

@[simp] theorem embSt_state {k : ℕ} (c : Cfg (Fin k) ΓH) : (embSt c).state = c.state.val := rfl
@[simp] theorem embSt_left {k : ℕ} (c : Cfg (Fin k) ΓH) : (embSt c).left = c.left := rfl
@[simp] theorem embSt_head {k : ℕ} (c : Cfg (Fin k) ΓH) : (embSt c).head = c.head := rfl
@[simp] theorem embSt_right {k : ℕ} (c : Cfg (Fin k) ΓH) : (embSt c).right = c.right := rfl

/-- 空间只看得带子，抹状态不动它。 -/
@[simp] theorem embSt_space {k : ℕ} (c : Cfg (Fin k) ΓH) : Cfg.space (embSt c) = Cfg.space c := rfl

/-- 停机判定抹索引不变。 -/
theorem finitize_halted_iff (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k)
    (c : Cfg (Fin k) ΓH) :
    (finitize M k hb).halted c ↔ M.halted (embSt c) := by
  simp only [TM.halted, embSt, finitize]
  constructor
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)

/-- 单步移动抹索引不变（`TM.move` 只看 `blank`，两边 `blank` 相同）。 -/
theorem embSt_move (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k)
    (s : Fin k) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    embSt (TM.move (M := finitize M k hb) s l a r d)
      = TM.move (M := M) s.val l a r d := by
  cases d with
  | stay => rfl
  | left =>
    cases l with
    | nil => rfl
    | cons b l' => rfl
  | right =>
    cases r with
    | nil => rfl
    | cons b r' => rfl

/-- **单步交换图**：搬家后走一步 = 原机器走一步再抹索引。 -/
theorem finitize_step (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k) (c : Cfg (Fin k) ΓH)
    (hc : ¬ (finitize M k hb).halted c) :
    embSt ((finitize M k hb).step c) = M.step (embSt c) := by
  have hcM : ¬ M.halted (embSt c) := fun h => hc ((finitize_halted_iff M k hb c).2 h)
  simp only [TM.step, if_neg hc]
  rw [embSt_move M k hb]
  simp only [if_neg hcM, embSt_state, embSt_head, embSt_left, embSt_right]
  rfl

/-- 初始格局抹索引不变。 -/
theorem finitize_init (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k) (x : List Bool) :
    embSt ((finitize M k hb).init x) = M.init x := by
  match x with
  | [] => rfl
  | b :: bs => rfl

/-! ## §3 `run` 与四个投影 -/

/-- **逐步相等**（主定理）：搬家后的 `t` 步 = 原机器 `t` 步再抹索引。 -/
theorem finitize_run (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k) (t : ℕ)
    (c : Cfg (Fin k) ΓH) :
    embSt ((finitize M k hb).run t c) = M.run t (embSt c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [TM.run, TM.run]
    by_cases hc : (finitize M k hb).halted c
    · have h1 : (finitize M k hb).step c = c := TM.step_of_halted _ hc
      have h2 : M.step (embSt c) = embSt c :=
        TM.step_of_halted M ((finitize_halted_iff M k hb c).1 hc)
      rw [h1, h2]
      exact ih c
    · have hstep : embSt ((finitize M k hb).step c) = M.step (embSt c) :=
        finitize_step M k hb c hc
      rw [← hstep]
      exact ih ((finitize M k hb).step c)

/-- 投影 1：状态号。 -/
theorem finitize_run_state (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k) (t : ℕ)
    (c : Cfg (Fin k) ΓH) :
    ((finitize M k hb).run t c).state.val = (M.run t (embSt c)).state := by
  have h := congrArg Cfg.state (finitize_run M k hb t c)
  simpa using h

/-- 投影 2：停机判定。 -/
theorem finitize_run_halted (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k) (t : ℕ)
    (c : Cfg (Fin k) ΓH) :
    (finitize M k hb).halted ((finitize M k hb).run t c) ↔ M.halted (M.run t (embSt c)) := by
  rw [finitize_halted_iff]
  rw [finitize_run]

/-- 投影 3：接受判定。 -/
theorem finitize_run_accept (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k) (t : ℕ)
    (c : Cfg (Fin k) ΓH) :
    ((finitize M k hb).run t c).state = (finitize M k hb).accept
      ↔ (M.run t (embSt c)).state = M.accept := by
  constructor
  · intro h
    have h2 : (M.run t (embSt c)).state = ((finitize M k hb).run t c).state.val := by
      simpa using (congrArg Cfg.state (finitize_run M k hb t c)).symm
    have h3 : (finitize M k hb).accept.val = M.accept := rfl
    rw [h2, ← h3]
    exact congrArg Fin.val h
  · intro h
    apply Fin.ext
    have h2 : (M.run t (embSt c)).state = ((finitize M k hb).run t c).state.val := by
      simpa using (congrArg Cfg.state (finitize_run M k hb t c)).symm
    have h3 : (finitize M k hb).accept.val = M.accept := rfl
    rw [← h2, h3]
    exact h

/-! ## §4 空间口径与停机口径不变 -/

/-- `runInSpace` 的交换图：搬家后的有界跑 = 原机器有界跑再抹索引。 -/
theorem finitize_runInSpace (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k) (S t : ℕ)
    (c : Cfg (Fin k) ΓH) :
    Option.map embSt ((finitize M k hb).runInSpace S t c) = M.runInSpace S t (embSt c) := by
  induction t generalizing c with
  | zero =>
    by_cases hs : c.space ≤ S
    · simp [TM.runInSpace, hs]
    · simp [TM.runInSpace, hs]
  | succ t ih =>
    by_cases hs : c.space ≤ S
    · by_cases hh : (finitize M k hb).halted c
      · have hth : M.halted (embSt c) := (finitize_halted_iff M k hb c).1 hh
        simp [TM.runInSpace, hs, hh, hth]
      · have hth : ¬ M.halted (embSt c) := fun h => hh ((finitize_halted_iff M k hb c).2 h)
        have hstep : embSt ((finitize M k hb).step c) = M.step (embSt c) :=
          finitize_step M k hb c hh
        simp only [TM.runInSpace, embSt_space, hs, hh, hth, ↓reduceIte]
        rw [ih ((finitize M k hb).step c), hstep]
    · simp [TM.runInSpace, hs]

/-- 同一预算下接受判定完全相同。 -/
theorem finitize_acceptsInSpaceBound (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k)
    (x : List Bool) (S T : ℕ) :
    (finitize M k hb).acceptsInSpaceBound x S T = M.acceptsInSpaceBound x S T := by
  unfold TM.acceptsInSpaceBound
  have hmap : Option.map embSt ((finitize M k hb).runInSpace S T ((finitize M k hb).init x))
      = M.runInSpace S T (M.init x) := by
    rw [finitize_runInSpace, finitize_init]
  rw [← hmap]
  cases hx : (finitize M k hb).runInSpace S T ((finitize M k hb).init x) with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    rw [decide_eq_decide]
    have h3 : (finitize M k hb).accept.val = M.accept := by
      show M.accept = M.accept; rfl
    constructor
    · intro h
      rw [embSt_state, h, h3]
    · intro h
      apply Fin.ext
      rw [h3]
      exact h

/-- 投影 4：`acceptsInSpace` 只差预算里的表大小（`k` 与 `ΓH = Fin 10`）。 -/
theorem finitize_acceptsInSpace (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k)
    (x : List Bool) (S : ℕ) :
    acceptsInSpace (m := 10) (finitize M k hb) x S
      = M.acceptsInSpaceBound x S (configCount k 10 S) := by
  show (finitize M k hb).acceptsInSpaceBound x S (configCount k 10 S) = _
  exact finitize_acceptsInSpaceBound M k hb x S (configCount k 10 S)

/-- 停机口径不变（`haltsWithin` 两边等价）。 -/
theorem finitize_halts (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k)
    (x : List Bool) (t : ℕ) :
    (finitize M k hb).haltsWithin x t ↔ M.haltsWithin x t := by
  unfold TM.haltsWithin
  rw [finitize_run_halted, finitize_init]

/-- `embSt` 单射（状态号相同 + 带子相同 ⇒ 格局相同）。 -/
theorem embSt_inj {k : ℕ} {c c' : Cfg (Fin k) ΓH} (h : embSt c = embSt c') : c = c' := by
  obtain ⟨s, l, a, r⟩ := c
  obtain ⟨s', l', a', r'⟩ := c'
  have hs : s.val = s'.val := congrArg Cfg.state h
  have hl : l = l' := congrArg Cfg.left h
  have ha : a = a' := congrArg Cfg.head h
  have hr : r = r' := congrArg Cfg.right h
  subst hl; subst ha; subst hr
  have hss : s = s' := Fin.ext hs
  subst hss
  rfl

/-- **严格空间口径里的停机判定也不变**：`HaltsInSpace` 两边同真同假
（`configCount` 常数写死成 `(k,10)`）。 -/
theorem finitize_haltsInSpace_iff (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k)
    (x : List Bool) (S : ℕ) :
    HaltsInSpace (m := 10) (finitize M k hb) x S
      ↔ ∃ c : Cfg ℕ ΓH,
          M.runInSpace S (configCount k 10 S) (M.init x) = some c ∧ M.halted c := by
  unfold HaltsInSpace
  have hmap := finitize_runInSpace M k hb S (configCount k 10 S) ((finitize M k hb).init x)
  rw [finitize_init] at hmap
  constructor
  · rintro ⟨c, hc, hh⟩
    refine ⟨embSt c, ?_, (finitize_halted_iff M k hb c).1 hh⟩
    rw [← hmap, hc]
    rfl
  · rintro ⟨d, hd, hh⟩
    have hlt : d.state < k := by
      rcases (by simpa [TM.halted] using hh : d.state = M.accept ∨ d.state = M.reject) with h | h
      · rw [h]; exact hb.accept_lt
      · rw [h]; exact hb.reject_lt
    refine ⟨⟨⟨d.state, hlt⟩, d.left, d.head, d.right⟩, ?_, ?_⟩
    · cases hr : (finitize M k hb).runInSpace S (configCount k 10 S) ((finitize M k hb).init x) with
      | none =>
        rw [hr] at hmap
        simp only [Option.map_none] at hmap
        rw [← hmap] at hd
        exact absurd hd (by simp)
      | some c =>
        rw [hr] at hmap
        simp only [Option.map_some] at hmap
        have hcd : embSt c = d := Option.some.inj (hmap.trans hd)
        have hce : c = (⟨⟨d.state, hlt⟩, d.left, d.head, d.right⟩ : Cfg (Fin k) ΓH) := by
          apply embSt_inj
          rw [hcd]
          rfl
        rw [hce]
    · exact (finitize_halted_iff M k hb _).2 (hh)

/-- **严格空间口径整条不变**：搬家前后 `InSpaceStrictly` 同真同假
（停机侧换成本仓 `ℕ` 机器上的 `runInSpace` 说法，接受侧用 `acceptsInSpace`）。 -/
theorem finitize_inSpaceStrictly_iff (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k)
    (L : Language) (S : ℕ → ℕ) :
    InSpaceStrictly (m := 10) (finitize M k hb) L S
      ↔ (∀ x, (∃ c : Cfg ℕ ΓH,
            M.runInSpace (S x.length) (configCount k 10 (S x.length)) (M.init x) = some c
              ∧ M.halted c) ∧
          (x ∈ L ↔ M.acceptsInSpaceBound x (S x.length)
            (configCount k 10 (S x.length)) = true)) := by
  unfold InSpaceStrictly
  refine forall_congr' (fun x => ?_)
  rw [finitize_haltsInSpace_iff, finitize_acceptsInSpace]

/-! ## §5 实际机器怎么满足前提 -/

/-- **`finitize_of_bounded`**：把前提写成显式 ∀ 形式，结论是搬家后的逐步相等。
实际机器（`tableTM` 家族）用有限枚举就能验 `delta_closed`（`Fin k × Fin 10` 个格子），
所以 `StateClosed` 是**可判定**的，`finitize` 能直接吃 `ofClosed`。 -/
theorem finitize_of_bounded (M : TM ℕ ΓH) (k : ℕ)
    (hs : M.start < k) (ha : M.accept < k) (hr : M.reject < k)
    (hδ : ∀ q : Fin k, ∀ g : ΓH, (M.δ q.val g).1 < k)
    (t : ℕ) (c : Cfg (Fin k) ΓH) :
    embSt ((finitize M k (StateBounded.ofClosed ⟨hs, ha, hr, hδ⟩)).run t c)
      = M.run t (embSt c) :=
  finitize_run M k (StateBounded.ofClosed ⟨hs, ha, hr, hδ⟩) t c

/-- 反过来：`StateBounded` 也能收成有限量词（无损）。 -/
theorem StateBounded.toClosed {M : TM ℕ ΓH} {k : ℕ} (h : StateBounded M k) :
    StateClosed M k :=
  ⟨h.start_lt, h.accept_lt, h.reject_lt, fun q _ => h.delta_lt q.val _ q.isLt⟩

/-- **直通洞#8**：`ComputesBoolInSpace` 可以从 `ℕ` 机器搬到 `Fin k` 机器。
左侧是本仓机器上同口径的“∃ 停格局 + 接受/拒绝对齐”条件。 -/
theorem finitize_computesBoolInSpace (M : TM ℕ ΓH) (k : ℕ) (hb : StateBounded M k)
    (f : List Bool → Bool) (S : ℕ → ℕ)
    (h : ∀ x, ∃ c : Cfg ℕ ΓH,
        M.runInSpace (S x.length) (configCount k 10 (S x.length)) (M.init x) = some c ∧
        ((c.state = M.accept ∧ f x = true) ∨ (c.state = M.reject ∧ f x = false))) :
    ComputesBoolInSpace (m := 10) (finitize M k hb) f S := by
  intro x
  obtain ⟨d, hd, hcase⟩ := h x
  have hlt : d.state < k := by
    rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact hb.accept_lt
    · rw [h1]; exact hb.reject_lt
  have hmap := finitize_runInSpace M k hb (S x.length) (configCount k 10 (S x.length))
    ((finitize M k hb).init x)
  rw [finitize_init] at hmap
  rw [hd] at hmap
  refine ⟨⟨⟨d.state, hlt⟩, d.left, d.head, d.right⟩, ?_, ?_⟩
  · cases hr : (finitize M k hb).runInSpace (S x.length) (configCount k 10 (S x.length))
        ((finitize M k hb).init x) with
    | none =>
      rw [hr] at hmap
      simp only [Option.map_none] at hmap
      exact absurd hmap (by simp)
    | some c =>
      rw [hr] at hmap
      simp only [Option.map_some] at hmap
      have hcd : embSt c = d := Option.some.inj hmap
      have hce : c = (⟨⟨d.state, hlt⟩, d.left, d.head, d.right⟩ : Cfg (Fin k) ΓH) := by
        apply embSt_inj
        rw [hcd]
        rfl
      rw [hce]
  · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, h2⟩
      apply Fin.ext
      show d.state = (finitize M k hb).accept.val
      rw [show (finitize M k hb).accept.val = M.accept from by show M.accept = M.accept; rfl]
      exact h1
    · right
      refine ⟨?_, h2⟩
      apply Fin.ext
      show d.state = (finitize M k hb).reject.val
      rw [show (finitize M k hb).reject.val = M.reject from by show M.reject = M.reject; rfl]
      exact h1

/-! ## §6 公理体检 -/

#print axioms PvsNP.finitize_halted_iff
#print axioms PvsNP.finitize_step
#print axioms PvsNP.finitize_run
#print axioms PvsNP.finitize_run_state
#print axioms PvsNP.finitize_run_halted
#print axioms PvsNP.finitize_run_accept
#print axioms PvsNP.finitize_runInSpace
#print axioms PvsNP.finitize_acceptsInSpaceBound
#print axioms PvsNP.finitize_acceptsInSpace
#print axioms PvsNP.finitize_halts
#print axioms PvsNP.finitize_inSpaceStrictly_iff
#print axioms PvsNP.finitize_of_bounded
#print axioms PvsNP.finitize_haltsInSpace_iff
#print axioms PvsNP.finitize_computesBoolInSpace
#print axioms PvsNP.StateBounded.ofClosed
#print axioms PvsNP.StateBounded.toClosed

end PvsNP
