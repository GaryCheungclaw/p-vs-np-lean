import PvsNP.ReadGroupGeneral

/-!
# L7cf · 读机的 accept 也要真（三槽非零时也得能停）

交接卡：`CARD_L7cf_读机真停机.md`。基线 `f15febd`。

## 缺口（`ReadGroupGeneral.read_all_not_halted`）

`Read3Fixed.read3FixedTM.accept = accQf`（三槽恒 0），而 `phDone` 末态带真实
三值 ⇒ **末态不 halted**（只在 `q' % 2^k ≠ 0` 时可证）。

## 路线：出口构型（与 `StepV2Decide` 同口径）

审计 `AUDIT_ACCEPT_20261202.md` 的结论是「accept 必须是**独立的终结标签**，
值放在带面上，不能塞进固定槽」。`StepV2Decide` 因此加了终结相位 `.phAcc`。
本文件照此办理：

* 状态层 `QH k := QF k ⊕ Bool`：`Sum.inl q` 是跑动段，`Sum.inr true` 是接受
  出口（`accept`），`Sum.inr false` 是拒绝出口（`reject`）；
* 转移 `rhδ`：`phDone` 上再走一步写 `Sum.inr true`（`Dir.stay`，带面不动）；
* 于是 `7k+10` 走完三值（带面 `pref` 三段携带 `q'`/`a'`/`d`），
  **再一步 `7k+11` 真停**在 `Sum.inr true`。

不改 `Read3Fixed.lean` 任何一行。

## `read3Fixed_q` / `_qa` 要不要同步

不要。它们的末相位是 `phMove1` / `phReadA`，不是 `phDone`，包一层后仍是
`Sum.inl`，本来就**不该停**（`mid_not_halted` 对任意 `Sum.inl` 状态成立）。
需要停的只有 `phDone` 这一个出口。

判据：零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace Read3Accept

open PvsNP.TapeV3
open PvsNP.Read3Fixed

/-! ## 1. 状态层：跑动段 `Sum.inl` + 两个终结标签 -/

/-- 新状态空间：跑动段 `QF k`，加上接受/拒绝两个终结标签（`true`/`false`）。 -/
abbrev QH (k : ℕ) : Type := QF k ⊕ Bool

/-- 跑动构型提升到新状态空间。 -/
abbrev liftCfg {k : ℕ} (c : Cfg (QF k) Γ) : Cfg (QH k) Γ :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 新转移：跑动段照抄 `r3fδ`；`phDone` 上一步跃迁到接受出口；出口自环。 -/
def rhδ (k : ℕ) (s : QH k) (g : Γ) : QH k × Γ × Dir :=
  match s with
  | Sum.inl q =>
    if q.2.2.2.1 = phDone then (Sum.inr true, g, Dir.stay)
    else (Sum.inl (r3fδ k q g).1, (r3fδ k q g).2.1, (r3fδ k q g).2.2)
  | Sum.inr _ => (Sum.inr true, g, Dir.stay)

/-- **带真停出口的读机**：`accept` / `reject` 是独立终结标签。 -/
def read3AccTM (k : ℕ) : TM (QH k) Γ where
  start := Sum.inl (startQf k)
  accept := Sum.inr true
  reject := Sum.inr false
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := rhδ k

abbrev MAcc (k : ℕ) : TM (QH k) Γ := read3AccTM k

/-- 入口构型（三槽 0、`phReadQ`），与 `read_all_general` 的起点逐字相同。 -/
abbrev entryCfg (k na nq' na' nd : ℕ) (La R : List Γ) : Cfg (QF k) Γ :=
  ⟨startQf k,
    pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La),
    some V3Sym.sep,
    cellm k na' ++ (cellm k nd ++ R)⟩

/-- 接受 ≠ 拒绝（`StepV2Decide.accept_ne_reject` 的对应物）。 -/
theorem accept_ne_reject (k : ℕ) : (MAcc k).accept ≠ (MAcc k).reject := by
  simp [MAcc, read3AccTM]

/-- 步数：`7k+10` 走完三值，再一步停。 -/
theorem steps_real_halt (k : ℕ) : 7 * k + 10 + 1 = 7 * k + 11 := by ring

/-! ## 2. 单步骨架 -/

/-- `run (t+1)` 就是再走一步（与 `run_succF` 同型，任意机器）。 -/
theorem run_succ_eq_step {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ)
    (c : Cfg Q Γ) : M.run (t + 1) c = M.step (M.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    show M.run (t + 1) (M.step c) = M.step (M.run t (M.step c))
    exact ih (M.step c)

/-- `Sum.inl` 状态永不停机（`accept`/`reject` 都是 `Sum.inr`）。 -/
theorem mid_not_halted (k : ℕ) (q : QF k) (l r : List Γ) (g : Γ) :
    ¬ (MAcc k).halted ⟨Sum.inl q, l, g, r⟩ := by
  rintro (h | h) <;> exact absurd h (by simp [MAcc, read3AccTM])

/-- 出口自环：`Sum.inr true` 是停机态，一步不动。 -/
theorem step_halt (k : ℕ) (l r : List Γ) (g : Γ) :
    (MAcc k).step ⟨Sum.inr true, l, g, r⟩ = ⟨Sum.inr true, l, g, r⟩ := by
  have h : (MAcc k).halted ⟨Sum.inr true, l, g, r⟩ := Or.inl rfl
  rw [TM.step, ite_eq_left h]

/-- `phDone` 上一步落到接受出口（带面原样带出）。 -/
theorem step_done (k : ℕ) (q : QF k) (g : Γ) (l r : List Γ)
    (h : q.2.2.2.1 = phDone) :
    (MAcc k).step ⟨Sum.inl q, l, g, r⟩ = ⟨Sum.inr true, l, g, r⟩ := by
  rw [TM.step, ite_eq_right (mid_not_halted k q l r g)]
  simp [MAcc, read3AccTM, rhδ, h, TM.move]

/-- 转移在非出口跑动态上与旧机逐字同构（状态只是 `Sum.inl` 包一层）。 -/
theorem δ_lift (k : ℕ) (q : QF k) (g : Γ) (h : q.2.2.2.1 ≠ phDone) :
    (MAcc k).δ (Sum.inl q) g
      = (Sum.inl (r3fδ k q g).1, (r3fδ k q g).2.1, (r3fδ k q g).2.2) := by
  simp [MAcc, read3AccTM, rhδ, h]

/-- `move` 与提升交换（两台机 `blank` 都是 `none`）。 -/
theorem move_lift (k : ℕ) (s : QF k) (a : Γ) (l r : List Γ) (d : Dir) :
    (MAcc k).move (Sum.inl s) l a r d = liftCfg ((M k).move s l a r d) := by
  cases d <;> cases l <;> cases r <;> simp [TM.move, liftCfg, MAcc, M, read3AccTM, read3FixedTM]

/-- 关键单步：非 `phDone` 的跑动步与新机构型逐字对应。 -/
theorem step_lift (k : ℕ) (q : QF k) (g : Γ) (l r : List Γ)
    (h : q.2.2.2.1 ≠ phDone) :
    (MAcc k).step ⟨Sum.inl q, l, g, r⟩ = liftCfg ((M k).step ⟨q, l, g, r⟩) := by
  rw [TM.step, ite_eq_right (mid_not_halted k q l r g)]
  by_cases hc : (M k).halted ⟨q, l, g, r⟩
  · rw [TM.step, ite_eq_left hc]
    -- 旧机停机只可能在 `accQf`（相位 done，与 `h` 矛盾）或 `rejQf`
    rcases hc with h1 | h1
    · have hq : q = accQf k := h1
      rw [hq] at h
      exact absurd rfl h
    · have hq : q = rejQf k := h1
      subst hq
      simp [MAcc, M, read3AccTM, read3FixedTM, rhδ, r3fδ, rejQf, phBad, phDone,
        TM.move, liftCfg]
  · rw [TM.step, ite_eq_right hc]
    rw [δ_lift k q g h]
    exact move_lift k (r3fδ k q g).1 (r3fδ k q g).2.1 l r (r3fδ k q g).2.2

/-- 旧机在 `phDone` 配置上一步不动（`Dir.stay`，即使三槽非零也不在 accept）。 -/
theorem old_step_done (k : ℕ) (c : Cfg (QF k) Γ)
    (h : c.state.2.2.2.1 = phDone) : (M k).step c = c := by
  rw [TM.step]
  by_cases hc : (M k).halted c
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    obtain ⟨q, l, g, r⟩ := c
    obtain ⟨qv, av, dv, ph, cnt⟩ := q
    have hp : ph = phDone := h
    simp [M, read3FixedTM, r3fδ, hp, TM.move]

/-! ## 3. 全程模拟：`7k+11` 步落接受出口 -/

/-- 任意时刻：要么与旧机逐字同构，要么已经停在接受出口（且旧机那时在 `phDone`）。 -/
theorem run_acc_disj (k : ℕ) (c : Cfg (QF k) Γ) :
    ∀ t : ℕ,
      (MAcc k).run t (liftCfg c) = liftCfg ((M k).run t c)
      ∨ ((MAcc k).run t (liftCfg c)
            = ⟨Sum.inr true, ((M k).run t c).left,
                ((M k).run t c).head, ((M k).run t c).right⟩
          ∧ ((M k).run t c).state.2.2.2.1 = phDone) := by
  intro t
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    have hn : (MAcc k).run (t + 1) (liftCfg c)
        = (MAcc k).step ((MAcc k).run t (liftCfg c)) :=
      run_succ_eq_step (MAcc k) t (liftCfg c)
    have ho : (M k).run (t + 1) c = (M k).step ((M k).run t c) :=
      run_succ_eq_step (M k) t c
    rw [hn, ho]
    rcases ih with ih | ⟨ih, ihph⟩
    · rw [ih]
      by_cases hd : ((M k).run t c).state.2.2.2.1 = phDone
      · right
        constructor
        · rw [step_done k _ _ _ _ hd, old_step_done k _ hd]
        · rw [old_step_done k _ hd]; exact hd
      · left
        rw [step_lift k _ _ _ _ hd]
    · rw [ih, step_halt]
      right
      refine ⟨?_, ?_⟩
      · rw [old_step_done k _ ihph]
      · rw [old_step_done k _ ihph]; exact ihph

/-- 旧机 `7k+10+1` 步原地不动（末态 `phDone`、三槽带值、不在 accept）。 -/
theorem old_run_stay (k na nq' na' nd : ℕ) (hk : 1 ≤ k) (La R : List Γ) :
    (M k).run (7 * k + 10 + 1) (entryCfg k na nq' na' nd La R)
      = (M k).run (7 * k + 10) (entryCfg k na nq' na' nd La R) := by
  rw [run_succ_eq_step, read3Fixed_full k 0 na nq' na' nd hk La R]
  exact old_step_done k _ rfl

/-- `Sum.inl` 构型 ≠ 接受出口构型。 -/
theorem liftCfg_ne_inr (k : ℕ) (c : Cfg (QF k) Γ) (b : Bool) (l r : List Γ) (g : Γ) :
    liftCfg c ≠ (⟨Sum.inr b, l, g, r⟩ : Cfg (QH k) Γ) := by
  intro h
  have hs := congrArg (fun c : Cfg (QH k) Γ => c.state) h
  exact absurd hs (by simp [liftCfg])

/-- 末步：`phDone` 上再走一步就是接受出口（带面照 `phDone` 那一刻原样带出）。 -/
theorem run_acc_succ_of_done (k : ℕ) (c : Cfg (QF k) Γ) (t : ℕ)
    (h : ((M k).run t c).state.2.2.2.1 = phDone) :
    (MAcc k).run (t + 1) (liftCfg c)
      = ⟨Sum.inr true, ((M k).run (t + 1) c).left,
          ((M k).run (t + 1) c).head, ((M k).run (t + 1) c).right⟩ := by
  have hn : (MAcc k).run (t + 1) (liftCfg c)
      = (MAcc k).step ((MAcc k).run t (liftCfg c)) :=
    run_succ_eq_step (MAcc k) t (liftCfg c)
  have ho : (M k).run (t + 1) c = (M k).step ((M k).run t c) :=
    run_succ_eq_step (M k) t c
  rw [hn, ho]
  rcases run_acc_disj k c t with ih | ⟨ih, _⟩
  · rw [ih, step_done k _ _ _ _ h, old_step_done k _ h]
  · rw [ih, step_halt, old_step_done k _ h]

/-- **主定理（构型）**：`7k+10` 走完三值，再一步停在接受出口，
带面三段 `pref` 携带 `q'`/`a'`/`d`。 -/
theorem read_acc_run (k na nq' na' nd : ℕ) (hk : 1 ≤ k) (La R : List Γ) :
    (MAcc k).run (7 * k + 10 + 1) (liftCfg (entryCfg k na nq' na' nd La R))
      = ⟨Sum.inr true,
          pref k na' (some V3Sym.sep) (pref k nq' (some V3Sym.sep)
            (pref k na (some V3Sym.sep) La)),
          some V3Sym.sep,
          cellm k nd ++ R⟩ := by
  have hfull := read3Fixed_full k 0 na nq' na' nd hk La R
  have hdone : ((M k).run (7 * k + 10) (entryCfg k na nq' na' nd La R)).state.2.2.2.1
      = phDone := by
    rw [hfull]
  rw [run_acc_succ_of_done k (entryCfg k na nq' na' nd La R) (7 * k + 10) hdone,
    old_run_stay k na nq' na' nd hk La R, hfull]

/-- **真停机**：`7k+10` 走完三值，再一步 `7k+11` 停——三槽非零也停。 -/
theorem read_all_halted (k na nq' na' nd : ℕ) (hk : 1 ≤ k) (La R : List Γ) :
    (MAcc k).halted
      ((MAcc k).run (7 * k + 10 + 1) (liftCfg (entryCfg k na nq' na' nd La R))) := by
  rw [read_acc_run k na nq' na' nd hk La R]
  exact Or.inl rfl

/-! ## 4. 判定口径 `IsReadDone`（与 `StepV2Decide.haltedD` 同构） -/

/-- 读机「到位」判定：停在接受出口。 -/
def IsReadDone (k : ℕ) (c : Cfg (QH k) Γ) : Prop := c.state = Sum.inr true

/-- 判定口径逐字就是 `state = accept`。 -/
theorem isReadDone_iff_accept (k : ℕ) (c : Cfg (QH k) Γ) :
    IsReadDone k c ↔ c.state = (MAcc k).accept := Iff.rfl

/-- 末态「到位」。 -/
theorem read_done_at_end (k na nq' na' nd : ℕ) (hk : 1 ≤ k) (La R : List Γ) :
    IsReadDone k
      ((MAcc k).run (7 * k + 10 + 1) (liftCfg (entryCfg k na nq' na' nd La R))) := by
  rw [read_acc_run k na nq' na' nd hk La R]; rfl

/-- 跑动段里的任何构型都「未到位」。 -/
theorem not_isReadDone_inl (k : ℕ) (q : QF k) (l r : List Γ) (g : Γ) :
    ¬ IsReadDone k ⟨Sum.inl q, l, g, r⟩ := by
  intro h
  exact absurd h (by simp [IsReadDone])

/-- 入口「未到位」：光进不出不算完。 -/
theorem entry_not_done (k na nq' na' nd : ℕ) (La R : List Γ) :
    ¬ IsReadDone k (liftCfg (entryCfg k na nq' na' nd La R)) :=
  not_isReadDone_inl k _ _ _ _

/-- 旧路径 `7k+10` 的末态（提升后）在新机里**未到位**——这正是缺口本身。 -/
theorem old_done_not_done (k na nq' na' nd : ℕ) (_hk : 1 ≤ k) (La R : List Γ) :
    ¬ IsReadDone k (liftCfg ((M k).run (7 * k + 10) (entryCfg k na nq' na' nd La R))) :=
  not_isReadDone_inl k _ _ _ _

end Read3Accept
end PvsNP
