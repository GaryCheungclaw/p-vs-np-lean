import PvsNP.PrefixGap

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

/-!
# T28 · 把 T26 的前缀缺口反例升到 `hsem` 层（`sliceLang jWalk q` 显式形 + 设备）

本文件只做 T26 自报的「剩余①」：算清 `sliceLang jWalk (X*X)` 的显式形状，
再造一台**对该语言正确**的机器，最后把 `hsem` 装配路线（`DeviceLayer` + `hflip`）
在 `jWalk` 这个目标上的**空转**写成定理。

零 sorry / admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace HsemCounter

open Polynomial

open PvsNP.SelfRefSem (OtmAccept HSem)
open PvsNP.PrefixGap (walkTM jWalk enumDecider_jWalk flipAccept_needs_prefix_gap
  not_otmAccept_single otmAccept_double walk_poly_one walk_poly_two)
open PvsNP.HFlipReal (FlipAccept HFlip ResidualObligation flipAccept_of_hflip)

/-! ## 1. `walkTM` 的通用扫描引理（`k` 步后头在位置 `k`，长度 `m ≥ k+1`） -/

theorem map_one_eq_replicate (l : List Bool) :
    l.map (fun _ => (1 : Fin 2)) = List.replicate l.length 1 := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [ih, List.replicate_succ]

theorem walk_init_nil : (walkTM.toTM).init ([] : List Bool) = ⟨0, [], 0, []⟩ := rfl

theorem walk_init_cons (b : Bool) (bs : List Bool) :
    (walkTM.toTM).init (b :: bs) = ⟨0, [], 1, List.replicate bs.length 1⟩ := by
  simp [TM.init, walkTM]

theorem walk_run_one_step {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

theorem eval_XX (n : ℕ) : ((Polynomial.X * Polynomial.X : ℕ[X]).eval n) = n * n := by
  simp [Polynomial.eval_mul]

/-- `k < m` 时，第 `k` 步的格局：状态 `0`，头在非 blank 格上，右边还剩 `m-k-1` 格。 -/
theorem walk_run_lt (m : ℕ) : ∀ k : ℕ, k < m →
    (walkTM.toTM).run k ((walkTM.toTM).init (List.replicate m true))
      = ⟨0, List.replicate k 1, 1, List.replicate (m - k - 1) 1⟩
  | 0, hk => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [TM.run, walk_init_cons, List.replicate_succ]
  | k + 1, hk => by
    have hk' : k < m := by omega
    have hstep : (walkTM.toTM).run (k + 1) ((walkTM.toTM).init (List.replicate m true))
        = (walkTM.toTM).step ((walkTM.toTM).run k ((walkTM.toTM).init (List.replicate m true))) := by
      rw [TM.run_add walkTM.toTM k 1, walk_run_one_step]
    rw [hstep, walk_run_lt m k hk']
    have hj : m - k - 1 = (m - k - 2) + 1 := by omega
    have hidx : m - (k + 1) - 1 = m - k - 2 := by omega
    rw [hj, hidx, List.replicate_succ]
    simp [TM.step, TM.halted, TM.move, walkTM, List.replicate_succ]

/-- 走满 `m` 步：头落在第一个 blank 上，状态仍是 `0`。 -/
theorem walk_run_at : ∀ m : ℕ,
    (walkTM.toTM).run m ((walkTM.toTM).init (List.replicate m true))
      = ⟨0, List.replicate m 1, 0, []⟩
  | 0 => rfl
  | m' + 1 => by
    have hstep : (walkTM.toTM).run (m' + 1) ((walkTM.toTM).init (List.replicate (m' + 1) true))
        = (walkTM.toTM).step
          ((walkTM.toTM).run m' ((walkTM.toTM).init (List.replicate (m' + 1) true))) := by
      rw [TM.run_add walkTM.toTM m' 1, walk_run_one_step]
    rw [hstep, walk_run_lt (m' + 1) m' (by omega)]
    simp [TM.step, TM.halted, TM.move, walkTM, List.replicate_succ]

/-- 再走一步：读到 blank，进 `accept = 1`。 -/
theorem walk_run_succ (m : ℕ) :
    (walkTM.toTM).run (m + 1) ((walkTM.toTM).init (List.replicate m true))
      = ⟨1, List.replicate m 1, 0, []⟩ := by
  have hstep : (walkTM.toTM).run (m + 1) ((walkTM.toTM).init (List.replicate m true))
      = (walkTM.toTM).step ((walkTM.toTM).run m ((walkTM.toTM).init (List.replicate m true))) := by
    rw [TM.run_add walkTM.toTM m 1, walk_run_one_step]
  rw [hstep, walk_run_at]
  simp [TM.step, TM.halted, TM.move, walkTM]

/-- `2 ≤ m` 时，时间 `m * m` 足够走完并驻点在接受态。 -/
theorem walk_accept_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ((walkTM.toTM).run (m * m) ((walkTM.toTM).init (List.replicate m true))).state
      = (1 : Fin 3) := by
  have hle : m + 1 ≤ m * m := by
    have h1 : m * 2 ≤ m * m := Nat.mul_le_mul_left m (by omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, m * m = (m + 1) + d := ⟨m * m - (m + 1), by omega⟩
  rw [hd, TM.run_add walkTM.toTM (m + 1) d, walk_run_succ m,
    TM.run_of_halted walkTM.toTM (Or.inl rfl) d]

/-! ## 2. 短串（长度 `≤ 1`）不接受 -/

theorem walk_state_zero_of_le_one {y : List Bool} (h : y.length ≤ 1) :
    ((walkTM.toTM).run ((Polynomial.X * Polynomial.X : ℕ[X]).eval y.length)
      ((walkTM.toTM).init y)).state = (0 : Fin 3) := by
  have hy : y = [] ∨ ∃ b, y = [b] := by
    cases y with
    | nil => exact Or.inl rfl
    | cons b bs =>
      right
      refine ⟨b, ?_⟩
      cases bs with
      | nil => rfl
      | cons b' bs' => simp at h
  rcases hy with rfl | ⟨b, rfl⟩
  · have h0 : ((Polynomial.X * Polynomial.X : ℕ[X]).eval ([] : List Bool).length) = 0 := by
      simp [Polynomial.eval_mul]
    rw [h0]
    rfl
  · have hb : ((Polynomial.X * Polynomial.X : ℕ[X]).eval ([b].length)) = 1 := by
      simp [Polynomial.eval_mul]
    have hinit : (walkTM.toTM).init [b] = ⟨0, [], 1, []⟩ := by
      simpa using walk_init_cons b []
    rw [hb, walk_run_one_step, hinit]
    simp [TM.step, TM.halted, TM.move, walkTM]

/-! ## 3. 从 `orun` 降到 `run`（`walkTM` 从不查询、从不拒绝） -/

/-- 非停机且状态不是 `ask`：一步 `ostep` 就退回 `TM.step`（`wr` 恒 `none`，缓冲空）。 -/
theorem walk_ostep {c : Cfg (Fin 3) (Fin 2)} (hc : ¬ walkTM.halted c)
    (hq : c.state ≠ walkTM.ask) :
    walkTM.ostep upspaceOracle ⟨c, []⟩ = ⟨(walkTM.toTM).step c, []⟩ := by
  have hos : walkTM.ostep upspaceOracle ⟨c, []⟩ = walkTM.plain ⟨c, []⟩ := by
    simp [OTM.ostep, hc, hq]
  rw [hos]
  simp [OTM.plain, walkTM]

/-- `walkTM` 的状态永远只可能是 `0`（走）或 `1`（接受）——与磁带内容无关。 -/
theorem walk_step_zero_blank_state (l r : List (Fin 2)) :
    ((walkTM.toTM).step ⟨0, l, 0, r⟩).state = (1 : Fin 3) := by
  simp [TM.step, TM.halted, TM.move, walkTM]

theorem walk_step_zero_nonblank_state {a : Fin 2} (ha : a ≠ 0) (l r : List (Fin 2)) :
    ((walkTM.toTM).step ⟨0, l, a, r⟩).state = (0 : Fin 3) := by
  cases r <;> simp [TM.step, TM.halted, TM.move, walkTM, ha]

theorem walk_step_one_state (b : Fin 2) (l r : List (Fin 2)) :
    ((walkTM.toTM).step ⟨1, l, b, r⟩).state = (1 : Fin 3) := by
  simp [TM.step, TM.halted, TM.move, walkTM]

theorem walk_state_mem {c : Cfg (Fin 3) (Fin 2)} (t : ℕ)
    (hc : c.state = 0 ∨ c.state = 1) :
    ((walkTM.toTM).run t c).state = 0 ∨ ((walkTM.toTM).run t c).state = 1 := by
  induction t generalizing c with
  | zero => simpa [TM.run] using hc
  | succ t ih =>
    have hstep : (walkTM.toTM).run (t + 1) c = (walkTM.toTM).step ((walkTM.toTM).run t c) := by
      rw [TM.run_add walkTM.toTM t 1, walk_run_one_step]
    rw [hstep]
    obtain h | h := ih hc
    · cases hrun : (walkTM.toTM).run t c with
      | mk st l hd r =>
        have hst : st = 0 := by
          rw [hrun] at h
          simpa using h
        rw [hst]
        fin_cases hd
        · exact Or.inr (walk_step_zero_blank_state l r)
        · exact Or.inl (walk_step_zero_nonblank_state (by decide) l r)
    · cases hrun : (walkTM.toTM).run t c with
      | mk st l hd r =>
        have hst : st = 1 := by
          rw [hrun] at h
          simpa using h
        rw [hst]
        exact Or.inr (walk_step_one_state hd l r)

theorem walk_orun_halted {c : Cfg (Fin 3) (Fin 2)} (hh : (walkTM.toTM).halted c) (t : ℕ) :
    walkTM.orun upspaceOracle t ⟨c, []⟩ = ⟨c, []⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hos : walkTM.ostep upspaceOracle ⟨c, []⟩ = ⟨c, []⟩ := by
      simp [OTM.ostep, hh]
    calc walkTM.orun upspaceOracle (t + 1) ⟨c, []⟩
        = walkTM.orun upspaceOracle t (walkTM.ostep upspaceOracle ⟨c, []⟩) := rfl
      _ = walkTM.orun upspaceOracle t ⟨c, []⟩ := by rw [hos]
      _ = ⟨c, []⟩ := ih

/-- `orun` 与 `run` 状态同步（缓冲恒空，且从不查询）。 -/
theorem walk_orun_eq (t : ℕ) (c : Cfg (Fin 3) (Fin 2))
    (hc : c.state = 0 ∨ c.state = 1) :
    walkTM.orun upspaceOracle t ⟨c, []⟩ = ⟨(walkTM.toTM).run t c, []⟩ := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rcases hc with h0 | h1
    · have hnh : ¬ (walkTM.toTM).halted c := by simp [TM.halted, walkTM, h0]
      have hq : c.state ≠ walkTM.ask := by simp [walkTM, h0]
      have hos : walkTM.ostep upspaceOracle ⟨c, []⟩ = ⟨(walkTM.toTM).step c, []⟩ :=
        walk_ostep hnh hq
      have hst : ((walkTM.toTM).step c).state = 0 ∨ ((walkTM.toTM).step c).state = 1 := by
        have h := walk_state_mem 1 (c := c) (Or.inl h0)
        rwa [walk_run_one_step] at h
      calc walkTM.orun upspaceOracle (t + 1) ⟨c, []⟩
          = walkTM.orun upspaceOracle t (walkTM.ostep upspaceOracle ⟨c, []⟩) := rfl
        _ = walkTM.orun upspaceOracle t ⟨(walkTM.toTM).step c, []⟩ := by rw [hos]
        _ = ⟨(walkTM.toTM).run t ((walkTM.toTM).step c), []⟩ := ih _ hst
        _ = ⟨(walkTM.toTM).run (t + 1) c, []⟩ := rfl
    · have hhalt : (walkTM.toTM).halted c := Or.inl h1
      have hos : walkTM.ostep upspaceOracle ⟨c, []⟩ = ⟨c, []⟩ := by
        simp [OTM.ostep, hhalt]
      calc walkTM.orun upspaceOracle (t + 1) ⟨c, []⟩
          = walkTM.orun upspaceOracle t (walkTM.ostep upspaceOracle ⟨c, []⟩) := rfl
        _ = walkTM.orun upspaceOracle t ⟨c, []⟩ := by rw [hos]
        _ = ⟨c, []⟩ := walk_orun_halted hhalt t
        _ = ⟨(walkTM.toTM).run (t + 1) c, []⟩ := by
            rw [TM.run_of_halted walkTM.toTM hhalt]

theorem walk_oinit_state (y : List Bool) : (walkTM.oinit y).cfg.state = (0 : Fin 3) := by
  cases y <;> rfl

theorem walk_orun_all (t : ℕ) (y : List Bool) :
    walkTM.orun upspaceOracle t (walkTM.oinit y)
      = ⟨(walkTM.toTM).run t ((walkTM.toTM).init y), []⟩ := by
  simpa [OTM.oinit] using walk_orun_eq t (walkTM.oinit y).cfg (Or.inl (walk_oinit_state y))

/-- `OtmAccept jWalk y` 逐字化成「`walkTM` 在 `y` 上跑 `|y|²` 步后处于状态 `1`」。 -/
theorem otmAccept_iff_run (y : List Bool) :
    OtmAccept jWalk y ↔
      ((walkTM.toTM).run ((Polynomial.X * Polynomial.X : ℕ[X]).eval y.length)
        ((walkTM.toTM).init y)).state = (1 : Fin 3) := by
  unfold OtmAccept
  rw [enumDecider_jWalk]
  show ((walkTM.orun upspaceOracle ((Polynomial.X * Polynomial.X : ℕ[X]).eval y.length)
      (walkTM.oinit y)).cfg.state = (1 : Fin 3)) ↔
    ((walkTM.toTM).run ((Polynomial.X * Polynomial.X : ℕ[X]).eval y.length)
      ((walkTM.toTM).init y)).state = (1 : Fin 3)
  rw [walk_orun_all]

/-- `walkTM` 的 `init` 只依赖输入长度（`inp` 恒为 `1`）。 -/
theorem walk_init_replicate_succ (m : ℕ) :
    (walkTM.toTM).init (List.replicate (m + 1) true) = ⟨0, [], 1, List.replicate m 1⟩ := by
  rw [List.replicate_succ, walk_init_cons]
  simp

theorem walk_init_eq_replicate (y : List Bool) :
    (walkTM.toTM).init y = (walkTM.toTM).init (List.replicate y.length true) := by
  cases y with
  | nil => rfl
  | cons b bs =>
    have hlen : (b :: bs).length = bs.length + 1 := rfl
    rw [hlen, List.replicate_succ, walk_init_cons b bs, ← List.replicate_succ,
      walk_init_replicate_succ]

/-- 长度 `≥ 2` 的证书一律被接受。 -/
theorem otmAccept_of_two_le {y : List Bool} (h : 2 ≤ y.length) : OtmAccept jWalk y := by
  rw [otmAccept_iff_run, walk_init_eq_replicate, eval_XX]
  exact walk_accept_of_two_le h

/-- 长度 `≤ 1` 的证书一律不被接受。 -/
theorem not_otmAccept_of_le_one {y : List Bool} (h : y.length ≤ 1) : ¬ OtmAccept jWalk y := by
  intro hacc
  rw [otmAccept_iff_run] at hacc
  rw [walk_state_zero_of_le_one h] at hacc
  exact absurd hacc (by decide)

/-- **`OtmAccept jWalk` 的完整判据**：证书长度 `≥ 2`。 -/
theorem otmAccept_walk_iff {y : List Bool} : OtmAccept jWalk y ↔ 2 ≤ y.length := by
  constructor
  · intro h
    by_contra hc
    exact not_otmAccept_of_le_one (by omega) h
  · exact otmAccept_of_two_le

/-! ## 4. `sliceLang jWalk (X*X)` 的显式形状 -/

theorem two_le_of_two_le_mul_self {n : ℕ} (h : 2 ≤ n * n) : 2 ≤ n := by
  by_contra hc
  have h1 : n ≤ 1 := by omega
  have h2 : n * n ≤ 1 := by
    calc n * n ≤ 1 * 1 := Nat.mul_le_mul h1 h1
      _ = 1 := rfl
  omega

/-- **显式形**：`sliceLang jWalk (X*X) = {x | 2 ≤ |x|}`。
也就是说：长度 `0`、`1` 的 `x` **不属于**；长度 `≥ 2` 的 `x` **属于**（取长度 `|x|²` 的全 `true` 证书）。 -/
theorem sliceLang_jWalk_two :
    PvsNP.sliceLang jWalk (Polynomial.X * Polynomial.X) =
      {x : List Bool | 2 ≤ x.length} := by
  ext x
  rw [PvsNP.SelfRefSem.mem_sliceLang_iff_exists_otm]
  constructor
  · rintro ⟨y, hy, hacc⟩
    rw [otmAccept_walk_iff, hy, eval_XX] at hacc
    exact two_le_of_two_le_mul_self hacc
  · intro hx
    refine ⟨List.replicate (x.length * x.length) true, ?_, ?_⟩
    · rw [List.length_replicate, eval_XX]
    · apply otmAccept_of_two_le
      rw [List.length_replicate]
      have h4 : 2 * 2 ≤ x.length * x.length := Nat.mul_le_mul hx hx
      omega


/-! ## 5. 设备机：`{x | 2 ≤ |x|}` 的判定器（4 状态 / 3 字母表，两步判长度）

状态：`0` = 还没数到格、`1` = 数到一格、`2` = 接受（≥ 2 格，停机）、`3` = 拒绝。
字母表：`0` blank、`1` 读作 `true`、`2` 读作 `false`。
时间 `T x = |x| + 1`：读两格就够（多出来的步数落在接受/拒绝驻点上）。 -/

def twoTM : TM (Fin 4) (Fin 3) where
  start := 0
  accept := 2
  reject := 3
  blank := 0
  inp := fun b => if b then 1 else 2
  δ := fun q a =>
    if q = 0 then (if a = 0 then (3, 0, Dir.stay) else (1, a, Dir.right))
    else if q = 1 then (if a = 0 then (3, 0, Dir.stay) else (2, a, Dir.right))
    else (q, a, Dir.stay)

theorem two_inp_ne_zero (b : Bool) : twoTM.inp b ≠ (0 : Fin 3) := by
  cases b <;> simp [twoTM]

theorem two_init_nil : twoTM.init ([] : List Bool) = ⟨0, [], 0, []⟩ := rfl

theorem two_init_cons (a : Bool) (l : List Bool) :
    twoTM.init (a :: l) = ⟨0, [], twoTM.inp a, l.map twoTM.inp⟩ := rfl

theorem run_two_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 2 c = M.step (M.step c) := rfl

theorem two_step_zero_nonblank_cons {a b : Fin 3} (ha : a ≠ 0) (l r : List (Fin 3)) :
    twoTM.step ⟨0, l, a, b :: r⟩ = ⟨1, a :: l, b, r⟩ := by
  simp [TM.step, TM.halted, TM.move, twoTM, ha]

theorem two_step_zero_nonblank_nil {a : Fin 3} (ha : a ≠ 0) (l : List (Fin 3)) :
    twoTM.step ⟨0, l, a, []⟩ = ⟨1, a :: l, 0, []⟩ := by
  simp [TM.step, TM.halted, TM.move, twoTM, ha]

theorem two_step_one_nonblank_cons {a b : Fin 3} (ha : a ≠ 0) (l r : List (Fin 3)) :
    twoTM.step ⟨1, l, a, b :: r⟩ = ⟨2, a :: l, b, r⟩ := by
  simp [TM.step, TM.halted, TM.move, twoTM, ha]

theorem two_step_one_nonblank_state {a : Fin 3} (ha : a ≠ 0) (l r : List (Fin 3)) :
    (twoTM.step ⟨1, l, a, r⟩).state = (2 : Fin 4) := by
  cases r <;> simp [TM.step, TM.halted, TM.move, twoTM, ha]

theorem two_step_zero_blank_nil :
    twoTM.step ⟨0, [], 0, []⟩ = ⟨3, [], 0, []⟩ := by
  simp [TM.step, TM.halted, TM.move, twoTM]

theorem two_step_one_blank_nil (l : List (Fin 3)) :
    twoTM.step ⟨1, l, 0, []⟩ = ⟨3, l, 0, []⟩ := by
  simp [TM.step, TM.halted, TM.move, twoTM]

/-- 长度 `≥ 2`：两步后进接受态。 -/
theorem two_run_two_accept (a b : Bool) (rest : List Bool) :
    (twoTM.run 2 (twoTM.init (a :: b :: rest))).state = (2 : Fin 4) := by
  rw [run_two_eq, two_init_cons a (b :: rest), List.map_cons,
    two_step_zero_nonblank_cons (two_inp_ne_zero a)]
  exact two_step_one_nonblank_state (two_inp_ne_zero b) _ _

/-- 长度 `0`：一步拒绝。 -/
theorem two_run_one_nil : (twoTM.run 1 (twoTM.init [])).state = (3 : Fin 4) := by
  rw [show twoTM.run 1 (twoTM.init []) = twoTM.step (twoTM.init []) from rfl,
    two_init_nil, two_step_zero_blank_nil]

/-- 长度 `1`：两步拒绝。 -/
theorem two_run_two_single (a : Bool) :
    (twoTM.run 2 (twoTM.init [a])).state = (3 : Fin 4) := by
  rw [run_two_eq, two_init_cons a [], List.map_nil,
    two_step_zero_nonblank_nil (two_inp_ne_zero a), two_step_one_blank_nil]

/-- **设备判据**：跑 `|x| + 1` 步接受 ⟺ `2 ≤ |x|`。 -/
theorem two_accept_iff (x : List Bool) :
    ((twoTM.run (x.length + 1) (twoTM.init x)).state = (2 : Fin 4)) ↔ 2 ≤ x.length := by
  constructor
  · intro h
    by_contra hc
    have hle : x.length ≤ 1 := by omega
    have hx : x = [] ∨ ∃ a, x = [a] := by
      cases x with
      | nil => exact Or.inl rfl
      | cons a xs =>
        right
        refine ⟨a, ?_⟩
        cases xs with
        | nil => rfl
        | cons b rest => simp at hle
    rcases hx with rfl | ⟨a, rfl⟩
    · simp only [List.length_nil] at h
      norm_num at h
      rw [two_run_one_nil] at h
      exact absurd h (by decide)
    · simp only [List.length_cons, List.length_nil, Nat.zero_add] at h
      norm_num at h
      rw [two_run_two_single] at h
      exact absurd h (by decide)
  · intro h
    cases x with
    | nil => simp at h
    | cons a xs =>
      cases xs with
      | nil => simp at h
      | cons b rest =>
        have h2 := two_run_two_accept a b rest
        have hhalt : twoTM.halted (twoTM.run 2 (twoTM.init (a :: b :: rest))) := Or.inl h2
        have hT : (a :: b :: rest).length + 1 = 2 + ((a :: b :: rest).length - 1) := by
          simp
          omega
        rw [hT, TM.run_add twoTM 2 ((a :: b :: rest).length - 1),
          TM.run_of_halted twoTM hhalt]
        exact h2

/-- **`hsem` 在 `jWalk` 上为真**：`{x | 2 ≤ |x|}` 由 `twoTM` 在 `|x| + 1` 步内判定。 -/
theorem hsem_jWalk_two :
    HSem jWalk (Polynomial.X * Polynomial.X) twoTM (fun x => x.length + 1) := by
  intro x
  rw [sliceLang_jWalk_two]
  simpa [twoTM] using two_accept_iff x

/-! ## 6. `hsem` 装配路线在 `jWalk` 上的空转（`DeviceLayer` + `hflip` 不可同时成立） -/

/-- **义务不可满足**：`jWalk` 上不存在「`DeviceLayer` + `hflip`」这套假设的实例。
不是设备造不出（§5 就有一台判定同一语言的机器），而是 `hflip` 那条义务
（`homeAt` 形状 / 前缀封闭）在该目标上**无解**。 -/
theorem hsem_device_hflip_unsat :
    ∀ (k K : ℕ) (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
      (Qb : Type) [DecidableEq Qb] (B : TM Qb (Option Bool)) (bb : ℕ → ℕ),
      ¬ (PvsNP.HSemAssembly.DeviceLayer M T B (Polynomial.X * Polynomial.X) bb ∧ HFlip B jWalk) := by
  intro k K M T Qb inst B bb h
  obtain ⟨hD, hH⟩ := h
  exact @flipAccept_needs_prefix_gap Qb inst B
    (flipAccept_of_hflip (j := jWalk) hD.1 hH)

/-- 连「去符号翻转」的剩余义务 `ResidualObligation` 在 `jWalk` 上都不存在。 -/
theorem residualObligation_false_jWalk : ¬ ResidualObligation jWalk := by
  rintro ⟨Q, inst, B, bb, -, h⟩
  exact @flipAccept_needs_prefix_gap Q inst B h

/-- **`hsem_counter`**：`jWalk` 这个目标上的三件事同时成立 ——

1. 【**义务不可满足**】任何「`DeviceLayer` + `hflip`」组合都不成立
   （`hsem_of_device` 的假设集在该目标是空集，定理对它永不可用）；
2. 【整包空】连 `ResidualObligation`（`hflip` 去掉符号翻转、只剩「全的补判定器」）也没有；
3. 【**结论却真**】`hsem` 的结论在 `jWalk` 上成立：一台 4 状态机两步判长度。

所以问题不是「设备不存在」，而是「`hflip` 这套义务对这类目标无解」：
它把 `OtmAccept` 的**前缀封闭性**当成了目标的性质，而 `jWalk` 恰好违反它（T26）。 -/
theorem hsem_counter :
    (∀ (k K : ℕ) (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
      (Qb : Type) [DecidableEq Qb] (B : TM Qb (Option Bool)) (bb : ℕ → ℕ),
      ¬ (PvsNP.HSemAssembly.DeviceLayer M T B (Polynomial.X * Polynomial.X) bb ∧ HFlip B jWalk))
    ∧ ¬ ResidualObligation jWalk
    ∧ HSem jWalk (Polynomial.X * Polynomial.X) twoTM (fun x => x.length + 1) :=
  ⟨hsem_device_hflip_unsat, residualObligation_false_jWalk, hsem_jWalk_two⟩

/-! ## 7. 公理审计 -/

#print axioms PvsNP.HsemCounter.walk_run_lt
#print axioms PvsNP.HsemCounter.walk_accept_of_two_le
#print axioms PvsNP.HsemCounter.otmAccept_walk_iff
#print axioms PvsNP.HsemCounter.sliceLang_jWalk_two
#print axioms PvsNP.HsemCounter.two_accept_iff
#print axioms PvsNP.HsemCounter.hsem_jWalk_two
#print axioms PvsNP.HsemCounter.hsem_device_hflip_unsat
#print axioms PvsNP.HsemCounter.residualObligation_false_jWalk
#print axioms PvsNP.HsemCounter.hsem_counter

end HsemCounter
end PvsNP
