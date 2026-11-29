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

end HsemCounter
end PvsNP
