import PvsNP.SetupTM

/-!
# E3 `setupTM` 的运行规格（完整：分相规格 + 主定理 + 步数闭式）

**已证**：单步/物理写法一族 `stepR`…`cfS`、计数右行 `rk_mid`/`rk_end`、
计数左行 `lk_run`/`lk_run_cf`/`lk_blank`、就地写串 `wr_run`、左行写串 `pw_run`、
内嵌 `shiftRTM` 的对齐 `sh_step`/`sh_run`/`sh_phase_cf`、
摊开机第一相 `phaseA`（外壁 + 状态段前缀 `preP` + 尾墙，回到内壁）、
右边距 `margin_one`/`margin_run`、右行到首格 `phaseC`、
摊开相 `exH_one`/`ex_one`/`exTail_run`/`phaseD`、
收尾 `home_walk`/`phaseE`/`phaseF`，以及主定理 `setupTM_run`（含步数闭式
`setupSteps`；`m=1,W=5` 代入得 223、`m=2` 得 283，与实测一致）。

`SetupTM.sδ` 在 commit `c151691` 里修过两处（`mg` 多写一格、`sh` 缺宽度参数），
本文件 §1–§9 的通用件与 `phaseA`/`phaseC` 不受影响，§11 是按**修好后的表**写的。

零 sorry、零 admit。
-/

namespace PvsNP
namespace SetupTM

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.ShiftTM
open PvsNP.RoundDyn
open PvsNP.StepAcc

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {k K : ℕ}

/-! ## 1. 物理前缀写法 `Cf` -/

/-- 配置的「物理」写法：`P` 是读头左边那串格子（**左→右**，不是最近的在前）。 -/
def Cf (q : StS k K) (P : List ΓH) (a : ΓH) (S : List ΓH) : Cfg (StS k K) ΓH :=
  ⟨q, P.reverse, a, S⟩

theorem cf_right (q : StS k K) (P : List ΓH) (a : ΓH) (S : List ΓH) :
    (Cf q P a S).right = S := rfl

/-! ## 2. 单步（物理写法） -/

theorem stepR (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' b : ΓH} {S : List ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.right)) (L : List ΓH) :
    (setupTM M dflt W m).run 1 ⟨q, L, a, b :: S⟩ = ⟨q', a' :: L, b, S⟩ := by
  rw [stepOf _ q q' a a' Dir.right hq hr h L (b :: S), mvRight]

theorem stepL (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' b : ΓH} {S : List ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.left)) (L : List ΓH) :
    (setupTM M dflt W m).run 1 ⟨q, b :: L, a, S⟩ = ⟨q', L, b, a' :: S⟩ := by
  rw [stepOf _ q q' a a' Dir.left hq hr h (b :: L) S, mvLeft]

theorem stepLnil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' : ΓH} {S : List ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.left)) :
    (setupTM M dflt W m).run 1 ⟨q, [], a, S⟩ = ⟨q', [], hz, a' :: S⟩ := by
  rw [stepOf _ q q' a a' Dir.left hq hr h [] S]
  rfl

theorem stepS (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' : ΓH} {S : List ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.stay)) (L : List ΓH) :
    (setupTM M dflt W m).run 1 ⟨q, L, a, S⟩ = ⟨q', L, a', S⟩ := by
  rw [stepOf _ q q' a a' Dir.stay hq hr h L S, mvStay]

/-- 物理写法：右一步。 -/
theorem cfR (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' b : ΓH} {S : List ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.right)) (P : List ΓH) :
    (setupTM M dflt W m).run 1 (Cf q P a (b :: S)) = Cf q' (P ++ [a']) b S := by
  have h1 : (setupTM M dflt W m).run 1 (Cf q P a (b :: S)) = ⟨q', a' :: P.reverse, b, S⟩ :=
    stepR M dflt W m hq hr h P.reverse
  rw [h1]
  simp [Cf, List.reverse_append]

/-- 物理写法：左一步（左边有格）。 -/
theorem cfL (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' c : ΓH} {S : List ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.left)) (P : List ΓH) :
    (setupTM M dflt W m).run 1 (Cf q (P ++ [c]) a S) = Cf q' P c (a' :: S) := by
  have h1 : (setupTM M dflt W m).run 1 (Cf q (P ++ [c]) a S)
      = ⟨q', P.reverse, c, a' :: S⟩ := by
    rw [show Cf q (P ++ [c]) a S = ⟨q, (P ++ [c]).reverse, a, S⟩ from rfl,
      show (P ++ [c]).reverse = c :: P.reverse from by simp]
    exact stepL M dflt W m hq hr h P.reverse
  rw [h1]; rfl

/-- 物理写法：左一步（左边全空白）。 -/
theorem cfLnil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' : ΓH} {S : List ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.left)) :
    (setupTM M dflt W m).run 1 (Cf q [] a S) = Cf q' [] hz (a' :: S) := by
  rw [show Cf q [] a S = ⟨q, [], a, S⟩ from rfl]
  exact stepLnil M dflt W m hq hr h

/-- 物理写法：不动。 -/
theorem cfS (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' : ΓH} {S : List ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.stay)) (P : List ΓH) :
    (setupTM M dflt W m).run 1 (Cf q P a S) = Cf q' P a' S := by
  rw [show Cf q P a S = ⟨q, P.reverse, a, S⟩ from rfl]
  exact stepS M dflt W m hq hr h P.reverse

/-- 右一步（右侧走完，补空白）。 -/
theorem stepRnil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {q q' : StS k K} {a a' : ΓH}
    (hq : q ≠ (setupTM M dflt W m).accept) (hr : q ≠ (setupTM M dflt W m).reject)
    (h : (setupTM M dflt W m).δ q a = (q', a', Dir.right)) (L : List ΓH) :
    (setupTM M dflt W m).run 1 ⟨q, L, a, []⟩ = ⟨q', a' :: L, hz, []⟩ := by
  rw [stepOf _ q q' a a' Dir.right hq hr h L []]
  rfl

/-! ## 3. 计数右行 `rk` / 计数左行 `lk` -/

/-- 右行 `c` 步（右侧有 `b`），落在 `rk 0` 上。 -/
theorem rk_mid_raw (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (hn : next ≠ StCtx.dead) :
    ∀ (c : ℕ), 1 ≤ c → ∀ (A : List ΓH), A.length = c - 1 → ∀ (b : ΓH) (B L : List ΓH) (x : ΓH),
      (setupTM M dflt W m).run c ⟨Sum.inl (StCtx.rk c next), L, x, A ++ b :: B⟩
        = ⟨Sum.inl (StCtx.rk 0 next), A.reverse ++ (x :: L), b, B⟩
  | 0, hc, _, _, _, _, _, _ => by omega
  | 1, hc, A, hA, b, B, L, x => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.reverse_nil]
      exact stepR M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
        (dRkSucc M dflt W m 0 next x) L
    | cons a t => simp at hA
  | c + 2, hc, A, hA, b, B, L, x => by
    obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
      cases A with
      | nil => simp at hA
      | cons a t => exact ⟨a, t, rfl⟩
    have hA' : A'.length = (c + 1) - 1 := by simp at hA ⊢; omega
    simp only [List.cons_append]
    rw [show c + 2 = 1 + (c + 1) from by omega, TM.run_add,
      show 1 + (c + 1) = c + 2 from by omega,
      stepR M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
        (dRkSucc M dflt W m (c + 1) next x) L,
      rk_mid_raw M dflt W m next hn (c + 1) (by omega) A' hA' b B (x :: L) a]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- 物理写法：右行 `c` 步（右侧有 `b`），再一步退出。 -/
theorem rk_mid (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (hn : next ≠ StCtx.dead) (c : ℕ) (hc : 1 ≤ c)
    (A : List ΓH) (hA : A.length = c - 1) (b : ΓH) (B : List ΓH)
    (P : List ΓH) (x : ΓH) :
    (setupTM M dflt W m).run (c + 1) (Cf (Sum.inl (.rk c next)) P x (A ++ b :: B))
      = Cf (Sum.inl next) (P ++ x :: A) b B := by
  rw [TM.run_add,
    show Cf (Sum.inl (StCtx.rk c next)) P x (A ++ b :: B)
      = (⟨Sum.inl (StCtx.rk c next), P.reverse, x, A ++ b :: B⟩ : Cfg (StS k K) ΓH) from rfl,
    rk_mid_raw M dflt W m next hn c hc A hA b B P.reverse x,
    show (⟨Sum.inl (StCtx.rk 0 next), A.reverse ++ (x :: P.reverse), b, B⟩ : Cfg (StS k K) ΓH)
      = Cf (Sum.inl (StCtx.rk 0 next)) (P ++ x :: A) b B from by simp [Cf, List.reverse_append, List.reverse_cons, List.append_assoc]]
  exact cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
    (dRkZero M dflt W m next b) (P ++ x :: A)

/-- 右行 `c` 步（右侧正好走完，末尾补空白），落在 `rk 0` 上。 -/
theorem rk_end_raw (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (hn : next ≠ StCtx.dead) :
    ∀ (c : ℕ), 1 ≤ c → ∀ (A : List ΓH), A.length = c - 1 → ∀ (L : List ΓH) (x : ΓH),
      (setupTM M dflt W m).run c ⟨Sum.inl (StCtx.rk c next), L, x, A⟩
        = ⟨Sum.inl (StCtx.rk 0 next), A.reverse ++ (x :: L), hz, []⟩
  | 0, hc, _, _, _, _ => by omega
  | 1, hc, A, hA, L, x => by
    cases A with
    | nil =>
      simp only [List.reverse_nil, List.nil_append]
      exact stepRnil M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
        (dRkSucc M dflt W m 0 next x) L
    | cons a t => simp at hA
  | c + 2, hc, A, hA, L, x => by
    obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
      cases A with
      | nil => simp at hA
      | cons a t => exact ⟨a, t, rfl⟩
    have hA' : A'.length = (c + 1) - 1 := by simp at hA ⊢; omega
    rw [show c + 2 = 1 + (c + 1) from by omega, TM.run_add,
      show 1 + (c + 1) = c + 2 from by omega,
      stepR M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
        (dRkSucc M dflt W m (c + 1) next x) L,
      rk_end_raw M dflt W m next hn (c + 1) (by omega) A' hA' (x :: L) a]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- 物理写法：右行 `c` 步（右侧正好走完），再一步退出。 -/
theorem rk_end (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (hn : next ≠ StCtx.dead) (c : ℕ) (hc : 1 ≤ c)
    (A : List ΓH) (hA : A.length = c - 1) (P : List ΓH) (x : ΓH) :
    (setupTM M dflt W m).run (c + 1) (Cf (Sum.inl (.rk c next)) P x A)
      = Cf (Sum.inl next) (P ++ x :: A) hz [] := by
  rw [TM.run_add,
    show Cf (Sum.inl (StCtx.rk c next)) P x A
      = (⟨Sum.inl (StCtx.rk c next), P.reverse, x, A⟩ : Cfg (StS k K) ΓH) from rfl,
    rk_end_raw M dflt W m next hn c hc A hA P.reverse x,
    show (⟨Sum.inl (StCtx.rk 0 next), A.reverse ++ (x :: P.reverse), hz, []⟩ : Cfg (StS k K) ΓH)
      = Cf (Sum.inl (StCtx.rk 0 next)) (P ++ x :: A) hz [] from by simp [Cf, List.reverse_append, List.reverse_cons, List.append_assoc]]
  exact cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
    (dRkZero M dflt W m next hz) (P ++ x :: A)

/-- 左行 `c` 步 + 一步退出。 -/
theorem lk_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (hn : next ≠ StCtx.dead) (c : ℕ) (hc : 1 ≤ c)
    (A : List ΓH) (hA : A.length = c - 1) (y : ΓH) (L S : List ΓH) (x : ΓH) :
    (setupTM M dflt W m).run (c + 1) (⟨Sum.inl (.lk c next), A ++ (y :: L), x, S⟩)
      = ⟨Sum.inl next, L, y, A.reverse ++ (x :: S)⟩ := by
  have hne : ∀ c', 1 ≤ c' → (Sum.inl (.lk c' next) : StS k K) ≠ (setupTM M dflt W m).accept :=
    fun c' _ => ctx_ne_dead _ (by simp)
  have hne' : ∀ c', 1 ≤ c' → (Sum.inl (.lk c' next) : StS k K) ≠ (setupTM M dflt W m).reject :=
    fun c' _ => ctx_ne_dead _ (by simp)
  have hδ : ∀ (c' : ℕ) (g : ΓH), 1 ≤ c' →
      (setupTM M dflt W m).δ (Sum.inl (.lk c' next)) g
        = (Sum.inl (.lk (c' - 1) next), g, Dir.left) :=
    fun c' g hc' => dLk M dflt W m c' hc' next g
  rw [TM.run_add,
    writeL (setupTM M dflt W m) (fun c' => Sum.inl (.lk c' next)) hne hne' hδ c hc A hA y L S x]
  exact stepS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
    (dLkZero M dflt W m next y) L

/-- 物理写法：左行 `c` 步 + 退出。 -/
theorem lk_run_cf (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (hn : next ≠ StCtx.dead) (c : ℕ) (hc : 1 ≤ c)
    (A : List ΓH) (hA : A.length = c - 1) (y : ΓH) (L : List ΓH) (x : ΓH) (S : List ΓH) :
    (setupTM M dflt W m).run (c + 1) (Cf (Sum.inl (.lk c next)) ((A ++ y :: L).reverse) x S)
      = Cf (Sum.inl next) L.reverse y (A.reverse ++ (x :: S)) := by
  rw [show Cf (Sum.inl (StCtx.lk c next)) ((A ++ y :: L).reverse) x S
      = (⟨Sum.inl (StCtx.lk c next), A ++ (y :: L), x, S⟩ : Cfg (StS k K) ΓH) from by
    simp [Cf]]
  rw [lk_run M dflt W m next hn c hc A hA y L S x]
  simp [Cf, List.reverse_reverse]

/-! ## 4. 就地写一串（右行）/ 左行写一串 -/

theorem cfWrOne (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (y : ΓH) (next : StCtx k K) (hn : next ≠ StCtx.dead)
    (P : List ΓH) (x b : ΓH) (S : List ΓH) :
    (setupTM M dflt W m).run 1 (Cf (Sum.inl (.wr [y] next)) P x (b :: S))
      = Cf (Sum.inl next) (P ++ [y]) b S :=
  cfR M dflt W m (ctx_ne_dead (StCtx.wr [y] next) (by simp))
    (ctx_ne_dead (StCtx.wr [y] next) (by simp)) (dWrOne M dflt W m y next x) P

theorem cfWrCons (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (y z : ΓH) (zs : List ΓH) (next : StCtx k K) (hn : next ≠ StCtx.dead)
    (P : List ΓH) (x b : ΓH) (S : List ΓH) :
    (setupTM M dflt W m).run 1 (Cf (Sum.inl (.wr (y :: z :: zs) next)) P x (b :: S))
      = Cf (Sum.inl (.wr (z :: zs) next)) (P ++ [y]) b S :=
  cfR M dflt W m (ctx_ne_dead (StCtx.wr (y :: z :: zs) next) (by simp))
    (ctx_ne_dead (StCtx.wr (y :: z :: zs) next) (by simp)) (dWrCons M dflt W m y z zs next x) P

/-- 就地写 `pat`（物理写法）：右带拆成 `B ++ b :: rest`、`|B| + 1 = |pat|`，
写完正好停在 `b` 上。 -/
theorem wr_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (hn : next ≠ StCtx.dead) :
    ∀ (pat B : List ΓH), pat ≠ [] → ∀ (b : ΓH) (rest : List ΓH), B.length + 1 = pat.length →
      ∀ (P : List ΓH) (x : ΓH),
      (setupTM M dflt W m).run pat.length (Cf (Sum.inl (.wr pat next)) P x (B ++ b :: rest))
        = Cf (Sum.inl next) (P ++ pat) b rest
  | [], B, hne, b, rest, _, P, x => by exact absurd rfl hne
  | [y], B, hne, b, rest, hB, P, x => by
    have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_cons, List.length_nil] at hB; omega)
    subst hB0
    have hlen : ([y] : List ΓH).length = 1 := rfl
    rw [hlen, show (([] : List ΓH) ++ (b :: rest)) = b :: rest from rfl]
    exact cfWrOne M dflt W m y next hn P x b rest
  | y :: z :: zs, B, hne, b, rest, hB, P, x => by
    obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, B = b0 :: b1 := by
      cases B with
      | nil => simp at hB
      | cons a t => exact ⟨a, t, rfl⟩
    have hB' : b1.length + 1 = (z :: zs).length := by
      simp only [List.length_cons] at hB ⊢; omega
    have hlen : (y :: z :: zs : List ΓH).length = 1 + (z :: zs).length := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add,
      show (((b0 :: b1) ++ (b :: rest)) : List ΓH) = b0 :: (b1 ++ (b :: rest)) from rfl]
    rw [cfWrCons M dflt W m y z zs next hn P x b0 (b1 ++ b :: rest)]
    have hIH := wr_run M dflt W m next hn (z :: zs) b1 (by simp) b rest hB' (P ++ [y]) b0
    rw [hIH, List.append_assoc, List.singleton_append]

/-! ## 5. 左行写一串（左边全空白） -/

theorem cfPwOne (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (y : ΓH) (v₀ : ℕ) (x : ΓH) (S : List ΓH) :
    (setupTM M dflt W m).run 1 (Cf (Sum.inl (.pw [y] v₀)) [] x S)
      = Cf (Sum.inl (.fin v₀)) [] y S :=
  cfS M dflt W m (ctx_ne_dead (StCtx.pw [y] v₀) (by simp))
    (ctx_ne_dead (StCtx.pw [y] v₀) (by simp)) (dPwOne M dflt W m y v₀ x) []

theorem cfPwCons (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (y z : ΓH) (zs : List ΓH) (v₀ : ℕ) (x : ΓH) (S : List ΓH) :
    (setupTM M dflt W m).run 1 (Cf (Sum.inl (.pw (y :: z :: zs) v₀)) [] x S)
      = Cf (Sum.inl (.pw (z :: zs) v₀)) [] hz (y :: S) :=
  cfLnil M dflt W m (ctx_ne_dead (StCtx.pw (y :: z :: zs) v₀) (by simp))
    (ctx_ne_dead (StCtx.pw (y :: z :: zs) v₀) (by simp)) (dPwCons M dflt W m y z zs v₀ x)

/-- 左行写 `pat ++ [z]`（左边全空白）：最后停在 `z` 上，左边空白。 -/
theorem pw_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (v₀ : ℕ) :
    ∀ (pat : List ΓH) (z : ΓH) (x : ΓH) (S : List ΓH),
      (setupTM M dflt W m).run (pat.length + 1) (Cf (Sum.inl (.pw (pat ++ [z]) v₀)) [] x S)
        = Cf (Sum.inl (.fin v₀)) [] z (pat.reverse ++ S)
  | [], z, x, S => by
    rw [show (([] : List ΓH).length + 1) = 1 from rfl]
    exact cfPwOne M dflt W m z v₀ x S
  | [y], z, x, S => by
    have hst : (Sum.inl (StCtx.pw (([y] : List ΓH) ++ [z]) v₀) : StS k K)
        = Sum.inl (StCtx.pw (y :: z :: []) v₀) := by simp
    have hlen : (([y] : List ΓH).length + 1) = 1 + 1 := rfl
    rw [hlen, TM.run_add, hst,
      cfPwCons M dflt W m y z [] v₀ x S]
    exact cfPwOne M dflt W m z v₀ hz (y :: S)
  | y :: z :: zs, z', x, S => by
    have hst : (Sum.inl (StCtx.pw ((y :: z :: zs) ++ [z']) v₀) : StS k K)
        = Sum.inl (StCtx.pw (y :: z :: (zs ++ [z'])) v₀) := by simp
    have hlen : (y :: z :: zs : List ΓH).length + 1 = 1 + ((z :: zs).length + 1) := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add, hst,
      cfPwCons M dflt W m y z (zs ++ [z']) v₀ x S,
      show (Sum.inl (StCtx.pw (z :: (zs ++ [z'])) v₀) : StS k K)
        = Sum.inl (StCtx.pw ((z :: zs) ++ [z']) v₀) from by simp,
      pw_run M dflt W m v₀ (z :: zs) z' hz (y :: S)]
    simp

/-! ## 6. 模拟 `shiftRTM` -/

/-- 通用单步（`δ` 已给定）。 -/
theorem stepAt {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (s s' : Q) (a a' : ΓH) (dd : Dir)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject) (hδ : M.δ s a = (s', a', dd)) (L r : List ΓH) :
    M.step ⟨s, L, a, r⟩ = M.move s' L a' r dd := by
  have hh : ¬ M.halted ⟨s, L, a, r⟩ := fun h => h.elim hne hne'
  unfold TM.step
  rw [if_neg hh, hδ]

theorem move_sh (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m w : ℕ)
    (q : StSh) (next : StCtx k K) (L : List ΓH) (a : ΓH) (R : List ΓH) (d : Dir) :
    (setupTM M dflt W m).move (Sum.inl (.sh w q next)) L a R d
      = ⟨Sum.inl (.sh w q next), ((shiftRTM w).move q L a R d).left,
          ((shiftRTM w).move q L a R d).head, ((shiftRTM w).move q L a R d).right⟩ := by
  cases d with
  | stay => rfl
  | left => cases L <;> rfl
  | right => cases R <;> rfl

/-- 模拟一步 = `shiftRTM` 的一步（状态套上 `next`）。 -/
theorem sh_step (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m w : ℕ)
    (s : StSh) (h : s ≠ StSh.halt) (next : StCtx k K)
    (L : List ΓH) (a : ΓH) (R : List ΓH) :
    (setupTM M dflt W m).step ⟨Sum.inl (.sh w s next), L, a, R⟩
      = ⟨Sum.inl (.sh w ((shiftRTM w).step ⟨s, L, a, R⟩).state next),
          ((shiftRTM w).step ⟨s, L, a, R⟩).left,
          ((shiftRTM w).step ⟨s, L, a, R⟩).head,
          ((shiftRTM w).step ⟨s, L, a, R⟩).right⟩ := by
  have hne : (Sum.inl (StCtx.sh w s next) : StS k K) ≠ (setupTM M dflt W m).accept :=
    ctx_ne_dead _ (by simp)
  have hne' : (Sum.inl (StCtx.sh w s next) : StS k K) ≠ (setupTM M dflt W m).reject :=
    ctx_ne_dead _ (by simp)
  have h1 : (setupTM M dflt W m).step ⟨Sum.inl (.sh w s next), L, a, R⟩
      = (setupTM M dflt W m).move (Sum.inl (.sh w (shδ w s a).1 next)) L (shδ w s a).2.1 R
          (shδ w s a).2.2 :=
    stepAt _ _ _ _ _ _ hne hne' (dShOther M dflt W m w s h next a) L R
  have h2 : (shiftRTM w).step ⟨s, L, a, R⟩
      = (shiftRTM w).move (shδ w s a).1 L (shδ w s a).2.1 R (shδ w s a).2.2 :=
    stepAt (shiftRTM w) s _ a _ _ h h rfl L R
  rw [h1, h2]
  cases hd : shδ w s a with
  | mk s' ad =>
    cases hd2 : ad with
    | mk a' d =>
      cases d <;> (cases L <;> cases R <;> rfl)

/-- 跑 `j` 步 = `shiftRTM` 跑 `j` 步（前提：中间不碰 `halt`）。 -/
theorem sh_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m w : ℕ)
    (next : StCtx k K) (j : ℕ) (s : StSh) (L : List ΓH) (a : ΓH) (R : List ΓH)
    (hh : ∀ i < j, ((shiftRTM w).run i ⟨s, L, a, R⟩).state ≠ StSh.halt) :
    (setupTM M dflt W m).run j ⟨Sum.inl (.sh w s next), L, a, R⟩
      = ⟨Sum.inl (.sh w ((shiftRTM w).run j ⟨s, L, a, R⟩).state next),
          ((shiftRTM w).run j ⟨s, L, a, R⟩).left,
          ((shiftRTM w).run j ⟨s, L, a, R⟩).head,
          ((shiftRTM w).run j ⟨s, L, a, R⟩).right⟩ := by
  induction j generalizing s L a R with
  | zero => rfl
  | succ j ih =>
    have hs : s ≠ StSh.halt := hh 0 (by omega)
    have hstep : ∀ i < j, ((shiftRTM w).run i ((shiftRTM w).step ⟨s, L, a, R⟩)).state ≠ StSh.halt := by
      intro i hi
      have h2 := hh (i + 1) (by omega)
      rw [show (shiftRTM w).run (i + 1) ⟨s, L, a, R⟩
        = (shiftRTM w).run i ((shiftRTM w).step ⟨s, L, a, R⟩) from rfl] at h2
      exact h2
    rw [show (setupTM M dflt W m).run (j + 1) ⟨Sum.inl (.sh w s next), L, a, R⟩
        = (setupTM M dflt W m).run j
          ((setupTM M dflt W m).step ⟨Sum.inl (.sh w s next), L, a, R⟩) from rfl,
      show (shiftRTM w).run (j + 1) ⟨s, L, a, R⟩
        = (shiftRTM w).run j ((shiftRTM w).step ⟨s, L, a, R⟩) from rfl,
      sh_step M dflt W m w s hs next L a R]
    exact ih _ _ _ _ hstep

/-- 一段 `shiftRTM w` + 退出：`S` 右移 `W` 格（贴墙插 `W` 个 `hz`）。 -/
theorem sh_phase_cf (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m w : ℕ)
    (hW : 1 ≤ w) (next : StCtx k K) (hn : next ≠ StCtx.dead) (P : List ΓH) (S : List ΓH)
    (hS : hs ∉ S) :
    (setupTM M dflt W m).run (shiftSteps w S + 1)
      (Cf (Sum.inl (.sh w StSh.go next)) P hs (S ++ [hs]))
      = Cf (Sum.inl next) P hs (List.replicate w hz ++ S ++ [hs]) := by
  have h1 : (setupTM M dflt W m).run (shiftSteps w S)
      (⟨Sum.inl (StCtx.sh w StSh.go next), P.reverse, hs, S ++ [hs]⟩ : Cfg (StS k K) ΓH)
      = (⟨Sum.inl (StCtx.sh w StSh.halt next), P.reverse, hs,
          List.replicate w hz ++ S ++ [hs]⟩ : Cfg (StS k K) ΓH) := by
    have h := sh_run M dflt W m w next (shiftSteps w S) StSh.go P.reverse hs (S ++ [hs])
      (shiftRTM_safe w hW S P.reverse hS)
    simp only [shiftRTM_run w hW S P.reverse hS] at h
    exact h
  calc (setupTM M dflt W m).run (shiftSteps w S + 1)
        (Cf (Sum.inl (.sh w StSh.go next)) P hs (S ++ [hs]))
      = (setupTM M dflt W m).run 1 ((setupTM M dflt W m).run (shiftSteps w S)
          (⟨Sum.inl (StCtx.sh w StSh.go next), P.reverse, hs, S ++ [hs]⟩ : Cfg (StS k K) ΓH)) := by
        rw [show Cf (Sum.inl (StCtx.sh w StSh.go next)) P hs (S ++ [hs])
          = (⟨Sum.inl (StCtx.sh w StSh.go next), P.reverse, hs, S ++ [hs]⟩ :
              Cfg (StS k K) ΓH) from rfl, TM.run_add]
    _ = (setupTM M dflt W m).run 1
          ⟨Sum.inl (StCtx.sh w StSh.halt next), P.reverse, hs,
            List.replicate w hz ++ S ++ [hs]⟩ := by rw [h1]
    _ = Cf (Sum.inl next) P hs (List.replicate w hz ++ S ++ [hs]) :=
        stepS M dflt W m (ctx_ne_dead (StCtx.sh w StSh.halt next) (by simp))
          (ctx_ne_dead (StCtx.sh w StSh.halt next) (by simp))
          (dShHalt M dflt W m w next hs) P.reverse

/-! ## 7. 小件 -/

theorem vOf_lt (M : TM (Fin k) (Fin K)) (g : ΓH) : vOf M g < K := by
  unfold vOf
  split <;> exact (M.inp _).isLt

theorem cellP_length (M : TM (Fin k) (Fin K)) {W : ℕ} (hK : K + 3 ≤ W) :
    (cellP M W).length = W :=
  cell_length W M.blank.val (by have := M.blank.isLt; omega)

theorem cellP_notMem (M : TM (Fin k) (Fin K)) (W : ℕ) : hs ∉ cellP M W := by
  simp only [cellP, cell]
  exact fun h => (List.mem_cons.mp h).elim (by decide) (hs_notMem_cbody _ _)

theorem headcellLen {W v : ℕ} (h : v + 2 ≤ W) : (headcell W v).length = W := by
  have := cbody_length W v h
  simp only [headcell, List.length_cons]
  omega

theorem cellsOfLen (W : ℕ) (vs : List ℕ) (h : ∀ v ∈ vs, v + 2 ≤ W) :
    (cellsOf W vs).length = W * vs.length := by
  induction vs with
  | nil => simp [cellsOf]
  | cons a t ih =>
    rw [show cellsOf W (a :: t) = cell W a ++ cellsOf W t from by
      simp [cellsOf, List.flatMap_cons]]
    rw [List.length_append, cell_length W a (h a (by simp)),
      ih (fun v hv => h v (by simp [hv])), List.length_cons]
    ring

theorem rep_split (n : ℕ) (a : ΓH) (X : List ΓH) :
    List.replicate (n + 1) a ++ X = List.replicate n a ++ (a :: X) := by
  induction n generalizing X with
  | zero => rfl
  | succ k ih =>
    show a :: (List.replicate (k + 1) a ++ X) = a :: (List.replicate k a ++ (a :: X))
    rw [ih]

theorem headD_cons_tail (l : List ΓH) (d : ΓH) (h : l ≠ []) : l.headD d :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- 左行 `c+1` 步（左边全空白）：右边多出 `c` 个 `hz`。 -/
theorem lk_blank (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (hn : next ≠ StCtx.dead) (c : ℕ) :
    ∀ (x : ΓH) (S : List ΓH),
      (setupTM M dflt W m).run (c + 2) (Cf (Sum.inl (.lk (c + 1) next)) [] x S)
        = Cf (Sum.inl next) [] hz (List.replicate c hz ++ (x :: S)) := by
  intro x S
  rw [show c + 2 = 1 + (c + 1) from by omega, TM.run_add,
    cfLnil M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dLkSucc M dflt W m c next x)]
  cases c with
  | zero =>
    exact cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dLkZero M dflt W m next hz) []
  | succ c' =>
    rw [lk_blank M dflt W m next hn c' hz (x :: S), rep_split]

/-! ## 8. 第一相：外壁 + 前缀 -/

/-- 前缀去掉外壁（`2k+3` 长）。 -/
def preCell (M : TM (Fin k) (Fin K)) : List ΓH := (preP M).tail

theorem preP_eq (M : TM (Fin k) (Fin K)) : preP M = hs :: preCell M := rfl

theorem preCell_length (M : TM (Fin k) (Fin K)) : (preCell M).length = 2 * k + 3 := by
  have h : (preP M).length = (preCell M).length + 1 := by
    rw [preP_eq]; rfl
  rw [preP_length] at h
  omega

theorem preCell_eq (M : TM (Fin k) (Fin K)) :
    preCell M = hz :: (List.replicate (M.start.val + 1) ho ++
      List.replicate (2 * k + 1 - M.start.val) hz) := rfl

theorem hs_notMem_preCell (M : TM (Fin k) (Fin K)) : hs ∉ preCell M := by
  rw [preCell_eq]
  simp [hs_ne_hz, hs_ne_ho]

/-- 第一相：外壁 + 状态段前缀 + 尾墙，回到内壁（`|A|+1 = m`）。 -/
theorem phaseA (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (h₀ : ΓH) (A : List ΓH) (hlen : (h₀ :: A).length = m) :
    (setupTM M dflt W m).run (4 * k + 16 + 2 * m) (Cf (Sum.inl .goL) [] h₀ A)
      = Cf (Sum.inl (.mg 2)) (preP M) hs ((h₀ :: A) ++ [hs]) := by
  have hpre : (preP M).length = 2 * k + 4 := preP_length M
  have s1 : (setupTM M dflt W m).run 1 (Cf (Sum.inl .goL) [] h₀ A)
      = Cf (Sum.inl .mkWall) [] hz (h₀ :: A) :=
    cfLnil M dflt W m (ctx_ne_dead (StCtx.goL) (by simp))
      (ctx_ne_dead (StCtx.goL) (by simp)) (dGoL M dflt W m h₀)
  have s2 : (setupTM M dflt W m).run 1 (Cf (Sum.inl .mkWall) [] hz (h₀ :: A))
      = Cf (Sum.inl (.lk (2 * k + 4) (.wr (preP M) (.rk (m + 1) .mkTrail)))) [] hs
          (h₀ :: A) :=
    cfS M dflt W m (ctx_ne_dead (StCtx.mkWall) (by simp))
      (ctx_ne_dead (StCtx.mkWall) (by simp)) (dMkWall M dflt W m hz) []
  have s3 : (setupTM M dflt W m).run ((2 * k + 3) + 2)
      (Cf (Sum.inl (.lk (2 * k + 4) (.wr (preP M) (.rk (m + 1) .mkTrail)))) [] hs (h₀ :: A))
      = Cf (Sum.inl (.wr (preP M) (.rk (m + 1) .mkTrail))) [] hz
          (List.replicate (2 * k + 3) hz ++ (hs :: h₀ :: A)) :=
    lk_blank M dflt W m (.wr (preP M) (.rk (m + 1) .mkTrail)) (by simp) (2 * k + 3) hs (h₀ :: A)
  have s4 : (setupTM M dflt W m).run (preP M).length
      (Cf (Sum.inl (.wr (preP M) (.rk (m + 1) .mkTrail))) [] hz
        (List.replicate (2 * k + 3) hz ++ (hs :: h₀ :: A)))
      = Cf (Sum.inl (.rk (m + 1) .mkTrail)) (preP M) hs (h₀ :: A) :=
    wr_run M dflt W m (.rk (m + 1) .mkTrail) (by simp) (preP M)
      (List.replicate (2 * k + 3) hz) (by simp [preP_eq]) hs (h₀ :: A)
      (by rw [List.length_replicate]; omega) [] hz
  have s5 : (setupTM M dflt W m).run (m + 1 + 1)
      (Cf (Sum.inl (.rk (m + 1) .mkTrail)) (preP M) hs (h₀ :: A))
      = Cf (Sum.inl .mkTrail) (preP M ++ (hs :: (h₀ :: A))) hz [] :=
    rk_end M dflt W m (.mkTrail) (by simp) (m + 1) (by omega) (h₀ :: A) hlen (preP M) hs
  have s6 : (setupTM M dflt W m).run 1 (Cf (Sum.inl .mkTrail) (preP M ++ (hs :: (h₀ :: A))) hz [])
      = Cf (Sum.inl (.lk (m + 1) (.mg 2))) (preP M ++ (hs :: (h₀ :: A))) hs [] :=
    cfS M dflt W m (ctx_ne_dead (StCtx.mkTrail) (by simp))
      (ctx_ne_dead (StCtx.mkTrail) (by simp)) (dMkTrail M dflt W m hs) _
  have s7 : (setupTM M dflt W m).run (m + 1 + 1)
      (Cf (Sum.inl (.lk (m + 1) (.mg 2)))
        ((h₀ :: A).reverse ++ (hs :: (preP M).reverse)).reverse hs [])
      = Cf (Sum.inl (.mg 2)) (preP M) hs ((h₀ :: A) ++ [hs]) := by
    have h := lk_run_cf M dflt W m (.mg 2) (by simp) (m + 1) (by omega) (h₀ :: A).reverse
      (by simp; omega) hs (preP M).reverse hs []
    rw [show (preP M).reverse.reverse = preP M from List.reverse_reverse _,
      show ((h₀ :: A).reverse).reverse = (h₀ :: A) from List.reverse_reverse _] at h
    exact h
  rw [show 4 * k + 16 + 2 * m
      = 1 + (1 + (((2 * k + 3) + 2) + ((preP M).length + ((m + 1 + 1) + (1 + ((m + 1 + 1) + 0))))))
      from by rw [hpre]; omega]
  rw [TM.run_add, s1, TM.run_add, s2, TM.run_add, s3, TM.run_add, s4, TM.run_add, s5,
    TM.run_add, s6]
  rw [show Cf (Sum.inl (.lk (m + 1) (.mg 2))) (preP M ++ (hs :: (h₀ :: A))) hs []
      = Cf (Sum.inl (.lk (m + 1) (.mg 2)))
          ((h₀ :: A).reverse ++ (hs :: (preP M).reverse)).reverse hs [] from by
    simp [Cf, List.reverse_append, List.reverse_reverse, List.singleton_append]]
  exact s7

/-! ## 9. 与设计无关的真的相规格

`phaseC`（右行 `2W+1` 格）只用到 `rk` 引理，与下面 §10 的两处表错无关，照样成立。

（`SetupTM.sδ` 在 commit `c151691` 已修；§11 就在修好后的表上把
「左边距」「摊开」「收尾」和主定理全部证完了。）
-/

/-- `hz^W = hz :: hz^(W−1)`（`W ≥ 1`）。 -/
theorem repW {W : ℕ} (hW : 1 ≤ W) :
    (List.replicate W hz : List ΓH) = hz :: List.replicate (W - 1) hz := by
  conv_lhs => rw [show W = W - 1 + 1 from by omega]
  rw [List.replicate_succ]

/-- 右行 `2W+1` 格到第一个待摊开的符号（只依赖 `rk`，与 §10 无关）。 -/
theorem phaseC (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (P : List ΓH) (b : ΓH) (B : List ΓH) :
    (setupTM M dflt W m).run (2 * W + 2)
      (Cf (Sum.inl (.rk (2 * W + 1) (.exH m))) P hs
        (cellP M W ++ (cellP M W ++ (b :: B))))
      = Cf (Sum.inl (.exH m)) (P ++ hs :: (cellP M W ++ cellP M W)) b B := by
  have hcP : (cellP M W).length = W := cellP_length M hK
  have hlen : (cellP M W ++ cellP M W).length = (2 * W + 1) - 1 := by
    simp only [List.length_append, hcP]; omega
  have h1 : 1 ≤ 2 * W + 1 := by omega
  rw [show cellP M W ++ (cellP M W ++ (b :: B))
      = (cellP M W ++ cellP M W) ++ (b :: B) from (List.append_assoc _ _ _).symm]
  exact rk_mid M dflt W m (.exH m) (by simp) (2 * W + 1) h1
    (cellP M W ++ cellP M W) hlen b B P hs

/-! ## 10. 旧设计遗留的小工具

历史：修表前这里曾用 `decide` 在旧表上钉死两处设计错（`mg` 每步多写一格、
`ex` 用了 `shδ W` 而非 `shiftRTM (W−1)`）。两处在 commit `c151691` 已修，
对应的反例见证已删。下面只留两件与新旧表都无关的小工具：
`M1`（见证机）与 `seek_state`（`seek` 在右带全空时永远右移）。 -/

/-- 见证机：1 态 1 符、`inp _ = 0`、恒 `stay`。 -/
def M1 : TM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

/-- `sh w .seek` 在「右带全空、读头是空白」上：每步右移一格，状态永远是 `.seek`。 -/
theorem seek_state (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m w : ℕ)
    (next : StCtx k K) (n : ℕ) (L : List ΓH) :
    ((setupTM M dflt W m).run n ⟨Sum.inl (StCtx.sh w StSh.seek next), L, hz, []⟩).state
      = Sum.inl (StCtx.sh w StSh.seek next) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have hstep : (setupTM M dflt W m).step ⟨Sum.inl (StCtx.sh w StSh.seek next), L, hz, []⟩
        = ⟨Sum.inl (StCtx.sh w StSh.seek next), hz :: L, hz, []⟩ := by
      rw [sh_step M dflt W m w StSh.seek (by simp) next L hz [],
        stepAt (shiftRTM w) StSh.seek StSh.seek hz hz Dir.right
          (by rw [shiftRTM_accept w]; intro h; cases h)
          (by rw [shiftRTM_reject w]; intro h; cases h)
          (dSeekOther w hz hs_ne_hz.symm) L []]
      rfl
    exact (show ((setupTM M dflt W m).run n
        ((setupTM M dflt W m).step ⟨Sum.inl (StCtx.sh w StSh.seek next), L, hz, []⟩)).state
        = Sum.inl (StCtx.sh w StSh.seek next) from by rw [hstep]; exact ih (hz :: L))

/-! ## 11. 输出编码与步数闭式 -/

/-- 输出的整条带子（物理左→右；不含读头所停的那额外外墙 `hs`）。 -/
def TOut (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) : List ΓH :=
  hz :: (List.replicate (M.start.val + 1) ho ++
    (List.replicate (2 * k + 1 - M.start.val) hz ++
      (hs :: (cellP M W ++ (cellP M W ++
        (headcell W v₀ ++ (cellsOf W vs ++ [hm])))))))

/-- 摊开一格的开销：`shiftSteps (W−1) |S| + W + 2`。 -/
def cellSteps (W len : ℕ) : ℕ := (len + 3 + (len + 1) * (2 * (W - 1) + 1)) + W + 2

/-- 摊开 `k` 格的总步数。 -/
def expandSteps (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => expandSteps W k + cellSteps W k

/-- 左边距两轮 + 进 `rk` 一步。 -/
def marginSteps (W m : ℕ) : ℕ :=
  (m + 3 + (m + 1) * (2 * W + 1) + (2 * W + 5)) +
    ((W + m) + 3 + (W + m + 1) * (2 * W + 1) + (2 * W + 5)) + 1

/-- 整机步数闭式。 -/
def setupSteps (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) : ℕ :=
  4 * k + 16 + 2 * m +
    (marginSteps W m + (2 * W + 2 +
      (expandSteps W m + (W * (m + 2) + 4 + (2 * k + 6)))))

theorem TOut_eq (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    TOut M W v₀ vs
      = preCell M ++ (hs :: (cellP M W ++ (cellP M W ++
          (headcell W v₀ ++ (cellsOf W vs ++ [hm]))))) := by
  simp only [TOut, preCell_eq, List.cons_append, List.append_assoc]

theorem shiftSteps_of_length {W : ℕ} {S : List ΓH} {m : ℕ} (h : S.length = m) :
    shiftSteps W S = m + 3 + (m + 1) * (2 * W + 1) := by
  rw [shiftSteps, h]

theorem hs_notMem_headcell (W v : ℕ) : hs ∉ headcell W v := by
  simp only [headcell]
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact hs_ne_hhd h1
  · exact hs_notMem_cbody W v h1

/-! ### 11.1 左边距（`mg`） -/

/-- 左边距一步（`mg (j+1) → mg j`）：插 `W` 格空白、写一格 `cellP`、左行回内墙。 -/
theorem margin_one_cons (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (j : ℕ) (P : List ΓH) (s : ΓH) (ss : List ΓH)
    (hS : hs ∉ s :: ss) :
    (setupTM M dflt W m).run (shiftSteps W (s :: ss) + (2 * W + 5))
      (Cf (Sum.inl (.mg (j + 1))) P hs ((s :: ss) ++ [hs]))
      = Cf (Sum.inl (.mg j)) P hs ((cellP M W ++ (s :: ss)) ++ [hs]) := by
  have hcell : (cellP M W).length = W := cellP_length M hK
  have hne : (cellP M W) ≠ [] := by simp [cellP, cell]
  have s1 : (setupTM M dflt W m).run 1
      (Cf (Sum.inl (.mg (j + 1))) P hs ((s :: ss) ++ [hs]))
      = Cf (Sum.inl (.sh W .go (.bR (cellP M W) (.lk (W + 1) (.mg j))))) P hs
          ((s :: ss) ++ [hs]) :=
    cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dMg M dflt W m j hs) P
  have s2 : (setupTM M dflt W m).run (shiftSteps W (s :: ss) + 1)
      (Cf (Sum.inl (.sh W .go (.bR (cellP M W) (.lk (W + 1) (.mg j))))) P hs
        ((s :: ss) ++ [hs]))
      = Cf (Sum.inl (.bR (cellP M W) (.lk (W + 1) (.mg j)))) P hs
          (List.replicate W hz ++ (s :: ss) ++ [hs]) :=
    sh_phase_cf M dflt W m W (by omega) (.bR (cellP M W) (.lk (W + 1) (.mg j)))
      (by simp) P (s :: ss) hS
  have s3 : (setupTM M dflt W m).run 1
      (Cf (Sum.inl (.bR (cellP M W) (.lk (W + 1) (.mg j)))) P hs
        (List.replicate W hz ++ (s :: ss) ++ [hs]))
      = Cf (Sum.inl (.wr (cellP M W) (.lk (W + 1) (.mg j)))) (P ++ [hs]) hz
          (List.replicate (W - 1) hz ++ (s :: ss) ++ [hs]) := by
    rw [show List.replicate W hz ++ (s :: ss) ++ [hs]
        = hz :: (List.replicate (W - 1) hz ++ (s :: ss) ++ [hs]) from by
      simp only [repW (show 1 ≤ W by omega), List.cons_append]]
    exact cfR M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dB M dflt W m (cellP M W) (.lk (W + 1) (.mg j)) hs) P
  have s4 : (setupTM M dflt W m).run (cellP M W).length
      (Cf (Sum.inl (.wr (cellP M W) (.lk (W + 1) (.mg j)))) (P ++ [hs]) hz
        (List.replicate (W - 1) hz ++ (s :: ss) ++ [hs]))
      = Cf (Sum.inl (.lk (W + 1) (.mg j))) ((P ++ [hs]) ++ cellP M W) s (ss ++ [hs]) := by
    have h := wr_run M dflt W m (.lk (W + 1) (.mg j)) (by simp) (cellP M W)
      (List.replicate (W - 1) hz) hne s (ss ++ [hs])
      (by rw [List.length_replicate, hcell]; omega) (P ++ [hs]) hz
    simpa only [List.cons_append, List.append_assoc] using h
  have s5 : (setupTM M dflt W m).run ((W + 1) + 1)
      (Cf (Sum.inl (.lk (W + 1) (.mg j))) ((P ++ [hs]) ++ cellP M W) s (ss ++ [hs]))
      = Cf (Sum.inl (.mg j)) P hs ((cellP M W ++ (s :: ss)) ++ [hs]) := by
    have h := lk_run_cf M dflt W m (.mg j) (by simp) (W + 1) (by omega)
      (cellP M W).reverse (by rw [List.length_reverse, hcell]; omega) hs P.reverse s (ss ++ [hs])
    rw [show ((cellP M W).reverse ++ hs :: P.reverse).reverse = (P ++ [hs]) ++ cellP M W from by
        simp [List.reverse_append, List.reverse_cons, List.append_assoc]] at h
    simpa only [List.cons_append, List.append_assoc, List.reverse_reverse] using h
  have hT : shiftSteps W (s :: ss) + (2 * W + 5)
      = 1 + ((shiftSteps W (s :: ss) + 1) + (1 + ((cellP M W).length + ((W + 1) + 1)))) := by
    rw [hcell]; ring
  rw [hT, TM.run_add, s1, TM.run_add, s2, TM.run_add, s3, TM.run_add, s4]
  exact s5

/-- 左边距一步（任意非空 `S`）。 -/
theorem margin_one (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (j : ℕ) (P S : List ΓH)
    (hS : hs ∉ S) (hne : S ≠ []) :
    (setupTM M dflt W m).run (shiftSteps W S + (2 * W + 5))
      (Cf (Sum.inl (.mg (j + 1))) P hs (S ++ [hs]))
      = Cf (Sum.inl (.mg j)) P hs ((cellP M W ++ S) ++ [hs]) := by
  cases S with
  | nil => exact absurd rfl hne
  | cons s ss => exact margin_one_cons M dflt W m hW hK j P s ss hS

/-- 两轮左边距 + 进 `rk` 一步。 -/
theorem margin_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (P : List ΓH) (s : ΓH) (ss : List ΓH)
    (hS : hs ∉ s :: ss) (hmlen : (s :: ss).length = m) :
    (setupTM M dflt W m).run (marginSteps W m)
      (Cf (Sum.inl (.mg 2)) P hs ((s :: ss) ++ [hs]))
      = Cf (Sum.inl (.rk (2 * W + 1) (.exH m))) P hs
          ((cellP M W ++ (cellP M W ++ (s :: ss))) ++ [hs]) := by
  have hcell : (cellP M W).length = W := cellP_length M hK
  have hne2 : (cellP M W ++ (s :: ss)) ≠ [] := by simp [cellP, cell]
  have hS2 : hs ∉ cellP M W ++ (s :: ss) := by
    rw [List.mem_append]
    intro h
    rcases h with h | h
    · exact cellP_notMem M W h
    · exact hS h
  have h1 : (setupTM M dflt W m).run (shiftSteps W (s :: ss) + (2 * W + 5))
      (Cf (Sum.inl (.mg 2)) P hs ((s :: ss) ++ [hs]))
      = Cf (Sum.inl (.mg 1)) P hs ((cellP M W ++ (s :: ss)) ++ [hs]) :=
    margin_one M dflt W m hW hK 1 P (s :: ss) hS (by simp)
  have h2 : (setupTM M dflt W m).run
      (shiftSteps W (cellP M W ++ (s :: ss)) + (2 * W + 5))
      (Cf (Sum.inl (.mg 1)) P hs ((cellP M W ++ (s :: ss)) ++ [hs]))
      = Cf (Sum.inl (.mg 0)) P hs
          ((cellP M W ++ (cellP M W ++ (s :: ss))) ++ [hs]) :=
    margin_one M dflt W m hW hK 0 P (cellP M W ++ (s :: ss)) hS2 hne2
  have h3 : (setupTM M dflt W m).run 1
      (Cf (Sum.inl (.mg 0)) P hs
        ((cellP M W ++ (cellP M W ++ (s :: ss))) ++ [hs]))
      = Cf (Sum.inl (.rk (2 * W + 1) (.exH m))) P hs
          ((cellP M W ++ (cellP M W ++ (s :: ss))) ++ [hs]) :=
    cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dMgZero M dflt W m hs) P
  have hm : marginSteps W m
      = (shiftSteps W (s :: ss) + (2 * W + 5)) +
        ((shiftSteps W (cellP M W ++ (s :: ss)) + (2 * W + 5)) + 1) := by
    rw [marginSteps, shiftSteps_of_length hmlen,
      shiftSteps_of_length (show (cellP M W ++ (s :: ss)).length = W + m from by
        rw [List.length_append, hcell, hmlen])]
    ring
  rw [hm, TM.run_add, h1, TM.run_add, h2]
  exact h3

/-! ### 11.2 摊开相（`exH`/`ex`） -/

/-- 摊开头格一格。 -/
theorem exH_one (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (hW : 2 ≤ W)
    (n : ℕ) (P : List ΓH) (g : ΓH) (S : List ΓH) (hS : hs ∉ S)
    (hv : vOf M g + 2 ≤ W) :
    (setupTM M dflt W m).run (shiftSteps (W - 1) S + (W + 2))
      (Cf (Sum.inl (.exH (n + 1))) P g (S ++ [hs]))
      = Cf (Sum.inl (.ex (vOf M g) n)) (P ++ headcell W (vOf M g))
          ((S ++ [hs]).headD hz) ((S ++ [hs]).tail) := by
  have hpat : (headcell W (vOf M g)).length = W := headcellLen hv
  have hne : (headcell W (vOf M g)) ≠ [] := by simp [headcell]
  have s1 : (setupTM M dflt W m).run 1
      (Cf (Sum.inl (.exH (n + 1))) P g (S ++ [hs]))
      = Cf (Sum.inl (.sh (W - 1) .go
          (.wr (headcell W (vOf M g)) (.ex (vOf M g) n)))) P hs (S ++ [hs]) := by
    have h := cfS (S := S ++ [hs]) M dflt W m (ctx_ne_dead _ (by simp))
      (ctx_ne_dead _ (by simp)) (dExHSucc M dflt W m n g) P
    simpa only [headcell] using h
  have s2 : (setupTM M dflt W m).run (shiftSteps (W - 1) S + 1)
      (Cf (Sum.inl (.sh (W - 1) .go
        (.wr (headcell W (vOf M g)) (.ex (vOf M g) n)))) P hs (S ++ [hs]))
      = Cf (Sum.inl (.wr (headcell W (vOf M g)) (.ex (vOf M g) n))) P hs
          (List.replicate (W - 1) hz ++ S ++ [hs]) :=
    sh_phase_cf M dflt W m (W - 1) (by omega)
      (.wr (headcell W (vOf M g)) (.ex (vOf M g) n)) (by simp) P S hS
  have s3 : (setupTM M dflt W m).run (headcell W (vOf M g)).length
      (Cf (Sum.inl (.wr (headcell W (vOf M g)) (.ex (vOf M g) n))) P hs
        (List.replicate (W - 1) hz ++ S ++ [hs]))
      = Cf (Sum.inl (.ex (vOf M g) n)) (P ++ headcell W (vOf M g))
          ((S ++ [hs]).headD hz) ((S ++ [hs]).tail) := by
    have h := wr_run M dflt W m (.ex (vOf M g) n) (by simp) (headcell W (vOf M g))
      (List.replicate (W - 1) hz) hne ((S ++ [hs]).headD hz) ((S ++ [hs]).tail)
      (by rw [List.length_replicate, hpat]; omega) P hs
    simpa only [List.append_assoc, headD_cons_tail (S ++ [hs]) hz (by simp)] using h
  have hT : shiftSteps (W - 1) S + (W + 2)
      = 1 + ((shiftSteps (W - 1) S + 1) + (headcell W (vOf M g)).length) := by
    rw [hpat]; ring
  rw [hT, TM.run_add, s1, TM.run_add, s2]
  exact s3

/-- 摊开普通格一格。 -/
theorem ex_one (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (hW : 2 ≤ W)
    (v₀ n : ℕ) (P : List ΓH) (g : ΓH) (S : List ΓH) (hS : hs ∉ S)
    (hv : vOf M g + 2 ≤ W) :
    (setupTM M dflt W m).run (shiftSteps (W - 1) S + (W + 2))
      (Cf (Sum.inl (.ex v₀ (n + 1))) P g (S ++ [hs]))
      = Cf (Sum.inl (.ex v₀ n)) (P ++ cell W (vOf M g))
          ((S ++ [hs]).headD hz) ((S ++ [hs]).tail) := by
  have hpat : (cell W (vOf M g)).length = W := by
    simp only [cell, List.length_cons, cbody_length W (vOf M g) hv]; omega
  have hne : (cell W (vOf M g)) ≠ [] := by simp [cell]
  have s1 : (setupTM M dflt W m).run 1
      (Cf (Sum.inl (.ex v₀ (n + 1))) P g (S ++ [hs]))
      = Cf (Sum.inl (.sh (W - 1) .go
          (.wr (cell W (vOf M g)) (.ex v₀ n)))) P hs (S ++ [hs]) := by
    have h := cfS (S := S ++ [hs]) M dflt W m (ctx_ne_dead _ (by simp))
      (ctx_ne_dead _ (by simp)) (dExSucc M dflt W m v₀ n g) P
    simpa only [cell] using h
  have s2 : (setupTM M dflt W m).run (shiftSteps (W - 1) S + 1)
      (Cf (Sum.inl (.sh (W - 1) .go
        (.wr (cell W (vOf M g)) (.ex v₀ n)))) P hs (S ++ [hs]))
      = Cf (Sum.inl (.wr (cell W (vOf M g)) (.ex v₀ n))) P hs
          (List.replicate (W - 1) hz ++ S ++ [hs]) :=
    sh_phase_cf M dflt W m (W - 1) (by omega)
      (.wr (cell W (vOf M g)) (.ex v₀ n)) (by simp) P S hS
  have s3 : (setupTM M dflt W m).run (cell W (vOf M g)).length
      (Cf (Sum.inl (.wr (cell W (vOf M g)) (.ex v₀ n))) P hs
        (List.replicate (W - 1) hz ++ S ++ [hs]))
      = Cf (Sum.inl (.ex v₀ n)) (P ++ cell W (vOf M g))
          ((S ++ [hs]).headD hz) ((S ++ [hs]).tail) := by
    have h := wr_run M dflt W m (.ex v₀ n) (by simp) (cell W (vOf M g))
      (List.replicate (W - 1) hz) hne ((S ++ [hs]).headD hz) ((S ++ [hs]).tail)
      (by rw [List.length_replicate, hpat]; omega) P hs
    simpa only [List.append_assoc, headD_cons_tail (S ++ [hs]) hz (by simp)] using h
  have hT : shiftSteps (W - 1) S + (W + 2)
      = 1 + ((shiftSteps (W - 1) S + 1) + (cell W (vOf M g)).length) := by
    rw [hpat]; ring
  rw [hT, TM.run_add, s1, TM.run_add, s2]
  exact s3

/-- 摊开后续普通格：`ex v₀ (|syms|+1)` 把 `syms` 全摊完，停在 `ex v₀ 0`。 -/
theorem exTail_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (hW : 2 ≤ W)
    (v₀ : ℕ) :
    ∀ (syms : List ΓH) (g : ΓH), (∀ x ∈ g :: syms, vOf M x + 2 ≤ W) →
      hs ∉ syms → ∀ (P : List ΓH),
      (setupTM M dflt W m).run (expandSteps W (syms.length + 1))
        (Cf (Sum.inl (.ex v₀ (syms.length + 1))) P g (syms ++ [hs]))
        = Cf (Sum.inl (.ex v₀ 0))
            (P ++ cell W (vOf M g) ++ cellsOf W (syms.map (vOf M))) hs [] := by
  intro syms
  induction syms with
  | nil =>
    intro g hv hS P
    have hstep : expandSteps W (0 + 1) = shiftSteps (W - 1) [] + (W + 2) := by
      simp only [expandSteps, cellSteps, shiftSteps, List.length_nil]
      ring
    have h := ex_one M dflt W m hW v₀ 0 P g [] hS (hv g (by simp))
    simp only [List.length_nil, List.nil_append]
    rw [hstep]
    simpa only [List.nil_append, Nat.zero_add, cellsOf, List.flatMap_nil, List.map_nil,
      List.append_nil, List.headD_cons, List.tail_cons] using h
  | cons s ss ih =>
    intro g hv hS P
    have hv' : ∀ x ∈ s :: ss, vOf M x + 2 ≤ W := fun x hx => hv x (by simp [hx])
    have hS' : hs ∉ ss := fun h => hS (by simp [h])
    have hround : (setupTM M dflt W m).run (shiftSteps (W - 1) (s :: ss) + (W + 2))
        (Cf (Sum.inl (.ex v₀ (ss.length + 1 + 1))) P g ((s :: ss) ++ [hs]))
        = Cf (Sum.inl (.ex v₀ (ss.length + 1))) (P ++ cell W (vOf M g)) s (ss ++ [hs]) := by
      have h := ex_one M dflt W m hW v₀ (ss.length + 1) P g (s :: ss) hS (hv g (by simp))
      simpa only [List.cons_append, List.headD_cons, List.tail_cons] using h
    have hih := ih s hv' hS' (P ++ cell W (vOf M g))
    have hsteps : expandSteps W (ss.length + 1 + 1)
        = (shiftSteps (W - 1) (s :: ss) + (W + 2)) + expandSteps W (ss.length + 1) := by
      simp only [expandSteps, cellSteps, shiftSteps, List.length_cons]
      ring
    rw [show (s :: ss).length + 1 = ss.length + 1 + 1 from rfl, hsteps, TM.run_add,
      hround, hih]
    simp only [List.map_cons, cellsOf, List.flatMap_cons]
    rw [List.append_assoc]

/-- 摊开相：`exH (|syms|+1)` 把 `syms` 全摊完（第一格是头格），停在 `ex v₀ 0`。 -/
theorem phaseD (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (hW : 2 ≤ W) :
    ∀ (syms : List ΓH) (g : ΓH), (∀ x ∈ g :: syms, vOf M x + 2 ≤ W) →
      hs ∉ syms → ∀ (P : List ΓH),
      (setupTM M dflt W m).run (expandSteps W (syms.length + 1))
        (Cf (Sum.inl (.exH (syms.length + 1))) P g (syms ++ [hs]))
        = Cf (Sum.inl (.ex (vOf M g) 0))
            (P ++ headcell W (vOf M g) ++ cellsOf W (syms.map (vOf M))) hs [] := by
  intro syms
  induction syms with
  | nil =>
    intro g hv hS P
    have hstep : expandSteps W (0 + 1) = shiftSteps (W - 1) [] + (W + 2) := by
      simp only [expandSteps, cellSteps, shiftSteps, List.length_nil]
      ring
    have h := exH_one M dflt W m hW 0 P g [] hS (hv g (by simp))
    simp only [List.length_nil, List.nil_append]
    rw [hstep]
    simpa only [List.nil_append, Nat.zero_add, cellsOf, List.flatMap_nil, List.map_nil,
      List.append_nil, List.headD_cons, List.tail_cons] using h
  | cons s ss ih =>
    intro g hv hS P
    have hv' : ∀ x ∈ s :: ss, vOf M x + 2 ≤ W := fun x hx => hv x (by simp [hx])
    have hS' : hs ∉ ss := fun h => hS (by simp [h])
    have hround : (setupTM M dflt W m).run (shiftSteps (W - 1) (s :: ss) + (W + 2))
        (Cf (Sum.inl (.exH (ss.length + 1 + 1))) P g ((s :: ss) ++ [hs]))
        = Cf (Sum.inl (.ex (vOf M g) (ss.length + 1)))
            (P ++ headcell W (vOf M g)) s (ss ++ [hs]) := by
      have h := exH_one M dflt W m hW (ss.length + 1) P g (s :: ss) hS (hv g (by simp))
      simpa only [List.cons_append, List.headD_cons, List.tail_cons] using h
    have hih := exTail_run M dflt W m hW (vOf M g) ss s hv' hS'
      (P ++ headcell W (vOf M g))
    have hsteps : expandSteps W (ss.length + 1 + 1)
        = (shiftSteps (W - 1) (s :: ss) + (W + 2)) + expandSteps W (ss.length + 1) := by
      simp only [expandSteps, cellSteps, shiftSteps, List.length_cons]
      ring
    rw [show (s :: ss).length + 1 = ss.length + 1 + 1 from rfl, hsteps, TM.run_add,
      hround, hih]
    simp only [List.map_cons, cellsOf, List.flatMap_cons]
    rw [List.append_assoc]

/-! ### 11.3 收尾（`home`/`lk`/`fin`） -/

/-- `home` 左行穿过 `C`（不含 `hs`）到内墙，进 `lk (2k+4) (fin v₀)`。 -/
theorem home_walk (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (v₀ : ℕ)
    (C : List ΓH) :
    ∀ (hC : hs ∉ C) (hd : ΓH), hd ≠ hs → ∀ (S : List ΓH),
      (setupTM M dflt W m).run (C.length + 2)
        (Cf (Sum.inl (.home v₀)) (preP M ++ hs :: C) hd S)
        = Cf (Sum.inl (.lk (2 * k + 4) (StCtx.fin v₀))) (preP M) hs (C ++ (hd :: S)) := by
  induction C using List.reverseRecOn with
  | nil =>
    intro hC hd hhd S
    have h1 : (setupTM M dflt W m).run 1
        (Cf (Sum.inl (.home v₀)) (preP M ++ [hs]) hd S)
        = Cf (Sum.inl (.home v₀)) (preP M) hs (hd :: S) :=
      cfL M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
        (dHomeOther M dflt W m v₀ hd hhd) (preP M)
    have h2 : (setupTM M dflt W m).run 1
        (Cf (Sum.inl (.home v₀)) (preP M) hs (hd :: S))
        = Cf (Sum.inl (.lk (2 * k + 4) (StCtx.fin v₀))) (preP M) hs (hd :: S) :=
      cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
        (dHomeWall M dflt W m v₀) (preP M)
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, TM.run_add, h1, h2]
    rfl
  | append_singleton C' c ih =>
    intro hC hd hhd S
    have hc : c ≠ hs := fun h => hC (by simp [h])
    have hC' : hs ∉ C' := fun h => hC (by simp [h])
    have hstep : (setupTM M dflt W m).run 1
        (Cf (Sum.inl (.home v₀)) (preP M ++ hs :: (C' ++ [c])) hd S)
        = Cf (Sum.inl (.home v₀)) (preP M ++ hs :: C') c (hd :: S) := by
      have h : (setupTM M dflt W m).run 1
          (Cf (Sum.inl (.home v₀)) ((preP M ++ hs :: C') ++ [c]) hd S)
          = Cf (Sum.inl (.home v₀)) (preP M ++ hs :: C') c (hd :: S) :=
        cfL (a := hd) (S := S) M dflt W m (ctx_ne_dead _ (by simp))
          (ctx_ne_dead _ (by simp)) (dHomeOther M dflt W m v₀ hd hhd) (preP M ++ hs :: C')
      simpa only [List.cons_append, List.append_assoc] using h
    have hlen : (C' ++ [c]).length + 2 = 1 + (C'.length + 2) := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hlen, TM.run_add, hstep, ih hC' c hc (hd :: S)]
    simp only [List.cons_append, List.append_assoc, List.nil_append]

/-- 收尾：尾墙改 `hm`，左行回内墙。 -/
theorem phaseE (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (v₀ : ℕ)
    (C : List ΓH) (hC : hs ∉ C) (hlen : C.length = W * (m + 2)) :
    (setupTM M dflt W m).run (C.length + 4)
      (Cf (Sum.inl (.ex v₀ 0)) (preP M ++ hs :: C) hs [])
      = Cf (Sum.inl (.lk (2 * k + 4) (StCtx.fin v₀))) (preP M) hs (C ++ [hm]) := by
  have s1 : (setupTM M dflt W m).run 1
      (Cf (Sum.inl (.ex v₀ 0)) (preP M ++ hs :: C) hs [])
      = Cf (Sum.inl (.hmw v₀)) (preP M ++ hs :: C) hm [] :=
    cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dExZero M dflt W m v₀ hs) (preP M ++ hs :: C)
  have s2 : (setupTM M dflt W m).run 1
      (Cf (Sum.inl (.hmw v₀)) (preP M ++ hs :: C) hm [])
      = Cf (Sum.inl (.home v₀)) (preP M ++ hs :: C) hm [] :=
    cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dHmw M dflt W m v₀ hm) (preP M ++ hs :: C)
  have s3 := home_walk M dflt W m v₀ C hC hm (by decide) []
  have hT : C.length + 4 = 1 + (1 + (C.length + 2)) := by omega
  rw [hT, TM.run_add, s1, TM.run_add, s2]
  exact s3

/-- 收尾：左行 `2k+4` 回外壁，`fin` 写 `hs` 交棒 `StA`。 -/
theorem phaseF (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (v₀ : ℕ) (S : List ΓH) :
    (setupTM M dflt W m).run (2 * k + 6)
      (Cf (Sum.inl (.lk (2 * k + 4) (StCtx.fin v₀))) (preP M) hs S)
      = Cf (Sum.inr (Sum.inl (StR.entry M.start (finOf dflt v₀)))) [] hs
          (preCell M ++ (hs :: S)) := by
  have h1 : (setupTM M dflt W m).run ((2 * k + 4) + 1)
      (Cf (Sum.inl (.lk (2 * k + 4) (StCtx.fin v₀))) (preP M) hs S)
      = Cf (Sum.inl (.fin v₀)) [] hs (preCell M ++ (hs :: S)) := by
    have h := lk_run_cf M dflt W m (.fin v₀) (by simp) (2 * k + 4) (by omega)
      (preCell M).reverse (by rw [List.length_reverse, preCell_length]; omega) hs [] hs S
    rw [show ((preCell M).reverse ++ [hs]).reverse = preP M from by
        rw [preP_eq]; simp [List.reverse_append]] at h
    simpa only [List.reverse_reverse, List.reverse_nil] using h
  have h2 : (setupTM M dflt W m).run 1
      (Cf (Sum.inl (.fin v₀)) [] hs (preCell M ++ (hs :: S)))
      = Cf (Sum.inr (Sum.inl (StR.entry M.start (finOf dflt v₀)))) [] hs
          (preCell M ++ (hs :: S)) :=
    cfS M dflt W m (ctx_ne_dead _ (by simp)) (ctx_ne_dead _ (by simp))
      (dFin M dflt W m v₀ hs) []
  rw [show 2 * k + 6 = ((2 * k + 4) + 1) + 1 from by ring, TM.run_add, h1]
  exact h2

/-! ### 11.4 主定理 -/

/-- 摊开机主定理（符号版）：从任意非空输入串 `h₀ :: ss` 出发，`setupSteps` 步后交棒 `StA`。 -/
theorem setupTM_run_syms (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (h₀ : ΓH) (ss : List ΓH) (hmlen : (h₀ :: ss).length = m)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hS : hs ∉ h₀ :: ss) :
    (setupTM M dflt W m).run (setupSteps M dflt W m)
      (Cf (Sum.inl .goL) [] h₀ ss)
      = Cf (Sum.inr (Sum.inl (StR.entry M.start (finOf dflt (vOf M h₀))))) [] hs
          (TOut M W (vOf M h₀) (ss.map (vOf M))) := by
  have hv : ∀ x ∈ h₀ :: ss, vOf M x + 2 ≤ W := by
    intro x _
    have hx := vOf_lt M x
    omega
  set C : List ΓH := cellP M W ++ (cellP M W ++
    (headcell W (vOf M h₀) ++ cellsOf W (ss.map (vOf M)))) with hCdef
  have hClen : C.length = W * (m + 2) := by
    have hm : m = ss.length + 1 := by have := hmlen; simp at this; omega
    have h1 : (cellP M W).length = W := cellP_length M hK
    have h2 : (headcell W (vOf M h₀)).length = W := headcellLen (hv h₀ (by simp))
    have h3 : (cellsOf W (ss.map (vOf M))).length = W * ss.length := by
      rw [cellsOfLen W (ss.map (vOf M)) (fun v hv' => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv'
        exact hv x (by simp [hx])), List.length_map]
    simp only [hCdef, hm, List.length_append, h1, h2, h3]
    ring
  have hCnotmem : hs ∉ C := by
    rw [hCdef]
    simp only [List.mem_append, not_or]
    refine ⟨cellP_notMem M W, cellP_notMem M W, ?_, hs_notMem_cellsOf W _⟩
    exact hs_notMem_headcell W (vOf M h₀)
  -- 各相
  have pA := phaseA M dflt W m h₀ ss hmlen
  have pB := margin_run M dflt W m hW hK (preP M) h₀ ss hS hmlen
  have pC : (setupTM M dflt W m).run (2 * W + 2)
      (Cf (Sum.inl (.rk (2 * W + 1) (.exH m))) (preP M) hs
        ((cellP M W ++ (cellP M W ++ (h₀ :: ss))) ++ [hs]))
      = Cf (Sum.inl (.exH m)) (preP M ++ hs :: (cellP M W ++ cellP M W)) h₀ (ss ++ [hs]) := by
    have h := phaseC M dflt W m hW hK (preP M) h₀ (ss ++ [hs])
    simpa only [List.cons_append, List.append_assoc] using h
  have pD : (setupTM M dflt W m).run (expandSteps W m)
      (Cf (Sum.inl (.exH m)) (preP M ++ hs :: (cellP M W ++ cellP M W)) h₀ (ss ++ [hs]))
      = Cf (Sum.inl (.ex (vOf M h₀) 0)) (preP M ++ hs :: C) hs [] := by
    have h := phaseD M dflt W m hW ss h₀ (fun x hx => hv x (by simp [hx]))
      (fun hh => hS (by simp [hh])) (preP M ++ hs :: (cellP M W ++ cellP M W))
    rw [show ss.length + 1 = m from by have := hmlen; simp at this ⊢; omega] at h
    rw [hCdef]
    simpa only [List.cons_append, List.append_assoc] using h
  have pE := phaseE M dflt W m (vOf M h₀) C hCnotmem hClen
  have pF := phaseF M dflt W m (vOf M h₀) (C ++ [hm])
  -- 步数
  have htot : setupSteps M dflt W m
      = (4 * k + 16 + 2 * m) + (marginSteps W m + ((2 * W + 2) +
          (expandSteps W m + ((C.length + 4) + (2 * k + 6))))) := by
    rw [setupSteps, hClen]
    try ring
  have hfin : preCell M ++ (hs :: (C ++ [hm])) = TOut M W (vOf M h₀) (ss.map (vOf M)) := by
    rw [TOut_eq, hCdef]
    simp only [List.cons_append, List.append_assoc]
  rw [htot, TM.run_add, pA, TM.run_add, pB, TM.run_add, pC, TM.run_add, pD, TM.run_add, pE,
    ← hfin]
  exact pF

/-- **摊开机主定理**：标准输入 `b :: bs`（长度 `m`）摊成定宽块编码，交棒 `StA`。 -/
theorem setupTM_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) :
    (setupTM M dflt W m).run (setupSteps M dflt W m) ((setupTM M dflt W m).init (b :: bs))
      = ⟨Sum.inr (Sum.inl (StR.entry M.start (finOf dflt (M.inp b).val))), [], hs,
          TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ := by
  have hS : hs ∉ (inpB b :: bs.map inpB) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · cases b
      · exact hs_ne_hz h
      · exact hs_ne_ho h
    · obtain ⟨d, _, hd⟩ := List.mem_map.mp h
      cases d
      · exact hs_ne_hz hd.symm
      · exact hs_ne_ho hd.symm
  have h := setupTM_run_syms M dflt W m (inpB b) (bs.map inpB) (by simpa using hlen) hW hK hS
  have hv : vOf M (inpB b) = (M.inp b).val := vOf_inpB M b
  have hmaps : (bs.map inpB).map (vOf M) = bs.map fun c => (M.inp c).val := by
    simp [List.map_map, vOf_inpB]
  simpa only [Cf, List.reverse_nil, TM.init, setupTM, hv, hmaps] using h

/-! ### 11.5 实测对账（`decide`：闭式 vs 真表） -/

/-- 见证机（与 §10 的 `M1` 同形，这里只为 `decide` 复算步数）。 -/
def M1b : TM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

example : setupSteps M1b 0 5 1 = 223 := by decide
example : setupSteps M1b 0 5 2 = 283 := by decide

end SetupTM
end PvsNP
