import PvsNP.SetupTM

/-!
# E3 `setupTM` 的运行规格（部分：表有两处错，见 §10）

**已证（真的）**：单步/物理写法一族 `stepR`…`cfS`、计数右行 `rk_mid`/`rk_end`、
计数左行 `lk_run`/`lk_run_cf`/`lk_blank`、就地写串 `wr_run`、左行写串 `pw_run`、
内嵌 `shiftRTM` 的对齐 `sh_step`/`sh_run`/`sh_phase_cf`、
摊开机第一相 `phaseA`（外壁 + 状态段前缀 `preP` + 尾墙，回到内壁）、
右行到首格 `phaseC`。

**卡住（见 §10 与 `NOTES_E3_OBSTRUCTION.md`）**：`SetupTM.sδ` 有两处与设计不符，
使「左边距」「摊开」「收尾」「主定理」按设计**不可证**：

1. `mg (j+1)` 里 `wr (cellP M W)` 写了两遍（每步两格，而 `lk (W+1)` 只按一格回退），
   第二格把输入头和**尾墙 `hs` 一起吃拌**，`mg 0` 的 `shiftRTM` 找不到墙；
2. `ex`/`exH` 用的是 `shδ W`，而设计要 `shiftRTM (W−1)`（每摊一格多留一格空白）。

§10 用 `decide` 在这条**真实的表**上把它们钉死：
`setupTM_never_halts` 证明 `W=5、m=1`、输入 `[true]` 时机器**永不停机**。

零 sorry、零 admit（没有用 `sorry`/`admit` 假装成功）。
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

theorem move_sh (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (q : StSh) (next : StCtx k K) (L : List ΓH) (a : ΓH) (R : List ΓH) (d : Dir) :
    (setupTM M dflt W m).move (Sum.inl (.sh q next)) L a R d
      = ⟨Sum.inl (.sh q next), ((shiftRTM W).move q L a R d).left,
          ((shiftRTM W).move q L a R d).head, ((shiftRTM W).move q L a R d).right⟩ := by
  cases d with
  | stay => rfl
  | left => cases L <;> rfl
  | right => cases R <;> rfl

/-- 模拟一步 = `shiftRTM` 的一步（状态套上 `next`）。 -/
theorem sh_step (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (s : StSh) (h : s ≠ StSh.halt) (next : StCtx k K)
    (L : List ΓH) (a : ΓH) (R : List ΓH) :
    (setupTM M dflt W m).step ⟨Sum.inl (.sh s next), L, a, R⟩
      = ⟨Sum.inl (.sh ((shiftRTM W).step ⟨s, L, a, R⟩).state next),
          ((shiftRTM W).step ⟨s, L, a, R⟩).left,
          ((shiftRTM W).step ⟨s, L, a, R⟩).head,
          ((shiftRTM W).step ⟨s, L, a, R⟩).right⟩ := by
  have hne : (Sum.inl (StCtx.sh s next) : StS k K) ≠ (setupTM M dflt W m).accept :=
    ctx_ne_dead _ (by simp)
  have hne' : (Sum.inl (StCtx.sh s next) : StS k K) ≠ (setupTM M dflt W m).reject :=
    ctx_ne_dead _ (by simp)
  have h1 : (setupTM M dflt W m).step ⟨Sum.inl (.sh s next), L, a, R⟩
      = (setupTM M dflt W m).move (Sum.inl (.sh (shδ W s a).1 next)) L (shδ W s a).2.1 R
          (shδ W s a).2.2 :=
    stepAt _ _ _ _ _ _ hne hne' (dShOther M dflt W m s h next a) L R
  have h2 : (shiftRTM W).step ⟨s, L, a, R⟩
      = (shiftRTM W).move (shδ W s a).1 L (shδ W s a).2.1 R (shδ W s a).2.2 :=
    stepAt (shiftRTM W) s _ a _ _ h h rfl L R
  rw [h1, h2]
  cases hd : shδ W s a with
  | mk s' ad =>
    cases hd2 : ad with
    | mk a' d =>
      cases d <;> (cases L <;> cases R <;> rfl)

/-- 跑 `j` 步 = `shiftRTM` 跑 `j` 步（前提：中间不碰 `halt`）。 -/
theorem sh_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (j : ℕ) (s : StSh) (L : List ΓH) (a : ΓH) (R : List ΓH)
    (hh : ∀ i < j, ((shiftRTM W).run i ⟨s, L, a, R⟩).state ≠ StSh.halt) :
    (setupTM M dflt W m).run j ⟨Sum.inl (.sh s next), L, a, R⟩
      = ⟨Sum.inl (.sh ((shiftRTM W).run j ⟨s, L, a, R⟩).state next),
          ((shiftRTM W).run j ⟨s, L, a, R⟩).left,
          ((shiftRTM W).run j ⟨s, L, a, R⟩).head,
          ((shiftRTM W).run j ⟨s, L, a, R⟩).right⟩ := by
  induction j generalizing s L a R with
  | zero => rfl
  | succ j ih =>
    have hs : s ≠ StSh.halt := hh 0 (by omega)
    have hstep : ∀ i < j, ((shiftRTM W).run i ((shiftRTM W).step ⟨s, L, a, R⟩)).state ≠ StSh.halt := by
      intro i hi
      have h2 := hh (i + 1) (by omega)
      rw [show (shiftRTM W).run (i + 1) ⟨s, L, a, R⟩
        = (shiftRTM W).run i ((shiftRTM W).step ⟨s, L, a, R⟩) from rfl] at h2
      exact h2
    rw [show (setupTM M dflt W m).run (j + 1) ⟨Sum.inl (.sh s next), L, a, R⟩
        = (setupTM M dflt W m).run j
          ((setupTM M dflt W m).step ⟨Sum.inl (.sh s next), L, a, R⟩) from rfl,
      show (shiftRTM W).run (j + 1) ⟨s, L, a, R⟩
        = (shiftRTM W).run j ((shiftRTM W).step ⟨s, L, a, R⟩) from rfl,
      sh_step M dflt W m s hs next L a R]
    exact ih _ _ _ _ hstep

/-- 一段 `shiftRTM W` + 退出：`S` 右移 `W` 格（贴墙插 `W` 个 `hz`）。 -/
theorem sh_phase_cf (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (hW : 1 ≤ W) (next : StCtx k K) (hn : next ≠ StCtx.dead) (P : List ΓH) (S : List ΓH)
    (hS : hs ∉ S) :
    (setupTM M dflt W m).run (shiftSteps W S + 1)
      (Cf (Sum.inl (.sh StSh.go next)) P hs (S ++ [hs]))
      = Cf (Sum.inl next) P hs (List.replicate W hz ++ S ++ [hs]) := by
  have h1 : (setupTM M dflt W m).run (shiftSteps W S)
      (⟨Sum.inl (StCtx.sh StSh.go next), P.reverse, hs, S ++ [hs]⟩ : Cfg (StS k K) ΓH)
      = (⟨Sum.inl (StCtx.sh StSh.halt next), P.reverse, hs,
          List.replicate W hz ++ S ++ [hs]⟩ : Cfg (StS k K) ΓH) := by
    have h := sh_run M dflt W m next (shiftSteps W S) StSh.go P.reverse hs (S ++ [hs])
      (shiftRTM_safe W hW S P.reverse hS)
    simp only [shiftRTM_run W hW S P.reverse hS] at h
    exact h
  calc (setupTM M dflt W m).run (shiftSteps W S + 1)
        (Cf (Sum.inl (.sh StSh.go next)) P hs (S ++ [hs]))
      = (setupTM M dflt W m).run 1 ((setupTM M dflt W m).run (shiftSteps W S)
          (⟨Sum.inl (StCtx.sh StSh.go next), P.reverse, hs, S ++ [hs]⟩ : Cfg (StS k K) ΓH)) := by
        rw [show Cf (Sum.inl (StCtx.sh StSh.go next)) P hs (S ++ [hs])
          = (⟨Sum.inl (StCtx.sh StSh.go next), P.reverse, hs, S ++ [hs]⟩ :
              Cfg (StS k K) ΓH) from rfl, TM.run_add]
    _ = (setupTM M dflt W m).run 1
          ⟨Sum.inl (StCtx.sh StSh.halt next), P.reverse, hs,
            List.replicate W hz ++ S ++ [hs]⟩ := by rw [h1]
    _ = Cf (Sum.inl next) P hs (List.replicate W hz ++ S ++ [hs]) :=
        stepS M dflt W m (ctx_ne_dead (StCtx.sh StSh.halt next) (by simp))
          (ctx_ne_dead (StCtx.sh StSh.halt next) (by simp))
          (dShHalt M dflt W m next hs) P.reverse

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

`margin_one` / `phaseB` / `ex_*` / `expand_run` / `phaseE` 的「设计意图」规格
**对本文件的 `sδ` 不成立**：见 §10 的实测反例与 `NOTES_E3_OBSTRUCTION.md`。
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

/-! ## 10. 阻塞：`sδ` 有两处与设计不符（实测反例）

`SetupTM.lean` 的 `sδ`（按交接要求**只读、未改一字**）有两处使本文件的「摊开机运行规格」
**不成立**：

1. **`mg (j+1)` 多写一格**：表里是
   `sh .go (.bR (cellP) (.wr (cellP) (.lk (W+1) (.mg j))))`。
   `bR` 走一格、`wr` 写 `W` 格（正好吃掉 `shiftRTM W` 插进来的 `W` 格空白），
   紧接着**第二个 `wr (cellP)` 又写 `W` 格**——于是每步 `mg` 写**两格** `cellP`，
   而 `lk (W+1)` 只按**一格**回退。设计（`SetupTM` 头 ④、`NOTES_E2`）是一步一格。
   后果：第二格把输入头 `W` 个符号**连同尾墙 `hs` 一起覆写**；下一步 `mg 0` 的
   `shiftRTM` 再也找不到尾墙，`seek` 永远向右跑 → **机器永不停机**（见 `setupTM_never_halts`）。
   修法：删掉那个多余的 `.wr (cellP M W)`，即 `mg (j+1)` 的下一态改为
   `.lk (W + 1) (.mg j)`。

2. **摊开相的位移宽了一格**：`ex`/`exH` 用 `sh .go`，而 `sh` 一律委托给 `shδ W`
   （机器参数 `W`）；设计要 `shiftRTM (W−1)`（`SetupTM` 头 ⑥）。
   插 `W` 格空白却只写 `W` 格（墙格 + `W−1` 格空白）⇒ 每摊一格多留一格空白，
   下一轮读到的「输入符号」其实是空白。
   修法：`StCtx.sh` 加宽度参数（`sh (w : ℕ) (s : StSh) (next)`），`mg` 用 `sh W`、`ex/exH` 用 `sh (W-1)`；
   §6 的 `sh_*` 引理只多带一个 `w`，陈述形状不变。

这两处都不改陈述就无法自圆：`margin_one` / `phaseB` / `expand_run` 的「意图规格」
在现在的表上**假**，所以本文件不写它们（不硬凑）。`phaseC` 与 §1–§8 的通用件是真的，照留。
-/

/-- 见证机：1 态 1 符、`inp _ = 0`、恒 `stay`。 -/
def M1 : TM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

/-- `mg 0` 的位移相「下一态」（`W=5、k=1`）。 -/
def NXT : StCtx 1 1 := StCtx.bR (cellP M1 5) (StCtx.wr (cellP M1 5) (StCtx.lk 6 (StCtx.mg 0)))

/-- `sh .seek` 在「右带全空、读头是空白」上：每步右移一格，状态永远是 `.seek`。 -/
theorem seek_state (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (n : ℕ) (L : List ΓH) :
    ((setupTM M dflt W m).run n ⟨Sum.inl (StCtx.sh StSh.seek next), L, hz, []⟩).state
      = Sum.inl (StCtx.sh StSh.seek next) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have hstep : (setupTM M dflt W m).step ⟨Sum.inl (StCtx.sh StSh.seek next), L, hz, []⟩
        = ⟨Sum.inl (StCtx.sh StSh.seek next), hz :: L, hz, []⟩ := by
      rw [sh_step M dflt W m StSh.seek (by simp) next L hz [],
        stepAt (shiftRTM W) StSh.seek StSh.seek hz hz Dir.right
          (by rw [shiftRTM_accept W]; intro h; cases h)
          (by rw [shiftRTM_reject W]; intro h; cases h)
          (dSeekOther W hz hs_ne_hz.symm) L []]
      rfl
    exact (show ((setupTM M dflt W m).run n
        ((setupTM M dflt W m).step ⟨Sum.inl (StCtx.sh StSh.seek next), L, hz, []⟩)).state
        = Sum.inl (StCtx.sh StSh.seek next) from by rw [hstep]; exact ih (hz :: L))

/-- 实测①：`W=5、m=1`（`k=K=1`）**一个** `mg` 步之后：左边已有 `2·W` 格
（`preP` 5 + 内壁 1 + 两格 `cellP` = 16 格），回退却在 `lk 5`（只按一格算）。 -/
example :
    ((setupTM M1 0 5 1).run 62 ((setupTM M1 0 5 1).init [true])).state
      = Sum.inl (StCtx.lk 5 (StCtx.mg 1))
    ∧ ((setupTM M1 0 5 1).run 62 ((setupTM M1 0 5 1).init [true])).left.length = 16
    ∧ ((setupTM M1 0 5 1).run 62 ((setupTM M1 0 5 1).init [true])).right = [hz] := by
  decide

/-- **实测②（反例）**：`W=5、m=1`、输入 `[true]`：`300` 步后仍卡在 `mg 0` 的 `sh .seek`
（尾墙 `hs` 已被第二个 `wr (cellP)` 吃掉），此后每步只右移一格 ⇒ **永不停机**。 -/
theorem setupTM_never_halts (t : ℕ) (ht : 300 ≤ t) :
    ((setupTM M1 0 5 1).run t ((setupTM M1 0 5 1).init [true])).state ≠ Sum.inl StCtx.dead := by
  have hstate : ((setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])).state
      = Sum.inl (StCtx.sh StSh.seek NXT) := by decide
  have hright : ((setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])).right = [] := by
    decide
  have hhead : ((setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])).head = hz := by
    decide
  have hcfg : (setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])
      = ⟨Sum.inl (StCtx.sh StSh.seek NXT),
          ((setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])).left, hz, []⟩ := by
    conv_lhs =>
      rw [show (setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])
          = ⟨((setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])).state,
             ((setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])).left,
             ((setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])).head,
             ((setupTM M1 0 5 1).run 300 ((setupTM M1 0 5 1).init [true])).right⟩ from rfl]
    rw [hstate, hhead, hright]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  cases k with
  | zero =>
    rw [hstate]
    intro h
    exact absurd h (by simp)
  | succ j =>
    rw [TM.run_add, hcfg, seek_state M1 0 5 1 _ (j + 1) _]
    intro h
    exact absurd h (by simp)

end SetupTM
end PvsNP
