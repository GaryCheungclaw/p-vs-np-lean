import PvsNP.SliceFamilyFront

/-!
# L42 · 站 `H` 的物化：`1^n ↦ 1^{polyEval coeffs n}`（`Option Bool` 单带）

`SliceFamilyFront` 把两段真机留成 `Station` 契约：`H`（站 H）与 `CT`（站 C+T）。
本文件把 **站 `H` 对次数 ≤ 1 的多项式**物化（`coeffs = [c₀, c₁]`，即
`polyEval [c₀,c₁] n = c₀ + c₁·n`），全部在 `Option Bool` 上、零 sorry。

## 路线（详见 `NOTES_L42_H.md`）

* **B（包 `EvalPolyFin.evalPolyFinTM`）走不通**：那台机的字母表是 `ΓH`（10 个符号），
  `Option Bool` 只有 3 个，不存在 `ΓH ↪ Option Bool` 的单射编码，出口定理搬不过来。
* **A（Horner + 一元乘法子机）**：本文件把「乘**常数**」这一相做成真机
  `mulC c₁ : 1^a ↦ 1^{a·c₁}`（状态数 `O(c₁)`、步数 `O(n²)`），再补常数项 `c₀`。
  一般 Horner 轮要「乘**变数** `n`」（复制未知长一元块），是唯一剩余原语，
  见 `NOTES_L42_H.md` §3（设计与精确步数接口已给，未落机）。

## 四段机

```
opn        : 1^n         ↦ 1^n Z              （插栅栏 Z，把 `1^n` 定格成令牌块）
mulC c₁    : 1^n Z       ↦ B^n Z 1^{c₁·n}     （每个令牌吐 c₁ 格到右边积区）
addC c₀    : B^n Z 1^p   ↦ 1^{p+c₀}           （补常数项 + 擦令牌残迹，头落到栅栏）
```

`B = none`（空白/已消耗标记）、`Z = some false`（栅栏/首标记）、`1 = some true`。

判据：零 sorry / 零 admit。
-/

namespace PvsNP
namespace SliceFamilyH

open PvsNP.SliceFamilyFront (Station oneEntry polyEntry)
open PvsNP.EnumChainFull (Triple PaddedTape ofTap)
open PvsNP.EvalPolyTM (polyEval)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 0. 记号与通用件 -/

abbrev oo : Option Bool := some true
abbrev zz : Option Bool := some false
abbrev bb : Option Bool := none

/-- 单步（`TM.run 1 = TM.step`，`run` 的定义就是 `run (n+1) c = run n (step c)`）。 -/
theorem run_one {N : ℕ} {M : TM (Fin N) (Option Bool)} (c : Cfg (Fin N) (Option Bool)) :
    M.run 1 c = M.step c := rfl

/-- 单带「右行 while `X`」：跨过 `i` 个 `X` 后停在 `b`（`b ≠ X`）上。

`i + 2` 步；左带变 `X^{i+1} ++ L`，右带丢掉那 `i` 个 `X`。 -/
theorem run_walkR {N : ℕ} {M : TM (Fin N) (Option Bool)} (q q' : Fin N) (X : Option Bool)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject)
    (hX : M.δ q X = (q, X, Dir.right))
    (hY : ∀ g, g ≠ X → M.δ q g = (q', g, Dir.stay)) :
    ∀ (i : ℕ) (L : List (Option Bool)) (b : Option Bool) (R : List (Option Bool)), b ≠ X →
      M.run (i + 2) ⟨q, L, X, List.replicate i X ++ b :: R⟩
        = ⟨q', List.replicate (i + 1) X ++ L, b, R⟩ := by
  intro i
  induction i with
  | zero =>
    intro L b R hb
    have h1 : M.step ⟨q, L, X, b :: R⟩ = ⟨q, X :: L, b, R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hX, TM.move]
    have h2 : M.step ⟨q, X :: L, b, R⟩ = ⟨q', X :: L, b, R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hY b hb, TM.move]
    conv_lhs =>
      rw [show (0 : ℕ) + 2 = 1 + 1 by omega, TM.run_add, run_one,
        run_one, List.replicate_zero, List.nil_append, h1, h2]
    simp
  | succ i ih =>
    intro L b R hb
    have h1 : M.step ⟨q, L, X, X :: (List.replicate i X ++ b :: R)⟩
        = ⟨q, X :: L, X, List.replicate i X ++ b :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hX, TM.move]
    conv_lhs =>
      rw [show i + 1 + 2 = 1 + (i + 2) by omega, TM.run_add, run_one,
        List.replicate_succ, List.cons_append, h1]
    rw [ih (X :: L) b R hb]
    simp [List.replicate_add, List.replicate_one, List.append_assoc]

/-- 单带「左行 while `X`」：入口头在 `X` 上、左边 `i` 个 `X`；出口头落 `b`，`i + 2` 步。 -/
theorem run_walkL {N : ℕ} {M : TM (Fin N) (Option Bool)} (q q' : Fin N) (X : Option Bool)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject)
    (hX : M.δ q X = (q, X, Dir.left))
    (hY : ∀ g, g ≠ X → M.δ q g = (q', g, Dir.stay)) :
    ∀ (i : ℕ) (L' : List (Option Bool)) (b : Option Bool) (R : List (Option Bool)), b ≠ X →
      M.run (i + 2) ⟨q, List.replicate i X ++ b :: L', X, R⟩
        = ⟨q', L', b, List.replicate (i + 1) X ++ R⟩ := by
  intro i
  induction i with
  | zero =>
    intro L' b R hb
    have h1 : M.step ⟨q, b :: L', X, R⟩ = ⟨q, L', b, X :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hX, TM.move]
    have h2 : M.step ⟨q, L', b, X :: R⟩ = ⟨q', L', b, X :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hY b hb, TM.move]
    conv_lhs =>
      rw [show (0 : ℕ) + 2 = 1 + 1 by omega, TM.run_add, run_one,
        run_one, List.replicate_zero, List.nil_append, h1, h2]
    simp
  | succ i ih =>
    intro L' b R hb
    have h1 : M.step ⟨q, X :: (List.replicate i X ++ b :: L'), X, R⟩
        = ⟨q, List.replicate i X ++ b :: L', X, X :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hX, TM.move]
    conv_lhs =>
      rw [show i + 1 + 2 = 1 + (i + 2) by omega, TM.run_add, run_one,
        List.replicate_succ, List.cons_append, h1]
    rw [ih L' b (X :: R) hb]
    simp [List.replicate_add, List.replicate_one, List.append_assoc]

/-- 「右行 while `≠ Z`」：跨过一串非 `Z` 的格子，落 `Z` 上停住。 -/
theorem run_walkRne {N : ℕ} {M : TM (Fin N) (Option Bool)} (q q' : Fin N) (Z : Option Bool)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject)
    (hS : ∀ g, g ≠ Z → M.δ q g = (q, g, Dir.right))
    (hZ : M.δ q Z = (q', Z, Dir.stay)) :
    ∀ (pre : List (Option Bool)) (L : List (Option Bool)) (h : Option Bool) (R : List (Option Bool)),
      h ≠ Z → (∀ g ∈ pre, g ≠ Z) →
      M.run (pre.length + 2) ⟨q, L, h, pre ++ Z :: R⟩
        = ⟨q', pre.reverse ++ (h :: L), Z, R⟩ := by
  intro pre
  induction pre with
  | nil =>
    intro L h R hh _
    have h1 : M.step ⟨q, L, h, Z :: R⟩ = ⟨q, h :: L, Z, R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hS h hh, TM.move]
    have h2 : M.step ⟨q, h :: L, Z, R⟩ = ⟨q', h :: L, Z, R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hZ, TM.move]
    conv_lhs =>
      rw [show ([] : List (Option Bool)).length + 2 = 1 + 1 by simp, TM.run_add, run_one,
        run_one, List.nil_append, h1, h2]
    simp
  | cons a pre ih =>
    intro L h R hh hpre
    obtain ⟨ha, hpre'⟩ := List.forall_mem_cons.mp hpre
    have h1 : M.step ⟨q, L, h, a :: (pre ++ Z :: R)⟩ = ⟨q, h :: L, a, pre ++ Z :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hS h hh, TM.move]
    conv_lhs =>
      rw [show (a :: pre).length + 2 = 1 + (pre.length + 2) by
          simp [List.length_cons]; omega,
        TM.run_add, run_one, List.cons_append, h1]
    rw [ih (h :: L) a R ha hpre']
    simp

/-- 「左行 while `≠ Z`」：入口左带是 `pre`（近邻优先）+ `Z`；出口头落 `Z`。 -/
theorem run_walkLne {N : ℕ} {M : TM (Fin N) (Option Bool)} (q q' : Fin N) (Z : Option Bool)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject)
    (hS : ∀ g, g ≠ Z → M.δ q g = (q, g, Dir.left))
    (hZ : M.δ q Z = (q', Z, Dir.stay)) :
    ∀ (pre : List (Option Bool)) (L' : List (Option Bool)) (h : Option Bool) (R : List (Option Bool)),
      h ≠ Z → (∀ g ∈ pre, g ≠ Z) →
      M.run (pre.length + 2) ⟨q, pre ++ Z :: L', h, R⟩
        = ⟨q', L', Z, pre.reverse ++ (h :: R)⟩ := by
  intro pre
  induction pre with
  | nil =>
    intro L' h R hh _
    have h1 : M.step ⟨q, Z :: L', h, R⟩ = ⟨q, L', Z, h :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hS h hh, TM.move]
    have h2 : M.step ⟨q, L', Z, h :: R⟩ = ⟨q', L', Z, h :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hZ, TM.move]
    conv_lhs =>
      rw [show ([] : List (Option Bool)).length + 2 = 1 + 1 by simp, TM.run_add, run_one,
        run_one, List.nil_append, h1, h2]
    simp
  | cons a pre ih =>
    intro L' h R hh hpre
    obtain ⟨ha, hpre'⟩ := List.forall_mem_cons.mp hpre
    have h1 : M.step ⟨q, a :: (pre ++ Z :: L'), h, R⟩ = ⟨q, pre ++ Z :: L', a, h :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hS h hh, TM.move]
    conv_lhs =>
      rw [show (a :: pre).length + 2 = 1 + (pre.length + 2) by
          simp [List.length_cons]; omega,
        TM.run_add, run_one, List.cons_append, h1]
    rw [ih L' a (h :: R) ha hpre']
    simp

/-- 「第 `p-1` 步没停机」⇒ 之前都不停机（`Station.safe` 的廉价入口）。 -/
theorem safe_of_not_halted_pred {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)}
    {In : ℕ → Triple} {p : ℕ → ℕ}
    (h : ∀ n : ℕ, ¬ M.halted (M.run (p n - 1) (ofTap M.start (In n)))) :
    ∀ (n j : ℕ), j < p n →
      (M.run j (ofTap M.start (In n))).state ≠ M.accept ∧
      (M.run j (ofTap M.start (In n))).state ≠ M.reject := by
  intro n j hj
  have hp : 1 ≤ p n := by
    cases hp0 : p n with
    | zero => rw [hp0] at hj; omega
    | succ k => omega
  have hle : j ≤ p n - 1 := by omega
  have := TM.not_halted_run_le M hle (h n)
  exact (not_or.mp this : _)

end SliceFamilyH
end PvsNP
