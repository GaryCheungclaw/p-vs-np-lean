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
theorem run_one {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)} (c : Cfg Q (Option Bool)) :
    M.run 1 c = M.step c := rfl

/-- 单带「右行 while `X`」：跨过 `i` 个 `X` 后停在 `b`（`b ≠ X`）上。

`i + 2` 步；左带变 `X^{i+1} ++ L`，右带丢掉那 `i` 个 `X`。 -/
theorem run_walkR {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)} (q q' : Q) (X : Option Bool)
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
theorem run_walkL {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)} (q q' : Q) (X : Option Bool)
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
theorem run_walkRne {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)} (q q' : Q) (Z : Option Bool)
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
theorem run_walkLne {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)} (q q' : Q) (Z : Option Bool)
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

/-! ## 1. 站 `H` 第一段 `opn`：`1^n ↦ 1^n Z`

右行扫过一元令牌块（只读不写），到空白格写栅栏 `Z = some false`，随即接受。
状态：`0` = 右行扫 `1`；`1` = 接受（写完栅栏就进这里）；`2` 闲置；`3` 拒绝。
跑 `pre.length + 2` 步（`pre` = 头下首个 `1` 之后的令牌块）。 -/

/-- `opn` 真机（`Fin 4`，字母表 `Option Bool`）。 -/
def opnTM : TM (Fin 4) (Option Bool) where
  start := 0
  accept := 1
  reject := 3
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then (if g = oo then (0, oo, Dir.right) else (1, zz, Dir.stay))
    else (q, g, Dir.stay)

theorem opnTM_δ0 : opnTM.δ 0 oo = (0, oo, Dir.right) := by simp [opnTM]

theorem opnTM_δ0' {g : Option Bool} (hg : g ≠ oo) :
    opnTM.δ 0 g = (1, zz, Dir.stay) := by simp [opnTM, hg]

/-- 右行扫过整块令牌：`pre.length + 1` 步后头落空白格，左边积出 `pre.reverse ++ oo :: L`。 -/
theorem opnTM_walk (L pre : List (Option Bool)) (hpre : ∀ g ∈ pre, g = oo) :
    opnTM.run (pre.length + 1) ⟨0, L, oo, pre⟩
      = ⟨0, pre.reverse ++ oo :: L, none, []⟩ := by
  induction pre generalizing L with
  | nil =>
    have h1 : opnTM.step ⟨0, L, oo, ([] : List (Option Bool))⟩ = ⟨0, oo :: L, none, []⟩ := by
      simp [TM.step, TM.halted, opnTM, TM.move]
    rw [show ([].length : ℕ) + 1 = 1 by simp, run_one, h1]
    simp
  | cons a pre ih =>
    obtain ⟨ha, hpre'⟩ := List.forall_mem_cons.mp hpre
    subst ha
    have h1 : opnTM.step ⟨0, L, oo, oo :: pre⟩ = ⟨0, oo :: L, oo, pre⟩ := by
      simp [TM.step, TM.halted, opnTM, TM.move]
    rw [show (oo :: pre).length + 1 = 1 + (pre.length + 1) by
        simp only [List.length_cons]; omega,
      TM.run_add, run_one, h1]
    simpa [List.reverse_cons, List.singleton_append, List.append_assoc] using ih (oo :: L) hpre'

/-- `opn` 的出口：`pre.length + 2` 步后接受、带子是 `1^n Z`（头在栅栏上）。 -/
theorem opnTM_run (L pre : List (Option Bool)) (hpre : ∀ g ∈ pre, g = oo) :
    opnTM.run (pre.length + 2) ⟨0, L, oo, pre⟩
      = ⟨1, pre.reverse ++ oo :: L, zz, []⟩ := by
  have hw := opnTM_walk L pre hpre
  have hs1 : opnTM.step ⟨0, pre.reverse ++ oo :: L, none, []⟩
      = ⟨1, pre.reverse ++ oo :: L, zz, []⟩ := by
    simp [TM.step, TM.halted, opnTM, TM.move, oo]
  rw [show pre.length + 2 = (pre.length + 1) + 1 by omega,
    TM.run_add opnTM (pre.length + 1) 1, hw, run_one, hs1]

/-- `opn` 的倒数第二步还没停机（`Station.safe` 靠 `safe_of_not_halted_pred` 只需这一条）。 -/
theorem opnTM_notHalted (L pre : List (Option Bool)) (hpre : ∀ g ∈ pre, g = oo) :
    ¬ opnTM.halted (opnTM.run (pre.length + 1) ⟨0, L, oo, pre⟩) := by
  rw [opnTM_walk L pre hpre]
  simp [TM.halted, opnTM]

/-- 令牌块里的符号都是 `1`。 -/
theorem mem_replicate_oo {n : ℕ} {g : Option Bool} (hg : g ∈ List.replicate n oo) : g = oo :=
  (List.mem_replicate.mp hg).2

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

/-- **`opn` 的 `Station` 实例**：`In n = 1^{n+1}`（头在首个 `1`）、`Out n = 1^{n+1} Z`、`p n = n + 2`。
入口靠 `ofTap start` 就是字面格局；安全面走 `safe_of_not_halted_pred`（只需倒数第二步没停机）。 -/
theorem opnStation :
    Station opnTM (fun n => ⟨[], oo, List.replicate n oo⟩)
      (fun n => ⟨List.replicate (n + 1) oo, zz, []⟩) (fun n => n + 2) where
  blank_none := rfl
  exit := by
    intro n
    refine ⟨List.replicate n oo ++ [oo], zz, [], ?_, ?_⟩
    · simpa [ofTap, opnTM] using
        opnTM_run ([] : List (Option Bool)) (List.replicate n oo) (fun g hg => mem_replicate_oo hg)
    · refine ⟨rfl, 0, 0, ?_, by simp⟩
      simp [List.replicate_add, List.replicate_one]
  safe := by
    refine safe_of_not_halted_pred (M := opnTM)
      (In := fun n => ⟨[], oo, List.replicate n oo⟩) (p := fun n => n + 2) ?_
    intro n
    rw [show n + 2 - 1 = n + 1 by omega]
    simpa [ofTap, opnTM, List.length_replicate] using
      opnTM_notHalted [] (List.replicate n oo) (fun g hg => mem_replicate_oo hg)

/-! ## 2. 站 `H` 第一段 `mark`：`oneEntry n ↦ ⟨1^n ++ [zz], zz, []⟩`

入口头在标记 `zz` 上（`oneEntry` 的形状），右行扫过一元块到远端空白，写栅栏 `zz` 后接受。
状态：`0` 起手右移一格；`1` 扫 `1`（见非 `1` 收手）；`2` 写 `zz`；`3` 接受；`4` 拒绝。
步数 `n + 3`（`n = 0` 也是：右移一格 → 见空白 → 写 `zz`）。 -/

def markTM : TM (Fin 5) (Option Bool) where
  start := 0
  accept := 3
  reject := 4
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then (1, g, Dir.right)
    else if q = 1 then (if g = none then (2, none, Dir.stay) else (1, g, Dir.right))
    else if q = 2 then (3, zz, Dir.stay)
    else (q, g, Dir.stay)

theorem markTM_δ0 (g : Option Bool) : markTM.δ 0 g = (1, g, Dir.right) := by
  simp [markTM]

theorem markTM_δ1 {g : Option Bool} (hg : g ≠ none) :
    markTM.δ 1 g = (1, g, Dir.right) := by
  simp [markTM, hg]

theorem markTM_δ1' : markTM.δ 1 none = (2, none, Dir.stay) := by
  simp [markTM]

theorem markTM_δ2 (g : Option Bool) : markTM.δ 2 g = (3, zz, Dir.stay) := by
  simp [markTM]

/-- `X^m ++ (X :: l) = X :: (X^m ++ l)`（收尾归一用）。 -/
theorem cons_replicate_append :
    ∀ (m : ℕ) (X : Option Bool) (l : List (Option Bool)),
      List.replicate m X ++ (X :: l) = X :: (List.replicate m X ++ l)
  | 0, _, _ => rfl
  | m + 1, X, l => by
    rw [List.replicate_succ, List.cons_append, cons_replicate_append m X l]
    simp [List.cons_append]

/-- `n + 2` 步后的格局（还没写栅栏：头在空白上，状态 `2`）。 -/
theorem markTM_state_pred (n : ℕ) :
    (markTM.run (n + 2) ⟨0, [], zz, List.replicate n oo ++ [none]⟩).state = 2 := by
  rcases n with _ | m
  · simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    show (markTM.step (markTM.step ⟨0, [], zz, [none]⟩)).state = 2
    simp [TM.step, TM.halted, markTM, TM.move]
  · have h1 : markTM.step ⟨0, [], zz, List.replicate (m + 1) oo ++ [none]⟩
        = ⟨1, [zz], oo, List.replicate m oo ++ [none]⟩ := by
      simp [TM.step, TM.halted, markTM, TM.move, List.replicate_succ]
    have hw := run_walkRne (M := markTM) 1 2 none
      (by decide) (by decide) (fun g hg => markTM_δ1 hg) markTM_δ1'
      (List.replicate m oo) [zz] oo [] (by simp)
      (fun g hg => by rw [mem_replicate_oo hg]; decide)
    have hstep1 : markTM.run 1 ⟨0, [], zz, List.replicate (m + 1) oo ++ [none]⟩
        = ⟨1, [zz], oo, List.replicate m oo ++ [none]⟩ := by
      rw [run_one]; exact h1
    rw [show m + 1 + 2 = 1 + (m + 2) by omega, TM.run_add, hstep1,
      show m + 2 = (List.replicate m oo).length + 2 by simp, hw]

/-- `mark` 的整段：`n + 3` 步到接受，带子 `1^n ++ [zz]`、头在栅栏 `zz` 上。 -/
theorem markTM_run (n : ℕ) :
    markTM.run (n + 3) ⟨0, [], zz, List.replicate n oo ++ [none]⟩
      = ⟨3, List.replicate n oo ++ [zz], zz, []⟩ := by
  rcases n with _ | m
  · simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    show markTM.step (markTM.step (markTM.step ⟨0, [], zz, [none]⟩)) = ⟨3, [zz], zz, []⟩
    simp [TM.step, TM.halted, markTM, TM.move]
  · have h1 : markTM.step ⟨0, [], zz, List.replicate (m + 1) oo ++ [none]⟩
        = ⟨1, [zz], oo, List.replicate m oo ++ [none]⟩ := by
      simp [TM.step, TM.halted, markTM, TM.move, List.replicate_succ]
    have hw := run_walkRne (M := markTM) 1 2 none
      (by decide) (by decide) (fun g hg => markTM_δ1 hg) markTM_δ1'
      (List.replicate m oo) [zz] oo [] (by simp)
      (fun g hg => by rw [mem_replicate_oo hg]; decide)
    have hstep1 : markTM.run 1 ⟨0, [], zz, List.replicate (m + 1) oo ++ [none]⟩
        = ⟨1, [zz], oo, List.replicate m oo ++ [none]⟩ := by
      rw [run_one]; exact h1
    have h2 : markTM.step ⟨2, (List.replicate m oo).reverse ++ oo :: [zz], none, []⟩
        = ⟨3, (List.replicate m oo).reverse ++ oo :: [zz], zz, []⟩ := by
      simp [TM.step, TM.halted, markTM, TM.move]
    rw [show m + 1 + 3 = (1 + (m + 2)) + 1 by omega, TM.run_add, run_one, TM.run_add,
      hstep1, show m + 2 = (List.replicate m oo).length + 2 by simp, hw, h2]
    simp only [List.reverse_replicate]
    rw [cons_replicate_append]
    simp [List.replicate_succ]

/-- **`mark` 的 `Station`**：`oneEntry n ↦ ⟨1^n ++ [zz], zz, []⟩`，`n + 3` 步。 -/
theorem markStation :
    Station markTM (fun n => oneEntry n)
      (fun n => ⟨List.replicate n oo ++ [zz], zz, []⟩) (fun n => n + 3) where
  blank_none := rfl
  exit := by
    intro n
    exact ⟨_, _, _, markTM_run n, ⟨rfl, 0, 0, by simp, by simp⟩⟩
  safe := by
    refine safe_of_not_halted_pred (M := markTM) (In := fun n => oneEntry n)
      (p := fun n => n + 3) ?_
    intro n
    rw [show n + 3 - 1 = n + 2 by omega]
    have hst := markTM_state_pred n
    have hst' : (markTM.run (n + 2) (ofTap markTM.start (oneEntry n))).state = 2 := hst
    rw [TM.halted, hst']
    decide

/-! ## 3. 站 `H` 第二段 `mulTM c₁`

布局（左文最近格在前）：`zz(L) | B^k | 1^m | zz(M) | 1^P | zz(R)`。
每轮：左行跳 `1` 到块左端 → 右移一格吞掉块首令牌（写 `B`）→ 右行回 `M` →
右行到 `R` 冲压 `c₁` 个 `1` → 左行回 `M`。左端无 `1` 时四步入接受。
每轮 `2(待吞数) + 2P + 3c₁ + 9` 步。 -/

abbrev MQ (c1 : ℕ) : Type := Fin (c1 + 1) ⊕ Fin 12

/-- 冲压计数器状态（还剩 `k` 次）。 -/
def mPc {c1 : ℕ} (k : Fin (c1 + 1)) : MQ c1 := Sum.inl k

/-- 控制状态。 -/
def mc {c1 : ℕ} (i : Fin 12) : MQ c1 := Sum.inr i

def mPcK (c1 : ℕ) (k : ℕ) (hk : k ≤ c1) : MQ c1 := Sum.inl ⟨k, by omega⟩

/-- `mulTM c₁`：`Fin (c₁+1)` 是冲压计数器，`Fin 12` 是控制（见文件头的相位表）。 -/
def mulTM (c1 : ℕ) : TM (MQ c1) (Option Bool) where
  start := mc 10
  accept := mc 7
  reject := mc 9
  blank := none
  inp := some
  δ := fun q g =>
    match q with
    | Sum.inl k =>
        if (k : ℕ) = 0 then (mc 8, zz, Dir.left)
        else if g = zz then (Sum.inl k, oo, Dir.right)
        else (Sum.inl ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩, zz, Dir.stay)
    | Sum.inr i =>
        if i = 0 then (mc 1, zz, Dir.left)
        else if i = 1 then (if g = oo then (mc 1, oo, Dir.left) else (mc 2, g, Dir.stay))
        else if i = 2 then (mc 3, g, Dir.right)
        else if i = 3 then (if g = oo then (mc 4, none, Dir.stay) else (mc 7, g, Dir.stay))
        else if i = 4 then (if g = zz then (mc 5, zz, Dir.stay) else (mc 4, g, Dir.right))
        else if i = 5 then (mc 6, g, Dir.right)
        else if i = 6 then (if g = oo then (mc 6, oo, Dir.right)
          else (Sum.inl (⟨c1, by omega⟩ : Fin (c1 + 1)), g, Dir.stay))
        else if i = 8 then (if g = zz then (mc 0, zz, Dir.stay) else (mc 8, g, Dir.left))
        else if i = 10 then (mc 11, g, Dir.right)
        else if i = 11 then (mc 0, zz, Dir.left)
        else (q, g, Dir.stay)

theorem mul_δA (c1 : ℕ) : (mulTM c1).δ (mc 0) zz = (mc 1, zz, Dir.left) := by
  simp [mulTM, mc]

theorem mul_δB_oo (c1 : ℕ) : (mulTM c1).δ (mc 1) oo = (mc 1, oo, Dir.left) := by
  simp [mulTM, mc]

theorem mul_δB_ne (c1 : ℕ) {g : Option Bool} (hg : g ≠ oo) :
    (mulTM c1).δ (mc 1) g = (mc 2, g, Dir.stay) := by
  simp [mulTM, mc, hg]

theorem mul_δC (c1 : ℕ) (g : Option Bool) :
    (mulTM c1).δ (mc 2) g = (mc 3, g, Dir.right) := by
  simp [mulTM, mc]

theorem mul_δD_oo (c1 : ℕ) : (mulTM c1).δ (mc 3) oo = (mc 4, none, Dir.stay) := by
  simp [mulTM, mc]

theorem mul_δD_ne (c1 : ℕ) {g : Option Bool} (hg : g ≠ oo) :
    (mulTM c1).δ (mc 3) g = (mc 7, g, Dir.stay) := by
  simp [mulTM, mc, hg]

theorem mul_δE_zz (c1 : ℕ) : (mulTM c1).δ (mc 4) zz = (mc 5, zz, Dir.stay) := by
  simp [mulTM, mc]

theorem mul_δE_ne (c1 : ℕ) {g : Option Bool} (hg : g ≠ zz) :
    (mulTM c1).δ (mc 4) g = (mc 4, g, Dir.right) := by
  simp [mulTM, mc, hg]

theorem mul_δF (c1 : ℕ) (g : Option Bool) :
    (mulTM c1).δ (mc 5) g = (mc 6, g, Dir.right) := by
  simp [mulTM, mc]

theorem mul_δG_oo (c1 : ℕ) : (mulTM c1).δ (mc 6) oo = (mc 6, oo, Dir.right) := by
  simp [mulTM, mc]

theorem mul_δG_ne (c1 : ℕ) {g : Option Bool} (hg : g ≠ oo) :
    (mulTM c1).δ (mc 6) g = (mPcK c1 c1 (Nat.le_refl c1), g, Dir.stay) := by
  simp [mulTM, mc, mPcK, hg]

theorem mul_δJ_ne (c1 : ℕ) {g : Option Bool} (hg : g ≠ zz) :
    (mulTM c1).δ (mc 8) g = (mc 8, g, Dir.left) := by
  simp [mulTM, mc, hg]

theorem mul_δJ_zz (c1 : ℕ) : (mulTM c1).δ (mc 8) zz = (mc 0, zz, Dir.stay) := by
  simp [mulTM, mc]

theorem mul_δP0 (c1 : ℕ) (g : Option Bool) :
    (mulTM c1).δ (mc 10) g = (mc 11, g, Dir.right) := by
  simp [mulTM, mc]

theorem mul_δP1 (c1 : ℕ) (g : Option Bool) :
    (mulTM c1).δ (mc 11) g = (mc 0, zz, Dir.left) := by
  simp [mulTM, mc]

theorem mul_δPush_zz {c1 k : ℕ} (hk0 : k ≠ 0) (hk : k < c1 + 1) :
    (mulTM c1).δ (Sum.inl (⟨k, hk⟩ : Fin (c1 + 1))) zz =
      (Sum.inl (⟨k, hk⟩ : Fin (c1 + 1)), oo, Dir.right) := by
  simp [mulTM, hk0]

theorem mul_δPush_ne {c1 k : ℕ} (hk0 : k ≠ 0) (hk : k < c1 + 1) {g : Option Bool}
    (hg : g ≠ zz) :
    (mulTM c1).δ (Sum.inl (⟨k, hk⟩ : Fin (c1 + 1))) g =
      (Sum.inl (⟨k - 1, by omega⟩ : Fin (c1 + 1)), zz, Dir.stay) := by
  simp [mulTM, hk0, hg]

theorem mul_δPush_zero {c1 : ℕ} (hk : 0 < c1 + 1) (g : Option Bool) :
    (mulTM c1).δ (Sum.inl (⟨0, hk⟩ : Fin (c1 + 1))) g = (mc 8, zz, Dir.left) := by
  simp [mulTM, mc]

/-! ### 3.1 一回合：左五行（吞一个令牌）+ 右五行（冲压） -/

/-- 回合前半：从 `M` 出发吞掉块首令牌，回到 `M`（状态 `mc 5`）。 -/
theorem mul_head (c1 m P : ℕ) (b : Option Bool) (rest : List (Option Bool)) (hb : b ≠ oo) :
    (mulTM c1).run (2 * (m + 1) + 5)
      ⟨mc 0, List.replicate (m + 1) oo ++ b :: rest, zz, List.replicate P oo ++ [zz]⟩
    = ⟨mc 5, List.replicate m oo ++ none :: b :: rest, zz,
        List.replicate P oo ++ [zz]⟩ := by
  have h1 : (mulTM c1).step
      ⟨mc 0, List.replicate (m + 1) oo ++ b :: rest, zz, List.replicate P oo ++ [zz]⟩
      = ⟨mc 1, List.replicate m oo ++ b :: rest, oo,
          zz :: (List.replicate P oo ++ [zz])⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move, List.replicate_succ, List.cons_append]
  have h2 : (mulTM c1).run (m + 2)
      ⟨mc 1, List.replicate m oo ++ b :: rest, oo, zz :: (List.replicate P oo ++ [zz])⟩
      = ⟨mc 2, rest, b, List.replicate (m + 1) oo ++ zz :: (List.replicate P oo ++ [zz])⟩ := by
    have hw := run_walkL (M := mulTM c1) (mc 1) (mc 2) oo
      (by simp [TM.halted, mc, mulTM]) (by simp [TM.halted, mc, mulTM])
      (mul_δB_oo c1) (fun g hg => mul_δB_ne c1 hg) m rest b
      (zz :: (List.replicate P oo ++ [zz])) hb
    rw [hw]
  have h3 : (mulTM c1).step
      ⟨mc 2, rest, b, List.replicate (m + 1) oo ++ zz :: (List.replicate P oo ++ [zz])⟩
      = ⟨mc 3, b :: rest, oo, List.replicate m oo ++ zz :: (List.replicate P oo ++ [zz])⟩ := by
    rw [List.replicate_succ, List.cons_append]
    simp [TM.step, TM.halted, mulTM, mc, TM.move]
  have h4 : (mulTM c1).step
      ⟨mc 3, b :: rest, oo, List.replicate m oo ++ zz :: (List.replicate P oo ++ [zz])⟩
      = ⟨mc 4, b :: rest, none, List.replicate m oo ++ zz :: (List.replicate P oo ++ [zz])⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move]
  have h5 : (mulTM c1).run (m + 2)
      ⟨mc 4, b :: rest, none, List.replicate m oo ++ zz :: (List.replicate P oo ++ [zz])⟩
      = ⟨mc 5, List.replicate m oo ++ none :: b :: rest, zz,
          List.replicate P oo ++ [zz]⟩ := by
    have hw := run_walkRne (M := mulTM c1) (mc 4) (mc 5) zz
      (by simp [TM.halted, mc, mulTM]) (by simp [TM.halted, mc, mulTM])
      (fun g hg => mul_δE_ne c1 hg) (mul_δE_zz c1)
      (List.replicate m oo) (b :: rest) none (List.replicate P oo ++ [zz])
      (by simp)
      (fun g hg => by rw [mem_replicate_oo hg]; decide)
    simp only [List.length_replicate] at hw
    rw [hw, List.reverse_replicate]
  have hs1 : (mulTM c1).run 1
      ⟨mc 0, List.replicate (m + 1) oo ++ b :: rest, zz, List.replicate P oo ++ [zz]⟩
      = ⟨mc 1, List.replicate m oo ++ b :: rest, oo, zz :: (List.replicate P oo ++ [zz])⟩ := by
    rw [run_one]; exact h1
  have hs3 : (mulTM c1).run 1
      ⟨mc 2, rest, b, List.replicate (m + 1) oo ++ zz :: (List.replicate P oo ++ [zz])⟩
      = ⟨mc 3, b :: rest, oo, List.replicate m oo ++ zz :: (List.replicate P oo ++ [zz])⟩ := by
    rw [run_one]; exact h3
  have hs4 : (mulTM c1).run 1
      ⟨mc 3, b :: rest, oo, List.replicate m oo ++ zz :: (List.replicate P oo ++ [zz])⟩
      = ⟨mc 4, b :: rest, none, List.replicate m oo ++ zz :: (List.replicate P oo ++ [zz])⟩ := by
    rw [run_one]; exact h4
  have hA : (mulTM c1).run (1 + (m + 2))
      ⟨mc 0, List.replicate (m + 1) oo ++ b :: rest, zz, List.replicate P oo ++ [zz]⟩
      = ⟨mc 2, rest, b, List.replicate (m + 1) oo ++ zz :: (List.replicate P oo ++ [zz])⟩ := by
    rw [TM.run_add, hs1, h2]
  have hB : (mulTM c1).run ((1 + (m + 2)) + 1)
      ⟨mc 0, List.replicate (m + 1) oo ++ b :: rest, zz, List.replicate P oo ++ [zz]⟩
      = ⟨mc 3, b :: rest, oo, List.replicate m oo ++ zz :: (List.replicate P oo ++ [zz])⟩ := by
    rw [TM.run_add, hA, hs3]
  have hC : (mulTM c1).run (((1 + (m + 2)) + 1) + 1)
      ⟨mc 0, List.replicate (m + 1) oo ++ b :: rest, zz, List.replicate P oo ++ [zz]⟩
      = ⟨mc 4, b :: rest, none, List.replicate m oo ++ zz :: (List.replicate P oo ++ [zz])⟩ := by
    rw [TM.run_add, hB, hs4]
  have hD : (mulTM c1).run ((((1 + (m + 2)) + 1) + 1) + (m + 2))
      ⟨mc 0, List.replicate (m + 1) oo ++ b :: rest, zz, List.replicate P oo ++ [zz]⟩
      = ⟨mc 5, List.replicate m oo ++ none :: b :: rest, zz, List.replicate P oo ++ [zz]⟩ := by
    rw [TM.run_add, hC]
    exact h5
  rw [show 2 * (m + 1) + 5 = (((1 + (m + 2)) + 1) + 1) + (m + 2) by omega]
  exact hD

/-- 冲压循环：`2k` 步把 `R` 右推 `k` 格。 -/
theorem mul_push (c1 : ℕ) : ∀ (k : ℕ) (hk : k ≤ c1) (L : List (Option Bool)),
    (mulTM c1).run (2 * k) ⟨mPcK c1 k hk, L, zz, []⟩
      = ⟨mPcK c1 0 (Nat.zero_le c1), List.replicate k oo ++ L, zz, []⟩
  | 0, _, L => rfl
  | (k + 1), hk, L => by
    have h1 : (mulTM c1).step ⟨mPcK c1 (k + 1) hk, L, zz, []⟩
        = ⟨mPcK c1 (k + 1) hk, oo :: L, none, []⟩ := by
      simp [TM.step, TM.halted, mulTM, mc, mPcK, TM.move, Nat.succ_ne_zero, Nat.add_one_sub_one]
    have h2 : (mulTM c1).step ⟨mPcK c1 (k + 1) hk, oo :: L, none, []⟩
        = ⟨mPcK c1 k (by omega), oo :: L, zz, []⟩ := by
      simp [TM.step, TM.halted, mulTM, mc, mPcK, TM.move, Nat.succ_ne_zero]
    have h1' : (mulTM c1).run 1 ⟨mPcK c1 (k + 1) hk, L, zz, []⟩
        = ⟨mPcK c1 (k + 1) hk, oo :: L, none, []⟩ := by
      rw [run_one]; exact h1
    have hstep : (mulTM c1).run 2 ⟨mPcK c1 (k + 1) hk, L, zz, []⟩
        = ⟨mPcK c1 k (by omega), oo :: L, zz, []⟩ := by
      rw [show 2 = 1 + 1 by omega, TM.run_add, h1', run_one, h2]
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, TM.run_add, hstep, mul_push c1 k (by omega),
      List.replicate_succ, List.cons_append, cons_replicate_append]

/-! ### 3.2 回合后半 `mul_emit`：从 `mc 5` 冲压 `c₁` 个 `1` 后回 `mc 0` -/

/-- 右行到右墙：`mc 5` 从 `M` 穿过积区 `1^P`，落在右墙 `zz` 上，进冲压计数器（`k = c₁`）。 -/
theorem mul_wall (c1 P : ℕ) (L : List (Option Bool)) :
    (mulTM c1).run (P + 2)
      ⟨mc 5, L, zz, List.replicate P oo ++ [zz]⟩
    = ⟨mPcK c1 c1 (Nat.le_refl c1), List.replicate P oo ++ zz :: L, zz, []⟩ := by
  rcases P with _ | P'
  · have e1 : (mulTM c1).step ⟨mc 5, L, zz, List.replicate 0 oo ++ [zz]⟩
        = ⟨mc 6, zz :: L, zz, []⟩ := by
      simp [TM.step, TM.halted, mulTM, mc, TM.move]
    have e2 : (mulTM c1).step ⟨mc 6, zz :: L, zz, []⟩
        = ⟨mPcK c1 c1 (Nat.le_refl c1), zz :: L, zz, []⟩ := by
      simp [TM.step, TM.halted, mulTM, mc, mPcK, TM.move, (by decide : zz ≠ oo)]
    rw [show 0 + 2 = 1 + 1 by omega, TM.run_add, run_one, run_one, e1, e2]
    simp
  · have e1 : (mulTM c1).step ⟨mc 5, L, zz, List.replicate (P' + 1) oo ++ [zz]⟩
        = ⟨mc 6, zz :: L, oo, List.replicate P' oo ++ [zz]⟩ := by
      simp [TM.step, TM.halted, mulTM, mc, TM.move, List.replicate_succ, List.cons_append]
    have e2 : (mulTM c1).run (P' + 2)
        ⟨mc 6, zz :: L, oo, List.replicate P' oo ++ [zz]⟩
        = ⟨mPcK c1 c1 (Nat.le_refl c1), List.replicate (P' + 1) oo ++ zz :: L, zz, []⟩ := by
      have hw := run_walkR (M := mulTM c1) (mc 6) (mPcK c1 c1 (Nat.le_refl c1)) oo
        (by simp [TM.halted, mc, mulTM]) (by simp [TM.halted, mc, mulTM])
        (mul_δG_oo c1) (fun g hg => mul_δG_ne c1 hg) P' (zz :: L) zz [] (by simp)
      rw [hw]
    rw [show P' + 1 + 2 = 1 + (P' + 2) by omega, TM.run_add, run_one, e1, e2]

/-- 回程：冲压完（`k = 0`）从右墙左行回 `M`，`c₁ + P + 2` 步。 -/
theorem mul_back (c1 P : ℕ) (L : List (Option Bool)) :
    (mulTM c1).run (c1 + P + 2)
      ⟨mPcK c1 0 (Nat.zero_le c1), List.replicate (c1 + P) oo ++ zz :: L, zz, []⟩
    = ⟨mc 0, L, zz, List.replicate (c1 + P) oo ++ [zz]⟩ := by
  rcases Nat.eq_zero_or_pos (c1 + P) with h0 | hpos
  · have hc : c1 = 0 := by omega
    have hp : P = 0 := by omega
    rw [hc, hp]
    have e1 : (mulTM 0).step
        ⟨mPcK 0 0 (Nat.zero_le 0), List.replicate (0 + 0) oo ++ zz :: L, zz, []⟩
        = ⟨mc 8, L, zz, [zz]⟩ := by
      simp [TM.step, TM.halted, mulTM, mc, mPcK, TM.move]
    have e2 : (mulTM 0).step ⟨mc 8, L, zz, [zz]⟩ = ⟨mc 0, L, zz, [zz]⟩ := by
      simp [TM.step, TM.halted, mulTM, mc, TM.move]
    rw [show 0 + 0 + 2 = 1 + 1 by omega, TM.run_add, run_one, run_one, e1, e2]
    simp
  · obtain ⟨k, hk⟩ : ∃ k, c1 + P = k + 1 := ⟨c1 + P - 1, by omega⟩
    rw [hk]
    have hsplit : List.replicate (k + 1) oo ++ zz :: L
        = oo :: (List.replicate k oo ++ zz :: L) := by
      rw [List.replicate_succ, List.cons_append]
    have e1 : (mulTM c1).step
        ⟨mPcK c1 0 (Nat.zero_le c1), List.replicate (k + 1) oo ++ zz :: L, zz, []⟩
        = ⟨mc 8, List.replicate k oo ++ zz :: L, oo, [zz]⟩ := by
      rw [hsplit]
      simp [TM.step, TM.halted, mulTM, mc, mPcK, TM.move]
    have hw := run_walkLne (M := mulTM c1) (mc 8) (mc 0) zz
      (by simp [TM.halted, mc, mulTM]) (by simp [TM.halted, mc, mulTM])
      (fun g hg => mul_δJ_ne c1 hg) (mul_δJ_zz c1)
      (List.replicate k oo) L oo [zz] (by simp)
      (fun g hg => by rw [mem_replicate_oo hg]; decide)
    simp only [List.length_replicate] at hw
    rw [show k + 1 + 2 = 1 + (k + 2) by omega, TM.run_add, run_one, e1, hw,
      List.reverse_replicate]
    simp [List.replicate_succ', List.append_assoc]

/-- 回合后半：`mc 5` 冲压 `c₁` 个 `1`，回 `M`。共 `2P + 3c₁ + 4` 步。 -/
theorem mul_emit (c1 P : ℕ) (L : List (Option Bool)) :
    (mulTM c1).run (2 * P + 3 * c1 + 4)
      ⟨mc 5, L, zz, List.replicate P oo ++ [zz]⟩
    = ⟨mc 0, L, zz, List.replicate (P + c1) oo ++ [zz]⟩ := by
  have h1 := mul_wall c1 P L
  have h2 : (mulTM c1).run (2 * c1)
      ⟨mPcK c1 c1 (Nat.le_refl c1), List.replicate P oo ++ zz :: L, zz, []⟩
      = ⟨mPcK c1 0 (Nat.zero_le c1), List.replicate (c1 + P) oo ++ zz :: L, zz, []⟩ := by
    have hp := mul_push c1 c1 (Nat.le_refl c1) (List.replicate P oo ++ zz :: L)
    rw [hp, List.replicate_add, List.append_assoc]
  have h3 := mul_back c1 P L
  rw [show 2 * P + 3 * c1 + 4 = (P + 2) + (2 * c1 + (c1 + P + 2)) by omega,
    TM.run_add, TM.run_add, h1, h2, h3]
  rw [Nat.add_comm P c1]

/-! ### 3.3 整回合 + 全循环 -/

/-- 一回合：吞一个令牌 + 冲压 `c₁` 个 `1`。 -/
theorem mul_round (c1 m P : ℕ) (b : Option Bool) (rest : List (Option Bool)) (hb : b ≠ oo) :
    (mulTM c1).run (2 * (m + 1) + 2 * P + 3 * c1 + 9)
      ⟨mc 0, List.replicate (m + 1) oo ++ b :: rest, zz, List.replicate P oo ++ [zz]⟩
    = ⟨mc 0, List.replicate m oo ++ none :: b :: rest, zz,
        List.replicate (P + c1) oo ++ [zz]⟩ := by
  rw [show 2 * (m + 1) + 2 * P + 3 * c1 + 9 =
      (2 * (m + 1) + 5) + (2 * P + 3 * c1 + 4) by omega,
    TM.run_add, mul_head c1 m P b rest hb, mul_emit]

/-- 全部回合的步数（待吞数、积区长度）。 -/
def mulRounds (c1 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | (m + 1), P => (2 * (m + 1) + 2 * P + 3 * c1 + 9) + mulRounds c1 m (P + c1)

/-- 跑完全部回合：`1^n` 全变 `B`，积区 `c₁n` 个 `1`（头始终回 `M`）。 -/
theorem mul_run_all (c1 : ℕ) : ∀ (m P : ℕ) (b : Option Bool) (rest : List (Option Bool)),
    b ≠ oo →
    (mulTM c1).run (mulRounds c1 m P)
      ⟨mc 0, List.replicate m oo ++ b :: rest, zz, List.replicate P oo ++ [zz]⟩
    = ⟨mc 0, List.replicate m none ++ b :: rest, zz,
        List.replicate (P + c1 * m) oo ++ [zz]⟩
  | 0, P, b, rest, _ => by simp [mulRounds]
  | (m + 1), P, b, rest, hb => by
    rw [show mulRounds c1 (m + 1) P =
        (2 * (m + 1) + 2 * P + 3 * c1 + 9) + mulRounds c1 m (P + c1) from rfl,
      TM.run_add, mul_round c1 m P b rest hb,
      mul_run_all c1 m (P + c1) none (b :: rest) (by simp)]
    have hlft : List.replicate m none ++ none :: b :: rest
        = List.replicate (m + 1) none ++ b :: rest := by
      rw [List.replicate_succ, List.cons_append, cons_replicate_append]
    have hidx : (P + c1) + c1 * m = P + c1 * (m + 1) := by
      rw [Nat.mul_succ]; omega
    rw [hidx, hlft]

/-- prologue：从 `mid1`（头在 `M`、右侧空）两步入 `mc 0` 且造出右墙 `R`。 -/
theorem mul_prologue (c1 n : ℕ) :
    (mulTM c1).run 2 ⟨mc 10, List.replicate n oo ++ [zz], zz, []⟩
      = ⟨mc 0, List.replicate n oo ++ [zz], zz, [zz]⟩ := by
  have e1 : (mulTM c1).step ⟨mc 10, List.replicate n oo ++ [zz], zz, []⟩
      = ⟨mc 11, zz :: (List.replicate n oo ++ [zz]), none, []⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move]
  have e2 : (mulTM c1).step ⟨mc 11, zz :: (List.replicate n oo ++ [zz]), none, []⟩
      = ⟨mc 0, List.replicate n oo ++ [zz], zz, [zz]⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move]
  rw [show 2 = 1 + 1 by omega, TM.run_add, run_one, run_one, e1, e2]

/-- `mul` 的总步数：prologue 2 + 各回合 + 收手 4。 -/
def mulSteps (c1 n : ℕ) : ℕ := 2 + mulRounds c1 n 0 + 4

/-- 收手（`n = 0` 分支）：三步后状态 `mc 3`，左端仍是 `[zz]`。 -/
theorem mul_detect3_zero (c1 : ℕ) :
    (mulTM c1).run 3 ⟨mc 0, [zz], zz, List.replicate (c1 * 0) oo ++ [zz]⟩
      = ⟨mc 3, [zz], zz, List.replicate (c1 * 0) oo ++ [zz]⟩ := by
  have e1 : (mulTM c1).step ⟨mc 0, [zz], zz, List.replicate (c1 * 0) oo ++ [zz]⟩
      = ⟨mc 1, [], zz, zz :: (List.replicate (c1 * 0) oo ++ [zz])⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move]
  have e2 : (mulTM c1).step ⟨mc 1, [], zz, zz :: (List.replicate (c1 * 0) oo ++ [zz])⟩
      = ⟨mc 2, [], zz, zz :: (List.replicate (c1 * 0) oo ++ [zz])⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move]
  have e3 : (mulTM c1).step ⟨mc 2, [], zz, zz :: (List.replicate (c1 * 0) oo ++ [zz])⟩
      = ⟨mc 3, [zz], zz, List.replicate (c1 * 0) oo ++ [zz]⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move]
  rw [show 3 = 1 + 1 + 1 by omega, TM.run_add, TM.run_add, run_one, run_one, run_one, e1, e2, e3]

/-- 收手（`n = n'+1` 分支）：三步后状态 `mc 3`，左端全成 `B`。 -/
theorem mul_detect3_succ (c1 n' : ℕ) :
    (mulTM c1).run 3 ⟨mc 0, List.replicate (n' + 1) none ++ [zz], zz,
        List.replicate (c1 * (n' + 1)) oo ++ [zz]⟩
      = ⟨mc 3, List.replicate (n' + 1) none ++ [zz], zz,
          List.replicate (c1 * (n' + 1)) oo ++ [zz]⟩ := by
  have e1 : (mulTM c1).step ⟨mc 0, List.replicate (n' + 1) none ++ [zz], zz,
        List.replicate (c1 * (n' + 1)) oo ++ [zz]⟩
      = ⟨mc 1, List.replicate n' none ++ [zz], none,
          zz :: (List.replicate (c1 * (n' + 1)) oo ++ [zz])⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move, List.replicate_succ, List.cons_append]
  have e2 : (mulTM c1).step ⟨mc 1, List.replicate n' none ++ [zz], none,
      zz :: (List.replicate (c1 * (n' + 1)) oo ++ [zz])⟩
      = ⟨mc 2, List.replicate n' none ++ [zz], none,
          zz :: (List.replicate (c1 * (n' + 1)) oo ++ [zz])⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move]
  have e3 : (mulTM c1).step ⟨mc 2, List.replicate n' none ++ [zz], none,
      zz :: (List.replicate (c1 * (n' + 1)) oo ++ [zz])⟩
      = ⟨mc 3, List.replicate (n' + 1) none ++ [zz], zz,
          List.replicate (c1 * (n' + 1)) oo ++ [zz]⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move, List.cons_append, List.replicate_succ]
  rw [show 3 = 1 + 1 + 1 by omega, TM.run_add, TM.run_add, run_one, run_one, run_one, e1, e2, e3]

/-- 收手三步（不分 `n`）：`mc 0` 从 `M` 回看，认出左端无 `1`，两步后到 `mc 3`。 -/
theorem mul_run_detect (c1 n : ℕ) :
    (mulTM c1).run 3
      ⟨mc 0, List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩
    = ⟨mc 3, List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩ := by
  rcases n with _ | n'
  · simpa using mul_detect3_zero c1
  · simpa using mul_detect3_succ c1 n'

/-- 全部回合（入口已在 `mc 0`）。 -/
theorem mul_run_rounds (c1 n : ℕ) :
    (mulTM c1).run (mulRounds c1 n 0)
      ⟨mc 0, List.replicate n oo ++ [zz], zz, [zz]⟩
    = ⟨mc 0, List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩ := by
  simpa using mul_run_all c1 n 0 zz ([] : List (Option Bool)) (by simp)

/-- `mul` 全段：`⟨mc 10, 1^n ++ [zz], zz, []⟩` 精确 `mulSteps c1 n` 步进接受。 -/
theorem mul_run_final (c1 n : ℕ) :
    (mulTM c1).run (mulSteps c1 n)
      ⟨mc 10, List.replicate n oo ++ [zz], zz, []⟩
    = ⟨mc 7, List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩ := by
  have h3 : (mulTM c1).step
      ⟨mc 3, List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩
      = ⟨mc 7, List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩ := by
    simp [TM.step, TM.halted, mulTM, mc, TM.move]
  rw [show mulSteps c1 n = 2 + (mulRounds c1 n 0 + (3 + 1)) by
      simp only [mulSteps]; omega,
    TM.run_add, TM.run_add, TM.run_add, run_one, mul_prologue c1 n,
    mul_run_rounds c1 n, mul_run_detect c1 n, h3]

/-- **`mul` 的 `Station`**：`⟨1^n++[zz], zz, []⟩ ↦ ⟨B^n++[zz], zz, 1^{c₁n}++[zz]⟩`。 -/
theorem mulStation (c1 : ℕ) :
    Station (mulTM c1) (fun n => ⟨List.replicate n oo ++ [zz], zz, []⟩)
      (fun n => ⟨List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩)
      (fun n => mulSteps c1 n) where
  blank_none := rfl
  exit := by
    intro n
    refine ⟨List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz],
      ?_, rfl, 0, 0, by simp, by simp⟩
    have ho : ofTap (mulTM c1).start ⟨List.replicate n oo ++ [zz], zz, []⟩
        = ⟨mc 10, List.replicate n oo ++ [zz], zz, []⟩ := rfl
    have ha : (mulTM c1).accept = mc 7 := rfl
    rw [ho, ha]
    exact mul_run_final c1 n
  safe := by
    refine safe_of_not_halted_pred (M := mulTM c1)
      (In := fun n => ⟨List.replicate n oo ++ [zz], zz, []⟩) (p := fun n => mulSteps c1 n) ?_
    intro n
    show ¬ (mulTM c1).halted
      ((mulTM c1).run (mulSteps c1 n - 1)
        ⟨mc 10, List.replicate n oo ++ [zz], zz, []⟩)
    have hst : ((mulTM c1).run (mulSteps c1 n - 1)
        ⟨mc 10, List.replicate n oo ++ [zz], zz, []⟩).state = mc 3 := by
      rw [show mulSteps c1 n - 1 = 2 + (mulRounds c1 n 0 + 3) by
          simp only [mulSteps]; omega,
        TM.run_add, TM.run_add, mul_prologue c1 n, mul_run_rounds c1 n, mul_run_detect c1 n]
    have ha : (mulTM c1).accept = mc 7 := rfl
    have hr : (mulTM c1).reject = mc 9 := rfl
    rw [TM.halted, hst, ha, hr]
    simp [mc]

/-! ## 4. 站 `H` 第三段 `addTM c₀`

布局：`zz(L) | B^n | zz(M) | 1^p | zz(R)`（头在 `M`）。
`addTM c₀`：`B^n Z 1^p ↦ B^n Z 1^{p+c₀}`——在积区右端再冲 `c₀` 个 `1`，头回 `M`。
（`B = none` 就是空白格，所以左端那串 `B` 不影响后续 `PaddedTape`。）
状态：`Fin (c₀+1)` 是冲压计数器，`Fin 6` 是控制：
`0` 起手右移；`1` 右行扫 `1`；`2` 左行扫 `1` 回 `M`；`5` 落 `M`；`3` 接受；`4` 拒绝。 -/

abbrev MA (c0 : ℕ) : Type := Fin (c0 + 1) ⊕ Fin 6

/-- 冲压计数器状态（还剩 `k` 次）。 -/
def aPc {c0 : ℕ} (k : Fin (c0 + 1)) : MA c0 := Sum.inl k

/-- 控制状态。 -/
def ac {c0 : ℕ} (i : Fin 6) : MA c0 := Sum.inr i

def aPcK (c0 : ℕ) (k : ℕ) (hk : k ≤ c0) : MA c0 := Sum.inl ⟨k, by omega⟩

def addTM (c0 : ℕ) : TM (MA c0) (Option Bool) where
  start := ac 0
  accept := ac 3
  reject := ac 4
  blank := none
  inp := some
  δ := fun q g =>
    match q with
    | Sum.inl k =>
        if (k : ℕ) = 0 then (ac 2, zz, Dir.left)
        else if g = zz then (Sum.inl k, oo, Dir.right)
        else (Sum.inl ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩, zz, Dir.stay)
    | Sum.inr i =>
        if i = 0 then (ac 1, g, Dir.right)
        else if i = 1 then
          (if g = oo then (ac 1, oo, Dir.right)
           else (Sum.inl (⟨c0, by omega⟩ : Fin (c0 + 1)), g, Dir.stay))
        else if i = 2 then (if g = oo then (ac 2, oo, Dir.left) else (ac 5, g, Dir.stay))
        else if i = 5 then (ac 3, g, Dir.stay)
        else (q, g, Dir.stay)

theorem add_δ0 (c0 : ℕ) (g : Option Bool) :
    (addTM c0).δ (ac 0) g = (ac 1, g, Dir.right) := by
  simp [addTM, ac]

theorem add_δ1_oo (c0 : ℕ) : (addTM c0).δ (ac 1) oo = (ac 1, oo, Dir.right) := by
  simp [addTM, ac]

theorem add_δ1_ne (c0 : ℕ) {g : Option Bool} (hg : g ≠ oo) :
    (addTM c0).δ (ac 1) g = (aPcK c0 c0 (Nat.le_refl c0), g, Dir.stay) := by
  simp [addTM, ac, aPcK, hg]

theorem add_δ2_oo (c0 : ℕ) : (addTM c0).δ (ac 2) oo = (ac 2, oo, Dir.left) := by
  simp [addTM, ac]

theorem add_δ2_ne (c0 : ℕ) {g : Option Bool} (hg : g ≠ oo) :
    (addTM c0).δ (ac 2) g = (ac 5, g, Dir.stay) := by
  simp [addTM, ac, hg]

theorem add_δ5 (c0 : ℕ) (g : Option Bool) :
    (addTM c0).δ (ac 5) g = (ac 3, g, Dir.stay) := by
  simp [addTM, ac]

theorem add_δPush_zz {c0 k : ℕ} (hk0 : k ≠ 0) (hk : k < c0 + 1) :
    (addTM c0).δ (Sum.inl (⟨k, hk⟩ : Fin (c0 + 1))) zz =
      (Sum.inl (⟨k, hk⟩ : Fin (c0 + 1)), oo, Dir.right) := by
  simp [addTM, hk0]

theorem add_δPush_ne {c0 k : ℕ} (hk0 : k ≠ 0) (hk : k < c0 + 1) {g : Option Bool}
    (hg : g ≠ zz) :
    (addTM c0).δ (Sum.inl (⟨k, hk⟩ : Fin (c0 + 1))) g =
      (Sum.inl (⟨k - 1, by omega⟩ : Fin (c0 + 1)), zz, Dir.stay) := by
  simp [addTM, hk0, hg]

theorem add_δPush_zero {c0 : ℕ} (hk : 0 < c0 + 1) (g : Option Bool) :
    (addTM c0).δ (Sum.inl (⟨0, hk⟩ : Fin (c0 + 1))) g = (ac 2, zz, Dir.left) := by
  simp [addTM, ac]

/-! ### 4.1 右行到右墙 + 冲压 + 回程 -/

/-- 右行到右墙：`ac 0` 穿过积区 `1^p`，落在右墙 `zz` 上，进冲压计数器（`k = c₀`）。 -/
theorem a_wall (c0 p : ℕ) (L : List (Option Bool)) :
    (addTM c0).run (p + 2)
      ⟨ac 0, L, zz, List.replicate p oo ++ [zz]⟩
    = ⟨aPcK c0 c0 (Nat.le_refl c0), List.replicate p oo ++ zz :: L, zz, []⟩ := by
  rcases p with _ | p'
  · have e1 : (addTM c0).step ⟨ac 0, L, zz, List.replicate 0 oo ++ [zz]⟩
        = ⟨ac 1, zz :: L, zz, []⟩ := by
      simp [TM.step, TM.halted, addTM, ac, TM.move]
    have e2 : (addTM c0).step ⟨ac 1, zz :: L, zz, []⟩
        = ⟨aPcK c0 c0 (Nat.le_refl c0), zz :: L, zz, []⟩ := by
      simp [TM.step, TM.halted, addTM, ac, aPcK, TM.move, (by decide : zz ≠ oo)]
    rw [show 0 + 2 = 1 + 1 by omega, TM.run_add, run_one, run_one, e1, e2]
    simp
  · have e1 : (addTM c0).step ⟨ac 0, L, zz, List.replicate (p' + 1) oo ++ [zz]⟩
        = ⟨ac 1, zz :: L, oo, List.replicate p' oo ++ [zz]⟩ := by
      simp [TM.step, TM.halted, addTM, ac, TM.move, List.replicate_succ, List.cons_append]
    have e2 : (addTM c0).run (p' + 2)
        ⟨ac 1, zz :: L, oo, List.replicate p' oo ++ [zz]⟩
        = ⟨aPcK c0 c0 (Nat.le_refl c0), List.replicate (p' + 1) oo ++ zz :: L, zz, []⟩ := by
      have hw := run_walkR (M := addTM c0) (ac 1) (aPcK c0 c0 (Nat.le_refl c0)) oo
        (by simp [TM.halted, ac, addTM]) (by simp [TM.halted, ac, addTM])
        (add_δ1_oo c0) (fun g hg => add_δ1_ne c0 hg) p' (zz :: L) zz [] (by simp)
      rw [hw]
    rw [show p' + 1 + 2 = 1 + (p' + 2) by omega, TM.run_add, run_one, e1, e2]

/-- 冲压循环：`2k` 步把 `R` 右推 `k` 格。 -/
theorem a_push (c0 : ℕ) : ∀ (k : ℕ) (hk : k ≤ c0) (L : List (Option Bool)),
    (addTM c0).run (2 * k) ⟨aPcK c0 k hk, L, zz, []⟩
      = ⟨aPcK c0 0 (Nat.zero_le c0), List.replicate k oo ++ L, zz, []⟩
  | 0, _, L => rfl
  | (k + 1), hk, L => by
    have h1 : (addTM c0).step ⟨aPcK c0 (k + 1) hk, L, zz, []⟩
        = ⟨aPcK c0 (k + 1) hk, oo :: L, none, []⟩ := by
      simp [TM.step, TM.halted, addTM, ac, aPcK, TM.move, Nat.succ_ne_zero, Nat.add_one_sub_one]
    have h2 : (addTM c0).step ⟨aPcK c0 (k + 1) hk, oo :: L, none, []⟩
        = ⟨aPcK c0 k (by omega), oo :: L, zz, []⟩ := by
      simp [TM.step, TM.halted, addTM, ac, aPcK, TM.move, Nat.succ_ne_zero]
    have h1' : (addTM c0).run 1 ⟨aPcK c0 (k + 1) hk, L, zz, []⟩
        = ⟨aPcK c0 (k + 1) hk, oo :: L, none, []⟩ := by
      rw [run_one]; exact h1
    have hstep : (addTM c0).run 2 ⟨aPcK c0 (k + 1) hk, L, zz, []⟩
        = ⟨aPcK c0 k (by omega), oo :: L, zz, []⟩ := by
      rw [show 2 = 1 + 1 by omega, TM.run_add, h1', run_one, h2]
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, TM.run_add, hstep, a_push c0 k (by omega),
      List.replicate_succ, List.cons_append, cons_replicate_append]

/-- 回程：冲压完回 `M`（途中跨过 `k = c₀ + p` 个 `1`），落 `ac 5` 再一步接受。 -/
theorem a_back (c0 k : ℕ) (L : List (Option Bool)) :
    (addTM c0).run (k + 3)
      ⟨aPcK c0 0 (Nat.zero_le c0), List.replicate k oo ++ zz :: L, zz, []⟩
    = ⟨ac 3, L, zz, List.replicate k oo ++ [zz]⟩ := by
  rcases k with _ | k'
  · have e1 : (addTM c0).step
        ⟨aPcK c0 0 (Nat.zero_le c0), List.replicate 0 oo ++ zz :: L, zz, []⟩
        = ⟨ac 2, L, zz, [zz]⟩ := by
      simp [TM.step, TM.halted, addTM, ac, aPcK, TM.move]
    have e2 : (addTM c0).step ⟨ac 2, L, zz, [zz]⟩ = ⟨ac 5, L, zz, [zz]⟩ := by
      simp [TM.step, TM.halted, addTM, ac, TM.move, (by decide : zz ≠ oo)]
    have e3 : (addTM c0).step ⟨ac 5, L, zz, [zz]⟩ = ⟨ac 3, L, zz, [zz]⟩ := by
      simp [TM.step, TM.halted, addTM, ac, TM.move]
    rw [show 0 + 3 = 1 + 1 + 1 by omega, TM.run_add, TM.run_add, run_one, run_one, run_one,
      e1, e2, e3]
    simp
  · have hsplit : List.replicate (k' + 1) oo ++ zz :: L
        = oo :: (List.replicate k' oo ++ zz :: L) := by
      rw [List.replicate_succ, List.cons_append]
    have e1 : (addTM c0).step
        ⟨aPcK c0 0 (Nat.zero_le c0), List.replicate (k' + 1) oo ++ zz :: L, zz, []⟩
        = ⟨ac 2, List.replicate k' oo ++ zz :: L, oo, [zz]⟩ := by
      rw [hsplit]
      simp [TM.step, TM.halted, addTM, ac, aPcK, TM.move]
    have hw := run_walkL (M := addTM c0) (ac 2) (ac 5) oo
      (by simp [TM.halted, ac, addTM]) (by simp [TM.halted, ac, addTM])
      (add_δ2_oo c0) (fun g hg => add_δ2_ne c0 hg) k' L zz [zz] (by decide)
    have e2 : (addTM c0).step ⟨ac 5, L, zz, List.replicate (k' + 1) oo ++ [zz]⟩
        = ⟨ac 3, L, zz, List.replicate (k' + 1) oo ++ [zz]⟩ := by
      simp [TM.step, TM.halted, addTM, ac, TM.move]
    rw [show k' + 1 + 3 = 1 + ((k' + 2) + 1) by omega, TM.run_add, TM.run_add, run_one,
      run_one, e1, hw, e2]

/-- 回程的前 `k + 2` 步：已经落 `ac 5`（就是最后一步接受之前）。 -/
theorem a_back_pred (c0 k : ℕ) (L : List (Option Bool)) :
    ((addTM c0).run (k + 2)
      ⟨aPcK c0 0 (Nat.zero_le c0), List.replicate k oo ++ zz :: L, zz, []⟩).state = ac 5 := by
  rcases k with _ | k'
  · have e1 : (addTM c0).step
        ⟨aPcK c0 0 (Nat.zero_le c0), List.replicate 0 oo ++ zz :: L, zz, []⟩
        = ⟨ac 2, L, zz, [zz]⟩ := by
      simp [TM.step, TM.halted, addTM, ac, aPcK, TM.move]
    have e2 : (addTM c0).step ⟨ac 2, L, zz, [zz]⟩ = ⟨ac 5, L, zz, [zz]⟩ := by
      simp [TM.step, TM.halted, addTM, ac, TM.move, (by decide : zz ≠ oo)]
    rw [show 0 + 2 = 1 + 1 by omega, TM.run_add, run_one, run_one, e1, e2]
  · have hsplit : List.replicate (k' + 1) oo ++ zz :: L
        = oo :: (List.replicate k' oo ++ zz :: L) := by
      rw [List.replicate_succ, List.cons_append]
    have e1 : (addTM c0).step
        ⟨aPcK c0 0 (Nat.zero_le c0), List.replicate (k' + 1) oo ++ zz :: L, zz, []⟩
        = ⟨ac 2, List.replicate k' oo ++ zz :: L, oo, [zz]⟩ := by
      rw [hsplit]
      simp [TM.step, TM.halted, addTM, ac, aPcK, TM.move]
    have hw := run_walkL (M := addTM c0) (ac 2) (ac 5) oo
      (by simp [TM.halted, ac, addTM]) (by simp [TM.halted, ac, addTM])
      (add_δ2_oo c0) (fun g hg => add_δ2_ne c0 hg) k' L zz [zz] (by decide)
    rw [show k' + 1 + 2 = 1 + (k' + 2) by omega, TM.run_add, run_one, e1, hw]

/-- `add` 全段：`2p + 3c₀ + 5` 步把积区从 `1^p` 冲到 `1^{p+c₀}`，头回 `M` 并接受。 -/
theorem add_run (c0 p : ℕ) (L : List (Option Bool)) :
    (addTM c0).run (2 * p + 3 * c0 + 5)
      ⟨ac 0, L, zz, List.replicate p oo ++ [zz]⟩
    = ⟨ac 3, L, zz, List.replicate (p + c0) oo ++ [zz]⟩ := by
  have h1 := a_wall c0 p L
  have h2 : (addTM c0).run (2 * c0)
      ⟨aPcK c0 c0 (Nat.le_refl c0), List.replicate p oo ++ zz :: L, zz, []⟩
      = ⟨aPcK c0 0 (Nat.zero_le c0), List.replicate (c0 + p) oo ++ zz :: L, zz, []⟩ := by
    rw [a_push c0 c0 (Nat.le_refl c0) (List.replicate p oo ++ zz :: L),
      ← List.append_assoc, ← List.replicate_add]
  have h3 := a_back c0 (c0 + p) L
  rw [show 2 * p + 3 * c0 + 5 = (p + 2) + (2 * c0 + (c0 + p + 3)) by omega,
    TM.run_add, TM.run_add, h1, h2, h3]
  rw [Nat.add_comm p c0]

/-- 接受前一步（倒数第二步）的状态是 `ac 5`。 -/
theorem add_pred (c0 p : ℕ) (L : List (Option Bool)) :
    ((addTM c0).run (2 * p + 3 * c0 + 4)
      ⟨ac 0, L, zz, List.replicate p oo ++ [zz]⟩).state = ac 5 := by
  have h1 := a_wall c0 p L
  have h2 : (addTM c0).run (2 * c0)
      ⟨aPcK c0 c0 (Nat.le_refl c0), List.replicate p oo ++ zz :: L, zz, []⟩
      = ⟨aPcK c0 0 (Nat.zero_le c0), List.replicate (c0 + p) oo ++ zz :: L, zz, []⟩ := by
    rw [a_push c0 c0 (Nat.le_refl c0) (List.replicate p oo ++ zz :: L),
      ← List.append_assoc, ← List.replicate_add]
  have h3 := a_back_pred c0 (c0 + p) L
  rw [show 2 * p + 3 * c0 + 4 = (p + 2) + (2 * c0 + (c0 + p + 2)) by omega,
    TM.run_add, TM.run_add, h1, h2, h3]

/-- **`add` 的 `Station`**：`⟨B^n ++ [zz], zz, 1^{c₁n} ++ [zz]⟩ ↦ ⟨B^n ++ [zz], zz, 1^{c₀+c₁n} ++ [zz]⟩`。 -/
theorem addStation (c0 c1 : ℕ) :
    Station (addTM c0)
      (fun n => ⟨List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩)
      (fun n => ⟨List.replicate n none ++ [zz], zz, List.replicate (c0 + c1 * n) oo ++ [zz]⟩)
      (fun n => 2 * (c1 * n) + 3 * c0 + 5) where
  blank_none := rfl
  exit := by
    intro n
    refine ⟨List.replicate n none ++ [zz], zz, List.replicate (c0 + c1 * n) oo ++ [zz],
      ?_, rfl, 0, 0, by simp, by simp⟩
    simpa [ofTap, addTM, Nat.add_comm (c1 * n) c0] using
      add_run c0 (c1 * n) (List.replicate n none ++ [zz])
  safe := by
    refine safe_of_not_halted_pred (M := addTM c0)
      (In := fun n => ⟨List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩)
      (p := fun n => 2 * (c1 * n) + 3 * c0 + 5) ?_
    intro n
    show ¬ (addTM c0).halted
      ((addTM c0).run (2 * (c1 * n) + 3 * c0 + 5 - 1)
        ⟨ac 0, List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩)
    have hst : ((addTM c0).run (2 * (c1 * n) + 3 * c0 + 5 - 1)
        ⟨ac 0, List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩).state
        = ac 5 := by
      rw [show 2 * (c1 * n) + 3 * c0 + 5 - 1 = 2 * (c1 * n) + 3 * c0 + 4 by omega]
      exact add_pred c0 (c1 * n) (List.replicate n none ++ [zz])
    rw [TM.halted, hst]
    simp [addTM, ac]

/-! ## 4.5 收尾段 `cleanTM`：`B^n Z 1^k Z ↦ ⟨B^{n+1}, Z, 1^k ␣⟩`

`hStation` 的出口左边还留着「令牌残迹 `B^n` + 左墙 `Z`」、右边留着右墙 `Z`；
而 `polyEntry coeffs n = oneEntry (polyEval coeffs n)` 要的是「左带全空、右带 `1^k` 接空白」。
左带 `B^n` 本来全是空白，只需把**最左那堵墙**擦成空白（`PaddedTape` 允许远端空白）；
右带只需把右墙擦成空白（正好成为 `oneEntry` 的收尾空白）。积区的 `1` 一个都不搬。

两趟「出门—擦墙—回家」，每趟都靠「扫到下一个 `Z` 就停」认路（墙擦掉后中墙是唯一的 `Z`）：

| 相位 | 状态 | 动作 | 步数 |
|---|---|---|---|
| 左出 | `0` | 左移一格离开中墙 | 1 |
| 左扫 | `1` | 左行 while `≠ Z`，落左墙，转 `2` | `n + 1` |
| 擦左墙 | `2` | 写 `none`、右移 | 1 |
| 回中 | `3` | 右行 while `≠ Z`（全是空白），落中墙，转 `4` | `n + 1` |
| 右出 | `4` | 右移一格离开中墙 | 1 |
| 右扫 | `5` | 右行 while `≠ Z`，落右墙，转 `6` | `k + 1` |
| 擦右墙 | `6` | 写 `none`、左移 | 1 |
| 回中 | `7` | 左行 while `≠ Z`（全是 `1`/空白），落中墙，转 `8` | `k + 1` |

合计 `(2n + 4) + (2k + 4)`（`k = c₀ + c₁n`）。`8` 接受、`9` 拒绝。 -/

/-- 单带「左移 `pre.length + 1` 步」：左带 `pre`（近邻优先、全是非 `Z`）之后是 `Z`，
头落 `Z` 上（状态不变）。这是 `run_walkLne` 去掉最后那个 `hZ` 步的版本。 -/
theorem walkL_plain {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)} (q : Q) (Z : Option Bool)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject)
    (hS : ∀ g, g ≠ Z → M.δ q g = (q, g, Dir.left)) :
    ∀ (pre : List (Option Bool)) (L' : List (Option Bool)) (h : Option Bool) (R : List (Option Bool)),
      h ≠ Z → (∀ g ∈ pre, g ≠ Z) →
      M.run (pre.length + 1) ⟨q, pre ++ Z :: L', h, R⟩
        = ⟨q, L', Z, pre.reverse ++ (h :: R)⟩ := by
  intro pre
  induction pre with
  | nil =>
    intro L' h R hh _
    have h1 : M.step ⟨q, Z :: L', h, R⟩ = ⟨q, L', Z, h :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hS h hh, TM.move]
    rw [show ([] : List (Option Bool)).length + 1 = 1 by simp, List.nil_append, List.reverse_nil,
      run_one, h1]
    simp
  | cons a pre ih =>
    intro L' h R hh hpre
    obtain ⟨ha, hpre'⟩ := List.forall_mem_cons.mp hpre
    have h1 : M.step ⟨q, a :: (pre ++ Z :: L'), h, R⟩ = ⟨q, pre ++ Z :: L', a, h :: R⟩ := by
      simp [TM.step, TM.halted, hacc, hrej, hS h hh, TM.move]
    rw [show (a :: pre).length + 1 = 1 + (pre.length + 1) by
        simp [List.length_cons]; omega,
      List.cons_append, TM.run_add, run_one, h1]
    rw [ih L' a (h :: R) ha hpre']
    simp

/-- `clean` 机器（`Fin 10`）：两趟「出门—擦墙—回家」，把中墙两侧的墙擦成空白。 -/
def cleanTM : TM (Fin 10) (Option Bool) where
  start := 0
  accept := 8
  reject := 9
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then (1, g, Dir.left)
    else if q = 1 then (if g = zz then (2, zz, Dir.stay) else (1, g, Dir.left))
    else if q = 2 then (3, none, Dir.right)
    else if q = 3 then (if g = zz then (4, zz, Dir.stay) else (3, g, Dir.right))
    else if q = 4 then (5, g, Dir.right)
    else if q = 5 then (if g = zz then (6, zz, Dir.stay) else (5, g, Dir.right))
    else if q = 6 then (7, none, Dir.left)
    else if q = 7 then (if g = zz then (8, zz, Dir.stay) else (7, g, Dir.left))
    else (q, g, Dir.stay)

theorem clean_δ0 (g : Option Bool) : cleanTM.δ 0 g = (1, g, Dir.left) := by simp [cleanTM]

theorem clean_δ1_walk {g : Option Bool} (hg : g ≠ zz) :
    cleanTM.δ 1 g = (1, g, Dir.left) := by simp [cleanTM, hg]

theorem clean_δ1_zz : cleanTM.δ 1 zz = (2, zz, Dir.stay) := by simp [cleanTM]

theorem clean_δ2 (g : Option Bool) : cleanTM.δ 2 g = (3, none, Dir.right) := by simp [cleanTM]

theorem clean_δ3_walk {g : Option Bool} (hg : g ≠ zz) :
    cleanTM.δ 3 g = (3, g, Dir.right) := by simp [cleanTM, hg]

theorem clean_δ3_zz : cleanTM.δ 3 zz = (4, zz, Dir.stay) := by simp [cleanTM]

theorem clean_δ4 (g : Option Bool) : cleanTM.δ 4 g = (5, g, Dir.right) := by simp [cleanTM]

theorem clean_δ5_walk {g : Option Bool} (hg : g ≠ zz) :
    cleanTM.δ 5 g = (5, g, Dir.right) := by simp [cleanTM, hg]

theorem clean_δ5_zz : cleanTM.δ 5 zz = (6, zz, Dir.stay) := by simp [cleanTM]

theorem clean_δ6 (g : Option Bool) : cleanTM.δ 6 g = (7, none, Dir.left) := by simp [cleanTM]

theorem clean_δ7_walk {g : Option Bool} (hg : g ≠ zz) :
    cleanTM.δ 7 g = (7, g, Dir.left) := by simp [cleanTM, hg]

theorem clean_δ7_zz : cleanTM.δ 7 zz = (8, zz, Dir.stay) := by simp [cleanTM]

/-- 左趟：`⟨Z(w)...Z(head), zz, R⟩ ↦ ⟨B^{n+1}, Z(head), R⟩`（左墙已擦、头回到中墙，状态 `4`）。`2n + 4` 步。 -/
theorem clean_left (R : List (Option Bool)) (n : ℕ) :
    cleanTM.run (2 * n + 4) ⟨0, List.replicate n none ++ [zz], zz, R⟩
      = ⟨4, List.replicate (n + 1) none, zz, R⟩ := by
  rcases n with _ | n'
  · simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    show cleanTM.step (cleanTM.step (cleanTM.step (cleanTM.step ⟨0, [zz], zz, R⟩)))
      = ⟨4, List.replicate 1 none, zz, R⟩
    simp [TM.step, TM.halted, cleanTM, TM.move]
  · have h1 : cleanTM.step ⟨0, List.replicate (n' + 1) none ++ [zz], zz, R⟩
        = ⟨1, List.replicate n' none ++ [zz], none, zz :: R⟩ := by
      simp [TM.step, TM.halted, cleanTM, TM.move, List.replicate_succ]
    have hw : cleanTM.run (n' + 2) ⟨1, List.replicate n' none ++ [zz], none, zz :: R⟩
        = ⟨2, [], zz, List.replicate n' none ++ (none :: zz :: R)⟩ := by
      simpa [List.length_replicate, List.reverse_replicate] using
        (run_walkLne (M := cleanTM) 1 2 zz (by decide) (by decide)
          (fun g hg => clean_δ1_walk hg) (by rw [clean_δ1_zz])
          (List.replicate n' none) [] none (zz :: R) (by decide) (by simp))
    have h2 : cleanTM.step ⟨2, [], zz, List.replicate n' none ++ (none :: zz :: R)⟩
        = ⟨3, [none], none, List.replicate n' none ++ (zz :: R)⟩ := by
      rw [cons_replicate_append]
      simp [TM.step, TM.halted, cleanTM, TM.move]
    have hw2 : cleanTM.run (n' + 2) ⟨3, [none], none, List.replicate n' none ++ (zz :: R)⟩
        = ⟨4, List.replicate (n' + 1 + 1) none, zz, R⟩ := by
      have := run_walkRne (M := cleanTM) 3 4 zz (by decide) (by decide)
        (fun g hg => clean_δ3_walk hg) (by rw [clean_δ3_zz])
        (List.replicate n' none) [none] none R (by decide) (by simp)
      simpa [List.length_replicate, List.reverse_replicate, List.replicate_add] using this
    have hA : cleanTM.run 1 ⟨0, List.replicate (n' + 1) none ++ [zz], zz, R⟩
        = ⟨1, List.replicate n' none ++ [zz], none, zz :: R⟩ := by
      rw [run_one]; exact h1
    have hC : cleanTM.run 1 ⟨2, [], zz, List.replicate n' none ++ (none :: zz :: R)⟩
        = ⟨3, [none], none, List.replicate n' none ++ (zz :: R)⟩ := by
      rw [run_one]; exact h2
    rw [show 2 * (n' + 1) + 4 = 1 + (n' + 2 + (1 + (n' + 2))) by omega]
    rw [TM.run_add, hA, TM.run_add, hw, TM.run_add, hC, hw2]

/-- 右趟的前 `2k + 3` 步：擦掉右墙、头回到中墙（状态 `7`，还没接受）。 -/
theorem clean_right_pre (Lb : List (Option Bool)) (k : ℕ) :
    cleanTM.run (2 * k + 3) ⟨4, Lb, zz, List.replicate k oo ++ [zz]⟩
      = ⟨7, Lb, zz, List.replicate k oo ++ [none]⟩ := by
  rcases k with _ | k'
  · simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    show cleanTM.step (cleanTM.step (cleanTM.step ⟨4, Lb, zz, [zz]⟩))
      = ⟨7, Lb, zz, [none]⟩
    simp [TM.step, TM.halted, cleanTM, TM.move]
  · have h1 : cleanTM.step ⟨4, Lb, zz, List.replicate (k' + 1) oo ++ [zz]⟩
        = ⟨5, zz :: Lb, oo, List.replicate k' oo ++ [zz]⟩ := by
      simp [TM.step, TM.halted, cleanTM, TM.move, List.replicate_succ]
    have hw : cleanTM.run (k' + 2) ⟨5, zz :: Lb, oo, List.replicate k' oo ++ [zz]⟩
        = ⟨6, List.replicate k' oo ++ (oo :: (zz :: Lb)), zz, []⟩ := by
      simpa [List.length_replicate, List.reverse_replicate] using
        (run_walkRne (M := cleanTM) 5 6 zz (by decide) (by decide)
          (fun g hg => clean_δ5_walk hg) (by rw [clean_δ5_zz])
          (List.replicate k' oo) (zz :: Lb) oo [] (by decide) (by simp))
    have h2 : cleanTM.step ⟨6, List.replicate k' oo ++ (oo :: (zz :: Lb)), zz, []⟩
        = ⟨7, List.replicate k' oo ++ (zz :: Lb), oo, [none]⟩ := by
      rw [cons_replicate_append]
      simp [TM.step, TM.halted, cleanTM, TM.move]
    have hw2 : cleanTM.run (k' + 1) ⟨7, List.replicate k' oo ++ (zz :: Lb), oo, [none]⟩
        = ⟨7, Lb, zz, List.replicate (k' + 1) oo ++ [none]⟩ := by
      have := walkL_plain (M := cleanTM) 7 zz (by decide) (by decide)
        (fun g hg => clean_δ7_walk hg) (List.replicate k' oo) Lb oo [none] (by decide) (by simp)
      simpa [List.replicate_add] using this
    have hA : cleanTM.run 1 ⟨4, Lb, zz, List.replicate (k' + 1) oo ++ [zz]⟩
        = ⟨5, zz :: Lb, oo, List.replicate k' oo ++ [zz]⟩ := by
      rw [run_one]; exact h1
    have hC : cleanTM.run 1 ⟨6, List.replicate k' oo ++ (oo :: (zz :: Lb)), zz, []⟩
        = ⟨7, List.replicate k' oo ++ (zz :: Lb), oo, [none]⟩ := by
      rw [run_one]; exact h2
    rw [show 2 * (k' + 1) + 3 = 1 + (k' + 2 + (1 + (k' + 1))) by omega]
    rw [TM.run_add, hA, TM.run_add, hw, TM.run_add, hC, hw2]

/-- 右趟整段（`2k + 4`）：擦右墙、回中墙后接受。 -/
theorem clean_right (Lb : List (Option Bool)) (k : ℕ) :
    cleanTM.run (2 * k + 4) ⟨4, Lb, zz, List.replicate k oo ++ [zz]⟩
      = ⟨8, Lb, zz, List.replicate k oo ++ [none]⟩ := by
  have hlast : cleanTM.step ⟨7, Lb, zz, List.replicate k oo ++ [none]⟩
      = ⟨8, Lb, zz, List.replicate k oo ++ [none]⟩ := by
    simp [TM.step, TM.halted, cleanTM, TM.move]
  rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, TM.run_add, clean_right_pre Lb k, run_one,
    hlast]

/-- 整段 `2n + 4 + (2k + 4)` 步：`B^n Z 1^k Z ↦ ⟨B^{n+1}, Z, 1^k ␣⟩`（左带全空白）。 -/
theorem cleanTM_run (n k : ℕ) :
    cleanTM.run (2 * n + 4 + (2 * k + 4))
      ⟨0, List.replicate n none ++ [zz], zz, List.replicate k oo ++ [zz]⟩
      = ⟨8, List.replicate (n + 1) none, zz, List.replicate k oo ++ [none]⟩ := by
  rw [TM.run_add, clean_left (List.replicate k oo ++ [zz]) n,
    clean_right (List.replicate (n + 1) none) k]

/-- `polyEval [c₀, c₁] n = c₀ + c₁n`（`foldr` 展开）。 -/
theorem polyEval_pair (c0 c1 n : ℕ) : polyEval [c0, c1] n = c0 + c1 * n := by
  show (0 * n + c1) * n + c0 = c0 + c1 * n
  simp only [Nat.zero_mul, Nat.zero_add]
  omega

/-- **`clean` 的 `Station`**：`B^n Z 1^k Z ↦ oneEntry k`，`2n + 4 + (2k + 4)` 步（`k = c₀ + c₁n`）。 -/
theorem cleanStation (c0 c1 : ℕ) :
    Station cleanTM
      (fun n => ⟨List.replicate n none ++ [zz], zz,
        List.replicate (c0 + c1 * n) oo ++ [zz]⟩)
      (fun n => oneEntry (polyEval [c0, c1] n))
      (fun n => 2 * n + 4 + (2 * (c0 + c1 * n) + 4)) where
  blank_none := rfl
  exit := by
    intro n
    refine ⟨none :: List.replicate n none, zz,
      List.replicate (c0 + c1 * n) oo ++ [none], ?_, ?_⟩
    · show cleanTM.run (2 * n + 4 + (2 * (c0 + c1 * n) + 4))
        (ofTap cleanTM.start (⟨List.replicate n none ++ [zz], zz,
          List.replicate (c0 + c1 * n) oo ++ [zz]⟩ : Triple))
        = ⟨cleanTM.accept, none :: List.replicate n none, zz,
          List.replicate (c0 + c1 * n) oo ++ [none]⟩
      simpa [ofTap, cleanTM, List.replicate_succ] using cleanTM_run n (c0 + c1 * n)
    · rw [show polyEval [c0, c1] n = c0 + c1 * n from polyEval_pair c0 c1 n]
      refine ⟨rfl, n + 1, 0, ?_, ?_⟩
      · show none :: List.replicate n none = [] ++ List.replicate (n + 1) none
        rw [List.nil_append, List.replicate_succ]
      · show List.replicate (c0 + c1 * n) oo ++ [none]
          = (List.replicate (c0 + c1 * n) oo ++ [none]) ++ []
        simp
  safe := by
    refine safe_of_not_halted_pred (M := cleanTM)
      (In := fun n => ⟨List.replicate n none ++ [zz], zz,
        List.replicate (c0 + c1 * n) oo ++ [zz]⟩)
      (p := fun n => 2 * n + 4 + (2 * (c0 + c1 * n) + 4)) ?_
    intro n
    rw [show 2 * n + 4 + (2 * (c0 + c1 * n) + 4) - 1
        = 2 * n + 4 + (2 * (c0 + c1 * n) + 3) by omega]
    have hcfg : cleanTM.run (2 * n + 4 + (2 * (c0 + c1 * n) + 3))
        ⟨0, List.replicate n none ++ [zz], zz, List.replicate (c0 + c1 * n) oo ++ [zz]⟩
        = ⟨7, List.replicate (n + 1) none, zz,
          List.replicate (c0 + c1 * n) oo ++ [none]⟩ := by
      rw [TM.run_add, clean_left (List.replicate (c0 + c1 * n) oo ++ [zz]) n,
        clean_right_pre (List.replicate (n + 1) none) (c0 + c1 * n)]
    have hst : (cleanTM.run (2 * n + 4 + (2 * (c0 + c1 * n) + 3))
        (ofTap cleanTM.start (⟨List.replicate n none ++ [zz], zz,
          List.replicate (c0 + c1 * n) oo ++ [zz]⟩ : Triple))).state = 7 := by
      simpa [ofTap, cleanTM] using congrArg Cfg.state hcfg
    rw [TM.halted, hst]
    decide

/-! ## 5. 串成 `hTM`：`mulTM c₁ ▸ addTM c₀`（系数 `[c₀, c₁]`） -/

/-- 系数族 `[c₀, c₁]` 的机器：先 `mul` 把 `1^n` 变成积区 `1^{c₁n}`，再 `add` 补上常数项 `c₀`。 -/
def hTM (c0 c1 : ℕ) : TM (MQ c1 ⊕ MA c0) (Option Bool) := (mulTM c1).seq (addTM c0)

/-- `hTM` 的状态数（两段之和）。 -/
def KH (c0 c1 : ℕ) : ℕ := (c1 + 13) + (c0 + 7)

/-- `hTM` 步数：`mul` 段 + 交接 1 步 + `add` 段。 -/
def hSteps (c0 c1 n : ℕ) : ℕ := mulSteps c1 n + 1 + (2 * (c1 * n) + 3 * c0 + 5)

/-- **`hTM` 的 `Station`**：`⟨1^n++[zz], zz, []⟩ ↦ ⟨B^n++[zz], zz, 1^{c₀+c₁n}++[zz]⟩`。 -/
theorem hStation (c0 c1 : ℕ) :
    Station (hTM c0 c1)
      (fun n => ⟨List.replicate n oo ++ [zz], zz, []⟩)
      (fun n => ⟨List.replicate n none ++ [zz], zz, List.replicate (c0 + c1 * n) oo ++ [zz]⟩)
      (fun n => hSteps c0 c1 n) :=
  (mulStation c1).comp (addStation c0 c1)

/-- **`hTM` 的精确最终格局**（不止 `∃`）：`hSteps` 步后状态是后半段的接受态、
带子正好是 `B^n Z 1^{c₀+c₁n} Z`（`mul` 段的精确出口 + `add_run` 的精确出口）。

走 `TM.seq_run_append_cfg_free`：前半 `mul` 在 `mulSteps` 步内不停机（`mulStation.safe`）、
第 `mulSteps` 步到 `mc 7`（`mul_run_final`），交接后 `add` 的入口就是它 `Station` 的 `In`
（无空白加宽），于是 `addStation.safe` 直接可用。 -/
theorem hTM_run_exact (c0 c1 n : ℕ) :
    (hTM c0 c1).run (hSteps c0 c1 n)
      (ofTap (hTM c0 c1).start ⟨List.replicate n oo ++ [zz], zz, []⟩)
      = ⟨(hTM c0 c1).accept, List.replicate n none ++ [zz], zz,
          List.replicate (c0 + c1 * n) oo ++ [zz]⟩ := by
  have hmid : (mulTM c1).run (mulSteps c1 n)
      ⟨(mulTM c1).start, List.replicate n oo ++ [zz], zz, []⟩
      = ⟨(mulTM c1).accept, List.replicate n none ++ [zz], zz,
          List.replicate (c1 * n) oo ++ [zz]⟩ := mul_run_final c1 n
  have hMsafe : ∀ j < mulSteps c1 n,
      ¬ (mulTM c1).halted
        ((mulTM c1).run j ⟨(mulTM c1).start, List.replicate n oo ++ [zz], zz, []⟩) := by
    intro j hj
    obtain ⟨h1, h2⟩ := (mulStation c1).safe n j hj
    exact fun h => h.elim h1 h2
  have hadd : (addTM c0).run (2 * (c1 * n) + 3 * c0 + 5)
      ⟨(addTM c0).start, List.replicate n none ++ [zz], zz,
        List.replicate (c1 * n) oo ++ [zz]⟩
      = ⟨(addTM c0).accept, List.replicate n none ++ [zz], zz,
          List.replicate (c1 * n + c0) oo ++ [zz]⟩ :=
    add_run c0 (c1 * n) (List.replicate n none ++ [zz])
  show (hTM c0 c1).run (mulSteps c1 n + 1 + (2 * (c1 * n) + 3 * c0 + 5))
      ⟨Sum.inl (mulTM c1).start, List.replicate n oo ++ [zz], zz, []⟩
      = ⟨Sum.inr (addTM c0).accept, List.replicate n none ++ [zz], zz,
          List.replicate (c0 + c1 * n) oo ++ [zz]⟩
  have hseq := TM.seq_run_append_cfg_free (M := mulTM c1) (N := addTM c0) rfl
    ⟨(mulTM c1).start, List.replicate n oo ++ [zz], zz, []⟩ (mulSteps c1 n)
    (2 * (c1 * n) + 3 * c0 + 5) hMsafe (congrArg Cfg.state hmid)
  rw [hmid] at hseq
  rw [show (hTM c0 c1).run (mulSteps c1 n + 1 + (2 * (c1 * n) + 3 * c0 + 5))
      ⟨Sum.inl (mulTM c1).start, List.replicate n oo ++ [zz], zz, []⟩
      = ⟨Sum.inr ((addTM c0).run (2 * (c1 * n) + 3 * c0 + 5)
            ⟨(addTM c0).start, List.replicate n none ++ [zz], zz,
              List.replicate (c1 * n) oo ++ [zz]⟩).state,
          ((addTM c0).run (2 * (c1 * n) + 3 * c0 + 5)
            ⟨(addTM c0).start, List.replicate n none ++ [zz], zz,
              List.replicate (c1 * n) oo ++ [zz]⟩).left,
          ((addTM c0).run (2 * (c1 * n) + 3 * c0 + 5)
            ⟨(addTM c0).start, List.replicate n none ++ [zz], zz,
              List.replicate (c1 * n) oo ++ [zz]⟩).head,
          ((addTM c0).run (2 * (c1 * n) + 3 * c0 + 5)
            ⟨(addTM c0).start, List.replicate n none ++ [zz], zz,
              List.replicate (c1 * n) oo ++ [zz]⟩).right⟩ from hseq]
  rw [hadd]
  simp only [Nat.add_comm (c1 * n) c0]

/-- `hTM` 的精确轨迹：`hSteps` 步进接受，出口带子就是 `1^{c₀+c₁n}`（带空白加宽）。 -/
theorem hTM_run (c0 c1 n : ℕ) :
    ∃ L a R, (hTM c0 c1).run (hSteps c0 c1 n)
        (ofTap (hTM c0 c1).start ⟨List.replicate n oo ++ [zz], zz, []⟩)
        = ⟨(hTM c0 c1).accept, L, a, R⟩ ∧
      PaddedTape ⟨List.replicate n none ++ [zz], zz,
        List.replicate (c0 + c1 * n) oo ++ [zz]⟩ ⟨L, a, R⟩ :=
  (hStation c0 c1).exit n

/-! ## 6. 再往前接一站：`mark ▸ mul`（`oneEntry n ↦ ⟨B^n ++ [zz], zz, 1^{c₁n} ++ [zz]⟩`） -/

/-- `mark ▸ mul`：入口就是 `Station` 要的 `oneEntry`，为后面接 `add`/擦墙留口。 -/
theorem markMulStation (c1 : ℕ) :
    Station (markTM.seq (mulTM c1)) (fun n => oneEntry n)
      (fun n => ⟨List.replicate n none ++ [zz], zz, List.replicate (c1 * n) oo ++ [zz]⟩)
      (fun n => (n + 3) + 1 + mulSteps c1 n) :=
  Station.comp markStation (mulStation c1)

/-! ## 7. 对外 `H`：`mark ▸ mul ▸ add ▸ clean`（`oneEntry n ↦ oneEntry (c₀ + c₁n)`）

四段串起来就是 `SliceFamilyFront` 的 `H` 契约要的 `Station H oneEntry (oneEntry ∘ polyEval) hsteps`。
每次 `Station.comp` 加 1 步（交接），共两次。 -/

/-- 站 `H`（系数 `[c₀, c₁]`）：`markTM ▸ hTM ▸ cleanTM`。 -/
def HTM (c0 c1 : ℕ) : TM ((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10) (Option Bool) :=
  (markTM.seq (hTM c0 c1)).seq cleanTM

/-- `H` 的状态数：`5 + (c₁ + 13 + (c₀ + 7)) + 10`。 -/
def KHh (c0 c1 : ℕ) : ℕ := 5 + KH c0 c1 + 10

/-- `H` 的步数：`mark` + 交接 + `hTM` + 交接 + `clean`。 -/
def hHSteps (c0 c1 n : ℕ) : ℕ :=
  (n + 3) + 1 + hSteps c0 c1 n + 1 + (2 * n + 4 + (2 * (c0 + c1 * n) + 4))

/-- **站 `H` 的对外契约**（逐字对 `SliceFamilyFront.sliceChainFront` 的 `hH`）：
`Station H oneEntry (oneEntry ∘ polyEval [c₀,c₁]) hHSteps`。 -/
theorem HStation (c0 c1 : ℕ) :
    Station (HTM c0 c1) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval [c0, c1] n)) (fun n => hHSteps c0 c1 n) :=
  Station.comp (Station.comp markStation (hStation c0 c1)) (cleanStation c0 c1)

/-- `KHh` 的显式式：`c₀ + c₁ + 35`。 -/
theorem KHh_eq (c0 c1 : ℕ) : KHh c0 c1 = c0 + c1 + 35 := by
  simp [KHh, KH]
  omega

/-- **`H` 的精确轨迹**：`hHSteps` 步进接受，出口带子就是 `oneEntry (c₀ + c₁n)`（带空白加宽）。 -/
theorem HStation_run (c0 c1 n : ℕ) :
    ∃ L a R, (HTM c0 c1).run (hHSteps c0 c1 n)
        (ofTap (HTM c0 c1).start (oneEntry n))
        = ⟨(HTM c0 c1).accept, L, a, R⟩ ∧
      PaddedTape (oneEntry (polyEval [c0, c1] n)) ⟨L, a, R⟩ :=
  (HStation c0 c1).exit n

/-! ## 8. 契约自检：`HStation` 的 `In/Out/hsteps` 逐字对 `sliceChainFront` 的 `hH` 槽
给 `sliceChainFront` 喂 `HStation c0 c1` 时，编译器只报 `DecidableEq` 实例项的差别
（`instDecidableEqSum` vs 局部假设），机器/带形/步数三个槽全部逐字吻合。 -/

example (c0 c1 : ℕ) :
    Station (HTM c0 c1) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval [c0, c1] n)) (fun n => hHSteps c0 c1 n) :=
  HStation c0 c1

end SliceFamilyH
