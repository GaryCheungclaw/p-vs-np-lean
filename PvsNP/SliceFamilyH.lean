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

end SliceFamilyH
end PvsNP
