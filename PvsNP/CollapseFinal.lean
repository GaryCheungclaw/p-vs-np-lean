import PvsNP.Collapse
import PvsNP.SpaceAccount
import PvsNP.Budget
import PvsNP.PolyRouteB
import PvsNP.SymMap
import PvsNP.Interp
import PvsNP.Reindex
import PvsNP.EnumLoop

/-!
# T9 · 收口：`exists_slice_space_decider` 的四格逐条点名

`PvsNP/Collapse.lean:109`（**不许改**，那是别人的 `sorry`）：

```
theorem exists_slice_space_decider (j : ℕ) (q : ℕ[X]) :
    ∃ s : SpaceDecider,
      ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q
```

本文件的唯一目的：**把这个 `∃` 拆成四个格子，并说清哪几格现在已经能填**。
四格 = `SpaceDecider` 的 `k` / `m` / `M` / `d` 加上一条**语义**（`acceptsInSpace` 等于真判定）。

## 本文件机器检查过的结论

* **`d` 能填，且是免费的**：只要机器「单步空间 ≤ `sp.eval n`」+「`T x` 步内停机」+
  「`T x ≤ tp.eval n`」（`sp`/`tp` 任意两个多项式），就有**单一** `d` 使
  `acceptsInSpace M x (|x|^d + d)` 等于真跑结果。→ `exists_d_of_poly_space_steps`
* **`k` / `m` 能填，且是免费的**：任何 `TM (Qb ⊕ Fin 6) (Option Bool)` 都能搬成
  `TM (Fin k) (Fin 3)`（`k = |Qb| + 6`、`m = 3`），判定结果一字不差。
  → `exists_fin_form`（`m = 3` 就是 `Option Bool` 的三个符号，不造新字母表）
* **`M` 与语义：不能填**。`VerifierSimulation j q` 把「`M` + 空间/步数/停机/语义」写成
  一个显式 `Prop` 束；`sliceGap_of_simulation` 证明它**充分**给出 109 行那个 `∃`。
  缺的就是这个束的实例：一台「枚举 `2^{m}` 个候选、每个候选内跑 `enumDecider j`、
  ask 时用子 `SpaceDecider` 答」的机器。

## 不许哄的口径

* 本文件**没有**证 `exists_slice_space_decider`，也没有弱化它：`sliceGap_verbatim`
  逐字对齐 109 行的陈述；`sliceGap_of_simulation` 是「`VerifierSimulation → 原陈述」，
  方向是充分条件，不是等价改写。
* `d` / `k` / `m` 的「能填」是**条件式**：条件正是「机器存在且账对」。`d` 那一格填完
  只说明**最后一步算术已不是障碍**（T8/T9 的交付），不说明机器已经写出来。
* 极性坑（真坑，已有解法）：`EnumLoop.loopTM` 的接受判据是「**存在被内层机拒绝的候选**」
  （`EnumLoop.loop_decides`），而 `sliceLang` 要的是「存在被内层机**接受**的证书」。
  解法不需要新机器：`TM.swapOut`（换 `accept`/`reject` 两个字段）跑出的轨迹**逐字相同**
  （`TM.swapOut_run`），所以「验证器」与「反验证器」是同一台机器。→ §5

判据：零 sorry / 零 admit，公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP

/-! ## 5'. 极性互换机（放在 `PvsNP` 根命名空间，与 `TM.reindex` / `TM.mapSym` 一致） -/

/-- 输出极性互换：只换 `accept` / `reject` 两个字段，`δ` 一字不动。

`EnumLoop.loopTM` 找的是「被内层机拒绝的候选」，`sliceLang` 要的是「被验证器接受的证书」，
所以内层机得取**补**。而补机就是本定义 —— 不是新机器。 -/
def TM.swapOut {Q Γ : Type} (M : TM Q Γ) : TM Q Γ :=
  { M with accept := M.reject, reject := M.accept }

theorem TM.swapOut_halted {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.swapOut.halted c ↔ M.halted c := by
  unfold TM.halted
  show (c.state = M.reject ∨ c.state = M.accept) ↔ (c.state = M.accept ∨ c.state = M.reject)
  exact or_comm

theorem TM.swapOut_delta {Q Γ : Type} (M : TM Q Γ) (q : Q) (g : Γ) :
    M.swapOut.δ q g = M.δ q g := rfl

theorem TM.swapOut_accept {Q Γ : Type} (M : TM Q Γ) : M.swapOut.accept = M.reject := rfl

/-- `move` 不看 `accept` / `reject`（只看 `blank` 与 `δ`），所以换极性不动 `move`。 -/
theorem TM.swapOut_move {Q Γ : Type} (M : TM Q Γ) (q : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) : M.swapOut.move q l a r d = M.move q l a r d := by
  cases d <;> rfl

set_option linter.deprecated false in
theorem TM.swapOut_step {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.swapOut.step c = M.step c := by
  unfold TM.step
  by_cases h : M.halted c
  · rw [if_pos ((TM.swapOut_halted M c).2 h), if_pos h]
  · rw [if_neg (fun hx => h ((TM.swapOut_halted M c).1 hx)), if_neg h]
    rw [TM.swapOut_delta M c.state c.head]
    split
    exact TM.swapOut_move M _ _ _ _ _

/-- 换极性**不改变轨迹**（一步、乃至 `t` 步都逐字相同）。 -/
theorem TM.swapOut_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (t : ℕ) (c : Cfg Q Γ), M.swapOut.run t c = M.run t c
  | 0, c => rfl
  | t + 1, c => by
      show (TM.swapOut M).run t ((TM.swapOut M).step c) = M.run t (M.step c)
      rw [TM.swapOut_step]
      exact TM.swapOut_run M t (M.step c)

/-- 换极性只翻判定：停机配置上，`swapOut` 认 ⟺ 原机拒。 -/
theorem TM.swapOut_accept_iff {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    (M.swapOut.run t (M.swapOut.init x)).state = M.swapOut.accept ↔
      (M.run t (M.init x)).state = M.reject := by
  have hi : M.swapOut.init x = M.init x := rfl
  rw [hi, TM.swapOut_run, TM.swapOut_accept]

namespace CollapseFinal

open Polynomial Function

/-! ## 1. 陈述逐字抄 + 机器核对

`SliceGap j q` 就是 `Collapse.lean:109` 的陈述本身（一字不改）。下面的
`sliceGap_verbatim` 让 Lean 自己核对「我抄的这一行 = 那一行」。 -/

/-- `Collapse.lean:109` 的陈述，逐字。 -/
def SliceGap (j : ℕ) (q : ℕ[X]) : Prop :=
  ∃ s : SpaceDecider,
    ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q

/-- 核对：`SliceGap` 与 109 行展开后**同一陈述**（`Iff.rfl` 能过 ⇔ 抄得一字不差）。 -/
theorem sliceGap_verbatim (j : ℕ) (q : ℕ[X]) :
    SliceGap j q ↔
      ∃ s : SpaceDecider,
        ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q :=
  Iff.rfl

/-! ## 2. `d` 这一格：多项式空间 + 多项式步数 ⇒ 显式 `d`（免费）

这一段是 `SpaceAccount.space_account_poly` 的「机器任意」版：它不预设机器长什么样，
只要有**两个多项式**分别压住单步空间和总步数，就存在单一 `d`。 -/

/-- **`d` 可填（任意机器）**：`sp` 压单步空间、`tp` 压总步数（都在 `|x|` 上求值）、
且在 `T x` 步内停机 ⇒ 存在单一指数 `d`，使 `acceptsInSpace M x (|x|^d + d)` 就是
「`T x` 步后是否在 accept」。

注意 `d` 只由 `(sp, tp)` 决定（`exists_plan_two` 给的 `D`），与机器 `M`、与 `T` 无关。 -/
theorem exists_d_of_poly_space_steps {k K : ℕ} (M : TM (Fin k) (Fin K))
    (sp tp : ℕ[X]) (T : List Bool → ℕ) (hk : 1 ≤ k)
    (hspace : ∀ x, ∀ i ≤ T x, (M.run i (M.init x)).space ≤ sp.eval x.length)
    (hstep : ∀ x, T x ≤ tp.eval x.length)
    (hhalt : ∀ x, M.halted (M.run (T x) (M.init x))) :
    ∃ d : ℕ, ∀ x,
      acceptsInSpace M x (x.length ^ d + d)
        = decide ((M.run (T x) (M.init x)).state = M.accept) := by
  obtain ⟨D, hD⟩ := exists_plan_two sp tp
  refine ⟨D, fun x => ?_⟩
  have hbS : sp.eval x.length ≤ x.length ^ D + D := (hD x.length).1
  have hfit : T x ≤ k * (x.length ^ D + D + 1) := by
    have h1 : T x ≤ tp.eval x.length := hstep x
    have h2 : tp.eval x.length ≤ x.length ^ D + D := (hD x.length).2
    have h3 : x.length ^ D + D ≤ k * (x.length ^ D + D + 1) := by
      calc x.length ^ D + D = 1 * (x.length ^ D + D) := (Nat.one_mul _).symm
        _ ≤ k * (x.length ^ D + D) := Nat.mul_le_mul_right _ hk
        _ ≤ k * (x.length ^ D + D + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  exact TM.acceptsInSpace_of_run M x
    (b := sp.eval x.length) (S := x.length ^ D + D) (t := T x) (c := M.run (T x) (M.init x))
    hbS (hspace x) rfl (hhalt x) (le_configCount_of_le_mul hfit)


/-! ## 3. `k` / `m` 这两格：免费搬进 `Fin k` / `Fin 3`

`SpaceDecider` 要求 `M : TM (Fin k) (Fin m)`；仓库里真机建在
`TM (Qb ⊕ Fin 6) (Option Bool)` 上（`EnumLoop.loopTM`）。这里把那段搬运
**做成一件事**：`k := |Qb| + 6`（`Fintype.card`）、`m := 3`（`Option Bool` 三个符号）。 -/

/-- `Option Bool`（空白 + `0` + `1`）三个符号打进 `Fin 3`。 -/
def optBoolToFin3 : Option Bool → Fin 3
  | none => ⟨0, by omega⟩
  | some false => ⟨1, by omega⟩
  | some true => ⟨2, by omega⟩

/-- 上面的逆（`Fin 3` → `Option Bool`）。 -/
def fin3ToOptBool : Fin 3 → Option Bool
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some false
  | _ => some true

theorem fin3ToOptBool_optBoolToFin3 : ∀ a : Option Bool, fin3ToOptBool (optBoolToFin3 a) = a
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem optBoolToFin3_injective : Injective optBoolToFin3 := by
  intro a b h
  have := congrArg fin3ToOptBool h
  rwa [fin3ToOptBool_optBoolToFin3, fin3ToOptBool_optBoolToFin3] at this

/-- **`k` / `m` 可填（`loopTM` 版）**：任何内层机 `B : TM Qb (Option Bool)` 的循环机，
都有一份 `Fin k` / `Fin 3` 形态，判定结果**逐字相同**（步数取 `configCount k 3 S`）。

`k` 的显式值：`Fintype.card (Qb ⊕ Fin 6)`（循环机的状态数，`Fin 6` 是计数器）。
`m = 3`（`Option Bool` 的符号数）—— `SpaceDecider.m` 这一格从此不用再想。 -/
theorem exists_fin_form {Qb : Type} [Fintype Qb] [DecidableEq Qb]
    (B : TM Qb (Option Bool)) :
    ∃ (k : ℕ) (N : TM (Fin k) (Fin 3)),
      k = Fintype.card (Qb ⊕ Fin 6) ∧
      ∀ x S, acceptsInSpace N x S
        = (EnumLoop.loopTM B).acceptsInSpaceBound x S (configCount k 3 S) := by
  classical
  let e : (Qb ⊕ Fin 6) ≃ Fin (Fintype.card (Qb ⊕ Fin 6)) := Fintype.equivFin (Qb ⊕ Fin 6)
  refine ⟨Fintype.card (Qb ⊕ Fin 6),
    ((EnumLoop.loopTM B).reindex e).mapSym optBoolToFin3, rfl, ?_⟩
  intro x S
  show (((EnumLoop.loopTM B).reindex e).mapSym optBoolToFin3).acceptsInSpaceBound x S
      (configCount (Fintype.card (Qb ⊕ Fin 6)) 3 S)
    = (EnumLoop.loopTM B).acceptsInSpaceBound x S
      (configCount (Fintype.card (Qb ⊕ Fin 6)) 3 S)
  rw [mapSym_acceptsInSpaceBound (M := (EnumLoop.loopTM B).reindex e)
    optBoolToFin3 optBoolToFin3_injective x S]
  exact TM.acceptsInSpaceBound_reindex e (EnumLoop.loopTM B) x S _

/-! ## 4. 语义束：把「M + 三条账 + 语义」写成一个显式 `Prop`

这是 `Collapse.lean:109` **唯一**还缺的东西（`k`/`m`/`d` 已在 §2/§3 填掉）。
`sp` / `tp` / `T` 是**数据**（不是定理）；`hspace` / `hstep` / `hhalt` / `hsem`
是**这台机器必须满足的四条账**。 -/

/-- **验证器模拟束**（`exists_slice_space_decider` 的全部剩余内容）。

* `M`：那台机器（枚举 `2^{q.eval n}` 个候选 → 每个候选模拟 `enumDecider j`
  → ask 时用子 `SpaceDecider` 答）；
* `sp` / `tp`：单步空间、总步数的多项式上界；
* `T`：每个输入的停机时刻；
* 四条账：`hspace` / `hstep` / `hhalt` / `hsem`。

`hsem` 是**双向**的：既不许「接受多了」，也不许「接受少了」。 -/
structure VerifierSimulation (j : ℕ) (q : ℕ[X]) where
  k : ℕ
  K : ℕ
  M : TM (Fin k) (Fin K)
  hk : 1 ≤ k
  hK : 1 ≤ K
  /-- 单步空间的多项式上界（在 `|x|` 上求值）。 -/
  sp : ℕ[X]
  /-- 总步数的多项式上界。 -/
  tp : ℕ[X]
  /-- 停机时刻。 -/
  T : List Bool → ℕ
  hspace : ∀ x, ∀ i ≤ T x, (M.run i (M.init x)).space ≤ sp.eval x.length
  hstep : ∀ x, T x ≤ tp.eval x.length
  hhalt : ∀ x, M.halted (M.run (T x) (M.init x))
  hsem : ∀ x, ((M.run (T x) (M.init x)).state = M.accept) ↔ x ∈ sliceLang j q

/-- **组装定理（充分条件）**：`VerifierSimulation j q` ⇒ `Collapse.lean:109` 的陈述。
`d` 由 `sp` / `tp` 现算（§2），`k` / `m` 原样取（§3 说明它们永远不是障碍）。 -/
theorem sliceGap_of_simulation {j : ℕ} {q : ℕ[X]} (h : VerifierSimulation j q) :
    SliceGap j q := by
  obtain ⟨D, hD⟩ := exists_plan_two h.sp h.tp
  refine ⟨⟨h.k, h.K, h.M, D⟩, fun x => ?_⟩
  have hbS : h.sp.eval x.length ≤ x.length ^ D + D := (hD x.length).1
  have hfit : h.T x ≤ h.k * (x.length ^ D + D + 1) := by
    have h1 : h.T x ≤ h.tp.eval x.length := h.hstep x
    have h2 : h.tp.eval x.length ≤ x.length ^ D + D := (hD x.length).2
    have h3 : x.length ^ D + D ≤ h.k * (x.length ^ D + D + 1) := by
      calc x.length ^ D + D = 1 * (x.length ^ D + D) := (Nat.one_mul _).symm
        _ ≤ h.k * (x.length ^ D + D) := Nat.mul_le_mul_right _ h.hk
        _ ≤ h.k * (x.length ^ D + D + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  show acceptsInSpace h.M x (x.length ^ D + D) = true ↔ x ∈ sliceLang j q
  rw [TM.acceptsInSpace_of_run h.M x
    (b := h.sp.eval x.length) (S := x.length ^ D + D) (t := h.T x)
    (c := h.M.run (h.T x) (h.M.init x))
    hbS (h.hspace x) rfl (h.hhalt x) (le_configCount_of_le_mul hfit), decide_eq_true_iff]
  exact h.hsem x

/-- **缺口 = 上面那个束的实例**。写成 `Prop` 是为了在文件外可以「假设它」而不用 `sorry`：
`sorry` 版本的 `exists_slice_space_decider` 与本定义**只差一个 `VerifierSimulation` 实例**。 -/
def CertificateEnumGap (j : ℕ) (q : ℕ[X]) : Prop :=
  Nonempty (VerifierSimulation j q)

theorem sliceGap_of_enumGap {j : ℕ} {q : ℕ[X]} (h : CertificateEnumGap j q) : SliceGap j q :=
  h.elim sliceGap_of_simulation

end CollapseFinal
end PvsNP

#print axioms PvsNP.CollapseFinal.exists_d_of_poly_space_steps
#print axioms PvsNP.CollapseFinal.exists_fin_form
#print axioms PvsNP.CollapseFinal.sliceGap_of_simulation
#print axioms PvsNP.CollapseFinal.sliceGap_verbatim
#print axioms PvsNP.TM.swapOut_run
#print axioms PvsNP.TM.swapOut_accept_iff
