import PvsNP.AskRoundKStart
import PvsNP.RouteClose

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

/-!
# T3 · `k ≥ 3` 整机装配：`hangHaltK` 的检测段 / 停机段带子闭式

`AskRoundKStart`（F19）已经把 `hangHaltK` 从 `init` 起跑的两段做好了
（`run_to_scanK` / `scan_run_exact` / `pre_run` / `askRoundBK_from_init`），
`RouteClose`（T2）把 `k = 2` 的 `hangHalt` ↔ `askRoundBK` 整机带子换算收回。
本文件补 `k` 版的三件，名字与 `RouteClose` 的 `k = 2` 版本一一对应：

1. `hangHaltK_pre_run_exact`（+ `hangHaltK_scan_run_exact`）：检测段闭式，
   右带恰为 `l.reverse ++ g :: r`（`init` 版右带即 `left.reverse ++ head :: right`）。
2. `hangHaltK_run_at_zOf`：`hangHaltK` 整机闭式，`z := zOf M x t`，
   `t+1+(k+2)+(1+b+1)` 步后停在 `out i`，带子逐字是 `S` 跑 `b` 步后的带子。
3. `hangHaltK_askRoundBK_tape_agree`：`hangHaltK` 与 `askRoundBK`（`noutHaltK`、任意 `i0`）
   的终局带子逐格相等（写回符号取子机出口头格）。

两处「k 版自己的东西」（不是 `k = 2` 的平移）：

- 出口状态是 `Ctl.out i`（**不是**本机停机态，`hangHaltK.accept = inl M.accept`），
  所以第 2 件只到 `out i`，真停机由上层 `askRoundBK` 的 `inr (i, inr pending)` 给。
- 子机段 `run_sub` 需要标签契约 `HaltLabel S nout`（`k` 版标签可能缺 label 或重复 label，
  不像 `hangHalt` 直接 `if qs = S.accept`）。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice。
-/

namespace PvsNP

namespace HangK

open TM
open PvsNP.AskBranch
open PvsNP.AskRoundK
open PvsNP.AskRoundKStart
open PvsNP.RouteClose
open PvsNP.RouteBridge
open PvsNP.SeqBranchK
open PvsNP.SeqBranchK.OutWire

/-! ## 1. 检测段闭式（`hangHaltK` 版） -/

/-- **扫描段闭式**：左带全非空白 ⇒ `k+2` 步后停在 `pending`，右带恰为 `l.reverse ++ g :: r`。 -/
theorem hangHaltK_scan_run_exact {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (nout : Qs → Option (Fin k)) (l : List Γ) (g : Γ) (r : List Γ)
    (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    (hangHaltK k M ask S nout).run (l.length + 2) ⟨Sum.inr Ctl.scan, l, g, r⟩ =
      ⟨Sum.inr Ctl.pending, [], M.blank, l.reverse ++ g :: r⟩ :=
  AskRoundKStart.scan_run_exact k M ask S nout l g r hl hg

/-- **检测段闭式（从 `init` 起跑）**：`M` 恰在第 `t` 步进 `ask`、左带长 `k` 且全非空白
⇒ `t+1+(k+2)` 步后停在 `pending`，右带恰为 `left.reverse ++ head :: right`。 -/
theorem hangHaltK_pre_run_exact {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (nout : Qs → Option (Fin k))
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank) :
    (hangHaltK k M ask S nout).run (t + 1 + (k + 2)) ((hangHaltK k M ask S nout).init x) =
      ⟨Sum.inr Ctl.pending, [], M.blank,
        (M.run t (M.init x)).left.reverse ++ (M.run t (M.init x)).head ::
          (M.run t (M.init x)).right⟩ :=
  AskRoundKStart.pre_run k M ask S nout hbl x t h hask hacc hrej hbuf hlen hhead

/-! ## 2. `hangHaltK` 整机闭式（`z := zOf M x t`） -/

/-- **`hangHaltK` 整机闭式**：`t+1+(k+2)` 检测段 + `1` 步 `pending → sub` + `b+1` 步子机
⇒ 停在 `Ctl.out i`，带子逐字是 `S` 在交接块 `c0 M S (zOf M x t)` 上跑 `b` 步的带子。 -/
theorem hangHaltK_run_at_zOf {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (nout : Qs → Option (Fin k))
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hlab : HaltLabel S nout) (b : ℕ) (i : Fin k)
    (hnone : ∀ j, j < b →
      nout ((S.run j (c0 M S (zOf M x t))).state) = none)
    (hsome : nout ((S.run b (c0 M S (zOf M x t))).state) = some i) :
    (hangHaltK k M ask S nout).run (t + 1 + (k + 2) + (1 + b + 1))
        ((hangHaltK k M ask S nout).init x) =
      ⟨Sum.inr (Ctl.out i), (S.run b (c0 M S (zOf M x t))).left,
        (S.run b (c0 M S (zOf M x t))).head,
        (S.run b (c0 M S (zOf M x t))).right⟩ := by
  have hpre :
      (hangHaltK k M ask S nout).run (t + 1 + (k + 2)) ((hangHaltK k M ask S nout).init x) =
        ⟨Sum.inr Ctl.pending, [], M.blank, PvsNP.AskRoundKStart.zOf M x t⟩ :=
    AskRoundKStart.pre_run k M ask S nout hbl x t h hask hacc hrej hbuf hlen hhead
  rw [show t + 1 + (k + 2) + (1 + b + 1) = (t + 1 + (k + 2)) + (1 + (b + 1)) from by omega,
    TM.run_add (M := hangHaltK k M ask S nout) (t + 1 + (k + 2)) (1 + (b + 1)), hpre]
  rw [TM.run_add (M := hangHaltK k M ask S nout) 1 (b + 1),
    show (hangHaltK k M ask S nout).run 1 ⟨Sum.inr Ctl.pending, [], M.blank, zOf M x t⟩
        = (hangHaltK k M ask S nout).step
            ⟨Sum.inr Ctl.pending, [], M.blank, zOf M x t⟩ from rfl,
    AskRoundKStart.hangHaltK_step_pending k M ask S nout [] M.blank (zOf M x t)]
  exact run_sub k M ask S nout hbl (hnA_of_haltLabel hlab) (hnR_of_haltLabel hlab) b
    (c := c0 M S (zOf M x t)) hnone hsome

/-! ## 3. 整机带子换算（`k` 版） -/

/-- **整机带子换算（`k` 版）**：同一组前提（停机路线的 `hb` / `hbacc`）下，
`hangHaltK`（`noutHaltK`）跑 `t+1+(k+2)+(1+b+1)` 与 `askRoundBK`（`noutHaltK`、任意 `i0`）
跑 `t+k+b+7` 的终局带子**逐格一致** —— 只要写回符号取子机出口头格。

差别仍只两处：`askRoundBK` 多走派发 + 写回两步（均 `Dir.stay`），
以及状态层（`Ctl.out 0` ↔ `inr (0, inr pending)`，后者真停机）。 -/
theorem hangHaltK_askRoundBK_tape_agree {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ]
    [DecidableEq Qs] (k : ℕ) (hk : 1 < k) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)
    (v : Fin k → Γ) (i0 : Fin k)
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (b : ℕ)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbacc : (S.run b (c0 M S (zOf M x t))).state = S.accept)
    (hv : v ⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩ =
      (S.run b (c0 M S (zOf M x t))).head) :
    let cH := (hangHaltK k M ask S (noutHaltK (k := k) hk S)).run
      (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHaltK k M ask S (noutHaltK (k := k) hk S)).init x)
    let cB := (askRoundBK k M ask S (noutHaltK (k := k) hk S) v i0).run (t + k + b + 7)
      ((askRoundBK k M ask S (noutHaltK (k := k) hk S) v i0).init x)
    cH.left = cB.left ∧ cH.head = cB.head ∧ cH.right = cB.right := by
  have hz : ∀ j, j < b →
      noutHaltK (k := k) hk S ((S.run j (c0 M S (zOf M x t))).state) = none :=
    fun j hj => (noutHaltK_eq_none hk S _).mpr (hb_at_z M S b (zOf M x t) hb j hj)
  have hsome : noutHaltK (k := k) hk S ((S.run b (c0 M S (zOf M x t))).state) =
      some ⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩ := by
    rw [hbacc]
    exact noutHaltK_acc hk S
  have hH := hangHaltK_run_at_zOf k M ask S (noutHaltK (k := k) hk S) hbl x t h hask hacc
    hrej hbuf hlen hhead (haltLabel_noutHaltK hk S) b
    ⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩ hz hsome
  have hB := AskRoundKStart.askRoundBK_from_init k M ask S (noutHaltK (k := k) hk S) v i0
    hbl x t h hask hacc hrej hbuf hlen hhead (noutHaltK_hnA hk S) (noutHaltK_hnR hk S) b
    ⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩ hz hsome
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hH, hB]
  · rw [hH, hB]
    exact hv.symm
  · rw [hH, hB]

/-! ## 4. `decide` 小例（`k = 3`，玩具机 `toy`） -/

/-- 扫描段闭式在 `k = 3` 上直接算：`3+2` 步到 `pending`，右带 `[1,1,1] ++ [1]`。 -/
example :
    (hangHaltK 3 toy (0 : Fin 3) toy (noutHaltK (k := 3) (by decide) toy)).run (3 + 2)
        (⟨Sum.inr (Ctl.scan (k := 3) (Qs := Fin 3)), [1, 1, 1], 1, []⟩ :
          Cfg (Fin 3 ⊕ Ctl 3 (Fin 3)) (Fin 2)) =
      ⟨Sum.inr (Ctl.pending (k := 3) (Qs := Fin 3)), [], (0 : Fin 2), (1 : Fin 2) :: [1, 1, 1]⟩ := by
  decide

/-- 子机段标签：`toy` 的接受态 `1 ↦ out 0`，一步（带子不动）。 -/
example :
    (hangHaltK 3 toy (0 : Fin 3) toy (noutHaltK (k := 3) (by decide) toy)).run 1
        (⟨Sum.inr (Ctl.sub (1 : Fin 3)), [], 0, [1]⟩ :
          Cfg (Fin 3 ⊕ Ctl 3 (Fin 3)) (Fin 2)) =
      ⟨Sum.inr (Ctl.out ⟨0, by decide⟩), [], (0 : Fin 2), [1]⟩ := by
  decide

/-- `noutHaltK` 在 `k = 3` 上的取值：`accept ↦ 0`、`reject ↦ 1`、其余 `none`。 -/
example : (noutHaltK (k := 3) (by decide) toy (1 : Fin 3)).isSome = true := by decide

example : (noutHaltK (k := 3) (by decide) toy (2 : Fin 3)).isSome = true := by decide

example : (noutHaltK (k := 3) (by decide) toy (0 : Fin 3)).isSome = false := by decide

/-- 两个标签在 `Fin 3` 上确实不同（`k = 3` 实例）。 -/
example : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide

end HangK

end PvsNP
