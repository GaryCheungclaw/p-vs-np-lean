import PvsNP.TapeV3
import PvsNP.SeqTM

/-!
# L7i · 回首页机 `rewindV3TM`（V3 布局上左扫到 `start`）

交接卡：`CARD_L7i_V3回首页.md`。`RewindTM`（L6c）是 V2 符号上的；
V3 换了符号层（`V3Sym`，左端桩是 `.start`，见 `TapeV3`），本文件把它重写一遍。

## 机器（字母表 `Γ = Option V3Sym`，3 状态）

`go`：看当前格——
* 是 `some .start` ⇒ 进 `done`（accept，读头停在 `start` 上，`stay`）；
* 是 `none`（空白）⇒ 进 `bad`（reject，`stay`，一字不动）；
* 其它（`b x` / `sep` / `hd` / `endCfg` / `endSt`）⇒ 原样左移一格继续。

`done` / `bad` 上 `δ` 是 `stay` 自环。**带子一格不改**：第二分量恒等于读到的符号。

## `+2` 的来历

`δ : Q → Γ → Q × Γ × Dir` 一步只能「读一格 / 写一格 / 移一格」选一个动作，
不能既走一格又认出格子上的符号。左侧距离 `d` 处是 `start` 时：

* `d + 1` 步：依次左移，第 `d + 1` 步**踩上 `start`**（状态仍 `go`，`reach`）；
* 再 `1` 步：在 `go` 上**认出** `start` 才进 `done`（`run`）。

合计 `d + 2`；且 `d + 1` 步时尚未 accept（`not_accept`），故「恰」成立。

## 判据

零 `sorry` / `admit` / 新 `axiom` / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace RewindV3TM

open PvsNP.TapeV3

set_option autoImplicit false

/-- 机器字母表：`none` = 空白。 -/
abbrev Γ : Type := Option V3Sym

/-- 状态：`go` 左扫；`done` 命中 `start`；`bad` 撞空白。 -/
inductive St : Type
  | go | done | bad
  deriving DecidableEq, Repr

/-- 转移函数。`go` 上：`start` ⇒ accept，空白 ⇒ reject，其余左移并原样回写。 -/
def δ : St → Γ → St × Γ × Dir
  | .go, a => match a with
      | none => (.bad, none, .stay)
      | some .start => (.done, some .start, .stay)
      | some s => (.go, some s, .left)
  | .done, a => (.done, a, .stay)
  | .bad, a => (.bad, a, .stay)

/-- **回首页机**：从任意位置一路左移，遇到 `start` 停 accept；撞空白 reject。 -/
def rewindV3TM : TM St Γ where
  start := .go
  accept := .done
  reject := .bad
  blank := none
  inp := fun _ => none
  δ := δ

/-- 带子内容（左带反向 ++ 读头格 ++ 右带），与 `ShiftV2TM.tapeΓ` 同口径。 -/
def tapeΓ {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

@[simp] theorem tapeΓ_eq {Q : Type} (q : Q) (L : List Γ) (a : Γ) (R : List Γ) :
    tapeΓ (⟨q, L, a, R⟩ : Cfg Q Γ) = L.reverse ++ a :: R := rfl

/-! ## 1. `δ` 的化简 -/

@[simp] theorem blank_eq : rewindV3TM.blank = none := rfl

theorem δ_go_none : rewindV3TM.δ .go none = (.bad, none, Dir.stay) := rfl

theorem δ_go_start :
    rewindV3TM.δ .go (some V3Sym.start) = (.done, some V3Sym.start, Dir.stay) := rfl

theorem δ_go_left {s : V3Sym} (hs : s ≠ V3Sym.start) :
    rewindV3TM.δ .go (some s) = (.go, some s, Dir.left) := by
  change δ .go (some s) = (.go, some s, Dir.left)
  cases s with
  | start => exact absurd rfl hs
  | b n => rfl
  | sep => rfl
  | hd => rfl
  | endCfg => rfl
  | endSt => rfl

theorem δ_done (a : Γ) : rewindV3TM.δ .done a = (.done, a, Dir.stay) := rfl

theorem δ_bad (a : Γ) : rewindV3TM.δ .bad a = (.bad, a, Dir.stay) := rfl

/-! ## 2. 单步展开 -/

@[simp] theorem run_one (c : Cfg St Γ) : rewindV3TM.run 1 c = rewindV3TM.step c := rfl

/-- `go` 不是停机态。 -/
theorem go_not_halted (L : List Γ) (a : Γ) (R : List Γ) :
    ¬ rewindV3TM.halted ⟨.go, L, a, R⟩ := by
  simp [TM.halted, rewindV3TM]

/-- `go` 且读头是 `start` ⇒ 一步进 accept，读头留着。 -/
theorem step_go_start (L R : List Γ) :
    rewindV3TM.step ⟨.go, L, some V3Sym.start, R⟩
      = ⟨.done, L, some V3Sym.start, R⟩ := by
  have hn := go_not_halted L (some V3Sym.start) R
  have hδ : rewindV3TM.δ .go (some V3Sym.start) = (.done, some V3Sym.start, Dir.stay) :=
    δ_go_start
  simp [TM.step, TM.move, hn, hδ]

/-- `go` 且读头是空白 ⇒ 一步进 reject，带子不动。 -/
theorem step_go_none (L R : List Γ) :
    rewindV3TM.step ⟨.go, L, none, R⟩ = ⟨.bad, L, none, R⟩ := by
  have hn := go_not_halted L none R
  have hδ : rewindV3TM.δ .go none = (.bad, none, Dir.stay) := δ_go_none
  simp [TM.step, TM.move, hn, hδ]

/-- `go` 且读头是普通符号（非 `start`、非空白）⇒ 原样回写、左移一格。 -/
theorem step_go_left_cons {b : Γ} {L' : List Γ} {s : V3Sym} (hs : s ≠ V3Sym.start)
    (R : List Γ) :
    rewindV3TM.step ⟨.go, b :: L', some s, R⟩ = ⟨.go, L', b, some s :: R⟩ := by
  have hn := go_not_halted (b :: L') (some s) R
  have hδ : rewindV3TM.δ .go (some s) = (.go, some s, Dir.left) := δ_go_left hs
  simp [TM.step, TM.move, hn, hδ]

/-! ## 3. 拒绝路径：撞空白 1 步 reject，带子不变 -/

theorem rewindV3_reject (L R : List Γ) :
    (rewindV3TM.run 1 ⟨.go, L, none, R⟩).state = .bad ∧
    tapeΓ (rewindV3TM.run 1 ⟨.go, L, none, R⟩)
      = tapeΓ (⟨.go, L, none, R⟩ : Cfg St Γ) := by
  refine ⟨?_, ?_⟩
  · rw [run_one, step_go_none]
  · rw [run_one, step_go_none]
    simp [tapeΓ]

/-! ## 4. 左扫成段：`d + 1` 步踩上 `start`，再 1 步 accept -/

/-- **扫到那一刻**：左侧距离 `xs.length` 处是 `start` 时，`xs.length + 1` 步后读头
正压在 `start` 上（状态仍是 `go`，还没认）。 -/
theorem rewindV3_reach : ∀ (xs : List Γ) (a : Γ) (M R : List Γ),
    (∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none) → a ≠ some V3Sym.start → a ≠ none →
    rewindV3TM.run (xs.length + 1) ⟨.go, xs ++ some V3Sym.start :: M, a, R⟩
      = ⟨.go, M, some V3Sym.start, xs.reverse ++ a :: R⟩
  | [], a, M, R, _, ha, han => by
    have hstep : rewindV3TM.step ⟨.go, ([] : List Γ) ++ some V3Sym.start :: M, a, R⟩
        = ⟨.go, M, some V3Sym.start, a :: R⟩ := by
      cases a with
      | none => exact absurd rfl han
      | some s =>
        have hs : s ≠ V3Sym.start := fun h => ha (by rw [h])
        simpa using step_go_left_cons (b := some V3Sym.start) (L' := M) hs R
    rw [show ([] : List Γ).length + 1 = 1 from rfl, run_one, hstep]
    simp
  | x :: xs', a, M, R, hxs, ha, han => by
    have hx : x ≠ some V3Sym.start ∧ x ≠ none := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs', y ≠ some V3Sym.start ∧ y ≠ none :=
      fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    cases a with
    | none => exact absurd rfl han
    | some s =>
      have hs : s ≠ V3Sym.start := fun h => ha (by rw [h])
      have hstep : rewindV3TM.step ⟨.go, (x :: xs') ++ some V3Sym.start :: M, some s, R⟩
          = ⟨.go, xs' ++ some V3Sym.start :: M, x, some s :: R⟩ :=
        step_go_left_cons (b := x) (L' := xs' ++ some V3Sym.start :: M) hs R
      have hrec := rewindV3_reach xs' x M (some s :: R) hxs' hx.1 hx.2
      have hlen : (x :: xs').length + 1 = 1 + (xs'.length + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen, TM.run_add]
      simp only [run_one]
      rw [hstep, hrec]
      simp [List.reverse_cons, List.append_assoc]

/-- **精确落点**：`xs.length + 2` 步后进 accept，`start` 上，左右带逐字确定。 -/
theorem rewindV3_run (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    rewindV3TM.run (xs.length + 2) ⟨.go, xs ++ some V3Sym.start :: M, a, R⟩
      = ⟨.done, M, some V3Sym.start, xs.reverse ++ a :: R⟩ := by
  have hreach := rewindV3_reach xs a M R hxs ha han
  rw [show xs.length + 2 = (xs.length + 1) + 1 from by omega, TM.run_add, hreach, run_one,
    step_go_start]

/-- **恰**：`xs.length + 1` 步时还没 accept（状态是 `go`）。 -/
theorem rewindV3_not_accept (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    (rewindV3TM.run (xs.length + 1) ⟨.go, xs ++ some V3Sym.start :: M, a, R⟩).state ≠ .done := by
  rw [rewindV3_reach xs a M R hxs ha han]
  simp

/-- **带子逐字不变**（接受路径）：`tapeΓ` 起点 = 终点。 -/
theorem rewindV3_tape_eq (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    tapeΓ (rewindV3TM.run (xs.length + 2) ⟨.go, xs ++ some V3Sym.start :: M, a, R⟩)
      = tapeΓ (⟨.go, xs ++ some V3Sym.start :: M, a, R⟩ : Cfg St Γ) := by
  rw [rewindV3_run xs a M R hxs ha han]
  simp [tapeΓ, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- **步数上界**：`d + 2 ≤ 带长 + 2`。 -/
theorem rewindV3_steps_le (xs : List Γ) (a : Γ) (M R : List Γ) :
    xs.length + 2
      ≤ (tapeΓ (⟨.go, xs ++ some V3Sym.start :: M, a, R⟩ : Cfg St Γ)).length + 2 := by
  rw [tapeΓ_eq]
  simp only [List.length_append, List.length_reverse, List.length_cons]
  omega

/-! ## 5. 良形（`SeqTM.WF`） -/

theorem rewindV3_wf : SeqTM.WF rewindV3TM := by
  intro q a hq
  rcases hq with rfl | rfl
  · exact δ_done a
  · exact δ_bad a

/-! ## 6. 小测（`decide`，非 `native_decide`） -/

example : (rewindV3TM.step ⟨.go, [], some V3Sym.start, []⟩).state = .done := by decide

example : (rewindV3TM.step ⟨.go, [], none, []⟩).state = .bad := by decide

example : (rewindV3TM.step ⟨.go, [some (.b 1)], some (.hd), []⟩).state = .go := by decide

example : (rewindV3TM.step ⟨.bad, [some V3Sym.start], some (.sep), []⟩).state = .bad := by
  decide

/-- d = 2：`start` 距读头 2 格（左带 `[sep, start]`，近→远）⇒ 恰 4 步 accept（2 + 2）。 -/
example :
    (rewindV3TM.run 4 ⟨.go, [some .sep, some .start], some (.b 0), [some (.endCfg)]⟩).state
      = .done := by decide

/-- d = 2 的落点：读头停在 `start`，左带清空到底，路过符号按远→近翻到右侧。 -/
example :
    rewindV3TM.run 4 ⟨.go, [some .sep, some .start], some (.b 0), [some (.endCfg)]⟩
      = ⟨.done, [], some .start, [some .sep, some (.b 0), some .endCfg]⟩ := by
  decide

end RewindV3TM
end PvsNP
