import PvsNP.ShiftV2TM

/-!
# L6c · 回首页机 `rewindTM`（V2 布局上左扫到 `start`）

交接卡：`CARD_L6c_回首页.md`。依赖 `TapeV2`（`V2Sym`、`encodeV2`）与
`ShiftV2TM`（V2 布局上已机检的真 TM：`Γ = Option V2Sym`、`tapeΓ`），
以及 `TuringMachine` / `SeqTM`（TM 模型、`SeqTM.WF`）。

## 为什么需要它

`ShiftV2TM.shiftLTM` 停机时读头停在**被互换的两格之间**，回不到带首；后续「挪完头」
还要接下一步，所以需要一台只动读头、把读头送回 `start` 的机器。

## 机器（字母表 `Γ = Option V2Sym`，3 状态）

`go`：看当前格——
* 是 `some .start` ⇒ 进 `done`（accept，读头停在 `start` 上，`stay`）；
* 是 `none`（空白）⇒ 进 `bad`（reject，`stay`，一字不动）；
* 其它（`d` / `hd` / `endCfg` / `endSt` / `st`）⇒ 原样右移一格继续（`left`）。

`done` / `bad` 上 `δ` 是 `stay` 自环，故 `SeqTM.WF` 成立。**带子一格不改**：`δ` 的
第二分量恒等于读到的符号，且只在 `go` 上偶尔 `stay`。

## `+2` 的来历（与 L5i/L5l 的 `δ` 语义对齐）

`δ : Q → Γ → Q × Γ × Dir` 是「读一格 / 写一格 / 移一格」**三合一但只能做一次移动**：
一步之内不能既「走一格」又「认出新格子上的符号」。所以左侧距离 `d` 处是 `start` 时：

* `d + 1` 步：第一步离开当前格，第 `d` 步走到 `start` 的左邻，第 `d + 1` 步**踩上 `start`**
  （此时状态还是 `go`，`rewind_reach`）；
* 再 `1` 步：在 `go` 上**认出** `start` 才进 `done`（`rewind_run`）。

合计 `d + 2`，且 `d + 1` 步时尚未 accept（`rewind_not_accept`，故「恰」成立）。
这与 `SeekTM.seek_run` 的 `(d + 1) + 1` 同构。

## 判据

零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace RewindTM

open PvsNP.TapeV2
open PvsNP.ShiftV2TM (tapeΓ tapeΓ_eq)

set_option autoImplicit false

/-- 机器字母表：`none` = 空白。 -/
abbrev Γ : Type := Option V2Sym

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
def rewindTM : TM St Γ where
  start := .go
  accept := .done
  reject := .bad
  blank := none
  inp := fun _ => none
  δ := δ

/-! ## 1. `δ` 的化简（`go` 分三支；停机态 `stay`） -/

@[simp] theorem blank_eq : rewindTM.blank = none := rfl

theorem δ_go_none : rewindTM.δ .go none = (.bad, none, Dir.stay) := rfl

theorem δ_go_start :
    rewindTM.δ .go (some V2Sym.start) = (.done, some V2Sym.start, Dir.stay) := rfl

theorem δ_go_left {s : V2Sym} (hs : s ≠ V2Sym.start) :
    rewindTM.δ .go (some s) = (.go, some s, Dir.left) := by
  change δ .go (some s) = (.go, some s, Dir.left)
  cases s with
  | start => exact absurd rfl hs
  | d n => rfl
  | hd n => rfl
  | endCfg => rfl
  | endSt => rfl
  | st n => rfl

theorem δ_done (a : Γ) : rewindTM.δ .done a = (.done, a, Dir.stay) := rfl

theorem δ_bad (a : Γ) : rewindTM.δ .bad a = (.bad, a, Dir.stay) := rfl

/-! ## 2. 单步展开 -/

@[simp] theorem run_one (c : Cfg St Γ) : rewindTM.run 1 c = rewindTM.step c := rfl

/-- `go` 不是停机态。 -/
theorem go_not_halted (L : List Γ) (a : Γ) (R : List Γ) :
    ¬ rewindTM.halted ⟨.go, L, a, R⟩ := by
  simp [TM.halted, rewindTM]

/-- `go` 且读头是 `start` ⇒ 一步进 accept，读头留着。 -/
theorem step_go_start (L R : List Γ) :
    rewindTM.step ⟨.go, L, some V2Sym.start, R⟩ = ⟨.done, L, some V2Sym.start, R⟩ := by
  have hn := go_not_halted L (some V2Sym.start) R
  have hδ : rewindTM.δ .go (some V2Sym.start) = (.done, some V2Sym.start, Dir.stay) :=
    δ_go_start
  simp [TM.step, hn, hδ]

/-- `go` 且读头是空白 ⇒ 一步进 reject，带子不动。 -/
theorem step_go_none (L R : List Γ) :
    rewindTM.step ⟨.go, L, none, R⟩ = ⟨.bad, L, none, R⟩ := by
  have hn := go_not_halted L none R
  have hδ : rewindTM.δ .go none = (.bad, none, Dir.stay) := δ_go_none
  simp [TM.step, hn, hδ]

/-- `go` 且读头是普通符号（非 `start`、非空白）⇒ 原样回写、左移一格。 -/
theorem step_go_left_cons {b : Γ} {L' : List Γ} {s : V2Sym} (hs : s ≠ V2Sym.start)
    (R : List Γ) :
    rewindTM.step ⟨.go, b :: L', some s, R⟩ = ⟨.go, L', b, some s :: R⟩ := by
  have hn := go_not_halted (b :: L') (some s) R
  have hδ : rewindTM.δ .go (some s) = (.go, some s, Dir.left) := δ_go_left hs
  simp [TM.step, hn, hδ]

/-! ## 3. 两个「空白」步（拒绝路径） -/

/-- 读头已在空白上：一步 reject，带子一字不变。 -/
theorem rewind_reject (L R : List Γ) :
    (rewindTM.run 1 ⟨.go, L, none, R⟩).state = .bad ∧
    tapeΓ (rewindTM.run 1 ⟨.go, L, none, R⟩) = tapeΓ (⟨.go, L, none, R⟩ : Cfg St Γ) := by
  refine ⟨?_, ?_⟩
  · rw [run_one, step_go_none]
  · rw [run_one, step_go_none]
    simp [tapeΓ]

/-- 从写区最左格继续左移：头落到带外空白，**下一**步 reject。
只读不写，故「带子内容」仅多一格空白（与 `SeekTM.reject_blank_cfg` 同口径）。 -/
theorem rewind_reject_left {s : V2Sym} (hs : s ≠ V2Sym.start) (R : List Γ) :
    (rewindTM.run 2 ⟨.go, [], some s, R⟩).state = .bad ∧
    tapeΓ (rewindTM.run 2 ⟨.go, [], some s, R⟩)
      = none :: tapeΓ (⟨.go, [], some s, R⟩ : Cfg St Γ) := by
  have h1 : rewindTM.step ⟨.go, [], some s, R⟩ = ⟨.go, [], none, some s :: R⟩ := by
    have hn := go_not_halted [] (some s) R
    have hδ : rewindTM.δ .go (some s) = (.go, some s, Dir.left) := δ_go_left hs
    simp [TM.step, hn, hδ]
  have h2 : rewindTM.step ⟨.go, [], none, some s :: R⟩ = ⟨.bad, [], none, some s :: R⟩ :=
    step_go_none [] (some s :: R)
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
    simp only [run_one]
    rw [h1, h2]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
    simp only [run_one]
    rw [h1, h2]
    simp [tapeΓ]

/-! ## 4. 左扫成段：`d + 1` 步踩上 `start`，再 1 步 accept -/

/-- **扫到那一刻**：左侧距离 `xs.length` 处是 `start` 时，`xs.length + 1` 步后读头
正压在 `start` 上（状态仍是 `go`，还没认）。 -/
theorem rewind_reach : ∀ (xs : List Γ) (a : Γ) (M R : List Γ),
    (∀ x ∈ xs, x ≠ some V2Sym.start ∧ x ≠ none) → a ≠ some V2Sym.start → a ≠ none →
    rewindTM.run (xs.length + 1) ⟨.go, xs ++ some V2Sym.start :: M, a, R⟩
      = ⟨.go, M, some V2Sym.start, xs.reverse ++ a :: R⟩
  | [], a, M, R, _, ha, han => by
    have hstep : rewindTM.step ⟨.go, ([] : List Γ) ++ some V2Sym.start :: M, a, R⟩
        = ⟨.go, M, some V2Sym.start, a :: R⟩ := by
      cases a with
      | none => exact absurd rfl han
      | some s =>
        have hs : s ≠ V2Sym.start := fun h => ha (by rw [h])
        simpa using step_go_left_cons (b := some V2Sym.start) (L' := M) hs R
    rw [show ([] : List Γ).length + 1 = 1 from rfl, run_one, hstep]
    simp
  | x :: xs', a, M, R, hxs, ha, han => by
    have hx : x ≠ some V2Sym.start ∧ x ≠ none := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs', y ≠ some V2Sym.start ∧ y ≠ none :=
      fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    cases a with
    | none => exact absurd rfl han
    | some s =>
      have hs : s ≠ V2Sym.start := fun h => ha (by rw [h])
      have hstep : rewindTM.step ⟨.go, (x :: xs') ++ some V2Sym.start :: M, some s, R⟩
          = ⟨.go, xs' ++ some V2Sym.start :: M, x, some s :: R⟩ :=
        step_go_left_cons (b := x) (L' := xs' ++ some V2Sym.start :: M) hs R
      have hrec := rewind_reach xs' x M (some s :: R) hxs' hx.1 hx.2
      have hlen : (x :: xs').length + 1 = 1 + (xs'.length + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen, TM.run_add]
      simp only [run_one]
      rw [hstep, hrec]
      simp [List.reverse_cons, List.append_assoc]

/-- **精确落点**：`xs.length + 2` 步后进 accept，`start` 上，左右带逐字确定。 -/
theorem rewind_run (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V2Sym.start ∧ x ≠ none)
    (ha : a ≠ some V2Sym.start) (han : a ≠ none) :
    rewindTM.run (xs.length + 2) ⟨.go, xs ++ some V2Sym.start :: M, a, R⟩
      = ⟨.done, M, some V2Sym.start, xs.reverse ++ a :: R⟩ := by
  have hreach := rewind_reach xs a M R hxs ha han
  rw [show xs.length + 2 = (xs.length + 1) + 1 from by omega, TM.run_add, hreach, run_one,
    step_go_start]

/-- **恰**：`xs.length + 1` 步时还没 accept（状态是 `go`）。 -/
theorem rewind_not_accept (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V2Sym.start ∧ x ≠ none)
    (ha : a ≠ some V2Sym.start) (han : a ≠ none) :
    (rewindTM.run (xs.length + 1) ⟨.go, xs ++ some V2Sym.start :: M, a, R⟩).state ≠ .done := by
  rw [rewind_reach xs a M R hxs ha han]
  simp

/-- **带子逐字不变**（接受路径）：`tapeΓ` 起点 = 终点。 -/
theorem rewind_tape_eq (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V2Sym.start ∧ x ≠ none)
    (ha : a ≠ some V2Sym.start) (han : a ≠ none) :
    tapeΓ (rewindTM.run (xs.length + 2) ⟨.go, xs ++ some V2Sym.start :: M, a, R⟩)
      = tapeΓ (⟨.go, xs ++ some V2Sym.start :: M, a, R⟩ : Cfg St Γ) := by
  rw [rewind_run xs a M R hxs ha han]
  simp [tapeΓ, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- **步数上界**：`d + 2 ≤ 带长 + 2`。 -/
theorem rewind_steps_le (xs : List Γ) (a : Γ) (M R : List Γ) :
    xs.length + 2
      ≤ (tapeΓ (⟨.go, xs ++ some V2Sym.start :: M, a, R⟩ : Cfg St Γ)).length + 2 := by
  rw [tapeΓ_eq]
  simp only [List.length_append, List.length_reverse, List.length_cons]
  omega

/-! ## 5. 良形（`SeqTM.WF`） -/

theorem rewind_wf : SeqTM.WF rewindTM := by
  intro q a hq
  rcases hq with rfl | rfl
  · exact δ_done a
  · exact δ_bad a

/-! ## 6. 小测（`decide`，非 `native_decide`） -/

example : (rewindTM.step ⟨.go, [], some V2Sym.start, []⟩).state = .done := by decide

example : (rewindTM.step ⟨.go, [], none, []⟩).state = .bad := by decide

example : (rewindTM.step ⟨.go, [some (.d 3)], some (.hd 7), []⟩).state = .go := by decide

example : (rewindTM.step ⟨.bad, [some V2Sym.start], some (.d 1), []⟩).state = .bad := by decide

end RewindTM
end PvsNP
