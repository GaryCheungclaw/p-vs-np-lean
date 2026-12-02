import PvsNP.TapeV3
import PvsNP.SeqTM

/-!
# L7s · 回 `hd` 机 `seekHdLeftTM`（V3 布局上左扫到 `hd`）

交接卡：`CARD_L7s_回hd.md`。`WriteHeadV3TM` 写完后读头停在头值格之后，而
`ShiftRightV3TM` / `ShiftLeftV3TM` 要求**读头正压在 `hd` 上**。本机是相位间的胶水：
**只往左扫，碰到 `hd` 就停**（`hd` 必在头值格左侧，故左扫足够）。

## 机器（字母表 `Γ = Option V3Sym`，3 状态）

`go`：看当前格——
* 是 `some .hd` ⇒ 进 `done`（accept，读头停在 `hd` 上，`stay`）；
* 是 `none`（空白）⇒ 进 `bad`（reject，`stay`，一字不动）；
* 其它（`b x` / `sep` / `start` / `endCfg` / `endSt`）⇒ 原样左移一格继续。

`done` / `bad` 上 `δ` 是 `stay` 自环。**带子一格不改**。

⚠️ 调用者需保证当前读头在 `hd` **右侧**；本机不向右找。

## `+2` 的来历

`δ` 一步只能「读一格 / 写一格 / 移一格」选一个。左侧距离 `d` 处是 `hd` 时：

* `d + 1` 步：依次左移，第 `d + 1` 步**踩上 `hd`**（状态仍 `go`，`reach`）；
* 再 `1` 步：在 `go` 上**认出** `hd` 才进 `done`（`run`）。

合计 `d + 2`；且 `d + 1` 步时尚未 accept（`not_accept`），故「恰」成立。

## 判据

零 `sorry` / `admit` / 新 `axiom` / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace SeekHdV3TM

open PvsNP.TapeV3

set_option autoImplicit false

/-- 机器字母表：`none` = 空白。 -/
abbrev Γ : Type := Option V3Sym

/-- 状态：`go` 左扫；`done` 命中 `hd`；`bad` 撞空白。 -/
inductive St : Type
  | go | done | bad
  deriving DecidableEq, Repr

/-- 转移函数。`go` 上：`hd` ⇒ accept，空白 ⇒ reject，其余左移并原样回写。 -/
def δ : St → Γ → St × Γ × Dir
  | .go, a => match a with
      | none => (.bad, none, .stay)
      | some .hd => (.done, some .hd, .stay)
      | some s => (.go, some s, .left)
  | .done, a => (.done, a, .stay)
  | .bad, a => (.bad, a, .stay)

/-- **回 `hd` 机**：从任意位置一路左移，遇到 `hd` 停 accept；撞空白 reject。 -/
def seekHdLeftTM : TM St Γ where
  start := .go
  accept := .done
  reject := .bad
  blank := none
  inp := fun _ => none
  δ := δ

/-- 带子内容（左带反向 ++ 读头格 ++ 右带），与 `RewindV3TM.tapeΓ` 同口径。 -/
def tapeΓ {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

@[simp] theorem tapeΓ_eq {Q : Type} (q : Q) (L : List Γ) (a : Γ) (R : List Γ) :
    tapeΓ (⟨q, L, a, R⟩ : Cfg Q Γ) = L.reverse ++ a :: R := rfl

/-! ## 1. `δ` 的化简 -/

@[simp] theorem blank_eq : seekHdLeftTM.blank = none := rfl

theorem δ_go_none : seekHdLeftTM.δ .go none = (.bad, none, Dir.stay) := rfl

theorem δ_go_hd :
    seekHdLeftTM.δ .go (some V3Sym.hd) = (.done, some V3Sym.hd, Dir.stay) := rfl

theorem δ_go_left {s : V3Sym} (hs : s ≠ V3Sym.hd) :
    seekHdLeftTM.δ .go (some s) = (.go, some s, Dir.left) := by
  change δ .go (some s) = (.go, some s, Dir.left)
  cases s with
  | hd => exact absurd rfl hs
  | b n => rfl
  | sep => rfl
  | start => rfl
  | endCfg => rfl
  | endSt => rfl

theorem δ_done (a : Γ) : seekHdLeftTM.δ .done a = (.done, a, Dir.stay) := rfl

theorem δ_bad (a : Γ) : seekHdLeftTM.δ .bad a = (.bad, a, Dir.stay) := rfl

/-! ## 2. 单步展开 -/

@[simp] theorem run_one (c : Cfg St Γ) : seekHdLeftTM.run 1 c = seekHdLeftTM.step c := rfl

/-- `go` 不是停机态。 -/
theorem go_not_halted (L : List Γ) (a : Γ) (R : List Γ) :
    ¬ seekHdLeftTM.halted ⟨.go, L, a, R⟩ := by
  simp [TM.halted, seekHdLeftTM]

/-- `go` 且读头是 `hd` ⇒ 一步进 accept，读头留着。 -/
theorem step_go_hd (L R : List Γ) :
    seekHdLeftTM.step ⟨.go, L, some V3Sym.hd, R⟩
      = ⟨.done, L, some V3Sym.hd, R⟩ := by
  have hn := go_not_halted L (some V3Sym.hd) R
  have hδ : seekHdLeftTM.δ .go (some V3Sym.hd) = (.done, some V3Sym.hd, Dir.stay) :=
    δ_go_hd
  simp [TM.step, TM.move, hn, hδ]

/-- `go` 且读头是空白 ⇒ 一步进 reject，带子不动。 -/
theorem step_go_none (L R : List Γ) :
    seekHdLeftTM.step ⟨.go, L, none, R⟩ = ⟨.bad, L, none, R⟩ := by
  have hn := go_not_halted L none R
  have hδ : seekHdLeftTM.δ .go none = (.bad, none, Dir.stay) := δ_go_none
  simp [TM.step, TM.move, hn, hδ]

/-- `go` 且读头是普通符号（非 `hd`、非空白）⇒ 原样回写、左移一格。 -/
theorem step_go_left_cons {b : Γ} {L' : List Γ} {s : V3Sym} (hs : s ≠ V3Sym.hd)
    (R : List Γ) :
    seekHdLeftTM.step ⟨.go, b :: L', some s, R⟩ = ⟨.go, L', b, some s :: R⟩ := by
  have hn := go_not_halted (b :: L') (some s) R
  have hδ : seekHdLeftTM.δ .go (some s) = (.go, some s, Dir.left) := δ_go_left hs
  simp [TM.step, TM.move, hn, hδ]

/-! ## 3. 拒绝路径：撞空白 1 步 reject，带子不变 -/

theorem seekHdLeft_reject (L R : List Γ) :
    (seekHdLeftTM.run 1 ⟨.go, L, none, R⟩).state = .bad ∧
    tapeΓ (seekHdLeftTM.run 1 ⟨.go, L, none, R⟩)
      = tapeΓ (⟨.go, L, none, R⟩ : Cfg St Γ) := by
  refine ⟨?_, ?_⟩
  · rw [run_one, step_go_none]
  · rw [run_one, step_go_none]
    simp [tapeΓ]

/-! ## 4. 左扫成段：`d + 1` 步踩上 `hd`，再 1 步 accept -/

/-- **扫到那一刻**：左侧距离 `xs.length` 处是 `hd` 时，`xs.length + 1` 步后读头
正压在 `hd` 上（状态仍是 `go`，还没认）。 -/
theorem seekHdLeft_reach : ∀ (xs : List Γ) (a : Γ) (M R : List Γ),
    (∀ x ∈ xs, x ≠ some V3Sym.hd ∧ x ≠ none) → a ≠ some V3Sym.hd → a ≠ none →
    seekHdLeftTM.run (xs.length + 1) ⟨.go, xs ++ some V3Sym.hd :: M, a, R⟩
      = ⟨.go, M, some V3Sym.hd, xs.reverse ++ a :: R⟩
  | [], a, M, R, _, ha, han => by
    have hstep : seekHdLeftTM.step ⟨.go, ([] : List Γ) ++ some V3Sym.hd :: M, a, R⟩
        = ⟨.go, M, some V3Sym.hd, a :: R⟩ := by
      cases a with
      | none => exact absurd rfl han
      | some s =>
        have hs : s ≠ V3Sym.hd := fun h => ha (by rw [h])
        simpa using step_go_left_cons (b := some V3Sym.hd) (L' := M) hs R
    rw [show ([] : List Γ).length + 1 = 1 from rfl, run_one, hstep]
    simp
  | x :: xs', a, M, R, hxs, ha, han => by
    have hx : x ≠ some V3Sym.hd ∧ x ≠ none := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs', y ≠ some V3Sym.hd ∧ y ≠ none :=
      fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    cases a with
    | none => exact absurd rfl han
    | some s =>
      have hs : s ≠ V3Sym.hd := fun h => ha (by rw [h])
      have hstep : seekHdLeftTM.step ⟨.go, (x :: xs') ++ some V3Sym.hd :: M, some s, R⟩
          = ⟨.go, xs' ++ some V3Sym.hd :: M, x, some s :: R⟩ :=
        step_go_left_cons (b := x) (L' := xs' ++ some V3Sym.hd :: M) hs R
      have hrec := seekHdLeft_reach xs' x M (some s :: R) hxs' hx.1 hx.2
      have hlen : (x :: xs').length + 1 = 1 + (xs'.length + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen, TM.run_add]
      simp only [run_one]
      rw [hstep, hrec]
      simp [List.reverse_cons, List.append_assoc]

/-- **精确落点**：`xs.length + 2` 步后进 accept，`hd` 上，左右带逐字确定。 -/
theorem seekHdLeft_run (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.hd ∧ x ≠ none)
    (ha : a ≠ some V3Sym.hd) (han : a ≠ none) :
    seekHdLeftTM.run (xs.length + 2) ⟨.go, xs ++ some V3Sym.hd :: M, a, R⟩
      = ⟨.done, M, some V3Sym.hd, xs.reverse ++ a :: R⟩ := by
  have hreach := seekHdLeft_reach xs a M R hxs ha han
  rw [show xs.length + 2 = (xs.length + 1) + 1 from by omega, TM.run_add, hreach, run_one,
    step_go_hd]

/-- **恰**：`xs.length + 1` 步时还没 accept（状态是 `go`）。 -/
theorem seekHdLeft_not_accept (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.hd ∧ x ≠ none)
    (ha : a ≠ some V3Sym.hd) (han : a ≠ none) :
    (seekHdLeftTM.run (xs.length + 1)
      ⟨.go, xs ++ some V3Sym.hd :: M, a, R⟩).state ≠ .done := by
  rw [seekHdLeft_reach xs a M R hxs ha han]
  simp

/-- **带子逐字不变**（接受路径）：`tapeΓ` 起点 = 终点。 -/
theorem seekHdLeft_tape_eq (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.hd ∧ x ≠ none)
    (ha : a ≠ some V3Sym.hd) (han : a ≠ none) :
    tapeΓ (seekHdLeftTM.run (xs.length + 2) ⟨.go, xs ++ some V3Sym.hd :: M, a, R⟩)
      = tapeΓ (⟨.go, xs ++ some V3Sym.hd :: M, a, R⟩ : Cfg St Γ) := by
  rw [seekHdLeft_run xs a M R hxs ha han]
  simp [tapeΓ, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- **步数上界**：`d + 2 ≤ 带长 + 2`。 -/
theorem seekHdLeft_steps_le (xs : List Γ) (a : Γ) (M R : List Γ) :
    xs.length + 2
      ≤ (tapeΓ (⟨.go, xs ++ some V3Sym.hd :: M, a, R⟩ : Cfg St Γ)).length + 2 := by
  rw [tapeΓ_eq]
  simp only [List.length_append, List.length_reverse, List.length_cons]
  omega

/-! ## 5. 良形（`SeqTM.WF`） -/

theorem seekHdLeft_wf : SeqTM.WF seekHdLeftTM := by
  intro q a hq
  rcases hq with rfl | rfl
  · exact δ_done a
  · exact δ_bad a

/-! ## 6. 小测（`decide`，非 `native_decide`） -/

example : (seekHdLeftTM.step ⟨.go, [], some V3Sym.hd, []⟩).state = .done := by decide

example : (seekHdLeftTM.step ⟨.go, [], none, []⟩).state = .bad := by decide

example : (seekHdLeftTM.step ⟨.go, [some (.b 1)], some (.sep), []⟩).state = .go := by decide

example : (seekHdLeftTM.step ⟨.bad, [some V3Sym.hd], some (.sep), []⟩).state = .bad := by
  decide

/-- d = 2：`hd` 距读头 2 格（左带 `[sep, hd]`，近→远）⇒ 恰 4 步 accept（2 + 2）。 -/
example :
    (seekHdLeftTM.run 4 ⟨.go, [some .sep, some .hd], some (.b 0), [some (.endCfg)]⟩).state
      = .done := by decide

/-- d = 2 的落点：读头停在 `hd`，左带清空到底，路过符号按远→近翻到右侧。 -/
example :
    seekHdLeftTM.run 4 ⟨.go, [some .sep, some .hd], some (.b 0), [some (.endCfg)]⟩
      = ⟨.done, [], some .hd, [some .sep, some (.b 0), some .endCfg]⟩ := by
  decide

end SeekHdV3TM
end PvsNP
