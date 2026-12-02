import PvsNP.RewindV3TM

/-!
# L7al · 回首页机 accept 前不撞停机态（`rewindV3_not_halted_before`）

交接卡：`CARD_L7al_回首页不提前停.md`。

`rewindV3_reach` 只给终点（`xs.length + 1` 步踩上 `start` 仍在 `.go`），
`rewindV3_not_accept` 只给最后一步不是 `.done`。四段（`rew2/rew3/rew4/rew5`）需要的是**全程**：

> 对任意 `i ≤ xs.length + 1`，`run i` 的状态恒为 `.go`。

做法：对 `xs` 归纳、对 `i` 分 `0 / k+1`；左扫途中读头是 `start` 以外的符号
（或空白以外的符号），`δ` 必走 `step_go_left_cons`，状态只有 `.go → .go`。
同时给出精确配置 `rewindV3_run_go`（任意 `i`）。

判据：零 `sorry` / `admit` / 新 `axiom` / `native_decide`。
-/

namespace PvsNP
namespace RewindV3TM

open PvsNP.TapeV3

set_option autoImplicit false

/-- `(l ++ [x]).headD d = l.headD x`：拼接单元素不改变「首个元素」。 -/
theorem headD_append_singleton {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).headD d = l.headD x := by
  cases l with
  | nil => rfl
  | cons y ys => rfl

/-- **全程 `.go`**：从入口配置出发，只要步数 `i ≤ xs.length + 1`，状态恒为 `.go`
（左扫途中还没认 `start`，不可能提前进 `.done` / `.bad`）。 -/
theorem rewindV3_not_halted_before : ∀ (xs : List Γ) (a : Γ) (M R : List Γ),
    (∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none) → a ≠ some V3Sym.start →
    a ≠ none → ∀ i, i ≤ xs.length + 1 →
      (rewindV3TM.run i ⟨.go, xs ++ some V3Sym.start :: M, a, R⟩).state = .go
  | [], a, M, R, _, ha, han, i, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · rfl
    · cases a with
      | none => exact absurd rfl han
      | some s =>
        have hs : s ≠ V3Sym.start := fun h => ha (by rw [h])
        show (rewindV3TM.step
            ⟨.go, ([] : List Γ) ++ some V3Sym.start :: M, some s, R⟩).state = .go
        simp only [List.nil_append]
        rw [step_go_left_cons (b := some V3Sym.start) (L' := M) hs R]
  | x :: xs', a, M, R, hxs, ha, han, i, hi => by
    cases i with
    | zero => rfl
    | succ k =>
      have hx : x ≠ some V3Sym.start ∧ x ≠ none := hxs x (List.mem_cons_self ..)
      have hxs' : ∀ y ∈ xs', y ≠ some V3Sym.start ∧ y ≠ none :=
        fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hk : k ≤ xs'.length + 1 := by
        simp only [List.length_cons] at hi
        omega
      cases a with
      | none => exact absurd rfl han
      | some s =>
        have hs : s ≠ V3Sym.start := fun h => ha (by rw [h])
        have hstep : rewindV3TM.step
            ⟨.go, (x :: xs') ++ some V3Sym.start :: M, some s, R⟩
            = ⟨.go, xs' ++ some V3Sym.start :: M, x, some s :: R⟩ :=
          step_go_left_cons (b := x) (L' := xs' ++ some V3Sym.start :: M) hs R
        show (rewindV3TM.run k (rewindV3TM.step
            ⟨.go, (x :: xs') ++ some V3Sym.start :: M, some s, R⟩)).state = .go
        rw [hstep]
        exact rewindV3_not_halted_before xs' x M (some s :: R) hxs' hx.1 hx.2 k hk

/-- **`k + 1` 步的精确配置**（`k + 1 ≤ xs.length`）：左带剩 `xs.drop (k+1)`；
读头是刚扫过的第 `k+1` 个符号（`k = 0` 时是原读头 `a`）；
右带 = 已扫过的 `k` 个符号（近→远）再 `a`、再原 `R`。 -/
theorem rewindV3_run_go_succ : ∀ (xs : List Γ) (a : Γ) (M R : List Γ),
    (∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none) → a ≠ some V3Sym.start →
    a ≠ none → ∀ k, k + 1 ≤ xs.length →
      rewindV3TM.run (k + 1) ⟨.go, xs ++ some V3Sym.start :: M, a, R⟩ =
        ⟨.go, xs.drop (k + 1) ++ some V3Sym.start :: M,
          (xs.take (k + 1)).reverse.headD a,
          (xs.take k).reverse ++ a :: R⟩
  | [], a, M, R, _, _, _, k, hk => by
    simp only [List.length_nil] at hk
    omega
  | x :: xs', a, M, R, hxs, ha, han, k, hk => by
    have hx : x ≠ some V3Sym.start ∧ x ≠ none := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs', y ≠ some V3Sym.start ∧ y ≠ none :=
      fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    cases k with
    | zero =>
      cases a with
      | none => exact absurd rfl han
      | some s =>
        have hs : s ≠ V3Sym.start := fun h => ha (by rw [h])
        have hstep : rewindV3TM.step
            ⟨.go, (x :: xs') ++ some V3Sym.start :: M, some s, R⟩
            = ⟨.go, xs' ++ some V3Sym.start :: M, x, some s :: R⟩ :=
          step_go_left_cons (b := x) (L' := xs' ++ some V3Sym.start :: M) hs R
        show rewindV3TM.step
            ⟨.go, (x :: xs') ++ some V3Sym.start :: M, some s, R⟩ = _
        rw [hstep]
        simp [List.drop_succ_cons, List.take_succ_cons]
    | succ j =>
      have hk' : j + 1 ≤ xs'.length := by
        simp only [List.length_cons] at hk
        omega
      cases a with
      | none => exact absurd rfl han
      | some s =>
        have hs : s ≠ V3Sym.start := fun h => ha (by rw [h])
        have hstep : rewindV3TM.step
            ⟨.go, (x :: xs') ++ some V3Sym.start :: M, some s, R⟩
            = ⟨.go, xs' ++ some V3Sym.start :: M, x, some s :: R⟩ :=
          step_go_left_cons (b := x) (L' := xs' ++ some V3Sym.start :: M) hs R
        have ih := rewindV3_run_go_succ xs' x M (some s :: R) hxs' hx.1 hx.2 j hk'
        show rewindV3TM.run (j + 1) (rewindV3TM.step
            ⟨.go, (x :: xs') ++ some V3Sym.start :: M, some s, R⟩) = _
        rw [hstep, ih]
        simp [List.drop_succ_cons, List.take_succ_cons, List.append_assoc]

/-- **任意 `i ≤ xs.length` 的精确配置**（`i = 0` 即原配置；`i = k+1` 见上一引理）。 -/
theorem rewindV3_run_go (xs : List Γ) (a : Γ) (M R : List Γ)
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    ∀ i, i ≤ xs.length →
      rewindV3TM.run i ⟨.go, xs ++ some V3Sym.start :: M, a, R⟩ =
        match i with
        | 0 => ⟨.go, xs ++ some V3Sym.start :: M, a, R⟩
        | k + 1 =>
          ⟨.go, xs.drop (k + 1) ++ some V3Sym.start :: M,
            (xs.take (k + 1)).reverse.headD a,
            (xs.take k).reverse ++ a :: R⟩ := by
  intro i hi
  cases i with
  | zero => rfl
  | succ k => exact rewindV3_run_go_succ xs a M R hxs ha han k hi

/-! ## 小测（`decide`，非 `native_decide`） -/

/-- `xs` 长 3：前 3 步仍 `.go`（卡上的判据）。 -/
example :
    (rewindV3TM.run 3
      ⟨.go, [some .sep, some .hd, some (.b 0), some .start], some (.b 1), []⟩).state
      = .go := by decide

/-- 第 4 步（`xs.length + 1 = 3 + 1`）仍 `.go`；第 5 步才 `.done`。 -/
example :
    (rewindV3TM.run 4
      ⟨.go, [some .sep, some .hd, some (.b 0), some .start], some (.b 1), []⟩).state
      = .go := by decide

example :
    (rewindV3TM.run 5
      ⟨.go, [some .sep, some .hd, some (.b 0), some .start], some (.b 1), []⟩).state
      = .done := by decide

/-- 定理用在具体输入上（术语级，非 `decide`）：3 步后仍是 `.go`。 -/
example :
    (rewindV3TM.run 3
      ⟨.go, [some .sep, some .hd, some (.b 0)] ++ some .start :: [],
        some (.b 1), []⟩).state = .go :=
  rewindV3_not_halted_before [some .sep, some .hd, some (.b 0)] (some (.b 1)) []
    ([] : List Γ) (by decide) (by decide) (by decide) 3 (by decide)

/-- `run_go` 在 `i = 2` 上的落点。 -/
example :
    rewindV3TM.run 2
      ⟨.go, [some .sep, some .hd, some (.b 0)] ++ some .start :: [],
        some (.b 1), []⟩ =
      ⟨.go, [some (.b 0), some .start], some .hd, [some .sep, some (.b 1)]⟩ := by
  have h := rewindV3_run_go [some .sep, some .hd, some (.b 0)] (some (.b 1)) []
    ([] : List Γ) (by decide) (by decide) (by decide) 2 (by decide)
  simpa using h

end RewindV3TM
end PvsNP
