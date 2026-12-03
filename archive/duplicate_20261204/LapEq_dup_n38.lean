import PvsNP.LapMachine

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# N38 整趟等式：三条搬运归纳 → `run (2n + 14) = 归位格局`（双侧紧）

`LapMachine.lean`（N37）把定位腿 / 6 格核 / 归位腿串成了一台真机器 `N`，
逐腿单步全证 + 端到端 `#eval` 双侧紧（6 格 → 26 = 2·6+14，9 格 → 32），
但**没有**把加号拼成一条等式定理。本文件补上那三条纯搬运归纳：

1. `n_scan_run`   ：定位腿 `run pre.length`（`pre` 全是 `sy/sep`，头不碰状态格）；
2. `n_scan2_run`  ：过窗腿 `run mid.length`（`mid` 全非 `blank`，走到带尾空白）；
3. `n_back_run`   ：归位腿 `run (ys.length + 2)`（`ys` 全非哨兵，末格是哨兵 `none`），
   外加 `n_back_run_pred`（少一步：还没停机，`state = back`）。

拼成 `lap_run`：

```
run (2 * tape.length + 14) ⟨scan0, [], none, pre ++ [st q] ++ 窗 ++ post⟩
  = ⟨home, [], none, pre ++ 窗输出 ++ post ++ [blank]⟩
```

以及紧的那一半 `lap_run_pred`：`2 * tape.length + 13` 步时 `state = back`（未停机），
故 `2n + 14` 是**最小**停机步数（等式，不是上界）。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件，未改任何既有文件。
-/

namespace PvsNP

noncomputable section

variable {k m : ℕ}

/-! ## §1 搬运谓词与单步 -/

/-- 定位腿能「踩着走过去」的格子：数据格或分隔格（不是状态格、不是空白、不是哨兵）。 -/
inductive OKscan : NAlpha k m → Prop where
  | sy (a : Fin m) : OKscan (some (Cell.sy a))
  | sep : OKscan (some Cell.sep)

/-- 任一格 → 一定不是 `blank`（过窗腿用的谓词，直接写不等式即可）。 -/
abbrev NonBlank (x : NAlpha k m) : Prop := x ≠ some Cell.blank

/-- `scan0` 在哨兵上右移一步（含右带空的情形）：结果写成 `mzip`。 -/
theorem step_scan0 (M : TM (Fin k) (Fin m)) (tape : List (NAlpha k m)) :
    (N M).step ⟨.scan0, [], none, tape⟩ = mzip .scan [none] tape := by
  cases tape with
  | nil => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
  | cons x xs => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]

/-- `scan` 踩一格可搬格（`sy/sep`）右移一步，结果写成 `mzip`。 -/
theorem step_scan_ok (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (x : NAlpha k m)
    (hx : OKscan x) (rest : List (NAlpha k m)) :
    (N M).step ⟨.scan, l, x, rest⟩ = mzip .scan (x :: l) rest := by
  cases hx with
  | sy a =>
      cases rest with
      | nil => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
      | cons y ys => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
  | sep =>
      cases rest with
      | nil => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
      | cons y ys => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]

/-- `scan2` 踩一格非空白格右移一步，结果写成 `mzip`（`none` 也走这条兜底，右移）。 -/
theorem step_scan2_ne (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (x : NAlpha k m)
    (hx : NonBlank x) (rest : List (NAlpha k m)) :
    (N M).step ⟨.scan2, l, x, rest⟩ = mzip .scan2 (x :: l) rest := by
  cases x with
  | none =>
      cases rest with
      | nil => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
      | cons y ys => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
  | some c =>
      cases c with
      | st q =>
          cases rest with
          | nil => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
          | cons y ys => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
      | sy a =>
          cases rest with
          | nil => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
          | cons y ys => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
      | sep =>
          cases rest with
          | nil => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
          | cons y ys => simp [mzip, N, nDelta, TM.step, TM.halted, TM.move]
      | blank => exact absurd rfl hx

/-- `back` 在哨兵格（左邻是 `none`、头是 `some c`）上左移一步：头落到哨兵上，左带清空。 -/
theorem step_back_sentinel (M : TM (Fin k) (Fin m)) (c : Cell k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.back, [none], some c, xs⟩ = ⟨.back, [], none, some c :: xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-! ## §2 三条搬运归纳 -/

/-- **定位腿**（逐格归纳）：从「头在第 1 个可搬格」走到「头在状态格」，
正好 `pre.length` 步，走过的格子原样反扣到左带。

`mzip .scan l (pre ++ b :: bs)` 表示头在 `pre` 的第一个格（`pre` 非空时）。 -/
theorem n_scan_run (M : TM (Fin k) (Fin m)) :
    ∀ (pre : List (NAlpha k m)) (l : List (NAlpha k m)) (b : NAlpha k m) (bs : List (NAlpha k m)),
      (∀ x ∈ pre, OKscan x) →
      (N M).run pre.length (mzip .scan l (pre ++ b :: bs))
        = ⟨.scan, pre.reverse ++ l, b, bs⟩ := by
  intro pre
  induction pre with
  | nil => intro l b bs _; rfl
  | cons x xs ih =>
      intro l b bs h
      have hx : OKscan x := h x (by simp)
      have hxs : ∀ y ∈ xs, OKscan y := fun y hy => h y (by simp [hy])
      rw [List.length_cons, List.cons_append, List.reverse_cons]
      rw [show mzip .scan l (x :: (xs ++ b :: bs)) = ⟨.scan, l, x, xs ++ b :: bs⟩ from rfl]
      rw [show xs.length + 1 = xs.length + 1 from rfl]
      rw [show (N M).run (xs.length + 1) ⟨.scan, l, x, xs ++ b :: bs⟩
            = (N M).run xs.length ((N M).step ⟨.scan, l, x, xs ++ b :: bs⟩) from rfl]
      rw [step_scan_ok M l x hx (xs ++ b :: bs)]
      rw [ih (x :: l) b bs hxs]
      simp

/-- **过窗腿**（逐格归纳）：从「头在窗内第 2 格」一路右行到带尾空白，
正好 `mid.length` 步（`mid` 全非 `blank`）。 -/
theorem n_scan2_run (M : TM (Fin k) (Fin m)) :
    ∀ (mid : List (NAlpha k m)) (l : List (NAlpha k m)), (∀ c ∈ mid, NonBlank c) →
      (N M).run mid.length (mzip .scan2 l mid)
        = ⟨.scan2, mid.reverse ++ l, some Cell.blank, []⟩ := by
  intro mid
  induction mid with
  | nil => intro l _; rfl
  | cons x xs ih =>
      intro l h
      have hx : NonBlank x := h x (by simp)
      have hxs : ∀ c ∈ xs, NonBlank c := fun c hc => h c (by simp [hc])
      rw [List.length_cons, List.reverse_cons]
      rw [show mzip .scan2 l (x :: xs) = ⟨.scan2, l, x, xs⟩ from rfl]
      rw [show (N M).run (xs.length + 1) ⟨.scan2, l, x, xs⟩
            = (N M).run xs.length ((N M).step ⟨.scan2, l, x, xs⟩) from rfl]
      rw [step_scan2_ne M l x hx xs]
      rw [ih (x :: l) hxs]
      simp

/-- **归位腿**（逐格归纳）：左带 `ys ++ [none]`、头在 `some c` 上，
走 `ys.length + 2` 步停在 `home`（吃掉 `ys` 全部 + 哨兵 + 最后那步停机）。 -/
theorem n_back_run (M : TM (Fin k) (Fin m)) :
    ∀ (ys : List (NAlpha k m)) (c : Cell k m) (xs : List (NAlpha k m)),
      (∀ y ∈ ys, ∃ d : Cell k m, y = some d) →
      (N M).run (ys.length + 2) ⟨.back, ys ++ [none], some c, xs⟩
        = ⟨.home, [], none, ys.reverse ++ some c :: xs⟩ := by
  intro ys
  induction ys with
  | nil =>
      intro c xs _
      simp only [List.length_nil, Nat.zero_add, List.nil_append, List.reverse_nil]
      rw [show (N M).run 2 ⟨.back, [(none : NAlpha k m)], some c, xs⟩
            = (N M).step ((N M).step ⟨.back, [(none : NAlpha k m)], some c, xs⟩) from rfl]
      rw [step_back_sentinel M c xs]
      rw [show (N M).step ⟨.back, [], (none : NAlpha k m), some c :: xs⟩
            = ⟨.home, [], none, some c :: xs⟩ from n_step_back_halt M (some c :: xs)]
  | cons a ys ih =>
      intro c xs h
      obtain ⟨d, rfl⟩ : ∃ d : Cell k m, a = some d := h a (by simp)
      have hys : ∀ y ∈ ys, ∃ d : Cell k m, y = some d := fun y hy => h y (by simp [hy])
      rw [List.length_cons, List.reverse_cons, List.cons_append]
      rw [show ys.length + 1 + 2 = (ys.length + 2) + 1 from by omega]
      rw [show (N M).run ((ys.length + 2) + 1) ⟨.back, some d :: (ys ++ [none]), some c, xs⟩
            = (N M).run (ys.length + 2) ((N M).step ⟨.back, some d :: (ys ++ [none]), some c, xs⟩) from rfl]
      rw [show (N M).step ⟨.back, some d :: (ys ++ [none]), some c, xs⟩
            = ⟨.back, ys ++ [none], some d, some c :: xs⟩ from
            n_step_back_some M d c (ys ++ [none]) xs]
      rw [ih d (some c :: xs) hys]
      simp

/-- **归位腿（少一步版）**：走 `ys.length + 1` 步、把头送到哨兵上，但**还没**停机
（`state = back`）。用来钉紧性。 -/
theorem n_back_run_pred (M : TM (Fin k) (Fin m)) :
    ∀ (ys : List (NAlpha k m)) (c : Cell k m) (xs : List (NAlpha k m)),
      (∀ y ∈ ys, ∃ d : Cell k m, y = some d) →
      (N M).run (ys.length + 1) ⟨.back, ys ++ [none], some c, xs⟩
        = ⟨.back, [], none, ys.reverse ++ some c :: xs⟩ := by
  intro ys
  induction ys with
  | nil =>
      intro c xs _
      simp only [List.length_nil, Nat.zero_add, List.nil_append, List.reverse_nil]
      rw [show (N M).run 1 ⟨.back, [(none : NAlpha k m)], some c, xs⟩
            = (N M).step ⟨.back, [(none : NAlpha k m)], some c, xs⟩ from rfl]
      rw [step_back_sentinel M c xs]
  | cons a ys ih =>
      intro c xs h
      obtain ⟨d, rfl⟩ : ∃ d : Cell k m, a = some d := h a (by simp)
      have hys : ∀ y ∈ ys, ∃ d : Cell k m, y = some d := fun y hy => h y (by simp [hy])
      rw [List.length_cons, List.reverse_cons, List.cons_append]
      rw [show ys.length + 1 + 1 = (ys.length + 1) + 1 from by omega]
      rw [show (N M).run ((ys.length + 1) + 1) ⟨.back, some d :: (ys ++ [none]), some c, xs⟩
            = (N M).run (ys.length + 1) ((N M).step ⟨.back, some d :: (ys ++ [none]), some c, xs⟩) from rfl]
      rw [show (N M).step ⟨.back, some d :: (ys ++ [none]), some c, xs⟩
            = ⟨.back, ys ++ [none], some d, some c :: xs⟩ from
            n_step_back_some M d c (ys ++ [none]) xs]
      rw [ih d (some c :: xs) hys]
      simp

/-- **掉头 + 归位**（合腿）：`scan2` 走到带尾空白后掉头，再一路左行归位、停机。
左带写成 `r ++ l₁ ++ [none]`（`r` 是刚走过的格子的反序），`r` 非空、格全是 `some`。

步数 = `r.length + l₁.length + 2`（掉头 1 + `r.length - 1` + `l₁` 的格 + 哨兵 + 停机 1）。 -/
theorem n_turn_back (M : TM (Fin k) (Fin m)) (l₁ : List (NAlpha k m)) :
    ∀ (r : List (NAlpha k m)) (xs : List (NAlpha k m)),
      (∀ c ∈ r, ∃ d : Cell k m, c = some d) →
      (∀ c ∈ l₁, ∃ d : Cell k m, c = some d) → r ≠ [] →
      (N M).run (r.length + l₁.length + 2)
          ⟨.scan2, r ++ l₁ ++ [none], some Cell.blank, xs⟩
        = ⟨.home, [], none, l₁.reverse ++ r.reverse ++ some Cell.blank :: xs⟩ := by
  intro r
  induction r with
  | nil => intro xs _ _ hne; exact absurd rfl hne
  | cons a r' ih =>
      intro xs h hl₁ hne
      obtain ⟨d, rfl⟩ : ∃ d : Cell k m, a = some d := h a (by simp)
      have hr' : ∀ c ∈ r', ∃ d : Cell k m, c = some d := fun c hc => h c (by simp [hc])
      rw [List.length_cons, List.reverse_cons, List.cons_append, List.cons_append]
      rw [show r'.length + 1 + l₁.length + 2 = 1 + (r'.length + l₁.length + 2) from by omega]
      rw [TM.run_add]
      rw [show (N M).run 1 ⟨.scan2, some d :: (r' ++ l₁ ++ [none]), some Cell.blank, xs⟩
            = ⟨.back, r' ++ l₁ ++ [none], some d, some Cell.blank :: xs⟩ from
            n_step_turn M (some d) (r' ++ l₁ ++ [none]) xs]
      rw [← List.length_append]
      rw [n_back_run M (r' ++ l₁) d (some Cell.blank :: xs) (by
        intro y hy
        rcases List.mem_append.mp hy with h1 | h2
        · exact hr' y h1
        · exact hl₁ y h2)]
      simp

/-- **掉头 + 归位（少一步版）**：同上，但少走最后那步（`home`），停在 `state = back`。 -/
theorem n_turn_back_pred (M : TM (Fin k) (Fin m)) (l₁ : List (NAlpha k m)) :
    ∀ (r : List (NAlpha k m)) (xs : List (NAlpha k m)),
      (∀ c ∈ r, ∃ d : Cell k m, c = some d) →
      (∀ c ∈ l₁, ∃ d : Cell k m, c = some d) → r ≠ [] →
      (N M).run (r.length + l₁.length + 1)
          ⟨.scan2, r ++ l₁ ++ [none], some Cell.blank, xs⟩
        = ⟨.back, [], none, l₁.reverse ++ r.reverse ++ some Cell.blank :: xs⟩ := by
  intro r
  induction r with
  | nil => intro xs _ _ hne; exact absurd rfl hne
  | cons a r' ih =>
      intro xs h hl₁ hne
      obtain ⟨d, rfl⟩ : ∃ d : Cell k m, a = some d := h a (by simp)
      have hr' : ∀ c ∈ r', ∃ d : Cell k m, c = some d := fun c hc => h c (by simp [hc])
      rw [List.length_cons, List.reverse_cons, List.cons_append, List.cons_append]
      rw [show r'.length + 1 + l₁.length + 1 = 1 + (r'.length + l₁.length + 1) from by omega]
      rw [TM.run_add]
      rw [show (N M).run 1 ⟨.scan2, some d :: (r' ++ l₁ ++ [none]), some Cell.blank, xs⟩
            = ⟨.back, r' ++ l₁ ++ [none], some d, some Cell.blank :: xs⟩ from
            n_step_turn M (some d) (r' ++ l₁ ++ [none]) xs]
      rw [← List.length_append]
      rw [n_back_run_pred M (r' ++ l₁) d (some Cell.blank :: xs) (by
        intro y hy
        rcases List.mem_append.mp hy with h1 | h2
        · exact hr' y h1
        · exact hl₁ y h2)]
      simp

/-! ## §3 整趟装配：窗、输出、`mid`/`l₁` -/

/-- 6 格窗的「窗内 5 格 + 右邻 + 分隔」部分：`[sy b, sy a, sy c, sy d, sep]`。 -/
def wtail (b a c d : Fin m) : List (NAlpha k m) :=
  [some (Cell.sy b), some (Cell.sy a), some (Cell.sy c), some (Cell.sy d), some Cell.sep]

/-- 6 格核跑完写回的 6 格（带面形态）。 -/
def outTape (w : Win6 k m) : List (NAlpha k m) :=
  [some w.o0, some w.o1, some w.o2, some w.o3, some w.o4, some w.o5]

/-- 核的输出窗（命名中间量，免得等式里写 6 遍 `outWin6`）。 -/
def oWin (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) : Win6 k m :=
  outWin6 M q b a c d

/-- 出核后 `scan2` 要走过的格：窗内 `o1..o5` 加窗后 `post`。 -/
def midT (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) (post : List (NAlpha k m)) :
    List (NAlpha k m) :=
  [some (oWin M q b a c d).o1, some (oWin M q b a c d).o2, some (oWin M q b a c d).o3,
    some (oWin M q b a c d).o4, some (oWin M q b a c d).o5] ++ post

/-- 归位腿要踩的左带（到哨兵前）：窗内 `o0` 加定位腿扣下的 `pre.reverse`。 -/
def l1T (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) (pre : List (NAlpha k m)) :
    List (NAlpha k m) :=
  some (oWin M q b a c d).o0 :: pre.reverse

/-! ## §4 输出窗各格非空白（`o1..o5` 与 `sep` 同形，`o0` 是状态格） -/

theorem oWin_o1_ne (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) :
    (oWin M q b a c d).o1 ≠ Cell.blank := by
  intro h
  obtain ⟨q', a', dir, hd⟩ : ∃ q' a' dir, M.δ q a = (q', a', dir) := ⟨_, _, _, rfl⟩
  simp only [oWin, outWin6, hd] at h
  cases h

theorem oWin_o2_ne (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) :
    (oWin M q b a c d).o2 ≠ Cell.blank := by
  intro h
  obtain ⟨q', a', dir, hd⟩ : ∃ q' a' dir, M.δ q a = (q', a', dir) := ⟨_, _, _, rfl⟩
  simp only [oWin, outWin6, hd] at h
  cases h

theorem oWin_o3_ne (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) :
    (oWin M q b a c d).o3 ≠ Cell.blank := by
  intro h
  obtain ⟨q', a', dir, hd⟩ : ∃ q' a' dir, M.δ q a = (q', a', dir) := ⟨_, _, _, rfl⟩
  simp only [oWin, outWin6, hd] at h
  cases h

theorem oWin_o4_ne (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) :
    (oWin M q b a c d).o4 ≠ Cell.blank := by
  intro h
  obtain ⟨q', a', dir, hd⟩ : ∃ q' a' dir, M.δ q a = (q', a', dir) := ⟨_, _, _, rfl⟩
  simp only [oWin, outWin6, hd] at h
  cases h

theorem oWin_o5_ne (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) :
    (oWin M q b a c d).o5 ≠ Cell.blank := by
  intro h
  obtain ⟨q', a', dir, hd⟩ : ∃ q' a' dir, M.δ q a = (q', a', dir) := ⟨_, _, _, rfl⟩
  simp only [oWin, outWin6, hd] at h
  cases h

/-! ## §5 整趟等式 `lap_run` -/

/-- 每趟步数闭式：`L W = 2 * W + 14`（`W` = 每趟带面上的格数）。 -/
def lapCostN (W : ℕ) : ℕ := 2 * W + 14

theorem lapCostN_eq (W : ℕ) : lapCostN W = 2 * W + 14 := rfl

/-- 六段步数之和（`pre` 长 / `mid` 长 / `l₁` 长）。 -/
def lapSteps (nPre nMid nL : ℕ) : ℕ := 1 + (nPre + (1 + (10 + (1 + (nMid + (nMid + nL + 2))))))

/-- **整趟（分段和版）**：从启动格局跑「六段之和」步，落到归位格局。
六段 = 1（离开哨兵）+ `pre.length`（定位）+ 1（进核）+ 10（核）+ 1（出核）
+ `mid.length`（过窗）+ (`mid.length + l₁.length + 2`)（掉头 + 归位 + 停机）。 -/
theorem lap_run_core (M : TM (Fin k) (Fin m)) (pre post : List (NAlpha k m))
    (q : Fin k) (b a c d : Fin m)
    (hpre : ∀ x ∈ pre, OKscan x) (hpost : ∀ x ∈ post, ∃ e : Cell k m, x = some e ∧ e ≠ Cell.blank) :
    (N M).run
        (lapSteps pre.length (midT M q b a c d post).length (l1T M q b a c d pre).length)
        ⟨.scan0, [], none, pre ++ some (Cell.st q) :: (wtail b a c d ++ post)⟩
      = ⟨.home, [], none, pre ++ outTape (oWin M q b a c d) ++ post ++ [some Cell.blank]⟩ := by
  -- 六段各自的等式
  have h1 : (N M).run 1 ⟨.scan0, [], none, pre ++ some (Cell.st q) :: (wtail b a c d ++ post)⟩
      = mzip .scan [none] (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)) := by
    simp only [TM.run]
    exact step_scan0 M _
  have h2 : (N M).run pre.length (mzip .scan [none] (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)))
      = ⟨.scan, pre.reverse ++ [none], some (Cell.st q), wtail b a c d ++ post⟩ :=
    n_scan_run M pre [none] (some (Cell.st q)) (wtail b a c d ++ post) hpre
  have h3 : (N M).run 1 ⟨.scan, pre.reverse ++ [none], some (Cell.st q), wtail b a c d ++ post⟩
      = ⟨.ker (SQ6.readL q), some (Cell.st q) :: (pre.reverse ++ [none]), some (Cell.sy b),
          some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post⟩ := by
    simp only [TM.run]
    exact n_step_enter M (pre.reverse ++ [none]) q b (some (Cell.sy a))
      ([some (Cell.sy c), some (Cell.sy d), some Cell.sep] ++ post)
  have h4 : (N M).run 10
        ⟨.ker (SQ6.readL q), some (Cell.st q) :: (pre.reverse ++ [none]), some (Cell.sy b),
          some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post⟩
      = ⟨.ker SQ6.done, pre.reverse ++ [none], some (oWin M q b a c d).o0,
          some (oWin M q b a c d).o1 :: some (oWin M q b a c d).o2 :: some (oWin M q b a c d).o3
            :: some (oWin M q b a c d).o4 :: some (oWin M q b a c d).o5 :: post⟩ :=
    n_ker_run M (pre.reverse ++ [none]) q b a c d post
  have h5 : (N M).run 1
        ⟨.ker SQ6.done, pre.reverse ++ [none], some (oWin M q b a c d).o0,
          some (oWin M q b a c d).o1 :: some (oWin M q b a c d).o2 :: some (oWin M q b a c d).o3
            :: some (oWin M q b a c d).o4 :: some (oWin M q b a c d).o5 :: post⟩
      = mzip .scan2 (some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]))
          (midT M q b a c d post) := by
    simp only [TM.run]
    exact n_step_resume M (pre.reverse ++ [none]) ((oWin M q b a c d).o0)
      (some (oWin M q b a c d).o1)
      (some (oWin M q b a c d).o2 :: some (oWin M q b a c d).o3
        :: some (oWin M q b a c d).o4 :: some (oWin M q b a c d).o5 :: post)
  have hmidne : ∀ z ∈ midT M q b a c d post, z ≠ some Cell.blank := by
    intro z hz
    rw [midT] at hz
    rcases List.mem_append.mp hz with h5 | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with h | h | h | h | h
      · rw [h]; intro hh; exact oWin_o1_ne M q b a c d (Option.some.inj hh)
      · rw [h]; intro hh; exact oWin_o2_ne M q b a c d (Option.some.inj hh)
      · rw [h]; intro hh; exact oWin_o3_ne M q b a c d (Option.some.inj hh)
      · rw [h]; intro hh; exact oWin_o4_ne M q b a c d (Option.some.inj hh)
      · rw [h]; intro hh; exact oWin_o5_ne M q b a c d (Option.some.inj hh)
    · obtain ⟨e, he, hnb⟩ := hpost z hp
      rw [he]; intro hh; exact hnb (Option.some.inj hh)
  have h6 : (N M).run (midT M q b a c d post).length
        (mzip .scan2 (some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]))
          (midT M q b a c d post))
      = ⟨.scan2, (midT M q b a c d post).reverse ++ some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]),
          some Cell.blank, []⟩ :=
    n_scan2_run M (midT M q b a c d post) (some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]))
      hmidne
  have hr : ∀ z ∈ (midT M q b a c d post).reverse, ∃ e : Cell k m, z = some e := by
    intro z hz
    have hz1 : z ∈ midT M q b a c d post := by simpa using hz
    rw [midT] at hz1
    rcases List.mem_append.mp hz1 with h5 | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with h | h | h | h | h
      · exact ⟨(oWin M q b a c d).o1, h⟩
      · exact ⟨(oWin M q b a c d).o2, h⟩
      · exact ⟨(oWin M q b a c d).o3, h⟩
      · exact ⟨(oWin M q b a c d).o4, h⟩
      · exact ⟨(oWin M q b a c d).o5, h⟩
    · obtain ⟨e, he, _⟩ := hpost z hp
      exact ⟨e, he⟩
  have hl1 : ∀ z ∈ l1T M q b a c d pre, ∃ e : Cell k m, z = some e := by
    intro z hz
    rw [l1T] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact ⟨(oWin M q b a c d).o0, h⟩
    · have hp : z ∈ pre := by simpa using h
      cases hpre z hp with
      | sy a' => exact ⟨Cell.sy a', rfl⟩
      | sep => exact ⟨Cell.sep, rfl⟩
  have hmid_ne : midT M q b a c d post ≠ [] := by simp [midT]
  have hne : (midT M q b a c d post).reverse ≠ [] := by
    intro h
    exact hmid_ne (by simpa using congrArg List.reverse h)
  have h7 : (N M).run
        ((midT M q b a c d post).length + (l1T M q b a c d pre).length + 2)
        ⟨.scan2, (midT M q b a c d post).reverse ++ some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]),
          some Cell.blank, []⟩
      = ⟨.home, [], none, pre ++ outTape (oWin M q b a c d) ++ post ++ [some Cell.blank]⟩ := by
    have heq : (midT M q b a c d post).reverse ++ some (oWin M q b a c d).o0 :: (pre.reverse ++ [none])
        = (midT M q b a c d post).reverse ++ l1T M q b a c d pre ++ [none] := by
      unfold l1T
      rw [List.append_assoc, List.cons_append]
    rw [heq]
    rw [show (midT M q b a c d post).length + (l1T M q b a c d pre).length + 2
        = ((midT M q b a c d post).reverse).length + (l1T M q b a c d pre).length + 2 from by
        simp [List.length_reverse]]
    rw [n_turn_back M (l1T M q b a c d pre) (midT M q b a c d post).reverse [] hr hl1 hne]
    have hfin : (l1T M q b a c d pre).reverse
          ++ ((midT M q b a c d post).reverse).reverse ++ some Cell.blank :: []
        = pre ++ outTape (oWin M q b a c d) ++ post ++ [some Cell.blank] := by
      simp [l1T, midT, outTape, List.reverse_reverse, List.append_assoc]
    rw [hfin]
  -- 拼六段
  simp only [lapSteps]
  rw [TM.run_add]
  rw [h1]
  rw [TM.run_add]
  rw [h2]
  rw [TM.run_add]
  rw [h3]
  rw [TM.run_add]
  rw [h4]
  rw [TM.run_add]
  rw [h5]
  rw [TM.run_add]
  rw [h6]
  rw [h7]

/-- **整趟等式（`2n + 14` 形式）**：`n = tape.length`（带面格数），
从启动格局跑 `lapCost n` 步，落到归位格局。 -/
theorem lap_run_eq (M : TM (Fin k) (Fin m)) (pre post : List (NAlpha k m))
    (q : Fin k) (b a c d : Fin m)
    (hpre : ∀ x ∈ pre, OKscan x) (hpost : ∀ x ∈ post, ∃ e : Cell k m, x = some e ∧ e ≠ Cell.blank) :
    (N M).run (lapCostN (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)).length)
        ⟨.scan0, [], none, pre ++ some (Cell.st q) :: (wtail b a c d ++ post)⟩
      = ⟨.home, [], none, pre ++ outTape (oWin M q b a c d) ++ post ++ [some Cell.blank]⟩ := by
  have hidx : lapCostN (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)).length
      = lapSteps pre.length (midT M q b a c d post).length (l1T M q b a c d pre).length := by
    simp [lapCostN, lapSteps, wtail, midT, l1T]
    ring
  rw [hidx]
  exact lap_run_core M pre post q b a c d hpre hpost

/-- 六段步数之和的「少一步」版（最后一步停机省掉）。 -/
def lapStepsPred (nPre nMid nL : ℕ) : ℕ := 1 + (nPre + (1 + (10 + (1 + (nMid + (nMid + nL + 1))))))

/-- **整趟（少一步版）**：跑 `lapStepsPred …` 步时已经归位（头在哨兵上、左带清空），
但**还没**停机（`state = back`）。 -/
theorem lap_run_core_pred (M : TM (Fin k) (Fin m)) (pre post : List (NAlpha k m))
    (q : Fin k) (b a c d : Fin m)
    (hpre : ∀ x ∈ pre, OKscan x) (hpost : ∀ x ∈ post, ∃ e : Cell k m, x = some e ∧ e ≠ Cell.blank) :
    (N M).run
        (lapStepsPred pre.length (midT M q b a c d post).length (l1T M q b a c d pre).length)
        ⟨.scan0, [], none, pre ++ some (Cell.st q) :: (wtail b a c d ++ post)⟩
      = ⟨.back, [], none, pre ++ outTape (oWin M q b a c d) ++ post ++ [some Cell.blank]⟩ := by
  have h1 : (N M).run 1 ⟨.scan0, [], none, pre ++ some (Cell.st q) :: (wtail b a c d ++ post)⟩
      = mzip .scan [none] (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)) := by
    simp only [TM.run]
    exact step_scan0 M _
  have h2 : (N M).run pre.length (mzip .scan [none] (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)))
      = ⟨.scan, pre.reverse ++ [none], some (Cell.st q), wtail b a c d ++ post⟩ :=
    n_scan_run M pre [none] (some (Cell.st q)) (wtail b a c d ++ post) hpre
  have h3 : (N M).run 1 ⟨.scan, pre.reverse ++ [none], some (Cell.st q), wtail b a c d ++ post⟩
      = ⟨.ker (SQ6.readL q), some (Cell.st q) :: (pre.reverse ++ [none]), some (Cell.sy b),
          some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post⟩ := by
    simp only [TM.run]
    exact n_step_enter M (pre.reverse ++ [none]) q b (some (Cell.sy a))
      ([some (Cell.sy c), some (Cell.sy d), some Cell.sep] ++ post)
  have h4 : (N M).run 10
        ⟨.ker (SQ6.readL q), some (Cell.st q) :: (pre.reverse ++ [none]), some (Cell.sy b),
          some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post⟩
      = ⟨.ker SQ6.done, pre.reverse ++ [none], some (oWin M q b a c d).o0,
          some (oWin M q b a c d).o1 :: some (oWin M q b a c d).o2 :: some (oWin M q b a c d).o3
            :: some (oWin M q b a c d).o4 :: some (oWin M q b a c d).o5 :: post⟩ :=
    n_ker_run M (pre.reverse ++ [none]) q b a c d post
  have h5 : (N M).run 1
        ⟨.ker SQ6.done, pre.reverse ++ [none], some (oWin M q b a c d).o0,
          some (oWin M q b a c d).o1 :: some (oWin M q b a c d).o2 :: some (oWin M q b a c d).o3
            :: some (oWin M q b a c d).o4 :: some (oWin M q b a c d).o5 :: post⟩
      = mzip .scan2 (some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]))
          (midT M q b a c d post) := by
    simp only [TM.run]
    exact n_step_resume M (pre.reverse ++ [none]) ((oWin M q b a c d).o0)
      (some (oWin M q b a c d).o1)
      (some (oWin M q b a c d).o2 :: some (oWin M q b a c d).o3
        :: some (oWin M q b a c d).o4 :: some (oWin M q b a c d).o5 :: post)
  have hmidne : ∀ z ∈ midT M q b a c d post, z ≠ some Cell.blank := by
    intro z hz
    rw [midT] at hz
    rcases List.mem_append.mp hz with h5 | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with h | h | h | h | h
      · rw [h]; intro hh; exact oWin_o1_ne M q b a c d (Option.some.inj hh)
      · rw [h]; intro hh; exact oWin_o2_ne M q b a c d (Option.some.inj hh)
      · rw [h]; intro hh; exact oWin_o3_ne M q b a c d (Option.some.inj hh)
      · rw [h]; intro hh; exact oWin_o4_ne M q b a c d (Option.some.inj hh)
      · rw [h]; intro hh; exact oWin_o5_ne M q b a c d (Option.some.inj hh)
    · obtain ⟨e, he, hnb⟩ := hpost z hp
      rw [he]; intro hh; exact hnb (Option.some.inj hh)
  have h6 : (N M).run (midT M q b a c d post).length
        (mzip .scan2 (some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]))
          (midT M q b a c d post))
      = ⟨.scan2, (midT M q b a c d post).reverse ++ some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]),
          some Cell.blank, []⟩ :=
    n_scan2_run M (midT M q b a c d post) (some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]))
      hmidne
  have hr : ∀ z ∈ (midT M q b a c d post).reverse, ∃ e : Cell k m, z = some e := by
    intro z hz
    have hz1 : z ∈ midT M q b a c d post := by simpa using hz
    rw [midT] at hz1
    rcases List.mem_append.mp hz1 with h5 | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with h | h | h | h | h
      · exact ⟨(oWin M q b a c d).o1, h⟩
      · exact ⟨(oWin M q b a c d).o2, h⟩
      · exact ⟨(oWin M q b a c d).o3, h⟩
      · exact ⟨(oWin M q b a c d).o4, h⟩
      · exact ⟨(oWin M q b a c d).o5, h⟩
    · obtain ⟨e, he, _⟩ := hpost z hp
      exact ⟨e, he⟩
  have hl1 : ∀ z ∈ l1T M q b a c d pre, ∃ e : Cell k m, z = some e := by
    intro z hz
    rw [l1T] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact ⟨(oWin M q b a c d).o0, h⟩
    · have hp : z ∈ pre := by simpa using h
      cases hpre z hp with
      | sy a' => exact ⟨Cell.sy a', rfl⟩
      | sep => exact ⟨Cell.sep, rfl⟩
  have hmid_ne : midT M q b a c d post ≠ [] := by simp [midT]
  have hne : (midT M q b a c d post).reverse ≠ [] := by
    intro h
    exact hmid_ne (by simpa using congrArg List.reverse h)
  have h7 : (N M).run
        ((midT M q b a c d post).length + (l1T M q b a c d pre).length + 1)
        ⟨.scan2, (midT M q b a c d post).reverse ++ some (oWin M q b a c d).o0 :: (pre.reverse ++ [none]),
          some Cell.blank, []⟩
      = ⟨.back, [], none, pre ++ outTape (oWin M q b a c d) ++ post ++ [some Cell.blank]⟩ := by
    have heq : (midT M q b a c d post).reverse ++ some (oWin M q b a c d).o0 :: (pre.reverse ++ [none])
        = (midT M q b a c d post).reverse ++ l1T M q b a c d pre ++ [none] := by
      unfold l1T
      rw [List.append_assoc, List.cons_append]
    rw [heq]
    rw [show (midT M q b a c d post).length + (l1T M q b a c d pre).length + 1
        = ((midT M q b a c d post).reverse).length + (l1T M q b a c d pre).length + 1 from by
        simp [List.length_reverse]]
    rw [n_turn_back_pred M (l1T M q b a c d pre) (midT M q b a c d post).reverse [] hr hl1 hne]
    have hfin : (l1T M q b a c d pre).reverse
          ++ ((midT M q b a c d post).reverse).reverse ++ some Cell.blank :: []
        = pre ++ outTape (oWin M q b a c d) ++ post ++ [some Cell.blank] := by
      simp [l1T, midT, outTape, List.reverse_reverse, List.append_assoc]
    rw [hfin]
  simp only [lapStepsPred]
  rw [TM.run_add]
  rw [h1]
  rw [TM.run_add]
  rw [h2]
  rw [TM.run_add]
  rw [h3]
  rw [TM.run_add]
  rw [h4]
  rw [TM.run_add]
  rw [h5]
  rw [TM.run_add]
  rw [h6]
  rw [h7]

/-- **紧的半边（`2n + 13` 形式）**：跑 `2 * n + 13` 步时已归位但未停机。 -/
theorem lap_run_pred (M : TM (Fin k) (Fin m)) (pre post : List (NAlpha k m))
    (q : Fin k) (b a c d : Fin m)
    (hpre : ∀ x ∈ pre, OKscan x) (hpost : ∀ x ∈ post, ∃ e : Cell k m, x = some e ∧ e ≠ Cell.blank) :
    (N M).run (2 * (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)).length + 13)
        ⟨.scan0, [], none, pre ++ some (Cell.st q) :: (wtail b a c d ++ post)⟩
      = ⟨.back, [], none, pre ++ outTape (oWin M q b a c d) ++ post ++ [some Cell.blank]⟩ := by
  have hidx : 2 * (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)).length + 13
      = lapStepsPred pre.length (midT M q b a c d post).length (l1T M q b a c d pre).length := by
    simp [lapStepsPred, wtail, midT, l1T]
    ring
  rw [hidx]
  exact lap_run_core_pred M pre post q b a c d hpre hpost

/-- **`2n + 14` 是紧的**：`2n + 14` 步停机，`2n + 13` 步不停（`state = back`）。 -/
theorem lap_not_halted (M : TM (Fin k) (Fin m)) (pre post : List (NAlpha k m))
    (q : Fin k) (b a c d : Fin m)
    (hpre : ∀ x ∈ pre, OKscan x) (hpost : ∀ x ∈ post, ∃ e : Cell k m, x = some e ∧ e ≠ Cell.blank) :
    ¬ (N M).halted ((N M).run (2 * (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)).length + 13)
        ⟨.scan0, [], none, pre ++ some (Cell.st q) :: (wtail b a c d ++ post)⟩) := by
  rw [lap_run_pred M pre post q b a c d hpre hpost]
  intro h
  rcases h with h | h <;> cases h

/-! ## §6 `hlap` 形状：`L x = 2 * (W x) + 14` 与还差的那一条 -/

/-- `LapTMData.hlap` 要的常数形式：`L x = 2 * (W x) + 14`。 -/
def Lshape (W : List Bool → ℕ) : List Bool → ℕ := fun x => 2 * (W x) + 14

theorem Lshape_eq (W : List Bool → ℕ) (x : List Bool) : Lshape W x = 2 * (W x) + 14 := rfl

/-- **接到 `LapTMData.hlap` 的形状上**：只要 `W x` 恰好是带面格数（`= pre.length + 6 + post.length`），
`lap_run` 就是「每趟 `L x` 步」的等式定理。 -/
theorem lap_run_L (M : TM (Fin k) (Fin m)) (pre post : List (NAlpha k m))
    (q : Fin k) (b a c d : Fin m) (W : ℕ)
    (hW : W = (pre ++ some (Cell.st q) :: (wtail b a c d ++ post)).length)
    (hpre : ∀ x ∈ pre, OKscan x) (hpost : ∀ x ∈ post, ∃ e : Cell k m, x = some e ∧ e ≠ Cell.blank) :
    (N M).run (Lshape (fun _ => W) [])
        ⟨.scan0, [], none, pre ++ some (Cell.st q) :: (wtail b a c d ++ post)⟩
      = ⟨.home, [], none, pre ++ outTape (oWin M q b a c d) ++ post ++ [some Cell.blank]⟩ := by
  subst hW
  have h := lap_run_eq M pre post q b a c d hpre hpost
  simpa [Lshape, lapCostN] using h

end

end PvsNP

/-! ## §7 `#eval` 实测（两个不同 `n`，双侧紧） -/

open PvsNP

-- 6 格带面（`body6`，窗在 0 位）：26 = 2·6+14 步停机；25 = 2·6+13 步还停在 `back`
#eval ((N toyM).run (2 * 6 + 14) start6).state
#eval ((N toyM).run (2 * 6 + 13) start6).state
#eval decide ((N toyM).halted ((N toyM).run (2 * 6 + 14) start6))
#eval decide ((N toyM).halted ((N toyM).run (2 * 6 + 13) start6))
-- 末态带面：窗输出 6 格 ++ [blank]
#eval ((N toyM).run (2 * 6 + 14) start6).right
#eval ((N toyM).run (2 * 6 + 14) start6).left
#eval ((N toyM).run (2 * 6 + 14) start6).head

-- 9 格带面（`lap9`，窗右移 1、前 1 后 2）：32 = 2·9+14 步停机；31 = 2·9+13 步还停在 `back`
#eval ((N toyM).run (2 * 9 + 14) lap9).state
#eval ((N toyM).run (2 * 9 + 13) lap9).state
#eval decide ((N toyM).halted ((N toyM).run (2 * 9 + 14) lap9))
#eval decide ((N toyM).halted ((N toyM).run (2 * 9 + 13) lap9))

-- 两条闭式的数（与上面实测一致）
#eval (2 * 6 + 14, 2 * 9 + 14)

/-! ## 公理检查 -/
#print axioms PvsNP.n_scan_run
#print axioms PvsNP.n_scan2_run
#print axioms PvsNP.n_back_run
#print axioms PvsNP.n_turn_back
#print axioms PvsNP.lap_run_core
#print axioms PvsNP.lap_run_eq
#print axioms PvsNP.lap_run_pred
#print axioms PvsNP.lap_not_halted
#print axioms PvsNP.lap_run_L
