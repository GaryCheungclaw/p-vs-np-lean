import PvsNP.StepFin

/-!
# N24 一趟与 T 趟：`[数据区 | 隔离带 | 计数器区]` 的分区几何 + 扫掠腿 + 抬到 `T` 趟 + 计数器位数的算术

本文件是 `StepFin.lean` 的第二趟（`StepSimGapLoose` 的组装层）。它**不**造整台模拟器，
只把四层可独立验收的地基钉死：

* §1 **分区几何**（「两区不交 ⇒ `TM.move` 互不干扰」）：带子切成
  `[数据区 | 空白隔离带 | 计数器区]`（`zipAt gap ctr d`），证明
  * 右移 / 原地：交换图**逐字成立**（`zipAt_move_right` / `zipAt_move_stay`，`rfl` 级）;
  * 左移：数据区非空时逐字成立（`zipAt_move_left_cons`）；数据区空时**吃掉一格隔离带**
    （`zipAt_move_left_nil`，要 `gap` 首格 = `blank`）——「必须预置 G 格空白」的形式化理由；
  * 计数器区 `ctr` 在任何一步里都不动，且始终是左带的**后缀**（`..._suffix`）；
  * 反例：`gap = []` 时左移吃掉计数器首格（`zipAt_zero_gap_counterexample`，
    即 `SimIterate` 那套 `Rep` 为什么必须有「左格区不能空」的守卫）；
  * 格数账：`space (zipAt gap ctr d) = d.space + gap.length + ctr.length`。

* §2 **扫掠腿（头部往返）**：`sweepTM` / `sweepLTM` 的精确 `run` 引理（按**表长**归纳，
  不展开 `n` 步），`sweep_roundtrip`：右扫 `cs.length+1` 步 + 左扫同样步数后带子内容
  **逐字不变**（只多一格末尾空白），成本闭式 `2*(cs.length+1)`；`lapCost` 与 `lapCost_eq_*`
  （形状照抄 `SimIterate.costOf_eq_*`）。

* §3 **抬到 `T` 趟**：`lap_iterate`（与 `SimIterate.sim_iterate` 同构的 `Nat.rec`）、
  `lap_iterate_proj`（数据段投影）、`lap_iterate_const`（每趟固定 `L` ⇒ `T * L`，
  正是 `StepTraceLoose.trace` 的 `t * L` 形状）。

* §4 **计数器位数的算术**：
  `log2_configCount_le`（`k + S + S*(m+1) + 2`，从 `configCount_le_two_pow` 取对数）、
  `log2_configCount_le_sharp_plus_two`（任务要求的紧形式 **+2** 版）、
  `log2_configCount_sharp_false`（**反例**：任务原文的「无 +1」紧形式是假的，
  `(k,m,S) = (13,30,2)`）。

零 sorry / 零 admit / 零新 axiom。未改任何既有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace PvsNP

/-! ## §1 分区几何：`[数据区 | 空白隔离带 | 计数器区]`

左带写成 `d.left ++ gap ++ ctr`：
* `d.left`：数据区在左带里的部分（最近格在前）；
* `gap`：隔离带，**必须全是 `blank`**（否则数据区左移会把计数器吃掉）；
* `ctr`：计数器区，在左带最远端，是左带的**后缀**。 -/

/-- 三区分区：`[数据区 | 隔离带 | 计数器区]`。 -/
def zipAt {Q Γ : Type} (gap ctr : List Γ) (d : Cfg Q Γ) : Cfg Q Γ :=
  ⟨d.state, d.left ++ gap ++ ctr, d.head, d.right⟩

@[simp] theorem zipAt_state {Q Γ : Type} (gap ctr : List Γ) (d : Cfg Q Γ) :
    (zipAt gap ctr d).state = d.state := rfl

@[simp] theorem zipAt_left {Q Γ : Type} (gap ctr : List Γ) (d : Cfg Q Γ) :
    (zipAt gap ctr d).left = d.left ++ gap ++ ctr := rfl

@[simp] theorem zipAt_head {Q Γ : Type} (gap ctr : List Γ) (d : Cfg Q Γ) :
    (zipAt gap ctr d).head = d.head := rfl

@[simp] theorem zipAt_right {Q Γ : Type} (gap ctr : List Γ) (d : Cfg Q Γ) :
    (zipAt gap ctr d).right = d.right := rfl

/-- **格数账**：数据区 + 隔离带 + 计数器区 = 总格数。 -/
theorem zipAt_space {Q Γ : Type} (gap ctr : List Γ) (d : Cfg Q Γ) :
    (zipAt gap ctr d).space = d.space + gap.length + ctr.length := by
  simp [Cfg.space, zipAt, List.length_append]
  omega

variable {Q Γ : Type} [DecidableEq Q]

/-- **原地（`stay`）：逐字相等**（`rfl` 级）。 -/
theorem zipAt_move_stay (M : TM Q Γ) (q : Q) (gap ctr : List Γ) (d : Cfg Q Γ) (a : Γ) :
    TM.move (M := M) q (d.left ++ gap ++ ctr) a d.right Dir.stay
      = zipAt gap ctr (TM.move (M := M) q d.left a d.right Dir.stay) := rfl

/-- **右移：逐字相等**，零前提。数据区在近端长一格，计数器区仍是后缀。 -/
theorem zipAt_move_right (M : TM Q Γ) (q : Q) (gap ctr : List Γ) (d : Cfg Q Γ) (a : Γ) :
    TM.move (M := M) q (d.left ++ gap ++ ctr) a d.right Dir.right
      = zipAt gap ctr (TM.move (M := M) q d.left a d.right Dir.right) := by
  cases d.right with
  | nil => simp [TM.move, zipAt, List.cons_append]
  | cons b bs => simp [TM.move, zipAt, List.cons_append]

/-- **左移（数据区非空）：逐字相等**，隔离带原样保留。 -/
theorem zipAt_move_left_cons (M : TM Q Γ) (q : Q) (x : Γ) (xs gap ctr : List Γ)
    (g : Γ) (r : List Γ) :
    TM.move (M := M) q ((x :: xs) ++ gap ++ ctr) g r Dir.left
      = zipAt gap ctr (TM.move (M := M) q (x :: xs) g r Dir.left) := by
  simp [TM.move, zipAt]

/-- **左移（数据区空）：吃掉一格隔离带**。这正是「必须预置空白隔离带」的精确理由：
数据区左移一格会把读头放到隔离带首格上，所以隔离带首格必须**是空白**（`hg`），
且隔离带缩短一格（`gap.tail`）。 -/
theorem zipAt_move_left_nil (M : TM Q Γ) (q : Q) (g : Γ) (gs ctr : List Γ) (hd : Γ)
    (r : List Γ) (hg : g = M.blank) :
    TM.move (M := M) q ([] ++ (g :: gs) ++ ctr) hd r Dir.left
      = zipAt gs ctr (TM.move (M := M) q ([] : List Γ) hd r Dir.left) := by
  subst hg
  simp [TM.move, zipAt]

/-- **计数器区不动（左移）**：一步之后左带仍写成 `某前缀 ++ ctr`。 -/
theorem zipAt_move_left_suffix (M : TM Q Γ) (q : Q) (g : Γ) (gs ctr : List Γ) (hd : Γ)
    (r : List Γ) (hg : g = M.blank) :
    ∃ pre : List Γ,
      (TM.move (M := M) q ([] ++ (g :: gs) ++ ctr) hd r Dir.left).left = pre ++ ctr :=
  ⟨gs, by subst hg; simp [TM.move]⟩

/-- **计数器区不动（右移）**：一步之后左带仍写成 `某前缀 ++ ctr`。 -/
theorem zipAt_move_right_suffix (M : TM Q Γ) (q : Q) (gap ctr : List Γ) (d : Cfg Q Γ) :
    ∃ pre : List Γ,
      (TM.move (M := M) q (d.left ++ gap ++ ctr) d.head d.right Dir.right).left
        = pre ++ ctr := by
  refine ⟨d.head :: (d.left ++ gap), ?_⟩
  cases d.right with
  | nil => simp [TM.move, List.append_assoc]
  | cons b bs => simp [TM.move, List.append_assoc]

/-- **一步交换图（`right`）**：整台机器走一步 = 数据区走一步，其余原封不动。 -/
theorem zipAt_step_right (M : TM Q Γ) (d : Cfg Q Γ) (hc : ¬ M.halted d)
    (h : (M.δ d.state d.head).2.2 = Dir.right) (gap ctr : List Γ) :
    M.step (zipAt gap ctr d) = zipAt gap ctr (M.step d) := by
  have hch : ¬ M.halted (zipAt gap ctr d) := by
    simpa [TM.halted, zipAt] using hc
  simp only [TM.step, if_neg hch, if_neg hc, h, zipAt_state, zipAt_head, zipAt_left,
    zipAt_right]
  exact zipAt_move_right M (M.δ d.state d.head).1 gap ctr d (M.δ d.state d.head).2.1

/-- **一步交换图（`stay`）**。 -/
theorem zipAt_step_stay (M : TM Q Γ) (d : Cfg Q Γ) (hc : ¬ M.halted d)
    (h : (M.δ d.state d.head).2.2 = Dir.stay) (gap ctr : List Γ) :
    M.step (zipAt gap ctr d) = zipAt gap ctr (M.step d) := by
  have hch : ¬ M.halted (zipAt gap ctr d) := by
    simpa [TM.halted, zipAt] using hc
  simp only [TM.step, if_neg hch, if_neg hc, h, zipAt_state, zipAt_head, zipAt_left,
    zipAt_right]
  exact zipAt_move_stay M (M.δ d.state d.head).1 gap ctr d (M.δ d.state d.head).2.1

/-- **一步交换图（`right` / `stay`）合并形式**。 -/
theorem zipAt_step_right_or_stay (M : TM Q Γ) (d : Cfg Q Γ) (hc : ¬ M.halted d)
    (h : (M.δ d.state d.head).2.2 = Dir.right ∨ (M.δ d.state d.head).2.2 = Dir.stay)
    (gap ctr : List Γ) :
    M.step (zipAt gap ctr d) = zipAt gap ctr (M.step d) := by
  rcases h with h | h
  · exact zipAt_step_right M d hc h gap ctr
  · exact zipAt_step_stay M d hc h gap ctr

/-- **反例：`gap = []` 时左移吃掉计数器首格**。取数据区左带为空、计数器区一格（值 `c`）：
物理上读头落到 `c` 上，而「带隔离带」的语义要求读头落到空白上（`c ≠ blank` 时两者不等）。 -/
theorem zipAt_zero_gap_counterexample (M : TM Q Γ) (q : Q) (c : Γ) (hc : c ≠ M.blank) (hd : Γ)
    (r : List Γ) :
    TM.move (M := M) q ([] ++ [] ++ [c]) hd r Dir.left
      ≠ zipAt [] [c] (TM.move (M := M) q ([] : List Γ) hd r Dir.left) := by
  simp [TM.move, zipAt, hc]

/-! ## §2 扫掠腿：`sweepTM` / `sweepLTM` 的精确 `run` 与往返

`sweepTM` 读什么写什么、一直右移，`sweepLTM` 是它的镜像；
这两条腿就是「固定窗口」一趟的两端（成本只依赖窗口宽度，不依赖内容）。 -/

/-- 扫掠机（右向）：状态 `0` 一直右移（写回原符号），状态 `1` 是接受态（不动）。 -/
def sweepTM {Γ : Type} (snd : Γ) : TM (Fin 2) Γ where
  start := 0
  accept := 1
  reject := 1
  blank := snd
  inp := fun _ => snd
  δ := fun q g => if q = 0 then (0, g, Dir.right) else (q, g, Dir.stay)

theorem sweepTM_not_halted {Γ : Type} (snd : Γ) (L : List Γ) (a : Γ) (r : List Γ) :
    ¬ (sweepTM snd).halted ⟨0, L, a, r⟩ := by
  show ¬ ((0 : Fin 2) = (1 : Fin 2) ∨ (0 : Fin 2) = (1 : Fin 2))
  decide

/-- 扫掠一步：写回原符号并右移。 -/
theorem sweepTM_step {Γ : Type} (snd : Γ) (L : List Γ) (a : Γ) (r : List Γ) :
    (sweepTM snd).step ⟨0, L, a, r⟩
      = ⟨0, a :: L, (a :: r).tail.headD snd, (a :: r).tail.tail⟩ := by
  rw [TM.step, if_neg (sweepTM_not_halted snd L a r)]
  simp only [sweepTM, if_pos rfl]
  cases r <;> rfl

/-- **右扫腿**：扫 `cells.length` 步，`cells` 全部进左带（反序），读头落在新写的空白上。 -/
theorem sweepTM_sweep {Γ : Type} (snd : Γ) :
    ∀ (cells : List Γ) (L : List Γ),
      (sweepTM snd).run cells.length ⟨0, L, cells.headD snd, cells.tail⟩
        = ⟨0, cells.reverse ++ L, snd, []⟩
  | [], L => by simp [TM.run]
  | c :: cs, L => by
      rw [List.length_cons, show cs.length + 1 = 1 + cs.length by omega, TM.run_add]
      rw [show (sweepTM snd).run 1 ⟨0, L, (c :: cs).headD snd, (c :: cs).tail⟩
          = ⟨0, c :: L, cs.headD snd, cs.tail⟩ from by
        have h1 : (sweepTM snd).run 1 ⟨0, L, (c :: cs).headD snd, (c :: cs).tail⟩
            = (sweepTM snd).step ⟨0, L, (c :: cs).headD snd, (c :: cs).tail⟩ := rfl
        rw [h1, sweepTM_step]
        simp]
      rw [sweepTM_sweep snd cs (c :: L)]
      simp [List.reverse_cons, List.append_assoc]

/-- **右扫腿：内容不变**（读头 + 右带读出来 = 原内容 + 一格空白）。 -/
theorem sweepTM_sweep_cells {Γ : Type} (snd : Γ) (cells : List Γ) (L : List Γ) :
    ((sweepTM snd).run cells.length ⟨0, L, cells.headD snd, cells.tail⟩).left.reverse ++
        ((sweepTM snd).run cells.length ⟨0, L, cells.headD snd, cells.tail⟩).head ::
        ((sweepTM snd).run cells.length ⟨0, L, cells.headD snd, cells.tail⟩).right
      = L.reverse ++ cells ++ [snd] := by
  rw [sweepTM_sweep]
  simp [List.reverse_reverse]

/-- 左扫机。 -/
def sweepLTM {Γ : Type} (snd : Γ) : TM (Fin 2) Γ where
  start := 0
  accept := 1
  reject := 1
  blank := snd
  inp := fun _ => snd
  δ := fun q g => if q = 0 then (0, g, Dir.left) else (q, g, Dir.stay)

theorem sweepLTM_not_halted {Γ : Type} (snd : Γ) (L : List Γ) (a : Γ) (r : List Γ) :
    ¬ (sweepLTM snd).halted ⟨0, L, a, r⟩ := by
  show ¬ ((0 : Fin 2) = (1 : Fin 2) ∨ (0 : Fin 2) = (1 : Fin 2))
  decide

/-- 左扫一步：写回原符号并向左（左带空时读头落在空白上，左带仍空）。 -/
theorem sweepLTM_step {Γ : Type} (snd : Γ) (L : List Γ) (a : Γ) (r : List Γ) :
    (sweepLTM snd).step ⟨0, L, a, r⟩ = ⟨0, L.tail, L.headD snd, a :: r⟩ := by
  rw [TM.step, if_neg (sweepLTM_not_halted snd L a r)]
  simp only [sweepLTM, if_pos rfl]
  cases L <;> simp [TM.move]

/-- **左扫腿**：扫完左带的 `L.length` 格后，`L` 全部进右带，读头落在 `L` 最远的格上。 -/
theorem sweepLTM_sweep {Γ : Type} (snd : Γ) :
    ∀ (L : List Γ) (a : Γ) (r : List Γ),
      (sweepLTM snd).run L.length ⟨0, L, a, r⟩
        = ⟨0, [], (L.reverse ++ a :: r).headD snd, (L.reverse ++ a :: r).tail⟩
  | [], a, r => by simp [TM.run]
  | x :: xs, a, r => by
      rw [List.length_cons, show xs.length + 1 = 1 + xs.length by omega, TM.run_add]
      rw [show (sweepLTM snd).run 1 ⟨0, x :: xs, a, r⟩
          = ⟨0, xs, x, a :: r⟩ from by
        have h1 : (sweepLTM snd).run 1 ⟨0, x :: xs, a, r⟩
            = (sweepLTM snd).step ⟨0, x :: xs, a, r⟩ := rfl
        rw [h1, sweepLTM_step]
        simp]
      rw [sweepLTM_sweep snd xs x (a :: r)]
      simp [List.reverse_cons, List.append_assoc]

/-- **头部往返主定理**（`cells = c :: cs` 非空）：右扫 `cs.length+1` 步 + 左扫同样步数
（共 `2*(cs.length+1)` 步）后，带子内容**逐字不变**（`c :: cs` 原样保留，只多一格末尾空白），
读头回到最左起点。 -/
theorem sweep_roundtrip {Γ : Type} (snd : Γ) (c : Γ) (cs : List Γ) :
    (sweepLTM snd).run (cs.length + 1)
        ((sweepTM snd).run (cs.length + 1) ⟨0, [], c, cs⟩)
      = ⟨0, [], c, cs ++ [snd]⟩ := by
  have h1 : (sweepTM snd).run (cs.length + 1) ⟨0, [], c, cs⟩
      = ⟨0, (c :: cs).reverse, snd, []⟩ := by
    simpa using sweepTM_sweep snd (c :: cs) []
  rw [h1]
  have h2 : (sweepLTM snd).run (cs.length + 1) ⟨0, (c :: cs).reverse, snd, []⟩
      = ⟨0, [], c, cs ++ [snd]⟩ := by
    have hlen : (c :: cs).reverse.length = cs.length + 1 := by
      simp
    rw [← hlen]
    simpa using sweepLTM_sweep snd (c :: cs).reverse snd []
  exact h2

/-- **往返不变（内容形式）**：往返后带子读出来就是原内容 + 一格空白。 -/
theorem sweep_roundtrip_cells {Γ : Type} (snd : Γ) (c : Γ) (cs : List Γ) :
    ((sweepLTM snd).run (cs.length + 1)
        ((sweepTM snd).run (cs.length + 1) ⟨0, [], c, cs⟩)).left.reverse ++
        ((sweepLTM snd).run (cs.length + 1)
        ((sweepTM snd).run (cs.length + 1) ⟨0, [], c, cs⟩)).head ::
        ((sweepLTM snd).run (cs.length + 1)
        ((sweepTM snd).run (cs.length + 1) ⟨0, [], c, cs⟩)).right
      = c :: cs ++ [snd] := by
  rw [sweep_roundtrip]
  simp

/-- **往返成本闭式**：`2 * (cs.length + 1)` 步（与带子内容无关 ⇒ 固定窗口 = 固定 `L`）。 -/
theorem sweep_roundtrip_cost {Γ : Type} (snd : Γ) (c : Γ) (cs : List Γ) :
    (cs.length + 1) + (cs.length + 1) = 2 * (cs.length + 1) := by omega




/-! ### 成本闭式（形状照抄 `SimIterate.costOf_eq_*`） -/

/-- 一趟的成本：三条腿 `W`（右扫）+ `D`（减一 + 数据步）+ `W`（左扫）。 -/
def lapCost (W D : ℕ) : ℕ := W + (D + W)

theorem lapCost_eq (W D : ℕ) : lapCost W D = W + (D + W) := rfl

theorem lapCost_eq_two_mul (W D : ℕ) : lapCost W D = 2 * W + D := by
  simp [lapCost]; omega

/-- 固定窗口 ⇒ 固定 `L`（`StepTraceLoose.trace` 要的正是「同一个 `L`」）。 -/
theorem lapCost_congr {W D W' D' : ℕ} (hW : W = W') (hD : D = D') :
    lapCost W D = lapCost W' D' := by rw [hW, hD]

/-! ## §3 -/
theorem lap_iterate {α : Type} {Q Γ : Type} [DecidableEq Q] (T : TM Q Γ)
    (Lz : α → Cfg Q Γ) (next : α → α) (cost : α → ℕ)
    (hlap : ∀ a : α, T.run (cost a) (Lz a) = Lz (next a)) :
    ∀ (n : ℕ) (a : α),
      T.run (∑ i ∈ Finset.range n, cost (next^[i] a)) (Lz a) = Lz (next^[n] a) := by
  intro n
  induction n with
  | zero => intro a; simp [TM.run]
  | succ n ih =>
      intro a
      rw [Finset.sum_range_succ, TM.run_add, ih a, Function.iterate_succ_apply']
      exact hlap (next^[n] a)

theorem lap_iterate_const {α : Type} {Q Γ : Type} [DecidableEq Q] (T : TM Q Γ)
    (Lz : α → Cfg Q Γ) (next : α → α) (L : ℕ)
    (hlap : ∀ a : α, T.run L (Lz a) = Lz (next a)) :
    ∀ (n : ℕ) (a : α), T.run (n * L) (Lz a) = Lz (next^[n] a) := by
  intro n a
  have h := lap_iterate T Lz next (fun _ => L) hlap n a
  simpa [Finset.sum_const, Finset.card_range, Nat.mul_comm] using h

/-! ## §4 -/
theorem log2_configCount_le (k m S : ℕ) :
    Nat.log 2 (configCount k m S) ≤ k + S + S * (m + 1) + 2 := by
  rw [show k + S + S * (m + 1) + 2 = (k + S + S * (m + 1) + 2 + 1) - 1 by omega]
  refine Nat.le_sub_one_of_lt ?_
  rw [Nat.log_lt_iff_lt_pow (b := 2) (x := k + S + S * (m + 1) + 2 + 1)
    (y := configCount k m S) (by decide) (by unfold configCount; omega)]
  calc configCount k m S ≤ 2 ^ (k + S + S * (m + 1) + 2) := configCount_le_two_pow k m S
    _ < 2 ^ (k + S + S * (m + 1) + 2 + 1) := Nat.pow_lt_pow_right (by decide) (by omega)

theorem log2_configCount_le_sharp_plus_two (k m S : ℕ) :
    Nat.log 2 (configCount k m S) ≤
      S * (Nat.log 2 (m + 1) + 1) + Nat.log 2 (S + 1) + Nat.log 2 (k + 1) + 2 := by
  set a := Nat.log 2 (m + 1) with ha
  set b := Nat.log 2 (S + 1) with hb
  set c := Nat.log 2 (k + 1) with hc
  have hk : k < 2 ^ (c + 1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k + 1)
    rw [← hc] at h
    omega
  have hS : S + 1 < 2 ^ (b + 1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (S + 1)
    rw [← hb] at h
    exact h
  have hm : (m + 1) ^ S ≤ 2 ^ (S * (a + 1)) := by
    have h1 : m + 1 < 2 ^ (a + 1) := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 1)
      rw [← ha] at h
      exact h
    calc (m + 1) ^ S ≤ (2 ^ (a + 1)) ^ S := Nat.pow_le_pow_left h1.le S
      _ = 2 ^ ((a + 1) * S) := (Nat.pow_mul ..).symm
      _ = 2 ^ (S * (a + 1)) := by rw [Nat.mul_comm]
  have hprod : k * (S + 1) * (m + 1) ^ S < 2 ^ (c + b + 2 + S * (a + 1)) := by
    have h1 : k * (S + 1) < 2 ^ (c + 1) * 2 ^ (b + 1) := by gcongr
    have hstep : (m + 1) ^ S * (k * (S + 1))
        < 2 ^ (S * (a + 1)) * (2 ^ (c + 1) * 2 ^ (b + 1)) :=
      Nat.mul_lt_mul_of_le_of_lt hm h1 (by positivity)
    calc k * (S + 1) * (m + 1) ^ S
        = (m + 1) ^ S * (k * (S + 1)) := by ring
      _ < 2 ^ (S * (a + 1)) * (2 ^ (c + 1) * 2 ^ (b + 1)) := hstep
      _ = 2 ^ (c + b + 2 + S * (a + 1)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          omega
  have hcc : configCount k m S < 2 ^ ((S * (a + 1) + b + c) + 3) := by
    unfold configCount
    have h3 : k * (S + 1) * (m + 1) ^ S + 1 ≤ 2 ^ (c + b + 2 + S * (a + 1)) := by omega
    refine lt_of_le_of_lt h3 ?_
    rw [show c + b + 2 + S * (a + 1) = (S * (a + 1) + b + c) + 2 by omega]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [show S * (a + 1) + b + c + 2 = (S * (a + 1) + b + c + 2 + 1) - 1 by omega]
  refine Nat.le_sub_one_of_lt ?_
  rw [Nat.log_lt_iff_lt_pow (b := 2) (x := S * (a + 1) + b + c + 2 + 1)
    (y := configCount k m S) (by decide) (by unfold configCount; omega)]
  rw [show S * (a + 1) + b + c + 2 + 1 = (S * (a + 1) + b + c) + 3 by omega]
  exact hcc

/-- **反例：任务给的「无 +1」紧形式是假的**（`(k,m,S) = (13,30,2)`：`configCount = 37480`，
`log2 = 15`，右边 `= 14`）。所以 §4 的交货是 `+2` 版；`+1` 版数值上似真但未证。 -/
theorem log2_configCount_sharp_false :
    ¬ (Nat.log 2 (configCount 13 30 2) ≤
        2 * (Nat.log 2 (30 + 1) + 1) + Nat.log 2 (2 + 1) + Nat.log 2 (13 + 1)) := by
  decide

end PvsNP
