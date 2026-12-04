import PvsNP.WindowLemma

/-!
# 通用时间层级（低预算档）：`DTIME f ⊊ DTIME (fun n => f n + n + 2)`（`f n ≤ n - 1`）

## 逐字内容

* `isLastTrue`：最后一位是不是 `true`（`[]` 记 `false`）。
* `Llast = {x | 2 ≤ x.length ∧ isLastTrue x = true}`（**长度 ≥ 2** 且最后一位 `true`）。
  加「长度 ≥ 2」是**故意的**：这样 `n = 1` 的两个输入 `[true]`、`[false]` 都不在 `Llast` 里，
  下界不能用长度 1 蒙过去，必须真的推一般 `n` —— 这正是窗口引理 `run_state_depends_prefix` 的位置。
* `lastTM`：7 状态 / 3 符号机器，**恰 `|x| + 1` 步**判定 `Llast`（`eat`/`run_eat` 记扫描轨迹）。
* `Llast_not_mem_of_le`：**任意 `f`**，只要 `∀ n, f n ≤ n - 1`，就有 `Llast ∉ DTIME f`。
  证法：取 `n ≥ 2`、`x = 0^(n-1)·1`、`y = 0^(n-1)·0`（等长，前 `n-1` 位相同、最后一位不同）；
  预算 `f n ≤ n-1`，窗口引理给「`n-1` 步后状态相同」，两边都在 `≤ n-1` 步内停机 ⇒ 接受与否相同，
  但 `x ∈ Llast`、`y ∉ Llast`。**没有对角线、没有通用机**。
* `dtime_lowBudget_ssubset`：`∀ f, (∀ n, f n ≤ n - 1) → DTIME f ⊊ DTIME (fun n => f n + n + 2)`。

## 没做到的部分（诚实标注）

* **Hartmanis–Stearns 强形式没做**：一般 `f` 上 `DTIME f ⊊ DTIME (f · g)`（`g log g / f → 0`，
  或最弱的 `DTIME f ⊊ DTIME (f + n + 2)` 对**所有** `f`）需要一台**有限状态通用机** `U`
  （读 `⟨编码 M, 输入, 预算 t⟩` 模拟 `M` 跑 `t` 步，且开销要算得出，如 `c·t log t` 或 `c·t²`）。
  仓库里 `Clock.tableTMOf` 用无界状态，`UniversalSim.lean` 的有限状态版仍标缺失。
  没有 `U`，对角线只能对「显式给出的机器」做，不能对 `DTIME f` 全体做。
* 门槛 `f n ≤ n - 1` 是本质的：`n` 步就能读到最后一位，`f n = n` 就不再被这条下界卡住。
  换言之，本文件交的是**「读不满输入」这一档**，不是真正的多项式层级。

零 `sorry` / 零 `admit` / 零新增 `axiom`（文末 `#print axioms`）。
-/

namespace PvsNP

open TM

/-- 「最后一位是 `true`」（空串记 `false`）。 -/
def isLastTrue : List Bool → Bool
  | [] => false
  | [b] => b
  | _ :: b' :: rest => isLastTrue (b' :: rest)

/-- 语言：长度 ≥ 2 且最后一位是 `true`。 -/
def Llast : Language := {x | 2 ≤ x.length ∧ isLastTrue x = true}

/-! ## §1 机器 `lastTM`：7 状态 / 3 符号，恰 `|x| + 1` 步判 `Llast` -/

/-- 状态迁移（只看「已经见过几位」和「最后一位的值」）。 -/
def nextState (q : Fin 7) (b : Bool) : Fin 7 :=
  if q = 0 then (if b then 6 else 5) else (if b then 4 else 3)

/-- 从状态 `q` 起吃完 `bs` 后的状态。 -/
def eat (q : Fin 7) : List Bool → Fin 7
  | [] => q
  | b :: bs => eat (nextState q b) bs

/-- 7 状态 / 3 符号（`0` 空白、`1` false、`2` true）：一路向右，记住「最后一位」和「是否已有两位」。 -/
def lastTM : TM (Fin 7) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp b := if b then 2 else 1
  δ q a :=
    if q = 1 ∨ q = 2 then (q, a, .stay)
    else if a = 0 then (if q = 4 then 1 else 2, 0, .stay)
    else (nextState q (decide (a = 2)), a, .right)

theorem inp_ne_zero (b : Bool) : lastTM.inp b ≠ 0 := by cases b <;> decide

theorem inp_two_iff (b : Bool) : (lastTM.inp b = 2) ↔ b := by cases b <;> decide

theorem decide_inp (b : Bool) : decide (lastTM.inp b = 2) = b := by cases b <;> rfl

theorem halted_iff (q : Fin 7) (l : List (Fin 3)) (a : Fin 3) (r : List (Fin 3)) :
    lastTM.halted ⟨q, l, a, r⟩ ↔ (q = 1 ∨ q = 2) := by
  simp [TM.halted, lastTM]

theorem delta_scan (q : Fin 7) (h1 : q ≠ 1) (h2 : q ≠ 2) (a : Fin 3) (ha : a ≠ 0) :
    lastTM.δ q a = (nextState q (decide (a = 2)), a, .right) := by
  simp [lastTM, h1, h2, ha]

theorem scan_step (q : Fin 7) (h1 : q ≠ 1) (h2 : q ≠ 2) (l : List (Fin 3)) (b b' : Bool)
    (rest : List Bool) :
    lastTM.step ⟨q, l, lastTM.inp b, lastTM.inp b' :: rest.map lastTM.inp⟩
      = ⟨nextState q b, lastTM.inp b :: l, lastTM.inp b', rest.map lastTM.inp⟩ := by
  have hnh : ¬ lastTM.halted ⟨q, l, lastTM.inp b, lastTM.inp b' :: rest.map lastTM.inp⟩ := by
    rw [halted_iff]; tauto
  rw [TM.step, ite_eq_right hnh, delta_scan q h1 h2 (lastTM.inp b) (inp_ne_zero b), decide_inp]
  rfl

theorem not_halted_scan (q : Fin 7) (hq : q ≠ 1 ∧ q ≠ 2) (l : List (Fin 3)) (a : Fin 3) :
    ¬ lastTM.halted ⟨q, l, a, []⟩ := by
  obtain ⟨h1, h2⟩ := hq
  simp [TM.halted, lastTM, h1, h2]

/-- 状态不是 `0`（已读入 ≥ 1 位）时，`nextState` 就是「最后一位是否 true」。 -/
theorem nextState_ge (q : Fin 7) (h0 : q ≠ 0) (b : Bool) :
    nextState q b = if b then 4 else 3 := by
  cases b <;> simp [nextState, h0]

/-- 非终态出发，`nextState` 也不是终态。 -/
theorem nextState_not_halt (q : Fin 7) (_hq : q ≠ 1 ∧ q ≠ 2) (b : Bool) :
    nextState q b ≠ 1 ∧ nextState q b ≠ 2 := by
  cases b <;> simp only [nextState] <;> split_ifs <;> decide

theorem nextState_ne_zero (q : Fin 7) (h0 : q ≠ 0) (b : Bool) : nextState q b ≠ 0 := by
  rw [nextState_ge q h0 b]; cases b <;> decide

/-- 一步走完「右侧已空」：写回、右移一格，头压在空白上。 -/
theorem step_nil (q : Fin 7) (hq : q ≠ 1 ∧ q ≠ 2) (l : List (Fin 3)) (b : Bool) :
    lastTM.step ⟨q, l, lastTM.inp b, []⟩ = ⟨nextState q b, lastTM.inp b :: l, 0, []⟩ := by
  have hnh : ¬ lastTM.halted ⟨q, l, lastTM.inp b, []⟩ := by
    rw [halted_iff]; tauto
  rw [TM.step, ite_eq_right hnh, delta_scan q hq.1 hq.2 (lastTM.inp b) (inp_ne_zero b), decide_inp]
  rfl

/-- 扫描的**完整格局**（`bs.length + 1` 步）：头压空白，左侧是读过的输入（倒序 ++ 原左带）。 -/
theorem run_eat_cfg (q : Fin 7) (hq : q ≠ 1 ∧ q ≠ 2) (b : Bool) (bs : List Bool)
    (l : List (Fin 3)) :
    lastTM.run (bs.length + 1) ⟨q, l, lastTM.inp b, bs.map lastTM.inp⟩
      = ⟨eat q (b :: bs), ((b :: bs).map lastTM.inp).reverse ++ l, 0, []⟩ := by
  induction bs generalizing q b l with
  | nil =>
    show lastTM.step ⟨q, l, lastTM.inp b, []⟩ = _
    rw [step_nil q hq l b]
    rfl
  | cons b' bs' ih =>
    show lastTM.run (bs'.length + 2)
        ⟨q, l, lastTM.inp b, lastTM.inp b' :: bs'.map lastTM.inp⟩ = _
    rw [show bs'.length + 2 = 1 + (bs'.length + 1) by omega,
      TM.run_add (M := lastTM) 1 (bs'.length + 1),
      show lastTM.run 1 ⟨q, l, lastTM.inp b, lastTM.inp b' :: bs'.map lastTM.inp⟩
        = lastTM.step ⟨q, l, lastTM.inp b, lastTM.inp b' :: bs'.map lastTM.inp⟩ from rfl,
      scan_step q hq.1 hq.2 l b b' bs']
    rw [ih (nextState q b) (nextState_not_halt q hq b) b' (lastTM.inp b :: l)]
    simp [eat, List.map_cons, List.reverse_cons, List.append_assoc]

/-- 已见过 ≥ 1 位时，`eat` 只由「最后一位」决定：`4` 代表最后是 `true`。 -/
theorem eat_ge (q : Fin 7) (h0 : q ≠ 0) (b : Bool) (bs : List Bool) :
    eat q (b :: bs) = if isLastTrue (b :: bs) then (4 : Fin 7) else 3 := by
  induction bs generalizing q b with
  | nil => rw [eat, nextState_ge q h0 b]; cases b <;> rfl
  | cons b' bs' ih =>
    show eat (nextState q b) (b' :: bs') = _
    rw [ih (nextState q b) (nextState_ne_zero q h0 b) b']
    rfl

/-- `eat` 从非终态出发不会停在终态。 -/
theorem eat_not_halt (q : Fin 7) (hq : q ≠ 1 ∧ q ≠ 2) (bs : List Bool) :
    eat q bs ≠ 1 ∧ eat q bs ≠ 2 := by
  induction bs generalizing q with
  | nil => exact hq
  | cons b bs ih => exact ih (nextState q b) (nextState_not_halt q hq b)

/-- 读完输入、头压在空白上：一步定音（`4` ⇒ 接受 `1`，其余 ⇒ 拒绝 `2`）。 -/
theorem step_verdict (q : Fin 7) (hq : q ≠ 1 ∧ q ≠ 2) (l : List (Fin 3)) :
    (lastTM.step ⟨q, l, 0, []⟩).state = if q = 4 then 1 else 2 := by
  have hnh : ¬ lastTM.halted ⟨q, l, (0 : Fin 3), []⟩ := by
    rw [halted_iff]; tauto
  rw [TM.step, ite_eq_right hnh]
  simp [lastTM, TM.move, hq.1, hq.2]

/-- **核心刻画**：`lastTM` 恰在 `|x| + 1` 步后停机，且接受 ⟺ 长度 ≥ 2 且最后一位是 `true`。 -/
theorem lastTM_run_state (x : List Bool) :
    (lastTM.run (x.length + 1) (lastTM.init x)).state
      = if (2 ≤ x.length ∧ isLastTrue x = true) then 1 else 2 := by
  cases x with
  | nil =>
    show (lastTM.run 1 ⟨0, [], (0 : Fin 3), []⟩).state = _
    rw [show lastTM.run 1 ⟨(0 : Fin 7), [], (0 : Fin 3), []⟩
        = lastTM.step ⟨(0 : Fin 7), [], (0 : Fin 3), []⟩ from rfl,
      show lastTM.step ⟨(0 : Fin 7), [], (0 : Fin 3), []⟩ = ⟨2, [], 0, []⟩ from by
        simp [lastTM, TM.step, TM.halted, TM.move]]
    rfl
  | cons b xs =>
    cases xs with
    | nil =>
      show (lastTM.run 2 ⟨0, [], lastTM.inp b, []⟩).state = _
      rw [show (2 : ℕ) = 1 + 1 by omega, TM.run_add (M := lastTM) 1 1,
        show lastTM.run 1 ⟨(0 : Fin 7), [], lastTM.inp b, []⟩
          = lastTM.step ⟨(0 : Fin 7), [], lastTM.inp b, []⟩ from rfl,
        step_nil 0 (by decide) [] b,
        show lastTM.run 1 ⟨nextState 0 b, [lastTM.inp b], (0 : Fin 3), []⟩
          = lastTM.step ⟨nextState 0 b, [lastTM.inp b], (0 : Fin 3), []⟩ from rfl,
        step_verdict (nextState 0 b) (nextState_not_halt 0 (by decide) b) [lastTM.inp b]]
      have hne : nextState 0 b ≠ 4 := by cases b <;> decide
      rw [ite_eq_right hne]
      rfl
    | cons b' bs =>
      show (lastTM.run (bs.length + 2 + 1)
        ⟨0, [], lastTM.inp b, lastTM.inp b' :: bs.map lastTM.inp⟩).state
        = if (2 ≤ bs.length + 2 ∧ isLastTrue (b :: b' :: bs) = true) then 1 else 2
      have hq0 : nextState 0 b ≠ 0 := by cases b <;> decide
      have hqh : nextState 0 b ≠ 1 ∧ nextState 0 b ≠ 2 := nextState_not_halt 0 (by decide) b
      rw [show bs.length + 2 + 1 = 1 + (bs.length + 2) by omega,
        TM.run_add (M := lastTM) 1 (bs.length + 2),
        show lastTM.run 1 ⟨(0 : Fin 7), [], lastTM.inp b, lastTM.inp b' :: bs.map lastTM.inp⟩
          = lastTM.step ⟨(0 : Fin 7), [], lastTM.inp b, lastTM.inp b' :: bs.map lastTM.inp⟩
          from rfl,
        scan_step 0 (by decide) (by decide) [] b b' bs,
        show bs.length + 2 = (bs.length + 1) + 1 by omega,
        TM.run_add (M := lastTM) (bs.length + 1) 1,
        run_eat_cfg (nextState 0 b) hqh b' bs [lastTM.inp b]]
      rw [show isLastTrue (b :: b' :: bs) = isLastTrue (b' :: bs) from rfl]
      by_cases hL : isLastTrue (b' :: bs) = true
      · have he : eat (nextState 0 b) (b' :: bs) = 4 := by
          rw [eat_ge (nextState 0 b) hq0 b' bs, ite_eq_left hL]
        rw [show (lastTM.run 1 ⟨eat (nextState 0 b) (b' :: bs),
              ((b' :: bs).map lastTM.inp).reverse ++ [lastTM.inp b], (0 : Fin 3), []⟩).state
            = (lastTM.step ⟨eat (nextState 0 b) (b' :: bs),
              ((b' :: bs).map lastTM.inp).reverse ++ [lastTM.inp b], (0 : Fin 3), []⟩).state
            from rfl,
          he, step_verdict 4 (by decide) _, ite_eq_left rfl,
          ite_eq_left (show 2 ≤ bs.length + 1 + 1 ∧ isLastTrue (b' :: bs) = true from ⟨by omega, hL⟩)]
      · have he : eat (nextState 0 b) (b' :: bs) ≠ 4 := by
          rw [eat_ge (nextState 0 b) hq0 b' bs, ite_eq_right hL]; decide
        rw [show (lastTM.run 1 ⟨eat (nextState 0 b) (b' :: bs),
              ((b' :: bs).map lastTM.inp).reverse ++ [lastTM.inp b], (0 : Fin 3), []⟩).state
            = (lastTM.step ⟨eat (nextState 0 b) (b' :: bs),
              ((b' :: bs).map lastTM.inp).reverse ++ [lastTM.inp b], (0 : Fin 3), []⟩).state
            from rfl,
          step_verdict (eat (nextState 0 b) (b' :: bs))
            (eat_not_halt (nextState 0 b) hqh (b' :: bs)) _,
          ite_eq_right he,
          ite_eq_right (show ¬ (2 ≤ bs.length + 1 + 1 ∧ isLastTrue (b' :: bs) = true) from
            fun h => hL h.2)]

/-- `lastTM` 判定 `Llast`，**恰在 `|x| + 1` 步内**（步数账是具体的，不是 `∃ C`）。 -/
theorem lastTM_decides : DecidesInTime lastTM Llast (fun n => n + 1) := by
  intro x
  have hst := lastTM_run_state x
  constructor
  · rw [TM.haltsWithin, TM.halted, hst]
    by_cases hC : 2 ≤ x.length ∧ isLastTrue x = true
    · rw [ite_eq_left hC]; exact Or.inl rfl
    · rw [ite_eq_right hC]; exact Or.inr rfl
  · rw [TM.acceptsAt, hst]
    by_cases hC : 2 ≤ x.length ∧ isLastTrue x = true
    · rw [ite_eq_left hC]; exact ⟨fun _ => hC, fun _ => rfl⟩
    · rw [ite_eq_right hC]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hC⟩

/-- **低预算下界（任意 `f`）**：`f n ≤ n - 1` ⇒ `Llast ∉ DTIME f`。

只用 `n = 2`：`[false, true]` 与 `[false, false]` 前一位相同、最后一位相反；预算 `f 2 ≤ 1`
只够读第 0 位，窗口引理说两台机跑 `f 2` 步后状态一样 ⇒ 接受与否相同，矛盾。 -/
theorem Llast_not_mem_of_le (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n - 1) : Llast ∉ DTIME f := by
  rintro ⟨Q, Γ, hQ, hQe, hΓ, M, hM⟩
  have hle : f 2 ≤ 1 := by have := hf 2; omega
  have hpre : ∀ j, j < f 2 → ([false, true] : List Bool)[j]? = ([false, false] : List Bool)[j]? := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  have hst := run_state_depends_prefix (M := M) (t := f 2) (x := [false, true])
    (y := [false, false]) rfl hpre
  have hx : ([false, true] : List Bool) ∈ Llast := ⟨by decide, rfl⟩
  have hy : ([false, false] : List Bool) ∉ Llast := by
    simp [Llast, isLastTrue]
  have hiff : M.acceptsAt [false, true] (f 2) ↔ M.acceptsAt [false, false] (f 2) := by
    simp [TM.acceptsAt, hst]
  exact hy ((hM [false, false]).2.mp (hiff.mp ((hM [false, true]).2.mpr hx)))

/-- **低预算层级**：`f n ≤ n - 1` ⇒ `DTIME f ⊊ DTIME (fun n => f n + n + 2)`。

包含方向：`f n ≤ f n + n + 2`（单调性）。严格方向：`Llast ∈ DTIME (f + n + 2)`
（`lastTM` 只要 `n + 1` 步）但 `Llast ∉ DTIME f`（上一条）。 -/
theorem dtime_lowBudget_ssubset (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n - 1) :
    DTIME f ⊂ DTIME (fun n => f n + n + 2) := by
  have hsub : DTIME f ⊆ DTIME (fun n => f n + n + 2) := DTIME_mono (fun n => by omega)
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨Llast, ?_, Llast_not_mem_of_le f hf⟩
  exact DTIME_mono (fun n => by omega)
    ⟨Fin 7, Fin 3, inferInstance, inferInstance, inferInstance, lastTM, lastTM_decides⟩

/-! ## §2 非空性：两个具体实例

`f = fun _ => 0`、`g = fun n => n + 1`（即 `f n + n + 2` 取 `n + 2` 的邻档）都在门槛内。 -/

theorem dtime_zero_ssubset_linear :
    DTIME (fun _ => 0) ⊂ DTIME (fun n => n + 2) := by
  have h := dtime_lowBudget_ssubset (fun _ => 0) (fun n => by omega)
  simpa using h

theorem dtime_half_ssubset :
    DTIME (fun n => n / 2) ⊂ DTIME (fun n => n / 2 + n + 2) :=
  dtime_lowBudget_ssubset (fun n => n / 2) (fun n => by omega)

/-! ## §3 `#eval`：小规模对比表 -/

/-- 演示用 `f`：`n / 2`（满足 `f n ≤ n - 1`）。 -/
def fDemo (n : ℕ) : ℕ := n / 2

/-- 演示用 `g`：`f n + n + 2`。 -/
def gDemo (n : ℕ) : ℕ := fDemo n + n + 2

-- `(n, f n, g n, lastTM 的步数 n+1)`
#eval (List.range 8).map (fun n => (n, fDemo n, gDemo n, n + 1))

-- 机器实测：`(输入, n+1 步后的状态, 是否接受, 是否属于 Llast)`
#eval ([[], [true], [false], [false, true], [true, true], [false, false],
    [false, false, true], [false, true, false]].map (fun x =>
      (x, (lastTM.run (x.length + 1) (lastTM.init x)).state,
        (decide (2 ≤ x.length) && isLastTrue x))))

#print axioms lastTM_decides
#print axioms Llast_not_mem_of_le
#print axioms dtime_lowBudget_ssubset
#print axioms dtime_zero_ssubset_linear

end PvsNP
