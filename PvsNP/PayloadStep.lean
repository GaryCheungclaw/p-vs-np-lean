import PvsNP.VerdictClose

/-!
# N31 携带值步进机 `payTM`：一趟 = 一个格子的一步（且注入）

## 为什么需要这台机器

`VerdictClose` 的 §5 证了两条硬障碍：

* `lapTM_accept_eq_reject`：`lapTM` 的 `accept = reject = 3`，停机即接受；
* `sw_map_not_injective`：`lapTM` 一趟对数据区的映射是 `l ↦ l.map (sw σ)`，
  **不是单射**（`σ .dat = b1` 时 `[dat,b1]` 与 `[b1,b1]` 撞车）。

第二条的含义很硬：**一趟 = 一步** 与 **单射编码** 在 `lapTM` 上不可能同时成立。
根因不是「没写够」，而是 `lapTM` 的状态只有 `Fin 4`，**没有携带值**：一趟之内它把
每个 `dat` 格都按 `σ` 覆盖一遍，信息在格与格之间塌缩，任何有限状态都记不住被抹掉的
那一份。

## 本文件交什么

1. **状态设计**：`PStep = Fin 4 × PSym`（相位 × 携带符号）。四相位
   `0` 出（右扫、写第一格）、`1` 续扫（右扫、不写）、`2` 归（左扫回家）、`3` 停机。
2. **机器 `payTM σ`**：出扫时把**读到的符号装进状态**（并把它写回本格，payload 即原值），
   归扫时按 `σ` 写回 —— 一趟只动**一个**格子，payload 记住它的原始值。
3. **`pay_lap`（逐字）**：`2·|d|+3` 步后，数据区 = `sw1 σ d`（一次单步改写），
   状态 = 被改写那个符号的原值，相位回到 `0`、头回家格。
4. **`payStep_injective`**：一趟的映射 `(payload, data) ↦ (原值, sw1 σ data)` **是单射**，
   **对任意 `σ`**（不需要 `σ` 单射）。并用 `payload_separates_where_sw_collapses` 给出
   逐点见证：`[dat,b1]` 与 `[b1,b1]` 在 `sw` 下撞车，在 `payStep` 下被 payload 分开。
5. **`StepTracePoly` 的诚实账**：
   * `stepTracePoly_of_halting`：**能停机**的判定器上 `StepTracePoly` 可满足（真定理）；
   * `PayloadStepGap`：一般情形的**精确命名缺口**，把 `StepTracePoly.trace` 一条拆成
     五条各自命名的义务（`hinit / hstep / hinj / hinLap / hhalt`），
   * `stepTracePoly_of_payloadGap`：该缺口 ⇒ `Nonempty (StepTracePoly s)`（真定理，
     缺口因此**严格更细**，而不是把结论当假设）。

口径：零 sorry / 零 admit / 零新 axiom；只新建本文件，未改任何既有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

/-! ## §1 状态：相位 × 携带符号 -/

/-- 携带值步进机的状态：`(相位, 携带符号)`。 -/
abbrev PStep := Fin 4 × PSym

/-- 携带值步进机：一趟只改写**第一格**，并把它的原始值带在状态里。
（窗口 `hm :: d ++ [senR]`，头从家格 `hm` 出发。） -/
def payTM (σ : PSym → PSym) : TM PStep PSym where
  start := ((0 : Fin 4), PSym.blank)
  accept := ((3 : Fin 4), PSym.blank)
  reject := ((3 : Fin 4), PSym.blank)
  blank := PSym.blank
  inp := fun _ => PSym.dat
  δ := fun q g =>
    if q.1 = (0 : Fin 4) then
      (if g = PSym.hm then ((0, q.2), g, Dir.right)
       else if g = PSym.senR then ((2, q.2), g, Dir.left)
       else ((1, g), sw σ g, Dir.right))
    else if q.1 = (1 : Fin 4) then
      (if g = PSym.senR then ((2, q.2), g, Dir.left)
       else ((1, q.2), g, Dir.right))
    else if q.1 = (2 : Fin 4) then
      (if g = PSym.hm then ((0, q.2), g, Dir.stay)
       else ((2, q.2), g, Dir.left))
    else (((3 : Fin 4), PSym.blank), g, Dir.stay)

/-- 单步规则（数据区）：只改写**首格**。 -/
def sw1 (σ : PSym → PSym) : List PSym → List PSym
  | [] => []
  | a :: t => sw σ a :: t

/-- 一趟的抽象映射：`(携带值, 数据区) ↦ (被改写格的原值, 改写后的数据区)`。 -/
def payStep (σ : PSym → PSym) (c : PSym) (d : List PSym) : PSym × List PSym :=
  match d with
  | [] => (c, [])
  | a :: t => (a, sw σ a :: t)

/-! ## §2 基础引理：停机判定与相位单步 -/

theorem pay_phase_ne_halt {q : Fin 4} {c : PSym} (hq : q.val ≠ 3) :
    ((q, c) : PStep) ≠ ((3 : Fin 4), PSym.blank) := by
  intro h
  have h1 : q.val = 3 := by
    have h2 := congrArg (fun p : PStep => p.1.val) h
    simpa using h2
  exact hq h1

theorem pay_halted_iff (σ : PSym → PSym) (q : Fin 4) (c : PSym) (l : List PSym) (g : PSym)
    (r : List PSym) :
    (payTM σ).halted ⟨(q, c), l, g, r⟩ ↔ ((q, c) : PStep) = ((3 : Fin 4), PSym.blank) := by
  show ((q, c) : PStep) = ((3 : Fin 4), PSym.blank)
      ∨ ((q, c) : PStep) = ((3 : Fin 4), PSym.blank) ↔ _
  exact ⟨fun h => h.elim id id, fun h => Or.inl h⟩

theorem pay_run_one (σ : PSym → PSym) (c : Cfg PStep PSym) :
    (payTM σ).run 1 c = (payTM σ).step c := rfl

/-- 相位 0、家格上：右移一格，什么都不写。 -/
theorem pay_δ_0_hm (σ : PSym → PSym) (c : PSym) :
    (payTM σ).δ ((0 : Fin 4), c) PSym.hm = (((0, c), PSym.hm, Dir.right)) := rfl

/-- 相位 0、非家格非哨兵：写 `sw σ`，携带原值，右移。 -/
theorem pay_δ_0_other (σ : PSym → PSym) (c a : PSym) (ha : a ≠ PSym.hm) (hs : a ≠ PSym.senR) :
    (payTM σ).δ ((0 : Fin 4), c) a = (((1, a), sw σ a, Dir.right)) := by
  simp [payTM, ha, hs]

/-- 相位 1、哨兵：左移，转相位 2。 -/
theorem pay_δ_1_sen (σ : PSym → PSym) (c : PSym) :
    (payTM σ).δ ((1 : Fin 4), c) PSym.senR = (((2, c), PSym.senR, Dir.left)) := rfl

/-- 相位 1、非哨兵：右移，不写。 -/
theorem pay_δ_1_other (σ : PSym → PSym) (c a : PSym) (ha : a ≠ PSym.senR) :
    (payTM σ).δ ((1 : Fin 4), c) a = (((1, c), a, Dir.right)) := by
  simp [payTM, ha]

/-- 相位 2、家格：转相位 0，原地。 -/
theorem pay_δ_2_hm (σ : PSym → PSym) (c : PSym) :
    (payTM σ).δ ((2 : Fin 4), c) PSym.hm = (((0, c), PSym.hm, Dir.stay)) := rfl

/-- 相位 2、非家格：左移，不写。 -/
theorem pay_δ_2_other (σ : PSym → PSym) (c a : PSym) (ha : a ≠ PSym.hm) :
    (payTM σ).δ ((2 : Fin 4), c) a = (((2, c), a, Dir.left)) := by
  simp [payTM, ha]

theorem step_ph0_hm (σ : PSym → PSym) (c : PSym) (l r : List PSym) :
    (payTM σ).step ⟨((0 : Fin 4), c), l, PSym.hm, r⟩
      = ⟨((0 : Fin 4), c), PSym.hm :: l, r.headD PSym.blank, r.tail⟩ := by
  have hh : ¬ (payTM σ).halted ⟨((0 : Fin 4), c), l, PSym.hm, r⟩ := by
    rw [pay_halted_iff]; exact pay_phase_ne_halt (by decide)
  rw [TM.step, if_neg hh]
  simp only [pay_δ_0_hm]
  cases r <;> rfl

theorem step_ph0_write (σ : PSym → PSym) (c : PSym) (l : List PSym) (a : PSym)
    (r : List PSym) (hah : a ≠ PSym.hm) (has : a ≠ PSym.senR) :
    (payTM σ).step ⟨((0 : Fin 4), c), l, a, r⟩
      = ⟨((1 : Fin 4), a), sw σ a :: l, r.headD PSym.blank, r.tail⟩ := by
  have hh : ¬ (payTM σ).halted ⟨((0 : Fin 4), c), l, a, r⟩ := by
    rw [pay_halted_iff]; exact pay_phase_ne_halt (by decide)
  rw [TM.step, if_neg hh]
  simp only [pay_δ_0_other σ c a hah has]
  cases r <;> rfl

theorem step_ph1_sen (σ : PSym → PSym) (c : PSym) (l r : List PSym) :
    (payTM σ).step ⟨((1 : Fin 4), c), l, PSym.senR, r⟩
      = ⟨((2 : Fin 4), c), l.tail, l.headD PSym.blank, PSym.senR :: r⟩ := by
  have hh : ¬ (payTM σ).halted ⟨((1 : Fin 4), c), l, PSym.senR, r⟩ := by
    rw [pay_halted_iff]; exact pay_phase_ne_halt (by decide)
  rw [TM.step, if_neg hh]
  simp only [pay_δ_1_sen σ c]
  cases l <;> rfl

theorem step_ph1_other (σ : PSym → PSym) (c : PSym) (l : List PSym) (a : PSym)
    (r : List PSym) (ha : a ≠ PSym.senR) :
    (payTM σ).step ⟨((1 : Fin 4), c), l, a, r⟩
      = ⟨((1 : Fin 4), c), a :: l, r.headD PSym.blank, r.tail⟩ := by
  have hh : ¬ (payTM σ).halted ⟨((1 : Fin 4), c), l, a, r⟩ := by
    rw [pay_halted_iff]; exact pay_phase_ne_halt (by decide)
  rw [TM.step, if_neg hh]
  simp only [pay_δ_1_other σ c a ha]
  cases r <;> rfl

theorem step_ph2_hm (σ : PSym → PSym) (c : PSym) (l r : List PSym) :
    (payTM σ).step ⟨((2 : Fin 4), c), l, PSym.hm, r⟩
      = ⟨((0 : Fin 4), c), l, PSym.hm, r⟩ := by
  have hh : ¬ (payTM σ).halted ⟨((2 : Fin 4), c), l, PSym.hm, r⟩ := by
    rw [pay_halted_iff]; exact pay_phase_ne_halt (by decide)
  rw [TM.step, if_neg hh]
  simp only [pay_δ_2_hm σ c]
  rfl

theorem step_ph2_other (σ : PSym → PSym) (c : PSym) (l : List PSym) (a : PSym)
    (r : List PSym) (ha : a ≠ PSym.hm) :
    (payTM σ).step ⟨((2 : Fin 4), c), l, a, r⟩
      = ⟨((2 : Fin 4), c), l.tail, l.headD PSym.blank, a :: r⟩ := by
  have hh : ¬ (payTM σ).halted ⟨((2 : Fin 4), c), l, a, r⟩ := by
    rw [pay_halted_iff]; exact pay_phase_ne_halt (by decide)
  rw [TM.step, if_neg hh]
  simp only [pay_δ_2_other σ c a ha]
  cases l <;> rfl

/-! ## §3 三条腿的精确 `run` -/

/-- **出扫腿（相位 1，不写）**：从 `a` 右扫过 `cells`，停在哨兵上。
成本 `|cells| + 1`；数据逐字保留（左带反序）。 -/
theorem run_ph1 (σ : PSym → PSym) :
    ∀ (cells : List PSym) (l : List PSym) (a c : PSym), a ≠ PSym.senR →
      (∀ x ∈ cells, x ≠ PSym.senR) →
      (payTM σ).run (cells.length + 1)
          ⟨((1 : Fin 4), c), l, a, cells ++ [PSym.senR]⟩
        = ⟨((1 : Fin 4), c), (a :: cells).reverse ++ l, PSym.senR, []⟩
  | [], l, a, c, ha, _ => by
      simp only [List.length_nil, List.nil_append, Nat.zero_add]
      rw [pay_run_one, step_ph1_other σ c l a [PSym.senR] ha]
      simp
  | b :: bs, l, a, c, ha, hb => by
      have hb' : b ≠ PSym.senR := hb b (by simp)
      have hbs : ∀ x ∈ bs, x ≠ PSym.senR := fun x hx => hb x (by simp [hx])
      have hstep : (payTM σ).run 1 ⟨((1 : Fin 4), c), l, a, (b :: bs) ++ [PSym.senR]⟩
          = ⟨((1 : Fin 4), c), a :: l, b, bs ++ [PSym.senR]⟩ := by
        rw [pay_run_one, step_ph1_other σ c l a ((b :: bs) ++ [PSym.senR]) ha]
        rfl
      show (payTM σ).run ((b :: bs).length + 1)
          ⟨((1 : Fin 4), c), l, a, (b :: bs) ++ [PSym.senR]⟩ = _
      rw [List.length_cons, show bs.length + 1 + 1 = 1 + (bs.length + 1) by omega,
        TM.run_add (M := payTM σ) 1 (bs.length + 1), hstep]
      rw [run_ph1 σ bs (a :: l) b c hb' hbs]
      simp [List.reverse_cons, List.append_assoc]

/-- **出扫 + 写首格**：从相位 0、头在第一格 `a` 出发，先写 `sw σ a`（payload 存 `a`），
再右扫到哨兵。成本 `|cells| + 1`（`cells` 是头右边的格子）。 -/
theorem run_pay_out (σ : PSym → PSym) :
    ∀ (cells : List PSym) (l : List PSym) (a c : PSym), a ≠ PSym.hm → a ≠ PSym.senR →
      (∀ x ∈ cells, x ≠ PSym.senR) →
      (payTM σ).run (cells.length + 1)
          ⟨((0 : Fin 4), c), l, a, cells ++ [PSym.senR]⟩
        = ⟨((1 : Fin 4), a), (sw σ a :: cells).reverse ++ l, PSym.senR, []⟩
  | [], l, a, c, hah, has, _ => by
      simp only [List.length_nil, List.nil_append, Nat.zero_add]
      rw [pay_run_one, step_ph0_write σ c l a [PSym.senR] hah has]
      simp
  | b :: bs, l, a, c, hah, has, hb => by
      have hb' : b ≠ PSym.senR := hb b (by simp)
      have hbs : ∀ x ∈ bs, x ≠ PSym.senR := fun x hx => hb x (by simp [hx])
      have hstep : (payTM σ).run 1 ⟨((0 : Fin 4), c), l, a, (b :: bs) ++ [PSym.senR]⟩
          = ⟨((1 : Fin 4), a), sw σ a :: l, b, bs ++ [PSym.senR]⟩ := by
        rw [pay_run_one, step_ph0_write σ c l a ((b :: bs) ++ [PSym.senR]) hah has]
        rfl
      show (payTM σ).run ((b :: bs).length + 1)
          ⟨((0 : Fin 4), c), l, a, (b :: bs) ++ [PSym.senR]⟩ = _
      rw [List.length_cons, show bs.length + 1 + 1 = 1 + (bs.length + 1) by omega,
        TM.run_add (M := payTM σ) 1 (bs.length + 1), hstep]
      rw [run_ph1 σ bs (sw σ a :: l) b a hb' hbs]
      simp [List.reverse_cons, List.append_assoc]

/-- **归扫腿（相位 2）**：从 `cells` 的最右格左扫过 `cells`，落到家格上转相位 0。
成本 `|cells| + 2`。 -/
theorem run_ph2 (σ : PSym → PSym) :
    ∀ (cells : List PSym) (rest rr : List PSym) (a c : PSym),
      (∀ x ∈ cells, x ≠ PSym.hm) → a ≠ PSym.hm →
      (payTM σ).run (cells.length + 2)
          ⟨((2 : Fin 4), c), cells ++ PSym.hm :: rest, a, rr⟩
        = ⟨((0 : Fin 4), c), rest, PSym.hm, cells.reverse ++ a :: rr⟩
  | [], rest, rr, a, c, _, ha => by
      have hstep : (payTM σ).run 1 ⟨((2 : Fin 4), c), ([] : List PSym) ++ PSym.hm :: rest, a, rr⟩
          = ⟨((2 : Fin 4), c), rest, PSym.hm, a :: rr⟩ := by
        simp only [List.nil_append]
        rw [pay_run_one, step_ph2_other σ c (PSym.hm :: rest) a rr ha]
        simp
      show (payTM σ).run (([].length : ℕ) + 2)
          ⟨((2 : Fin 4), c), ([] : List PSym) ++ PSym.hm :: rest, a, rr⟩ = _
      rw [List.length_nil, Nat.zero_add, show (2 : ℕ) = 1 + 1 by omega,
        TM.run_add (M := payTM σ) 1 1, hstep]
      rw [pay_run_one, step_ph2_hm σ c rest (a :: rr)]
      simp
  | b :: bs, rest, rr, a, c, hc, ha => by
      have hb : b ≠ PSym.hm := hc b (by simp)
      have hbs : ∀ x ∈ bs, x ≠ PSym.hm := fun x hx => hc x (by simp [hx])
      have hstep : (payTM σ).run 1
          ⟨((2 : Fin 4), c), (b :: bs) ++ PSym.hm :: rest, a, rr⟩
          = ⟨((2 : Fin 4), c), bs ++ PSym.hm :: rest, b, a :: rr⟩ := by
        rw [pay_run_one, step_ph2_other σ c ((b :: bs) ++ PSym.hm :: rest) a rr ha]
        simp
      show (payTM σ).run ((b :: bs).length + 2)
          ⟨((2 : Fin 4), c), (b :: bs) ++ PSym.hm :: rest, a, rr⟩ = _
      rw [List.length_cons, show bs.length + 1 + 2 = 1 + (bs.length + 2) by omega,
        TM.run_add (M := payTM σ) 1 (bs.length + 2), hstep]
      rw [run_ph2 σ bs rest (a :: rr) b c hbs hb]
      simp [List.reverse_cons, List.append_assoc]

/-! ## §4 一趟的主定理：数据区 = 一次单步，且注入 -/

/-- 辅助：`R ≠ []` 时 `(R.tail).reverse ++ R.head :: xs = R.reverse ++ xs`。 -/
theorem tail_reverse_headD_cons (R : List PSym) (hR : R ≠ []) (xs : List PSym) :
    R.tail.reverse ++ R.headD PSym.blank :: xs = R.reverse ++ xs := by
  cases R with
  | nil => exact absurd rfl hR
  | cons r0 rs => simp [List.reverse_cons, List.append_assoc]

theorem tail_append_hm (R : List PSym) (hR : R ≠ []) :
    (R ++ [PSym.hm]).tail = R.tail ++ [PSym.hm] :=
  List.tail_append_of_ne_nil (xs := R) hR

theorem headD_append_hm (R : List PSym) (hR : R ≠ []) :
    (R ++ [PSym.hm]).headD PSym.blank = R.headD PSym.blank := by
  cases R with
  | nil => exact absurd rfl hR
  | cons r0 rs => rfl

theorem headD_mem' (l : List PSym) (a : PSym) (h : l ≠ []) : l.headD a ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => exact List.mem_cons_self ..

/-- **一趟（逐字）**：`2·|d|+3` 步后
数据区 = `sw1 σ d`（**一次**单步改写），状态携带被改写格的原值，
相位回 `0`、头回 home 格。这就是「一趟 = 一个格子的一步」。 -/
theorem pay_lap (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g)) (c a : PSym) (t : List PSym)
    (ha : okCell a) (ht : ∀ x ∈ t, okCell x) :
    (payTM σ).run (2 * ((a :: t).length) + 3)
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: t) ++ [PSym.senR]⟩
      = ⟨((0 : Fin 4), a), [], PSym.hm, (sw σ a :: t) ++ [PSym.senR]⟩ := by
  have hah : a ≠ PSym.hm := ha.2.1
  have has : a ≠ PSym.senR := ha.2.2
  cases t with
  | nil =>
    -- 成本 5 = 1 + 1 + 1 + 2
    have h1 : (payTM σ).run 1
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: ([] : List PSym)) ++ [PSym.senR]⟩
        = ⟨((0 : Fin 4), c), [PSym.hm], a, [PSym.senR]⟩ := by
      rw [pay_run_one, step_ph0_hm]; simp
    have h2 : (payTM σ).run 1 ⟨((0 : Fin 4), c), [PSym.hm], a, [PSym.senR]⟩
        = ⟨((1 : Fin 4), a), sw σ a :: [PSym.hm], PSym.senR, []⟩ := by
      rw [pay_run_one, step_ph0_write σ c [PSym.hm] a [PSym.senR] hah has]; simp
    have h3 : (payTM σ).run 1 ⟨((1 : Fin 4), a), sw σ a :: [PSym.hm], PSym.senR, []⟩
        = ⟨((2 : Fin 4), a), [PSym.hm], sw σ a, [PSym.senR]⟩ := by
      rw [pay_run_one, step_ph1_sen]; simp
    have h4 : (payTM σ).run 2 ⟨((2 : Fin 4), a), [PSym.hm], sw σ a, [PSym.senR]⟩
        = ⟨((0 : Fin 4), a), [], PSym.hm, [sw σ a, PSym.senR]⟩ := by
      have h := run_ph2 σ [] [] [PSym.senR] (sw σ a) a (by simp) (okCell_sw hσ ha).2.1
      simpa using h
    have hcost : 2 * ((a :: ([] : List PSym)).length) + 3 = ((1 + 1) + 1) + 2 := by simp
    have e1 : (payTM σ).run (1 + 1)
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: ([] : List PSym)) ++ [PSym.senR]⟩
        = ⟨((1 : Fin 4), a), sw σ a :: [PSym.hm], PSym.senR, []⟩ := by
      rw [TM.run_add (M := payTM σ) 1 1, h1, h2]
    have e2 : (payTM σ).run ((1 + 1) + 1)
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: ([] : List PSym)) ++ [PSym.senR]⟩
        = ⟨((2 : Fin 4), a), [PSym.hm], sw σ a, [PSym.senR]⟩ := by
      rw [TM.run_add (M := payTM σ) (1 + 1) 1, e1, h3]
    have e3 : (payTM σ).run (((1 + 1) + 1) + 2)
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: ([] : List PSym)) ++ [PSym.senR]⟩
        = ⟨((0 : Fin 4), a), [], PSym.hm, [sw σ a, PSym.senR]⟩ := by
      rw [TM.run_add (M := payTM σ) ((1 + 1) + 1) 2, e2, h4]
    rw [hcost]
    simpa using e3
  | cons b bs =>
    set R : List PSym := (sw σ a :: b :: bs).reverse with hRdef
    have hRne : R ≠ [] := by simp [hRdef]
    have hRok : ∀ x ∈ R, okCell x := by
      intro x hx
      rw [hRdef, List.mem_reverse] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact okCell_sw hσ ha
      · exact ht x hx'
    have hRhead : okCell (R.headD PSym.blank) :=
      hRok _ (headD_mem' R PSym.blank hRne)
    have hRlen : R.length = bs.length + 2 := by simp [hRdef]
    have htail : R.tail.length = bs.length + 1 := by
      rw [List.length_tail, hRlen]; omega
    have h1 : (payTM σ).run 1
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: b :: bs) ++ [PSym.senR]⟩
        = ⟨((0 : Fin 4), c), [PSym.hm], a, (b :: bs) ++ [PSym.senR]⟩ := by
      rw [pay_run_one, step_ph0_hm]; simp
    have h2 : (payTM σ).run ((b :: bs).length + 1)
        ⟨((0 : Fin 4), c), [PSym.hm], a, (b :: bs) ++ [PSym.senR]⟩
        = ⟨((1 : Fin 4), a), R ++ [PSym.hm], PSym.senR, []⟩ := by
      rw [run_pay_out σ (b :: bs) [PSym.hm] a c hah has
        (fun x hx => (ht x hx).2.2)]
    have h3 : (payTM σ).run 1 ⟨((1 : Fin 4), a), R ++ [PSym.hm], PSym.senR, []⟩
        = ⟨((2 : Fin 4), a), R.tail ++ [PSym.hm], R.headD PSym.blank, [PSym.senR]⟩ := by
      rw [pay_run_one, step_ph1_sen, tail_append_hm R hRne, headD_append_hm R hRne]
    have h4 : (payTM σ).run (R.tail.length + 2)
        ⟨((2 : Fin 4), a), R.tail ++ [PSym.hm], R.headD PSym.blank, [PSym.senR]⟩
        = ⟨((0 : Fin 4), a), [], PSym.hm, R.reverse ++ [PSym.senR]⟩ := by
      rw [run_ph2 σ R.tail [] [PSym.senR] (R.headD PSym.blank) a
        (fun x hx => (hRok x (List.mem_of_mem_tail hx)).2.1) hRhead.2.1]
      rw [tail_reverse_headD_cons R hRne [PSym.senR]]
    have hcost : 2 * ((a :: b :: bs).length) + 3
        = ((1 + ((b :: bs).length + 1)) + 1) + (R.tail.length + 2) := by
      simp only [List.length_cons]
      omega
    have e1 : (payTM σ).run (1 + ((b :: bs).length + 1))
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: b :: bs) ++ [PSym.senR]⟩
        = ⟨((1 : Fin 4), a), R ++ [PSym.hm], PSym.senR, []⟩ := by
      rw [TM.run_add (M := payTM σ) 1 ((b :: bs).length + 1), h1, h2]
    have e2 : (payTM σ).run ((1 + ((b :: bs).length + 1)) + 1)
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: b :: bs) ++ [PSym.senR]⟩
        = ⟨((2 : Fin 4), a), R.tail ++ [PSym.hm], R.headD PSym.blank, [PSym.senR]⟩ := by
      rw [TM.run_add (M := payTM σ) (1 + ((b :: bs).length + 1)) 1, e1, h3]
    have e3 : (payTM σ).run (((1 + ((b :: bs).length + 1)) + 1) + (R.tail.length + 2))
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: b :: bs) ++ [PSym.senR]⟩
        = ⟨((0 : Fin 4), a), [], PSym.hm, R.reverse ++ [PSym.senR]⟩ := by
      rw [TM.run_add (M := payTM σ) ((1 + ((b :: bs).length + 1)) + 1) (R.tail.length + 2),
        e2, h4]
    rw [hcost]
    simpa [hRdef, List.reverse_reverse] using e3

/-- **两趟 = 两步**（可迭代性见证：一趟的末态恰好又是规范形 `(0,·) / 头在家格 / 同一长度)`。 -/
theorem pay_lap_two (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g)) (c a : PSym) (t : List PSym)
    (ha : okCell a) (ht : ∀ x ∈ t, okCell x) :
    (payTM σ).run (2 * ((a :: t).length) + 3 + (2 * ((a :: t).length) + 3))
        ⟨((0 : Fin 4), c), [], PSym.hm, (a :: t) ++ [PSym.senR]⟩
      = ⟨((0 : Fin 4), sw σ a), [], PSym.hm, (sw1 σ (sw1 σ (a :: t))) ++ [PSym.senR]⟩ := by
  rw [TM.run_add (M := payTM σ) (2 * ((a :: t).length) + 3) (2 * ((a :: t).length) + 3),
    pay_lap σ hσ c a t ha ht,
    show 2 * ((a :: t).length) + 3 = 2 * ((sw σ a :: t).length) + 3 from by simp,
    pay_lap σ hσ a (sw σ a) t (okCell_sw hσ ha) ht]
  rfl

/-- **一趟的映射是单射**（对**任意** `σ`，不需要 `σ` 单射）：payload 记住被改写格的原值。 -/
theorem payStep_injective (σ : PSym → PSym) (c : PSym) :
    Function.Injective (payStep σ c) := by
  intro d d' h
  cases d with
  | nil =>
    cases d' with
    | nil => rfl
    | cons a' t' => simp [payStep] at h
  | cons a t =>
    cases d' with
    | nil => simp [payStep] at h
    | cons a' t' =>
      simp only [payStep, Prod.mk.injEq, List.cons.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rfl

/-- **逐点见证**：`sw` 把 `[dat,b1]` 与 `[b1,b1]` 撞在一起，`payStep` 用 payload 把它们分开。
（这就是「携带值」买到的东西，逐字可核。） -/
theorem payload_separates_where_sw_collapses (σ : PSym → PSym) (h : σ PSym.dat = PSym.b1) :
    (([PSym.dat, PSym.b1] : List PSym).map (sw σ) = ([PSym.b1, PSym.b1] : List PSym).map (sw σ))
      ∧ (payStep σ PSym.blank [PSym.dat, PSym.b1]
          ≠ payStep σ PSym.blank [PSym.b1, PSym.b1]) := by
  constructor
  · simp [sw, h]
  · simp [payStep, sw, h]

/-- 成本随输入变（**不是常数**）：`5 ≠ 7`。这正是 `StepTracePoly` 用 `L : List Bool → ℕ`
而不像 `StepTraceLoose` 用常数 `L` 的原因。 -/
theorem pay_cost_not_const :
    (2 * ([PSym.dat] : List PSym).length + 3)
      ≠ (2 * ([PSym.dat, PSym.b1] : List PSym).length + 3) := by
  simp

/-! ## §5 `StepTracePoly`：能停机的情形真满足；一般情形拆成精确命名的缺口

`StepTracePoly.trace` 一条要求 `N.run (t·L x) = f t (s.M.run t)`，而 `f` **不能依赖 `x`**
（结构体里的类型 `ℕ → Cfg → Cfg`）。一般情形下真正缺的是：

* 一个**与输入无关**的定长块编码 `f`（宽度靠机器自己垫），
* 每趟**成本 `L x` 与输入无关地一致**（本文件的 `payTM` 一趟 `2·|d|+3`，但 `d` 的宽度
  要先垫到 `|x|^d' + d'`，垫宽本身是剩余工程），
* 编码**单射**、趟内不超预算、终态接受性对齐。

下面把这几条各自命名，然后证明它们**合起来**就给出 `StepTracePoly`。
（`pay_lap` + `payStep_injective` 提供的是其中 `hstep` / `hinj` 的**局部**（未垫宽）版本。） -/

/-- 一般情形的**精确命名缺口**：与 `StepTracePoly` 只差把 `trace` 一条拆成五条。 -/
structure PayloadStepGap (s : SpaceDecider) where
  /-- 模拟机的状态/符号规模。 -/
  K : ℕ
  M' : ℕ
  N : TM (Fin K) (Fin M')
  /-- 一个模拟步的步数（按输入）。 -/
  L : List Bool → ℕ
  hL : ∀ x : List Bool, 0 < L x
  /-- 与输入**无关**的编码（这是硬约束：结构体的 `f` 类型里没有 `x`）。 -/
  f : ℕ → Cfg (Fin s.k) (Fin s.m) → Cfg (Fin K) (Fin M')
  d' : ℕ
  hd : s.d ≤ d'
  /-- 步数塞得进 `N` 自己的 `configCount`。 -/
  hfit : ∀ x : List Bool, Tbudget s x * L x ≤ configCount K M' (x.length ^ d' + d')
  /-- 初始格局的编码对齐。 -/
  hinit : ∀ x : List Bool, N.init x = f 0 (s.M.init x)
  /-- **一趟 = 一步**：在时刻 `t` 的编码上跑 `L x` 步 = 时刻 `t+1` 的编码。 -/
  hstep : ∀ (x : List Bool) (c : Cfg (Fin s.k) (Fin s.m)) (t : ℕ), t ≤ Tbudget s x →
    N.run (L x) (f t c) = f (t + 1) (s.M.step c)
  /-- **编码单射**（payload 机的 `payStep_injective` 是其局部模型）。 -/
  hinj : ∀ (x : List Bool) (t : ℕ), Function.Injective (f t)
  /-- **趟内不超预算**。 -/
  hinLap : ∀ (x : List Bool) (c : Cfg (Fin s.k) (Fin s.m)) (t i : ℕ), t ≤ Tbudget s x →
    i ≤ L x → (N.run i (f t c)).space ≤ x.length ^ d' + d'
  /-- 在预算末尾已停机。 -/
  hhalt : ∀ x : List Bool,
    N.halted (f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x)))
  /-- 终态接受性对齐（逐时刻）。 -/
  hacc : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
    ((f t (s.M.run t (s.M.init x))).state = N.accept ↔
      (s.M.run t (s.M.init x)).state = s.M.accept)
  /-- 超预算时 `N` 不得接受。 -/
  hover : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x))).state ≠ N.accept

/-- `run (n+1) = step ∘ run n`（`AskHang.run_succ` 未在本文件的导入闭包里，本地重证）。 -/
theorem tm_run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show M.run (n + 1) (M.step c) = M.step (M.run (n + 1) c)
    rw [ih (M.step c)]
    rfl

/-- `i ≤ T·L` 时 `i` 可拆成 `t·L + r`（`t ≤ T`, `r ≤ L`）。 -/
theorem exists_split_le_mul {L : ℕ} (hL : 0 < L) :
    ∀ (T i : ℕ), i ≤ T * L → ∃ t r : ℕ, t ≤ T ∧ r ≤ L ∧ i = t * L + r
  | 0, i, _ => ⟨0, i, le_rfl, by omega, by omega⟩
  | T + 1, i, hi => by
      have hi' : i ≤ T * L + L := by
        have hmul : (T + 1) * L = T * L + L := by ring
        omega
      by_cases h : i ≤ T * L
      · obtain ⟨t, r, ht, hr, he⟩ := exists_split_le_mul hL T i h
        exact ⟨t, r, by omega, hr, he⟩
      · exact ⟨T, i - T * L, by omega, by omega, by omega⟩

/-- **缺口 ⇒ `StepTracePoly`**（把 `trace` 一条拆成五条命名的义务后，其余逐条对得上）。 -/
theorem stepTracePoly_of_payloadGap {s : SpaceDecider} (h : PayloadStepGap s) :
    Nonempty (StepTracePoly s) := by
  obtain ⟨K, M', N, L, hL, f, d', hd, hfit, hinit, hstep, hinj, hinLap, hhalt, hacc, hover⟩ := h
  have htrace : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
      N.run (t * L x) (N.init x) = f t (s.M.run t (s.M.init x)) := by
    intro x t ht
    induction t with
    | zero => rw [Nat.zero_mul]; exact hinit x
    | succ k ih =>
      have hk : k ≤ Tbudget s x := by omega
      rw [show (k + 1) * L x = k * L x + L x by ring,
        TM.run_add (M := N) (k * L x) (L x), ih hk,
        hstep x (s.M.run k (s.M.init x)) k hk, tm_run_succ s.M k (s.M.init x)]
  refine ⟨{
    K := K
    M' := M'
    N := N
    L := L
    hL := hL
    f := f
    d' := d'
    hd := hd
    hfit := hfit
    trace := htrace
    halts := ?_
    spaceLe := ?_
    stateProj := ?_
    overflowKill := ?_ }⟩
  · intro x
    rw [htrace x (Tbudget s x) le_rfl]
    exact hhalt x
  · intro x i hi
    obtain ⟨t, r, ht, hr, he⟩ := exists_split_le_mul (L := L x) (hL x) (Tbudget s x) i hi
    rw [he, TM.run_add (M := N) (t * L x) r, htrace x t ht]
    exact hinLap x _ t r ht hr
  · intro x _
    rw [htrace x (Tbudget s x) le_rfl]
    exact hacc x (Tbudget s x) le_rfl
  · intro x hov
    rw [htrace x (Tbudget s x) le_rfl]
    exact hover x hov

/-- **能停机的判定器上 `StepTracePoly` 真可满足**（不靠任何缺口假设）。 -/
theorem stepTracePoly_of_halting (s : SpaceDecider)
    (h : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    Nonempty (StepTracePoly s) := by
  obtain ⟨ht⟩ := stepTrace_of_halting s h
  exact ⟨stepTraceLoose_to_poly (stepTrace_to_loose ht)⟩

/-- 端到端：`PayloadStepGap`（对每个判定器）⇒ `StepSimGapPoly` ⇒ `PSPACE ⊆ DSPACEStrict`。 -/
theorem pspace_subset_dspaceStrict_of_payloadGap
    (h : ∀ s : SpaceDecider, Nonempty (PayloadStepGap s)) : PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_stepSimGapPoly
    (fun s => (h s).elim fun g => ⟨Classical.choice (stepTracePoly_of_payloadGap g)⟩)

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.pay_lap
#print axioms PvsNP.pay_lap_two
#print axioms PvsNP.payStep_injective
#print axioms PvsNP.payload_separates_where_sw_collapses
#print axioms PvsNP.pay_cost_not_const
#print axioms PvsNP.stepTracePoly_of_payloadGap
#print axioms PvsNP.stepTracePoly_of_halting
#print axioms PvsNP.pspace_subset_dspaceStrict_of_payloadGap
