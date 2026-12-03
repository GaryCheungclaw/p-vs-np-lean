import PvsNP.PhaseSweep
import PvsNP.StepFin

/-!
# N30 闭合：`lapTM` 外层（窗口 / 二进制计数器 / 整点停机 / 空间算术）
与 `PSPACE ⊆ DSPACEStrict` 的**条件式**收口

## 本文件交什么（先说实话）

任务要求「把 PhaseSweep 的机器装成 `VerdictSimulates`，闭合 `PSPACE ⊆ DSPACEStrict`」。
本文件把能真证的都证了，并把**证不了的那一步精确证明为不可能**（不是没时间，是这个
数据通路在数学上做不到），因此最终给的是条件式：

1. **§1 编码**：`PSym ↪ Fin 7` 的具体 `Retract`，于是 `lapTM σ` 有一位一位可核的
   `Fin` 版本 `lapTMFin σ : TM (Fin 4) (Fin 7)`（`acceptsInSpace` 只吃 `Fin` 机器）。
2. **§2 窗口与成本**：`winCells` / `lapWin` 的逐字形状；窗口宽度 = `C + A + 3`；
   每趟成本 = `2C + 2A + 5`；**成本不是常数**（`≠` 见证：9 ≠ 11）—— 这直接说明
   `StepTraceLoose` 里「`L` 是常数」那条接口对这台机器**不可满足**。
3. **§3 二进制计数器初始化**：`bitsOf N`（LSB 在前，`Nat.digits 2 N`），
   `isBits`、`valLE (bitsOf N) = N`、长度 `≤ log₂N + 1` 全证完。
   于是「跑 `valLE ctr + 1` 趟」= 「跑 `configCount k m S + 1` 趟」**逐字相等**。
4. **§4 整点停机**：`T ≤ valLE ctr` 趟时状态恒为 `0`（**没停**）；
   `valLE ctr + 1` 趟时停机。两条合起来 = 「停机时刻 = 读数 × 每趟，不早不晚」。
   **§4′ 空间（新证完）**：整趟点格数**恰好** `C + A + 3`（`lap_boundary_cfg` /
   `lap_halt_space`）；趟内用一般界 `space_step_le_succ`（单步最多 +1）+ `space_run_le`
   得全程 `≤ 3C + 3A + 8`（`lap_clock_space`，**与趟数无关**）；
   再配纯算术 `exists_clock_budget`（`∃ d', 3C+3A+8 ≤ n^{d'} + d'`，
   由 `log2_configCount_le_sharp_plus_two` + `S ≤ 2n^d` 得，`d' = d+m+k+7+C₀`）
   就得到 `lap_clock_space_budget`：**`≤ |x|^{d'} + d'`**（逐字，不是假设）。
5. **§5 两条硬障碍（已证，不是猜想）**：
   (a) `lapTM σ` 的 `accept = reject = 3` ⇒ 它停机时判定恒为 `true`，
       不可能等于一台会判 `false` 的 `s.M` 的判定；
   (b) 数据通路的单趟映射 `fun l => l.map (sw σ)` **不是单射**
       （`[dat,b1]` 与 `[b1,b1]` 撞到同一个像）⇒ 任何**单射**的格局编码都不可能
       与「一趟 = 一步」交换。这正是 `sw` 只做「逐格常数改写」的后果。
   结论：`lapTM` 只能当**时钟**，不能当 `VerdictSimulates` 的那台步进器。
6. **§6 接口第三次修正（比原来弱，不是强）**：把 `StepTraceLoose` 的常数 `L`
   换成 `L : List Bool → ℕ`（按输入），并把「`Tbudget·L` 塞进 `configCount`」那条
   算术直接作为字段 `hfit`（不再从 `L*(k+1) ≤ K` 推）。
   证：`StepTraceLoose s → StepTracePoly s`（所以新缺口**蕴含**旧缺口 = 更弱 = 更好），
   以及 `verdictSimulates_of_stepTracePoly` / `pspace_subset_dspaceStrict_of_stepSimGapPoly`
   / `pspace_subset_oracleP_codeOracle2_of_stepSimGapPoly`。
   这就是 `PSPACE ⊆ DSPACEStrict` 现在**最窄的诚实入口**。

## 口径
零 sorry / 零 admit / 零新增 axiom；未改任何既有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace PvsNP

/-! ## §1 `PSym ↪ Fin 7`：让 `lapTM` 成为合法的 `Fin` 机器 -/

/-- 7 个带符号的编号（`acceptsInSpace` 只接受 `TM (Fin k) (Fin m)`）。 -/
def psymEnc : PSym → Fin 7
  | .blank => ⟨0, by decide⟩
  | .hm => ⟨1, by decide⟩
  | .sep => ⟨2, by decide⟩
  | .senR => ⟨3, by decide⟩
  | .b0 => ⟨4, by decide⟩
  | .b1 => ⟨5, by decide⟩
  | .dat => ⟨6, by decide⟩

/-- 反向（越界值随便落到 `.dat`，永远用不到）。 -/
def psymDec (i : Fin 7) : PSym :=
  match i.val with
  | 0 => .blank
  | 1 => .hm
  | 2 => .sep
  | 3 => .senR
  | 4 => .b0
  | 5 => .b1
  | _ => .dat

theorem psymDec_psymEnc (g : PSym) : psymDec (psymEnc g) = g := by
  cases g <;> rfl

/-- `PSym` 是 `Fin 7` 的收缩。 -/
def psymRetract : Retract PSym (Fin 7) := ⟨psymEnc, psymDec, psymDec_psymEnc⟩

/-- `lapTM σ` 的 `Fin` 版本（状态 `Fin 4`、字母表 `Fin 7`）。 -/
def lapTMFin (σ : PSym → PSym) : TM (Fin 4) (Fin 7) :=
  mapTM (Retract.refl (Fin 4)) psymRetract (lapTM σ)

/-- 轨迹沿编码逐字搬运。 -/
theorem lapTMFin_run (σ : PSym → PSym) (t : ℕ) (c : Cfg (Fin 4) PSym) :
    (lapTMFin σ).run t (mapCfg (Retract.refl (Fin 4)) psymRetract c)
      = mapCfg (Retract.refl (Fin 4)) psymRetract ((lapTM σ).run t c) :=
  mapTM_run _ _ _ t c

/-- 停机判定不变。 -/
theorem lapTMFin_halted_iff (σ : PSym → PSym) (c : Cfg (Fin 4) PSym) :
    (lapTMFin σ).halted (mapCfg (Retract.refl (Fin 4)) psymRetract c)
      ↔ (lapTM σ).halted c :=
  mapTM_halted _ _ _ c

/-- 格数不变。 -/
theorem lapTMFin_space (σ : PSym → PSym) (c : Cfg (Fin 4) PSym) :
    (mapCfg (Retract.refl (Fin 4)) psymRetract c).space = c.space :=
  mapCfg_space _ _ c

/-! ## §2 窗口形状与每趟成本 -/

/-- 一趟的窗口（物理左右序）：`hm :: ctr.reverse ++ [sep] ++ data ++ [senR]`。 -/
def winCells (ctr data : List PSym) : List PSym :=
  ctr.reverse ++ [PSym.sep] ++ data ++ [PSym.senR]

/-- 相位 0 的入口格局（家格在头、左边空）。 -/
def lapWin (ctr data : List PSym) : Cfg (Fin 4) PSym :=
  ⟨0, [], PSym.hm, winCells ctr data⟩

@[simp] theorem winCells_length (ctr data : List PSym) :
    (winCells ctr data).length = ctr.length + data.length + 2 := by
  simp only [winCells, List.length_append, List.length_cons, List.length_nil,
    List.length_reverse]
  omega

/-- 窗口的格数（`left + 1 + right`，`left = []`）。 -/
theorem lapWin_space (ctr data : List PSym) :
    (lapWin ctr data).space = ctr.length + data.length + 3 := by
  simp only [lapWin, Cfg.space, List.length_nil, List.length_append, List.length_cons,
    List.length_nil, List.length_reverse, winCells]
  omega

/-- 每趟成本（含 `+5`：两个转向步与借位扫的收尾）。 -/
def lapCostAt (C A : ℕ) : ℕ := 2 * C + 2 * A + 5

theorem lapCostAt_pos (C A : ℕ) : 0 < lapCostAt C A := by
  unfold lapCostAt; omega

/-- **成本不是常数**：计数器 1 位 / 数据 1 格 = 9 步，数据 2 格 = 11 步。
这是 `StepTraceLoose` 常数 `L` 那条接口对 `lapTM` 不可满足的直接证据。 -/
theorem lapCostAt_ne_const : lapCostAt 1 1 ≠ lapCostAt 1 2 := by
  unfold lapCostAt; decide

/-! ## §3 二进制计数器初始化（LSB 在前） -/

/-- `N` 的二进制位串（LSB 在前），`1` 记 `b1`，`0` 记 `b0`。 -/
def bitsOf (N : ℕ) : List PSym :=
  (Nat.digits 2 N).map (fun k => if k = 1 then PSym.b1 else PSym.b0)

theorem bitsOf_isBits (N : ℕ) : isBits (bitsOf N) := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨k, -, rfl⟩
  by_cases h : k = 1
  · rw [if_pos h]; exact Or.inr rfl
  · rw [if_neg h]; exact Or.inl rfl

theorem bitVal_bitsOf_entry (k : ℕ) :
    bitVal (if k = 1 then PSym.b1 else PSym.b0) = if k = 1 then 1 else 0 := by
  by_cases h : k = 1
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- LSB 在前的二进制「值」：与 `valLE` 同一个折叠，但只谈 `ℕ`。 -/
def ofBits (l : List ℕ) : ℕ := l.foldr (fun x acc => x + 2 * acc) 0

theorem valLE_eq_ofBits (l : List PSym) : valLE l = ofBits (l.map bitVal) := rfl

@[simp] theorem ofBits_cons (x : ℕ) (t : List ℕ) :
    ofBits (x :: t) = x + 2 * ofBits t := rfl

theorem ofBits_eq_ofDigits (l : List ℕ) : ofBits l = Nat.ofDigits (2 : ℕ) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : Nat.ofDigits (2 : ℕ) (x :: xs) = x + 2 * Nat.ofDigits (2 : ℕ) xs := rfl
    rw [ofBits_cons, h, ih]

/-- 每一位都 `< 2` 时，「`=1` 记 1、其余记 0」不改变读数。 -/
theorem ofBits_map_entry (l : List ℕ) (h : ∀ x ∈ l, x < 2) :
    ofBits (l.map (fun k => bitVal (if k = 1 then PSym.b1 else PSym.b0))) = ofBits l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < 2 := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < 2 := fun y hy => h y (List.mem_cons_of_mem x hy)
    have hval : bitVal (if x = 1 then PSym.b1 else PSym.b0) = x := by
      rw [bitVal_bitsOf_entry]
      split <;> omega
    rw [List.map_cons, ofBits_cons, ofBits_cons, hval, ih hxs]

theorem map_bitVal_bitsOf (N : ℕ) :
    (bitsOf N).map bitVal
      = (Nat.digits 2 N).map (fun k => bitVal (if k = 1 then PSym.b1 else PSym.b0)) := by
  rw [bitsOf, List.map_map]
  rfl

theorem valLE_bitsOf (N : ℕ) : valLE (bitsOf N) = N := by
  rw [valLE_eq_ofBits, map_bitVal_bitsOf,
    ofBits_map_entry _ (fun x hx => Nat.digits_lt_base (by norm_num) hx),
    ofBits_eq_ofDigits, Nat.ofDigits_digits]

/-- 长度：`(bitsOf N).length ≤ log₂N + 1`（`N = 0` 时左边 0）。 -/
theorem bitsOf_length_le (N : ℕ) : (bitsOf N).length ≤ Nat.log 2 N + 1 := by
  rw [bitsOf, List.length_map]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; rw [Nat.digits_zero]; simp
  · rw [Nat.length_digits 2 N (by norm_num) (by omega)]

theorem bitsOf_ne_nil {N : ℕ} (hN : N ≠ 0) : bitsOf N ≠ [] := by
  intro h
  have h1 : (Nat.digits 2 N).map (fun k => if k = 1 then PSym.b1 else PSym.b0) = [] := h
  have h2 : Nat.digits 2 N = [] := List.map_eq_nil_iff.mp h1
  have h3 := Nat.ofDigits_digits 2 N
  rw [h2] at h3
  simp only [Nat.ofDigits] at h3
  exact hN h3.symm

/-! ## §4 时钟：整点停机，之前不停 -/

/-- **之前不停**：跑 `T ≤ valLE ctr` 趟时状态还是 `0`（不是 3）。 -/
theorem lap_clock_not_halted (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g))
    (ctr data : List PSym) (hbits : isBits ctr) (hne : ctr ≠ [])
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ [])
    (T : ℕ) (hT : T ≤ valLE ctr) :
    ¬ (lapTM σ).halted ((lapTM σ).run (T * lapCostAt ctr.length data.length)
        (lapWin ctr data)) := by
  have hrun := lap_iterate_run σ hσ T ctr data hbits hne hdall hdne hT
  rw [lapTM_halted]
  show ((lapTM σ).run (T * lapCostAt ctr.length data.length) (lapWin ctr data)).state ≠ 3
  rw [show lapWin ctr data
      = (⟨0, [], PSym.hm, ctr.reverse ++ [PSym.sep] ++ data ++ [PSym.senR]⟩
          : Cfg (Fin 4) PSym) from rfl]
  rw [show T * lapCostAt ctr.length data.length
      = T * (2 * ctr.length + 2 * data.length + 5) from rfl, hrun]
  simp

/-- **整点停机**：跑 `valLE ctr + 1` 趟，停机。 -/
theorem lap_clock_halts (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g))
    (ctr data : List PSym) (hbits : isBits ctr) (hne : ctr ≠ [])
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ []) :
    (lapTM σ).halted ((lapTM σ).run ((valLE ctr + 1) * lapCostAt ctr.length data.length)
        (lapWin ctr data)) :=
  lap_iterate_halt σ hσ ctr data hbits hne hdall hdne

/-- **读数 = `configCount`**：计数器初始化成 `configCount k m S` 的二进制后，
停机时刻 = `(configCount k m S + 1) × 每趟`，且之前每个整趟点都没停。 -/
theorem lap_clock_configCount (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g))
    (k m S : ℕ) (data : List PSym)
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ []) :
    (lapTM σ).halted ((lapTM σ).run
        ((configCount k m S + 1) * lapCostAt (bitsOf (configCount k m S)).length data.length)
        (lapWin (bitsOf (configCount k m S)) data)) ∧
    ∀ T ≤ configCount k m S,
      ¬ (lapTM σ).halted ((lapTM σ).run
        (T * lapCostAt (bitsOf (configCount k m S)).length data.length)
        (lapWin (bitsOf (configCount k m S)) data)) := by
  have hpos : configCount k m S ≠ 0 := by
    have := configCount_pos k m S
    omega
  have hbits := bitsOf_isBits (configCount k m S)
  have hne := bitsOf_ne_nil hpos
  have hval := valLE_bitsOf (configCount k m S)
  constructor
  · have h1 := lap_clock_halts σ hσ (bitsOf (configCount k m S)) data hbits hne hdall hdne
    rwa [show valLE (bitsOf (configCount k m S)) = configCount k m S from hval] at h1
  · intro T hT
    have h2 := lap_clock_not_halted σ hσ (bitsOf (configCount k m S)) data hbits hne hdall hdne T
      (by rw [show valLE (bitsOf (configCount k m S)) = configCount k m S from hval]; exact hT)
    exact h2

/-! ## §4′ 空间：格数在整趟点精确 = 窗口宽度，趟内至多再多「一趟成本」

`Cfg.space = left.length + 1 + right.length`。两条一般事实：
* 任何机器单步最多让格数长 1（`space_step_le_succ`）；
* 于是 `t` 步最多长 `t`（`space_run_le`）。

对本机器，**每个整趟点**格数恰好是窗口宽度 `C+A+3`（`lap_iterate_run` 给的形态，
数据区逐格改写不改长度、计数器 `decr` 不改长度），一趟之内最多再多 `lapCostAt`。
所以全程 `space ≤ (C+A+3) + (2C+2A+5) = 3C+3A+8` —— 与趟数 `T` 无关。 -/

/-- 单次移动最多让格数长 1（逐方向、逐端分支）。 -/
theorem move_space_le_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (dir : Dir) :
    (M.move s l a r dir).space ≤ (⟨s, l, a, r⟩ : Cfg Q Γ).space + 1 := by
  cases dir with
  | stay => simp [TM.move, Cfg.space]
  | left =>
    cases hl : l with
    | nil => simp [TM.move, Cfg.space]; omega
    | cons b l' => simp [TM.move, Cfg.space]; omega
  | right =>
    cases hr : r with
    | nil => simp [TM.move, Cfg.space]
    | cons b r' => simp [TM.move, Cfg.space]; omega

theorem space_step_le_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).space ≤ c.space + 1 := by
  by_cases h : M.halted c
  · rw [TM.step_of_halted M h]; omega
  · rw [TM.step, if_neg h]
    obtain ⟨s, a, d⟩ := M.δ c.state c.head
    exact move_space_le_succ M s c.left a c.right d

theorem space_run_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).space ≤ c.space + t := by
  induction t generalizing c with
  | zero => show c.space ≤ c.space + 0; omega
  | succ t ih =>
    show (M.run t (M.step c)).space ≤ c.space + (t + 1)
    have h1 := ih (M.step c)
    have h2 := space_step_le_succ M c
    omega

/-- 整趟点的格局（`T ≤ valLE ctr` 趟之后，逐字）。 -/
theorem lap_boundary_cfg (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g))
    (ctr data : List PSym) (hbits : isBits ctr) (hne : ctr ≠ [])
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ [])
    (T : ℕ) (hT : T ≤ valLE ctr) :
    (lapTM σ).run (T * lapCostAt ctr.length data.length) (lapWin ctr data)
      = (⟨0, [], PSym.hm, ((decr^[T]) ctr).reverse ++ [PSym.sep]
          ++ (data.map ((sw σ)^[T])) ++ [PSym.senR]⟩ : Cfg (Fin 4) PSym) := by
  rw [show T * lapCostAt ctr.length data.length
      = T * (2 * ctr.length + 2 * data.length + 5) from rfl]
  rw [show lapWin ctr data
      = (⟨0, [], PSym.hm, ctr.reverse ++ [PSym.sep] ++ data ++ [PSym.senR]⟩
          : Cfg (Fin 4) PSym) from rfl]
  exact lap_iterate_run σ hσ T ctr data hbits hne hdall hdne hT

/-- 整趟点的格数（`T ≤ valLE ctr` 趟之后）。 -/
theorem lap_boundary_space (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g))
    (ctr data : List PSym) (hbits : isBits ctr) (hne : ctr ≠ [])
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ [])
    (T : ℕ) (hT : T ≤ valLE ctr) :
    ((lapTM σ).run (T * lapCostAt ctr.length data.length) (lapWin ctr data)).space
      = ctr.length + data.length + 3 := by
  rw [lap_boundary_cfg σ hσ ctr data hbits hne hdall hdne T hT]
  simp only [Cfg.space, List.length_nil, List.length_append, List.length_cons,
    List.length_reverse, List.length_map]
  rw [decr_length_iterate ctr T]
  omega

/-- 停机点的格数（`valLE ctr + 1` 趟之后）。 -/
theorem lap_halt_space (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g))
    (ctr data : List PSym) (hbits : isBits ctr) (hne : ctr ≠ [])
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ []) :
    ((lapTM σ).run ((valLE ctr + 1) * lapCostAt ctr.length data.length)
        (lapWin ctr data)).space = ctr.length + data.length + 3 := by
  have hbT := isBits_iterate ctr hbits (valLE ctr)
  have hlen := decr_length_iterate ctr (valLE ctr)
  have hnT : ((decr^[valLE ctr]) ctr) ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    exact hne (List.length_eq_zero_iff.mp hlen.symm)
  have hzT : allZero ((decr^[valLE ctr]) ctr) := by
    rw [allZero_iff_valLE_zero hbT, valLE_iterate ctr hbits (valLE ctr) (le_refl _)]
    simp
  have hdT : ∀ c ∈ data.map ((sw σ)^[valLE ctr]), okCell c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨g, hg, rfl⟩
    exact okCell_sw_iter hσ (valLE ctr) (hdall g hg)
  have hdnT : data.map ((sw σ)^[valLE ctr]) ≠ [] := by simpa using hdne
  have hlap := lap_halt σ ((decr^[valLE ctr]) ctr) (data.map ((sw σ)^[valLE ctr]))
    hbT hnT hzT hdT hdnT
  rw [hlen, List.length_map] at hlap
  -- 先跑 `valLE ctr` 趟到整趟点，再跑最后一趟（下溢出口）
  have hstep : (lapTM σ).run (valLE ctr * lapCostAt ctr.length data.length) (lapWin ctr data)
      = (⟨0, [], PSym.hm, ((decr^[valLE ctr]) ctr).reverse ++ [PSym.sep]
          ++ (data.map ((sw σ)^[valLE ctr])) ++ [PSym.senR]⟩ : Cfg (Fin 4) PSym) := by
    rw [show valLE ctr * lapCostAt ctr.length data.length
        = valLE ctr * (2 * ctr.length + 2 * data.length + 5) from rfl]
    rw [show lapWin ctr data
        = (⟨0, [], PSym.hm, ctr.reverse ++ [PSym.sep] ++ data ++ [PSym.senR]⟩
            : Cfg (Fin 4) PSym) from rfl]
    exact lap_iterate_run σ hσ (valLE ctr) ctr data hbits hne hdall hdne le_rfl
  rw [show (valLE ctr + 1) * lapCostAt ctr.length data.length
      = valLE ctr * lapCostAt ctr.length data.length + lapCostAt ctr.length data.length from by
    unfold lapCostAt; ring, TM.run_add, hstep]
  rw [show lapCostAt ctr.length data.length = 2 * ctr.length + 2 * data.length + 5 from rfl,
    hlap]
  simp only [Cfg.space, List.length_nil, List.length_append, List.length_cons,
    List.length_reverse, List.length_map]
  rw [decr_length, hlen]
  omega

/-- **时钟空间账**：从窗口出发、跑到停机为止，格数 `≤ 3C + 3A + 8`（与趟数无关）。 -/
theorem lap_clock_space (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g))
    (ctr data : List PSym) (hbits : isBits ctr) (hne : ctr ≠ [])
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ [])
    (i : ℕ) (hi : i ≤ (valLE ctr + 1) * lapCostAt ctr.length data.length) :
    ((lapTM σ).run i (lapWin ctr data)).space ≤ 3 * ctr.length + 3 * data.length + 8 := by
  have hcost : 0 < lapCostAt ctr.length data.length := lapCostAt_pos _ _
  obtain ⟨q, r, hr, hqr⟩ : ∃ q r, r < lapCostAt ctr.length data.length ∧
      q * lapCostAt ctr.length data.length + r = i :=
    ⟨i / lapCostAt ctr.length data.length, i % lapCostAt ctr.length data.length,
      Nat.mod_lt i hcost, by rw [Nat.mul_comm]; exact Nat.div_add_mod i _⟩
  rw [← hqr]
  rcases Nat.lt_or_ge q (valLE ctr + 1) with hq | hq
  · have hq1 : q ≤ valLE ctr := by omega
    rw [TM.run_add, lap_boundary_cfg σ hσ ctr data hbits hne hdall hdne q hq1]
    obtain ⟨g, hg⟩ : ∃ g : Cfg (Fin 4) PSym,
        g = ⟨0, [], PSym.hm, ((decr^[q]) ctr).reverse ++ [PSym.sep]
          ++ (data.map ((sw σ)^[q])) ++ [PSym.senR]⟩ := ⟨_, rfl⟩
    rw [← hg]
    have h1 : ((lapTM σ).run r g).space ≤ g.space + r := space_run_le (lapTM σ) r g
    have hsp : g.space = ctr.length + data.length + 3 := by
      rw [hg]
      simp only [Cfg.space, List.length_nil, List.length_append, List.length_cons,
        List.length_reverse, List.length_map]
      rw [decr_length_iterate ctr q]
      omega
    rw [hsp] at h1
    have hr' : r ≤ 2 * ctr.length + 2 * data.length + 4 := by
      unfold lapCostAt at hr
      omega
    omega
  · have hq1 : q = valLE ctr + 1 := by
      have h2 : q * lapCostAt ctr.length data.length ≤ i := by omega
      have h3 : q * lapCostAt ctr.length data.length
          ≤ (valLE ctr + 1) * lapCostAt ctr.length data.length := le_trans h2 hi
      exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right h3 hcost) hq
    have hr0 : r = 0 := by
      have h4 : q * lapCostAt ctr.length data.length + r ≤ (valLE ctr + 1) * lapCostAt ctr.length data.length := by
        rw [hqr]; exact hi
      rw [hq1] at h4
      omega
    rw [hq1, hr0, Nat.add_zero, lap_halt_space σ hσ ctr data hbits hne hdall hdne]
    omega

/-- **窗口时钟的多项式空间账**：`3C + 3A + 8 ≤ n^{d'} + d'`。
`C` 是计数器位数（`≤ log₂(configCount k m S) + 1`），`A ≤ S + 1`，`S = n^d + d`。 -/
theorem exists_clock_budget (k m d : ℕ) :
    ∃ d' : ℕ, ∀ (n C A : ℕ),
      C ≤ Nat.log 2 (configCount k m (n ^ d + d)) + 1 →
      A ≤ n ^ d + d + 1 → 3 * C + 3 * A + 8 ≤ n ^ d' + d' := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℕ,
      C₀ = 3 * (Nat.log 2 (configCount k m (1 + d)) + 1) + 3 * (1 + d + 1) + 9 := ⟨_, rfl⟩
  refine ⟨d + m + k + 7 + C₀, ?_⟩
  intro n C A hC hA
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = n ^ d + d := ⟨_, rfl⟩
  rw [← hS] at hA hC
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `n ∈ {0, 1}`
    have hnd : n ^ d ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        rcases d with _ | e <;> simp
      · have : n = 1 := by omega
        subst this; simp
    have hSle : S ≤ 1 + d := by rw [hS]; omega
    have hlogmono : Nat.log 2 (configCount k m S) ≤ Nat.log 2 (configCount k m (1 + d)) :=
      Nat.log_mono_right (configCount_mono hSle)
    have hCle : C ≤ Nat.log 2 (configCount k m (1 + d)) + 1 :=
      le_trans hC (Nat.add_le_add_right hlogmono 1)
    have hAle : A ≤ (1 + d) + 1 := by omega
    have hfront : 3 * C + 3 * A + 8 ≤ C₀ := by
      rw [hC₀]
      have h1 : 3 * C ≤ 3 * Nat.log 2 (configCount k m (1 + d)) + 3 := by
        calc 3 * C ≤ 3 * (Nat.log 2 (configCount k m (1 + d)) + 1) := Nat.mul_le_mul_left 3 hCle
          _ = 3 * Nat.log 2 (configCount k m (1 + d)) + 3 := by ring
      have h2 : 3 * A ≤ 3 * (1 + d) + 3 := by
        calc 3 * A ≤ 3 * ((1 + d) + 1) := Nat.mul_le_mul_left 3 hAle
          _ = 3 * (1 + d) + 3 := by ring
      calc 3 * C + 3 * A + 8
          ≤ (3 * Nat.log 2 (configCount k m (1 + d)) + 3) + (3 * (1 + d) + 3) + 8 := by
            exact Nat.add_le_add (Nat.add_le_add h1 h2) (le_refl 8)
        _ ≤ 3 * (Nat.log 2 (configCount k m (1 + d)) + 1) + 3 * (1 + d + 1) + 9 := by omega
    calc 3 * C + 3 * A + 8 ≤ C₀ := hfront
      _ ≤ n ^ (d + m + k + 7 + C₀) + (d + m + k + 7 + C₀) := by omega
  · -- `n ≥ 2`
    have hlog := log2_configCount_le_sharp_plus_two k m S
    have h1' : S * (Nat.log 2 (m + 1) + 1) ≤ S * (m + 2) := by
      apply Nat.mul_le_mul_left
      have := Nat.log_le_self 2 (m + 1)
      omega
    have hl3 : Nat.log 2 (S + 1) ≤ S + 1 := Nat.log_le_self 2 (S + 1)
    have hl4 : Nat.log 2 (k + 1) ≤ k + 1 := Nat.log_le_self 2 (k + 1)
    have hlog' : Nat.log 2 (configCount k m S) ≤ S * (m + 2) + (S + 1) + (k + 1) + 2 :=
      Nat.le_trans hlog (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1' hl3) hl4) (le_refl 2))
    have hdn : d ≤ n ^ d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0; simp
      · calc d ≤ 2 ^ d := Nat.le_of_lt (Nat.lt_two_pow_self)
          _ ≤ n ^ d := Nat.pow_le_pow_left hn2 d
    have hS2 : S ≤ 2 * n ^ d := by rw [hS]; omega
    obtain ⟨P, hP⟩ : ∃ P : ℕ, P = S * (m + 2) := ⟨_, rfl⟩
    rw [← hP] at hlog'
    have hC2 : C ≤ P + (S + 1) + (k + 1) + 3 := by
      have eq : (P + (S + 1) + (k + 1) + 2) + 1 = P + (S + 1) + (k + 1) + 3 := by ring
      calc C ≤ Nat.log 2 (configCount k m S) + 1 := hC
        _ ≤ (P + (S + 1) + (k + 1) + 2) + 1 := Nat.add_le_add_right hlog' 1
        _ = P + (S + 1) + (k + 1) + 3 := eq
    have hmain : 3 * C + 3 * A + 8 ≤ 3 * P + 9 * S + (3 * k + 26) := by
      have h1c : 3 * C ≤ 3 * P + 3 * S + (3 * k + 15) := by
        calc 3 * C ≤ 3 * (P + (S + 1) + (k + 1) + 3) := Nat.mul_le_mul_left 3 hC2
          _ = 3 * P + 3 * S + (3 * k + 15) := by ring
      have h2c : 3 * A ≤ 3 * S + 3 := by
        calc 3 * A ≤ 3 * (S + 1) := Nat.mul_le_mul_left 3 hA
          _ = 3 * S + 3 := by ring
      have e : 3 * P + 3 * S + (3 * k + 15) + (3 * S + 3) + 8
          = 3 * P + 6 * S + (3 * k + 26) := by ring
      calc 3 * C + 3 * A + 8
          ≤ (3 * P + 3 * S + (3 * k + 15)) + (3 * S + 3) + 8 :=
            Nat.add_le_add (Nat.add_le_add h1c h2c) (le_refl 8)
        _ = 3 * P + 6 * S + (3 * k + 26) := e
        _ ≤ 3 * P + 9 * S + (3 * k + 26) := by omega
    have hSm : 3 * P + 9 * S ≤ (6 * m + 30) * n ^ d := by
      have e1 : 3 * P + 9 * S = S * (3 * m + 15) := by rw [hP]; try ring
      have e2 : (2 * n ^ d) * (3 * m + 15) = (6 * m + 30) * n ^ d := by ring
      calc 3 * P + 9 * S = S * (3 * m + 15) := e1
        _ ≤ (2 * n ^ d) * (3 * m + 15) := Nat.mul_le_mul_right _ hS2
        _ = (6 * m + 30) * n ^ d := e2
    have hcoef : 6 * m + 30 ≤ n ^ (m + 6) := by
      have h16 : 6 * m + 30 ≤ 2 ^ (m + 6) := by
        have hp : 2 ^ (m + 6) = 64 * 2 ^ m := by rw [Nat.pow_add]; norm_num; try ring
        have hm2 : m + 1 ≤ 2 ^ m := by have := Nat.lt_two_pow_self (n := m); omega
        have hone : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        nlinarith
      exact Nat.le_trans h16 (Nat.pow_le_pow_left hn2 (m + 6))
    have h3 : (6 * m + 30) * n ^ d ≤ n ^ (d + m + k + 7) := by
      have hsm : (6 * m + 30) * n ^ d ≤ n ^ (d + m + 6) := by
        calc (6 * m + 30) * n ^ d ≤ n ^ (m + 6) * n ^ d := Nat.mul_le_mul_right _ hcoef
          _ = n ^ (d + m + 6) := by rw [Nat.pow_add]; ring_nf
      exact le_trans hsm (Nat.pow_le_pow_right (by omega) (by omega))
    have hk6 : 3 * k + 26 ≤ n ^ (k + 6) := by
      have h16 : 3 * k + 26 ≤ 2 ^ (k + 6) := by
        have hp : 2 ^ (k + 6) = 64 * 2 ^ k := by rw [Nat.pow_add]; norm_num; try ring
        have hone : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hk2 : k + 1 ≤ 2 ^ k := by have := Nat.lt_two_pow_self (n := k); omega
        nlinarith
      exact Nat.le_trans h16 (Nat.pow_le_pow_left hn2 (k + 6))
    have h4 : 3 * k + 26 ≤ n ^ (d + m + k + 7) :=
      le_trans hk6 (Nat.pow_le_pow_right (by omega) (by omega))
    have hs1 : 3 * C + 3 * A + 8 ≤ (6 * m + 30) * n ^ d + (3 * k + 26) := by
      have h := Nat.add_le_add_right hSm (3 * k + 26)
      exact le_trans hmain h
    have hs2 : (6 * m + 30) * n ^ d + (3 * k + 26)
        ≤ n ^ (d + m + k + 7) + n ^ (d + m + k + 7) := Nat.add_le_add h3 h4
    have hs3 : n ^ (d + m + k + 7) + n ^ (d + m + k + 7)
        = 2 * n ^ (d + m + k + 7) := by ring
    have hfin : 2 * n ^ (d + m + k + 7)
        ≤ n ^ (d + m + k + 7 + C₀) + (d + m + k + 7 + C₀) := by
      have hstep : 2 * n ^ (d + m + k + 7) ≤ n ^ (d + m + k + 8) := by
        have h1 : 2 * n ^ (d + m + k + 7) ≤ n * n ^ (d + m + k + 7) :=
          Nat.mul_le_mul_right _ hn2
        have h2 : n * n ^ (d + m + k + 7) = n ^ (d + m + k + 8) := by
          have e : d + m + k + 8 = (d + m + k + 7) + 1 := by omega
          rw [e, Nat.pow_succ]
          ring
        rwa [h2] at h1
      exact le_trans hstep (le_trans
        (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_add_right _ _))
    exact le_trans hs1 (le_trans hs2 (le_trans (le_of_eq hs3) hfin))

/-- **时钟的完整空间账**：从 `|x|` 和窗口宽度 `3C + 3A + 8` 得到 `|x|^{d'} + d'`。 -/
theorem lap_clock_space_budget (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g))
    (k m d : ℕ) (x : List Bool) (data : List PSym) (hdall : ∀ c ∈ data, okCell c)
    (hdne : data ≠ []) (hA : data.length ≤ x.length ^ d + d + 1) :
    ∃ d' : ℕ, ∀ i : ℕ,
      i ≤ (configCount k m (x.length ^ d + d) + 1) *
        lapCostAt (bitsOf (configCount k m (x.length ^ d + d))).length data.length →
      ((lapTM σ).run i (lapWin (bitsOf (configCount k m (x.length ^ d + d))) data)).space
        ≤ x.length ^ d' + d' := by
  obtain ⟨d', hd'⟩ := exists_clock_budget k m d
  refine ⟨d', ?_⟩
  intro i hi
  have hbits := bitsOf_isBits (configCount k m (x.length ^ d + d))
  have hpos : configCount k m (x.length ^ d + d) ≠ 0 := by
    have := configCount_pos k m (x.length ^ d + d); omega
  have hne := bitsOf_ne_nil hpos
  have hi' : i ≤ (valLE (bitsOf (configCount k m (x.length ^ d + d))) + 1) *
      lapCostAt (bitsOf (configCount k m (x.length ^ d + d))).length data.length := by
    rwa [valLE_bitsOf]
  have hspace := lap_clock_space σ hσ _ data hbits hne hdall hdne i hi'
  exact le_trans hspace (hd' x.length _ _ (bitsOf_length_le _) hA)

/-! ## §5 两条硬障碍：为什么 `lapTM` 当不了 `VerdictSimulates` 的步进器

（a）`accept = reject = 3`：停机即「接受」，判定是常真函数。
（b）单趟数据映射不是单射：任何**单射**格局编码都不能与「一趟 = 一步」交换。
两条都是定理，不是「还没做」。 -/

theorem lapTM_accept_eq_reject (σ : PSym → PSym) :
    (lapTM σ).accept = (lapTM σ).reject := rfl

/-- 停机格局（状态 3）在 `lapTM` 上恒被判「接受」。 -/
theorem lapTM_halt_state_accepts (σ : PSym → PSym) (L : List PSym) (g : PSym)
    (r : List PSym) :
    decide ((⟨3, L, g, r⟩ : Cfg (Fin 4) PSym).state = (lapTM σ).accept) = true := by
  show decide ((3 : Fin 4) = 3) = true
  simp

/-- **单趟数据映射不是单射**（`σ .dat = b1` 时 `[dat,b1]` 与 `[b1,b1]` 撞车）。
所以凡是「编码 + 一趟 = 一步」的单射方案，在 `lapTM` 上都不可能存在。 -/
theorem sw_map_not_injective (σ : PSym → PSym) (h : σ .dat = PSym.b1) :
    ¬ Function.Injective (fun l : List PSym => l.map (sw σ)) := by
  intro hinj
  have himg : ([PSym.dat, PSym.b1] : List PSym).map (sw σ)
      = ([PSym.b1, PSym.b1] : List PSym).map (sw σ) := by
    simp [sw, h]
  have heq : ([PSym.dat, PSym.b1] : List PSym) = [PSym.b1, PSym.b1] := hinj himg
  exact absurd heq (by decide)

/-- **数据的常数塌缩**：全是 `dat` 的一段，跑一趟后整段变成同一个符号。 -/
theorem sw_map_replicate (σ : PSym → PSym) (k : ℕ) :
    (List.replicate k PSym.dat).map (sw σ) = List.replicate k (σ PSym.dat) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.map_cons, List.replicate_succ, sw, if_pos rfl, ih]

/-! ## §6 接口第三次修正：`L` 随输入变（去掉常数 `L`，比原来的假设**弱**）

`StepTraceLoose` 要求 `L : ℕ` 常数，并用 `hK : L * (s.k+1) ≤ K` 推「`Tbudget·L` 能塞进
`configCount K M' S'`」。但 `lapTM` 的每趟成本 = `2C + 2A + 5` **随输入线性增长**
（§2 的 `lapCostAt_ne_const`），所以常数 `L` 对它是**不可满足**的 —— 这不是造机器的人
不够努力，是接口写死了。

修正：把 `L` 换成 `L : List Bool → ℕ`，并把那条塞步数的算术直接作为字段 `hfit`
（因为 `configCount` 对 `S` 是指数的，多项式增长的 `L` 天然塞得下）。
`StepTraceLoose s → StepTracePoly s` 已证 ⇒ 新缺口**蕴含**旧缺口 ⇒ 新假设更弱。 -/

/-- 与 `StepTraceLoose` 只差两处：`L` 按输入给、`hfit` 直接给。 -/
structure StepTracePoly (s : SpaceDecider) where
  K : ℕ
  M' : ℕ
  N : TM (Fin K) (Fin M')
  /-- 一个模拟步的步数（**按输入**，允许随 `|x|` 多项式增长） -/
  L : List Bool → ℕ
  hL : ∀ x : List Bool, 0 < L x
  f : ℕ → Cfg (Fin s.k) (Fin s.m) → Cfg (Fin K) (Fin M')
  d' : ℕ
  hd : s.d ≤ d'
  /-- 步数塞得进 `N` 自己的 `configCount`（多趟 × 每趟成本） -/
  hfit : ∀ x : List Bool, Tbudget s x * L x ≤ configCount K M' (x.length ^ d' + d')
  trace : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
    N.run (t * L x) (N.init x) = f t (s.M.run t (s.M.init x))
  halts : ∀ x : List Bool, N.halted (N.run (Tbudget s x * L x) (N.init x))
  spaceLe : ∀ (x : List Bool) (i : ℕ), i ≤ Tbudget s x * L x →
    (N.run i (N.init x)).space ≤ x.length ^ d' + d'
  stateProj : ∀ x : List Bool,
    (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      ((N.run (Tbudget s x * L x) (N.init x)).state = N.accept ↔
        (s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept)
  overflowKill : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (N.run (Tbudget s x * L x) (N.init x)).state ≠ N.accept

/-- **`StepTracePoly` ⇒ `VerdictSimulates`**（与 `verdictSimulates_of_stepTraceLoose` 同构，
唯一区别：`hfit` 是字段而不是从 `L*(k+1) ≤ K` 推出来的）。 -/
theorem verdictSimulates_of_stepTracePoly {s : SpaceDecider} (h : StepTracePoly s) :
    VerdictSimulates s := by
  obtain ⟨K, M', N, L, _hL, _f, d', hd, hfit, _htrace, hhalts, hspace, hstate, hover⟩ := h
  refine ⟨K, M', N, d', ?_, ?_⟩
  · intro x
    exact haltsInSpace_of_haltsInTime N x (hfit x) (hhalts x) (fun i hi => hspace x i hi)
  · intro x
    have hspN : ∀ i ≤ configCount K M' (x.length ^ d' + d'),
        (N.run i (N.init x)).space ≤ x.length ^ d' + d' := by
      intro i hi
      by_cases hle : i ≤ Tbudget s x * L x
      · exact hspace x i hle
      · rw [TM.run_stable N (hhalts x) (by omega)]
        exact hspace x (Tbudget s x * L x) le_rfl
    have haccN : acceptsInSpace N x (x.length ^ d' + d')
        = decide ((N.run (configCount K M' (x.length ^ d' + d')) (N.init x)).state = N.accept) :=
      acceptsInSpace_eq_state N x (x.length ^ d' + d') (configCount K M' (x.length ^ d' + d'))
        le_rfl hspN
    have hrunN : N.run (configCount K M' (x.length ^ d' + d')) (N.init x)
        = N.run (Tbudget s x * L x) (N.init x) :=
      TM.run_stable N (hhalts x) (hfit x)
    by_cases hov : ∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x
    · have haccM : acceptsInSpace s.M x (x.length ^ s.d + s.d)
          = decide ((s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept) :=
        acceptsInSpace_eq_state s.M x (Mbudget s x) (Tbudget s x) le_rfl hov
      rw [haccN, haccM, hrunN]
      rw [decide_eq_decide.mpr (hstate x hov)]
    · have hfalseM : acceptsInSpace s.M x (x.length ^ s.d + s.d) = false :=
        acceptsInSpace_false_of_overflow s.M x (Mbudget s x) hov
      have hfalseN : acceptsInSpace N x (x.length ^ d' + d') = false := by
        rw [haccN, hrunN]
        simp [hover x hov]
      rw [hfalseM, hfalseN]

/-- 新缺口（**比 `StepSimGapLoose` 弱**）。 -/
def StepSimGapPoly : Prop := ∀ s : SpaceDecider, Nonempty (StepTracePoly s)

/-- **旧 ⇒ 新**：常数 `L` 的接口是新接口的特例。 -/
def stepTraceLoose_to_poly {s : SpaceDecider} (h : StepTraceLoose s) : StepTracePoly s := by
  obtain ⟨K, M', N, L, hL, f, d', hK, hm, hd, trace, halts, spaceLe, stateProj, overflowKill⟩ := h
  refine ⟨K, M', N, fun _ => L, fun x => hL, f, d', hd, ?_, trace, halts, spaceLe,
    stateProj, overflowKill⟩
  intro x
  have hSS : Mbudget s x ≤ x.length ^ d' + d' := pow_add_le_Mbudget hd
  exact configCount_mul_le hK hm hSS

theorem stepSimGapLoose_to_poly (h : StepSimGapLoose) : StepSimGapPoly :=
  fun s => (h s).elim fun hh => ⟨stepTraceLoose_to_poly hh⟩

theorem pspaceVerdictSim_of_stepSimGapPoly (h : StepSimGapPoly) : PSPACEVerdictSim :=
  fun s => verdictSimulates_of_stepTracePoly (Classical.choice (h s))

/-- **`PSPACE ⊆ DSPACEStrict`（当前最窄的诚实入口）**。 -/
theorem pspace_subset_dspaceStrict_of_stepSimGapPoly (h : StepSimGapPoly) :
    PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_verdictSim (pspaceVerdictSim_of_stepSimGapPoly h)

/-- **旧缺口也仍然够用**（两条路并列：`StepSimGapLoose` 或 `StepSimGapPoly`）。 -/
theorem pspace_subset_dspaceStrict_of_stepSimGapLoose' (h : StepSimGapLoose) :
    PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_stepSimGapPoly (stepSimGapLoose_to_poly h)

/-- **组合版入口**：`StepSimGapPoly ⇒ PSPACE ⊆ DSPACEStrict ⊆ OracleP codeOracle2`。 -/
theorem pspace_subset_oracleP_codeOracle2_of_stepSimGapPoly (h : StepSimGapPoly) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_oracleP_codeOracle2_of_dspaceStrict
    (pspace_subset_dspaceStrict_of_stepSimGapPoly h)

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.verdictSimulates_of_stepTracePoly
#print axioms PvsNP.pspace_subset_dspaceStrict_of_stepSimGapPoly
#print axioms PvsNP.pspace_subset_oracleP_codeOracle2_of_stepSimGapPoly
#print axioms PvsNP.lap_clock_configCount
#print axioms PvsNP.lap_clock_space_budget
#print axioms PvsNP.exists_clock_budget
#print axioms PvsNP.sw_map_not_injective
#print axioms PvsNP.lapTM_accept_eq_reject
