import PvsNP.StepHSafe
import PvsNP.ChkStateH

/-!
# P10 `CarrierH`：回合搬运机（一）弃置区跳过机 `skipTraceTM`

## 机器 A：`skipTraceTM`

**入口**（读头压桥 `hm`，右侧是弃置区 = 读痕倒序，再往右是下一段的头 `hd :: rest`）：

    cfH q L (hm :: trace.reverse ++ hd :: rest)      （q = 2 * 扫格数）

**出口**（弃置区整段涂成 `hz`，读头正好停在 `hd`，`hd :: rest` 一字不动）：

    cfH 0 (hz^j ++ L) (hd :: rest)                   （j = hm :: trace.reverse 的格数）

机器**不知道**弃置区长度：长度编在起始状态里（`start = 2 * N`，与 `SkipTM.skipTM` 同一套），
每步无条件「读什么涂什么成 `hz`、右移、计数减 2」；`0` = accept = reject = 停机。

步数闭式见 `skipTraceSteps` / `skipTrace_steps`；逐字出口见 `skipTrace_run`；
中途不停机见 `skipTrace_noHalt`；带长不增（每步原地改字，不拓新格）见 `skipTrace_space`。

零 sorry、零 admit；只新建本文件，不改已绿件。
-/

set_option autoImplicit false

namespace PvsNP
namespace CarrierH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 1. 机器：状态 `2c`（还剩 `c` 格要涂），`0` 停机 -/

/-- 转移：停机态外，无条件把当前格涂成 `hz`、右移、剩余格数减一。 -/
def skipTraceδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then (0, g, Dir.stay) else (q - 2, hz, Dir.right)

/-- 弃置区跳过机 `skipTraceTM N`：从「还要涂 `N` 格」开始（`N` 只进 `start`）。 -/
def skipTraceTM (N : ℕ) : TM ℕ ΓH where
  start := 2 * N
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := skipTraceδ

theorem skipTraceTM_blank (N : ℕ) : (skipTraceTM N).blank = hz := rfl

/-- 非零状态读任何符号：涂 `hz`、右移、计数减一。 -/
theorem skipTraceTM_δ (N q : ℕ) (hq : q ≠ 0) (g : ΓH) :
    (skipTraceTM N).δ q g = (q - 2, hz, Dir.right) := by
  simp [skipTraceTM, skipTraceδ, hq]

/-- 停机态（`0`）是定态。 -/
theorem skipTraceTM_δ_zero (N : ℕ) (g : ΓH) :
    (skipTraceTM N).δ 0 g = (0, g, Dir.stay) := by
  simp [skipTraceTM, skipTraceδ]

/-- 非零状态没停机。 -/
theorem skipTrace_not_halted (N q : ℕ) (hq : q ≠ 0) (L y : List ΓH) :
    ¬ (skipTraceTM N).halted (cfH q L y) := by
  cases y with
  | nil => simp [TM.halted, skipTraceTM, cfH, hq]
  | cons a t => simp [TM.halted, skipTraceTM, cfH, hq]

/-! ## 2. 单步与多步 -/

/-- **单步**：`q ≠ 0` 时，读头格被涂成 `hz`、左带长一格、右带短一格、状态 `q ↦ q - 2`。 -/
theorem skipTrace_step (N q : ℕ) (hq : q ≠ 0) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    (skipTraceTM N).run 1 (⟨q, L, a, t⟩ : Cfg ℕ ΓH) = cfH (q - 2) (hz :: L) t := by
  have hnh : ¬ (skipTraceTM N).halted (⟨q, L, a, t⟩ : Cfg ℕ ΓH) := by
    simp [TM.halted, skipTraceTM, hq]
  show (skipTraceTM N).step (⟨q, L, a, t⟩ : Cfg ℕ ΓH) = cfH (q - 2) (hz :: L) t
  unfold TM.step
  rw [if_neg hnh, skipTraceTM_δ N q hq a]
  cases t with
  | nil => rw [cfH_nil]; rfl
  | cons b t' => rw [cfH_cons]; rfl

/-- **`j` 步的逐步形态**：状态 `2*(|x|−j)`、左带 `hz^j ++ L`、右带 `x.drop j ++ rest`。 -/
theorem skipTrace_run_prog (N : ℕ) (x : List ΓH) (L rest : List ΓH) :
    ∀ j ≤ x.length,
      (skipTraceTM N).run j (cfH (2 * x.length) L (x ++ rest))
        = cfH (2 * (x.length - j)) (List.replicate j hz ++ L) (x.drop j ++ rest) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.sub_zero, List.replicate_zero, List.nil_append, List.drop_zero]
    rfl
  | succ j ih =>
    intro hj
    have hj' : j ≤ x.length := by omega
    have hlt : j < x.length := by omega
    have hlen : 1 ≤ (x.drop j).length := by
      rw [List.length_drop]; omega
    cases hxj : x.drop j with
    | nil => rw [hxj, List.length_nil] at hlen; omega
    | cons b xd =>
      have hxd : xd = x.drop (j + 1) := by
        rw [← List.tail_drop (l := x) (i := j), hxj]
        rfl
      have hq : 2 * (x.length - j) ≠ 0 := by omega
      rw [TM.run_add (M := skipTraceTM N) j 1, ih hj']
      rw [show (x.drop j) ++ rest = b :: (xd ++ rest) from by rw [hxj]; rfl, cfH_cons,
        skipTrace_step N (2 * (x.length - j)) hq (List.replicate j hz ++ L) b (xd ++ rest),
        hxd]
      have hrep : List.replicate (j + 1) hz = hz :: List.replicate j hz := List.replicate_succ
      rw [hrep, List.cons_append,
        show 2 * (x.length - j) - 2 = 2 * (x.length - (j + 1)) from by omega]

/-- **主循环**：`|x|` 步后弃置区 `x` 全涂 `hz`，读头落在 `rest` 首格。 -/
theorem skipTrace_run_gen (N : ℕ) (x : List ΓH) (L rest : List ΓH) :
    (skipTraceTM N).run x.length (cfH (2 * x.length) L (x ++ rest))
      = cfH 0 (List.replicate x.length hz ++ L) rest := by
  have h := skipTrace_run_prog N x L rest x.length (le_refl _)
  rw [List.drop_length, Nat.sub_self] at h
  simpa using h

/-! ## 3. 逐字出口与步数闭式 -/

/-- 步数闭式：扫过的格数 = `hm` 一格 + 弃置区 `trace` 的长度。 -/
def skipTraceSteps (trace : List ΓH) : ℕ := trace.length + 1

theorem skipTrace_steps (trace : List ΓH) :
    skipTraceSteps trace = trace.length + 1 := rfl

theorem skipTraceSteps_cons (a : ΓH) (trace : List ΓH) :
    skipTraceSteps (a :: trace) = skipTraceSteps trace + 1 := by
  simp [skipTraceSteps]

/-- **`skipTrace_run`（逐字出口）**：入口 `hm :: trace.reverse ++ hd :: rest`，
`skipTraceSteps trace` 步后读头停在 `hd`，中间全涂 `hz`，`hd :: rest` 原样。 -/
theorem skipTrace_run (trace : List ΓH) (hd : ΓH) (L rest : List ΓH) :
    (skipTraceTM (skipTraceSteps trace)).run (skipTraceSteps trace)
      (cfH (2 * skipTraceSteps trace) L (hm :: (List.reverse trace ++ hd :: rest)))
      = cfH 0 (List.replicate (skipTraceSteps trace) hz ++ L) (hd :: rest) := by
  have h := skipTrace_run_gen (skipTraceSteps trace) (hm :: List.reverse trace) L (hd :: rest)
  have hlen : (hm :: List.reverse trace).length = skipTraceSteps trace := by
    simp [skipTraceSteps]
  rw [hlen] at h
  simpa [skipTraceSteps, List.cons_append] using h

/-! ## 4. 中途不停机 / 带长不增 -/

/-- **`skipTrace_noHalt`**：前 `|x|` 步里一步都没进停机态（状态一直是 `2*(|x|−j) ≠ 0`）。 -/
theorem skipTrace_noHalt (N : ℕ) (x : List ΓH) (L rest : List ΓH) :
    ∀ j < x.length,
      ¬ (skipTraceTM N).halted ((skipTraceTM N).run j (cfH (2 * x.length) L (x ++ rest))) := by
  intro j hj
  rw [skipTrace_run_prog N x L rest j (by omega)]
  exact skipTrace_not_halted N (2 * (x.length - j)) (by omega) (List.replicate j hz ++ L) _

/-- `cfH` 下右带非空时，整条带子的格数（含读头格）= `|L| + |a :: t|`。 -/
theorem cellCount_cfH_cons (q : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    PvsNP.ChkStateH.cellCount (cfH q L (a :: t)) = L.length + 1 + t.length := by
  rw [cfH_cons]
  simp [PvsNP.ChkStateH.cellCount]

theorem cellCount_cfH_nil (q : ℕ) (L : List ΓH) :
    PvsNP.ChkStateH.cellCount (cfH q L []) = L.length + 1 := by
  rw [cfH_nil]
  simp [PvsNP.ChkStateH.cellCount]

/-- **`skipTrace_space`**：全程不拓新格（每步原地改字），整段步数内带长始终等于初始带长。 -/
theorem skipTrace_space (N : ℕ) (x : List ΓH) (hx : 1 ≤ x.length) (L rest : List ΓH)
    (hrest : rest ≠ []) (j : ℕ) (hj : j ≤ x.length) :
    PvsNP.ChkStateH.cellCount ((skipTraceTM N).run j (cfH (2 * x.length) L (x ++ rest)))
      = PvsNP.ChkStateH.cellCount (cfH (2 * x.length) L (x ++ rest)) := by
  cases x with
  | nil => simp at hx
  | cons a x' =>
    rw [skipTrace_run_prog N (a :: x') L rest j hj, List.cons_append,
      cellCount_cfH_cons (2 * (a :: x').length) L a (x' ++ rest)]
    cases hd2 : (a :: x').drop j ++ rest with
    | nil =>
      exact absurd (List.append_eq_nil_iff.mp hd2).2 hrest
    | cons b t =>
      rw [cellCount_cfH_cons]
      have h0 : (b :: t).length = ((a :: x').drop j ++ rest).length := by rw [hd2]
      have htd : t.length + 1 = ((a :: x').drop j).length + rest.length := by
        rw [List.length_append, List.length_cons] at h0
        omega
      have hxc : (a :: x').length = x'.length + 1 := rfl
      have hdrop_len : ((a :: x').drop j).length + j = x'.length + 1 := by
        rw [List.length_drop]
        omega
      simp only [List.length_append, List.length_replicate]
      omega

/-! ## 5. `decide` 实例 -/

/-- 弃置区空（只有桥 `hm`）：1 步。 -/
theorem skipTrace_demo_nil :
    (skipTraceTM 1).run 1 (cfH 2 [hy] (hm :: hs :: [ho]))
      = cfH 0 [hz, hy] (hs :: [ho]) := by decide

/-- 弃置区两格：3 步，中间全涂 `hz`，`hd :: rest` 原样。 -/
theorem skipTrace_demo_two :
    (skipTraceTM 3).run 3 (cfH 6 [hy] (hm :: (List.reverse [ho, hx] ++ hs :: [ho])))
      = cfH 0 [hz, hz, hz, hy] (hs :: [ho]) := by decide

/-! ## 6. 机器 B：状态格前移机 `hoForwardTM`

**逐字入口**（读头压状态块分界 `ho`，左侧是 `c` 格 `hz` 垫片 + 再远一格的块头 `ho`）：

    ⟨1, hz^c ++ ho :: rest, ho, S⟩

**逐字出口**（块头那颗 `ho` 被吃成 `hz`、零块涨一格，读头回到分界 `ho` 上）：

    ⟨0, hz^(c+1) ++ rest, ho, S⟩                   （2c+3 步）

物理读法：带上 `rest | ho | hz^c | ho(读头) | S` → `rest | hz^(c+1) | ho(读头) | S`
（块头一格变零、零块前移一格；`TM.move` 不删格，格数不变）。

手法与 `PvsNP.BudgetLoopH3.blh3_round_walk` 同构（`hw` 换成 `ho`）：左行 `c+1` 格到块头 →
吃掉块头（写 `hz`、右移）→ 右行 `c+1` 格回分界。分段见 `hoForward_walk_to_ho` /
`hoForward_back_walk`；主定理 `hoForward_run`；步数闭式 `hoForwardSteps`。
-/

/-- 转移：`1` 起转左行；`4` 左行扫 `hz`、撞块头就吃掉；`5` 右行扫 `hz`、撞分界停。 -/
def hoForwardδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then (0, g, Dir.stay)
  else if q = 1 then (4, g, Dir.left)
  else if q = 4 then (if g = hz then (4, hz, Dir.left) else (5, hz, Dir.right))
  else if q = 5 then (if g = hz then (5, hz, Dir.right) else (0, g, Dir.stay))
  else (0, g, Dir.stay)

/-- 状态格前移机。 -/
def hoForwardTM : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := hoForwardδ

theorem hoForward_not_halted (q : ℕ) (hq : q ≠ 0) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ hoForwardTM.halted ⟨q, l, a, r⟩ := by
  simp [TM.halted, hoForwardTM, hq]

theorem hoForward_stay_halted (l : List ΓH) (a : ΓH) (r : List ΓH) :
    hoForwardTM.halted (⟨0, l, a, r⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, hoForwardTM]

theorem hoForward_δ_1 (g : ΓH) : hoForwardTM.δ 1 g = (4, g, Dir.left) := by
  simp [hoForwardTM, hoForwardδ]

theorem hoForward_δ_4_hz : hoForwardTM.δ 4 hz = (4, hz, Dir.left) := by
  simp [hoForwardTM, hoForwardδ]

theorem hoForward_δ_4_ho : hoForwardTM.δ 4 ho = (5, hz, Dir.right) := by
  simp [hoForwardTM, hoForwardδ, Ne.symm hz_ne_ho]

theorem hoForward_δ_5_hz : hoForwardTM.δ 5 hz = (5, hz, Dir.right) := by
  simp [hoForwardTM, hoForwardδ]

theorem hoForward_δ_5_ho : hoForwardTM.δ 5 ho = (0, ho, Dir.stay) := by
  simp [hoForwardTM, hoForwardδ, Ne.symm hz_ne_ho]

/-! ### 6.1 单步（五个相） -/

theorem hoForward_step_restart (b : ΓH) (l' : List ΓH) (x : ΓH) (rr : List ΓH) :
    hoForwardTM.run 1 ⟨1, b :: l', x, rr⟩ = ⟨4, l', b, x :: rr⟩ := by
  have hnh : ¬ hoForwardTM.halted (⟨1, b :: l', x, rr⟩ : Cfg ℕ ΓH) :=
    hoForward_not_halted 1 (by decide) _ _ _
  show hoForwardTM.step (⟨1, b :: l', x, rr⟩ : Cfg ℕ ΓH) = ⟨4, l', b, x :: rr⟩
  unfold TM.step
  rw [if_neg hnh, hoForward_δ_1]
  rfl

theorem hoForward_step_seek_hz (b : ΓH) (l' : List ΓH) (rr : List ΓH) :
    hoForwardTM.run 1 ⟨4, b :: l', hz, rr⟩ = ⟨4, l', b, hz :: rr⟩ := by
  have hnh : ¬ hoForwardTM.halted (⟨4, b :: l', hz, rr⟩ : Cfg ℕ ΓH) :=
    hoForward_not_halted 4 (by decide) _ _ _
  show hoForwardTM.step (⟨4, b :: l', hz, rr⟩ : Cfg ℕ ΓH) = ⟨4, l', b, hz :: rr⟩
  unfold TM.step
  rw [if_neg hnh, hoForward_δ_4_hz]
  rfl

theorem hoForward_step_seek_ho (l : List ΓH) (b : ΓH) (rr : List ΓH) :
    hoForwardTM.run 1 ⟨4, l, ho, b :: rr⟩ = ⟨5, hz :: l, b, rr⟩ := by
  have hnh : ¬ hoForwardTM.halted (⟨4, l, ho, b :: rr⟩ : Cfg ℕ ΓH) :=
    hoForward_not_halted 4 (by decide) _ _ _
  show hoForwardTM.step (⟨4, l, ho, b :: rr⟩ : Cfg ℕ ΓH) = ⟨5, hz :: l, b, rr⟩
  unfold TM.step
  rw [if_neg hnh, hoForward_δ_4_ho]
  rfl

theorem hoForward_step_back_hz (l : List ΓH) (x : ΓH) (rr : List ΓH) :
    hoForwardTM.run 1 ⟨5, l, hz, x :: rr⟩ = ⟨5, hz :: l, x, rr⟩ := by
  have hnh : ¬ hoForwardTM.halted (⟨5, l, hz, x :: rr⟩ : Cfg ℕ ΓH) :=
    hoForward_not_halted 5 (by decide) _ _ _
  show hoForwardTM.step (⟨5, l, hz, x :: rr⟩ : Cfg ℕ ΓH) = ⟨5, hz :: l, x, rr⟩
  unfold TM.step
  rw [if_neg hnh, hoForward_δ_5_hz]
  rfl

theorem hoForward_step_back_ho (l : List ΓH) (rr : List ΓH) :
    hoForwardTM.run 1 ⟨5, l, ho, rr⟩ = ⟨0, l, ho, rr⟩ := by
  have hnh : ¬ hoForwardTM.halted (⟨5, l, ho, rr⟩ : Cfg ℕ ΓH) :=
    hoForward_not_halted 5 (by decide) _ _ _
  show hoForwardTM.step (⟨5, l, ho, rr⟩ : Cfg ℕ ΓH) = ⟨0, l, ho, rr⟩
  unfold TM.step
  rw [if_neg hnh, hoForward_δ_5_ho]
  rfl

/-! ### 6.2 拼装用恒等式 -/

theorem hoForward_rep_succ (k : ℕ) (l : List ΓH) :
    List.replicate (k + 1) hz ++ l = hz :: (List.replicate k hz ++ l) := by
  rw [List.replicate_succ, List.cons_append]

theorem hoForward_rep_snoc (k : ℕ) (rr : List ΓH) :
    List.replicate k hz ++ hz :: rr = List.replicate (k + 1) hz ++ rr := by
  rw [show hz :: rr = [hz] ++ rr from rfl, ← List.append_assoc,
    show List.replicate k hz ++ [hz] = List.replicate (k + 1) hz from by
      rw [← List.replicate_append_replicate]
      simp]

/-! ### 6.3 左行 / 右行 -/

/-- **左行**（`c+1` 步）：读头在 `hz` 上，左行过 `c` 格 `hz`，停在 `x` 上；
扫过的格子在右带按 `hz` 记下。 -/
theorem hoForward_seek_walk (x : ΓH) :
    ∀ (c : ℕ) (rest rr : List ΓH),
      hoForwardTM.run (c + 1) ⟨4, List.replicate c hz ++ x :: rest, hz, rr⟩
        = ⟨4, rest, x, List.replicate (c + 1) hz ++ rr⟩ := by
  intro c
  induction c with
  | zero =>
    intro rest rr
    simpa using hoForward_step_seek_hz x rest rr
  | succ c ih =>
    intro rest rr
    rw [show c + 1 + 1 = 1 + (c + 1) from by ring, TM.run_add (m := 1) (n := c + 1),
      hoForward_rep_succ c (x :: rest), hoForward_step_seek_hz, ih rest (hz :: rr),
      show 1 + (c + 1) = (c + 1) + 1 from by ring, hoForward_rep_snoc (c + 1) rr]

/-- **右行**（`k` 步）：读头在 `hz` 上，右行过 `k` 格 `hz`，停在 `x` 上；
扫过的格子在左带按 `hz` 记下。 -/
theorem hoForward_back_walk (x : ΓH) :
    ∀ (k : ℕ) (l rr : List ΓH),
      hoForwardTM.run k ⟨5, l, hz, List.replicate k hz ++ x :: rr⟩
        = ⟨5, List.replicate k hz ++ l, hz, x :: rr⟩ := by
  intro k
  induction k with
  | zero => intro l rr; rfl
  | succ k ih =>
    intro l rr
    rw [show k + 1 = 1 + k from by ring, TM.run_add (m := 1) (n := k),
      show 1 + k = k + 1 from by ring, hoForward_rep_succ k (x :: rr),
      hoForward_step_back_hz, ih (hz :: l) rr, hoForward_rep_snoc k l]

/-- **起转 + 左行**（`c+1` 步）：入口读头在分界 `ho` 上，出口停在块头 `ho` 上。 -/
theorem hoForward_walk_to_ho (c : ℕ) (rest rr : List ΓH) :
    hoForwardTM.run (c + 1) ⟨1, List.replicate c hz ++ ho :: rest, ho, rr⟩
      = ⟨4, rest, ho, List.replicate c hz ++ ho :: rr⟩ := by
  cases c with
  | zero =>
    simpa using hoForward_step_restart ho rest ho rr
  | succ c =>
    rw [show c + 1 + 1 = 1 + (c + 1) from by ring, TM.run_add (m := 1) (n := c + 1),
      hoForward_rep_succ c (ho :: rest), hoForward_step_restart,
      hoForward_seek_walk ho c rest (ho :: rr)]

/-- **吃掉块头 + 右走回位**（`c+2` 步）：从块头 `ho` 上扣掉一格、右走跳过 `c` 个 `hz`、
撞回分界停机。 -/
theorem hoForward_back_to_start (c : ℕ) (rest rr : List ΓH) :
    hoForwardTM.run (c + 2) ⟨4, rest, ho, List.replicate c hz ++ ho :: rr⟩
      = ⟨0, List.replicate (c + 1) hz ++ rest, ho, rr⟩ := by
  cases c with
  | zero =>
    show hoForwardTM.run 2 ⟨4, rest, ho, ho :: rr⟩ = ⟨0, List.replicate (0 + 1) hz ++ rest, ho, rr⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (m := 1) (n := 1),
      hoForward_step_seek_ho rest ho rr, hoForward_step_back_ho]
    rfl
  | succ c =>
    show hoForwardTM.run (c + 2)
        (hoForwardTM.run 1 ⟨4, rest, ho, hz :: (List.replicate c hz ++ ho :: rr)⟩)
      = ⟨0, List.replicate (c + 1 + 1) hz ++ rest, ho, rr⟩
    rw [hoForward_step_seek_ho, TM.run_add (m := c) (n := 2),
      hoForward_back_walk ho c (hz :: rest) rr]
    show hoForwardTM.run 2 ⟨5, List.replicate c hz ++ (hz :: rest), hz, ho :: rr⟩
      = ⟨0, List.replicate (c + 1 + 1) hz ++ rest, ho, rr⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (m := 1) (n := 1),
      hoForward_step_back_hz, hoForward_step_back_ho]
    exact congrArg (fun l => (⟨0, l, ho, rr⟩ : Cfg ℕ ΓH))
      (by
        rw [show hz :: (List.replicate c hz ++ hz :: rest)
            = List.replicate (c + 1) hz ++ hz :: rest from
          (hoForward_rep_succ c (hz :: rest)).symm,
          hoForward_rep_snoc (c + 1) rest])

/-! ### 6.4 主定理 -/

/-- 步数闭式：左行 `c+1` + 吃块头/右行回位 `c+2`。 -/
def hoForwardSteps (c : ℕ) : ℕ := 2 * c + 3

/-- **`hoForward_run`（逐字）**：块头那颗 `ho` 被吃成 `hz`、零块涨一格（前移一格），
读头回到分界 `ho` 上；`rest`、`S` 一字不动，格数不变。 -/
theorem hoForward_run (c : ℕ) (rest S : List ΓH) :
    hoForwardTM.run (hoForwardSteps c)
      ⟨1, List.replicate c hz ++ ho :: rest, ho, S⟩
      = ⟨0, List.replicate (c + 1) hz ++ rest, ho, S⟩ := by
  rw [hoForwardSteps, show 2 * c + 3 = (c + 1) + (c + 2) from by ring,
    TM.run_add (m := c + 1) (n := c + 2),
    hoForward_walk_to_ho c rest S, hoForward_back_to_start c rest S]

/-! ### 6.5 `decide` 实例（`c = 1`） -/

theorem hoForward_demo :
    hoForwardTM.run (hoForwardSteps 1) ⟨1, [hz, ho, hy], ho, [hs]⟩
      = ⟨0, [hz, hz, hy], ho, [hs]⟩ := by decide

end CarrierH
end PvsNP

#print axioms PvsNP.CarrierH.skipTraceTM_δ
#print axioms PvsNP.CarrierH.skipTraceTM_δ_zero
#print axioms PvsNP.CarrierH.skipTrace_not_halted
#print axioms PvsNP.CarrierH.skipTrace_step
#print axioms PvsNP.CarrierH.skipTrace_run_prog
#print axioms PvsNP.CarrierH.skipTrace_run_gen
#print axioms PvsNP.CarrierH.skipTrace_steps
#print axioms PvsNP.CarrierH.skipTraceSteps_cons
#print axioms PvsNP.CarrierH.skipTrace_run
#print axioms PvsNP.CarrierH.skipTrace_noHalt
#print axioms PvsNP.CarrierH.skipTrace_space
#print axioms PvsNP.CarrierH.skipTrace_demo_nil
#print axioms PvsNP.CarrierH.skipTrace_demo_two
#print axioms PvsNP.CarrierH.hoForward_not_halted
#print axioms PvsNP.CarrierH.hoForward_step_restart
#print axioms PvsNP.CarrierH.hoForward_step_seek_hz
#print axioms PvsNP.CarrierH.hoForward_step_seek_ho
#print axioms PvsNP.CarrierH.hoForward_step_back_hz
#print axioms PvsNP.CarrierH.hoForward_step_back_ho
#print axioms PvsNP.CarrierH.hoForward_seek_walk
#print axioms PvsNP.CarrierH.hoForward_back_walk
#print axioms PvsNP.CarrierH.hoForward_walk_to_ho
#print axioms PvsNP.CarrierH.hoForward_run
#print axioms PvsNP.CarrierH.hoForward_demo
