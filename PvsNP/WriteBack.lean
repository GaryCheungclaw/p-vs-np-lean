import PvsNP.BridgeDet
import PvsNP.EnumStrip

/-!
# E7 · 数值写回：`navL`（左行回状态槽）+ `copyRun`（把值写进槽）

E6（`PvsNP/BridgeDet.lean`）把「读」做完：`readHdr = navR` 从状态槽扫 `W+1` 步到格子区第一格、
`decodeCell` 把格值读回来。本文件补最后一块：**读到的值原地写进槽**。

## §1 `navL`：符号驱动的左行

`navL` 从「格子区第一格」往左走：跨过那一格的 `s`，走过槽的尾巴，
**停在槽首的标记 `x` 上**（槽写成 `x w^(W-1)`，`x` 就是「这一格要写值」的标记）。
机器只有 4 个状态、**不带计数器**：步数是带子量的函数（`|U| + 3`），
和 `readHdr` 一样是「符号驱动、参数全在带子上」。

* `navL_walk`：状态 1，走过 `U` 停在 `x`，`|U|+2` 步；
* `navL_run`：状态 0，`s :: U ++ x :: s :: L` → 停在 `x`，`|U|+3` 步；
* `navL_noHalt`：这一趟内不撞自己的两个出口。

## §2 `writeValue`：`StepCopy2.copyRun` 现成 unary 复制原语

`copyRun` 的入口正好是 `x | w^pad | s | o^(k+1) | z` —— 即「标记 `x` + W 宽垫片 + 源块」。
`navL` 停在的 `x` 就是它的入口头符号，所以两者能直接接上。

## §3 整趟 `writeBack = navL ▸ copyRun`

逐字给出口 + 显式步数（`(W+2) + 1 + writeValueSteps k (W-1)`），零 sorry、零新公理。

口径差见 `NOTES_E7_WRITEBACK.md` §4：`copyRun` 的输出**不是**一个干净的定宽格
（会多出一个 `s`、源块还留一份），所以「槽 → `encCellW W v`」这一句本文件**没有**证；
挡住的位置和最小补法写在 NOTES §4。
-/

namespace PvsNP
namespace WriteBack

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false

/-! ## 1. `navL`：左行停在槽首的 `x` 上 -/

/-- **`navL`**：状态 `0` 跨过 `s`，状态 `1` 走到 `x` 上（接受，stay）。
状态：`0` 找 `s` / `1` 找 `x` / `2` 接受 / `3` 拒绝。 -/
def navL : TM (Fin 4) ΓL where
  start := 0
  accept := 2
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 4) then
      (if g = s then ((1 : Fin 4), s, Dir.left) else ((0 : Fin 4), g, Dir.left))
    else if q = (1 : Fin 4) then
      (if g = x then ((2 : Fin 4), x, Dir.stay) else ((1 : Fin 4), g, Dir.left))
    else (q, g, Dir.stay)

/-- `run (k+1) = run k ∘ step`（`rfl` 级）。 -/
theorem run_succ_eq {Q : Type} [DecidableEq Q] (M : TM Q ΓL) (k : ℕ) (c : Cfg Q ΓL) :
    M.run (k + 1) c = M.run k (M.step c) := rfl

theorem navL_step0_ns (L : List ΓL) (a b : ΓL) (hb : b ≠ s) (R : List ΓL) :
    navL.step ⟨(0 : Fin 4), a :: L, b, R⟩ = ⟨(0 : Fin 4), L, a, b :: R⟩ := by
  have hnot : ¬ navL.halted ⟨(0 : Fin 4), a :: L, b, R⟩ := by simp [TM.halted, navL]
  have hd : navL.δ (0 : Fin 4) b = ((0 : Fin 4), b, Dir.left) := by simp [navL, hb]
  rw [TM.step, if_neg hnot, hd]
  rfl

theorem navL_step0_s (L : List ΓL) (b : ΓL) (R : List ΓL) :
    navL.step ⟨(0 : Fin 4), b :: L, s, R⟩ = ⟨(1 : Fin 4), L, b, s :: R⟩ := by
  have hnot : ¬ navL.halted ⟨(0 : Fin 4), b :: L, s, R⟩ := by simp [TM.halted, navL]
  have hd : navL.δ (0 : Fin 4) s = ((1 : Fin 4), s, Dir.left) := by simp [navL]
  rw [TM.step, if_neg hnot, hd]
  rfl

theorem navL_step1_ns (L : List ΓL) (a b : ΓL) (hbs : b ≠ s) (hbx : b ≠ x) (R : List ΓL) :
    navL.step ⟨(1 : Fin 4), a :: L, b, R⟩ = ⟨(1 : Fin 4), L, a, b :: R⟩ := by
  have hnot : ¬ navL.halted ⟨(1 : Fin 4), a :: L, b, R⟩ := by simp [TM.halted, navL]
  have hd : navL.δ (1 : Fin 4) b = ((1 : Fin 4), b, Dir.left) := by simp [navL, hbx]
  rw [TM.step, if_neg hnot, hd]
  rfl

theorem navL_step1_x (L : List ΓL) (R : List ΓL) :
    navL.step ⟨(1 : Fin 4), L, x, R⟩ = ⟨(2 : Fin 4), L, x, R⟩ := by
  have hnot : ¬ navL.halted ⟨(1 : Fin 4), L, x, R⟩ := by simp [TM.halted, navL]
  have hd : navL.δ (1 : Fin 4) x = ((2 : Fin 4), x, Dir.stay) := by simp [navL]
  rw [TM.step, if_neg hnot, hd]
  rfl

/-- **`navL_walk`**（状态 1）：走过 `Wh`（不含 `s`/`x`），停在 `x` 上，`|Wh|+2` 步。 -/
theorem navL_walk : ∀ (Wh : List ΓL), (∀ c ∈ Wh, c ≠ s ∧ c ≠ x) →
    ∀ (L : List ΓL) (a : ΓL), a ≠ s → a ≠ x → ∀ (R : List ΓL),
      navL.run (Wh.length + 2) ⟨(1 : Fin 4), Wh ++ x :: s :: L, a, R⟩
        = ⟨(2 : Fin 4), s :: L, x, Wh.reverse ++ a :: R⟩
  | [], _, L, a, has, hax, R => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show 0 + 2 = (0 + 1) + 1 from rfl, run_succ_eq,
      navL_step1_ns (s :: L) x a has hax (R := R), run_succ_eq,
      navL_step1_x (s :: L) (a :: R)]
    rfl
  | c :: Wh, hWh, L, a, has, hax, R => by
    have hc : c ≠ s ∧ c ≠ x := hWh c (by simp)
    have hWh' : ∀ d ∈ Wh, d ≠ s ∧ d ≠ x := fun d hd => hWh d (by simp [hd])
    rw [show (c :: Wh).length + 2 = (Wh.length + 2) + 1 from by
      simp only [List.length_cons], run_succ_eq]
    rw [show (c :: Wh) ++ x :: s :: L = c :: (Wh ++ x :: s :: L) from rfl]
    rw [show navL.step ⟨(1 : Fin 4), c :: (Wh ++ x :: s :: L), a, R⟩
        = ⟨(1 : Fin 4), Wh ++ x :: s :: L, c, a :: R⟩ from
        navL_step1_ns (Wh ++ x :: s :: L) c a has hax (R := R)]
    rw [navL_walk Wh hWh' L c hc.1 hc.2 (a :: R)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **`navL_run`**（状态 0）：跨过 `s` 走过 `U`，停在槽首 `x` 上，`|U|+3` 步。 -/
theorem navL_run (U : List ΓL) (hU : ∀ c ∈ U, c ≠ s ∧ c ≠ x)
    (L : List ΓL) (a : ΓL) (has : a ≠ s) (hax : a ≠ x) (R : List ΓL) :
    navL.run (U.length + 3) ⟨(0 : Fin 4), (s :: U) ++ x :: s :: L, a, R⟩
      = ⟨(2 : Fin 4), s :: L, x, U.reverse ++ s :: a :: R⟩ := by
  cases U with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show 0 + 3 = ((0 + 1) + 1) + 1 from rfl, run_succ_eq]
    rw [show ([s] ++ x :: s :: L) = s :: (x :: s :: L) from rfl]
    rw [show navL.step ⟨(0 : Fin 4), s :: (x :: s :: L), a, R⟩
        = ⟨(0 : Fin 4), x :: s :: L, s, a :: R⟩ from
        navL_step0_ns (x :: s :: L) s a has (R := R)]
    rw [run_succ_eq]
    rw [show navL.step ⟨(0 : Fin 4), x :: s :: L, s, a :: R⟩
        = ⟨(1 : Fin 4), s :: L, x, s :: a :: R⟩ from navL_step0_s (s :: L) x (a :: R)]
    rw [run_succ_eq, navL_step1_x (s :: L) (s :: a :: R)]
    rfl
  | cons u U' =>
    have hu : u ≠ s ∧ u ≠ x := hU u (by simp)
    have hU' : ∀ c ∈ U', c ≠ s ∧ c ≠ x := fun c hc => hU c (by simp [hc])
    rw [show (u :: U').length + 3 = (U'.length + 2) + 1 + 1 from by
      simp only [List.length_cons]]
    rw [run_succ_eq]
    rw [show (s :: (u :: U')) ++ x :: s :: L = s :: ((u :: U') ++ x :: s :: L) from rfl]
    rw [show navL.step ⟨(0 : Fin 4), s :: ((u :: U') ++ x :: s :: L), a, R⟩
        = ⟨(0 : Fin 4), (u :: U') ++ x :: s :: L, s, a :: R⟩ from
        navL_step0_ns ((u :: U') ++ x :: s :: L) s a has (R := R)]
    rw [run_succ_eq]
    rw [show ((u :: U') ++ x :: s :: L) = u :: (U' ++ x :: s :: L) from rfl]
    rw [show navL.step ⟨(0 : Fin 4), u :: (U' ++ x :: s :: L), s, a :: R⟩
        = ⟨(1 : Fin 4), U' ++ x :: s :: L, u, s :: a :: R⟩ from
        navL_step0_s (U' ++ x :: s :: L) u (a :: R)]
    rw [navL_walk U' hU' L u hu.1 hu.2 (s :: a :: R)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- 状态 1 的「还在走」：`|Wh|+1` 步以内状态恒 `1`。 -/
theorem navL_walk_state : ∀ (Wh : List ΓL), (∀ c ∈ Wh, c ≠ s ∧ c ≠ x) →
    ∀ (L : List ΓL) (a : ΓL), a ≠ s → a ≠ x → ∀ (R : List ΓL) (i : ℕ),
      i ≤ Wh.length + 1 →
      (navL.run i ⟨(1 : Fin 4), Wh ++ x :: s :: L, a, R⟩).state = (1 : Fin 4)
  | [], _, L, a, has, hax, R, i, hi => by
    simp only [List.length_nil] at hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · rfl
    · simp only [List.nil_append]
      rw [run_succ_eq, navL_step1_ns (s :: L) x a has hax (R := R)]
      rfl
  | c :: Wh, hWh, L, a, has, hax, R, i, hi => by
    have hc : c ≠ s ∧ c ≠ x := hWh c (by simp)
    have hWh' : ∀ d ∈ Wh, d ≠ s ∧ d ≠ x := fun d hd => hWh d (by simp [hd])
    cases i with
    | zero => rfl
    | succ j =>
      rw [run_succ_eq]
      rw [show (c :: Wh) ++ x :: s :: L = c :: (Wh ++ x :: s :: L) from rfl]
      rw [show navL.step ⟨(1 : Fin 4), c :: (Wh ++ x :: s :: L), a, R⟩
          = ⟨(1 : Fin 4), Wh ++ x :: s :: L, c, a :: R⟩ from
          navL_step1_ns (Wh ++ x :: s :: L) c a has hax (R := R)]
      exact navL_walk_state Wh hWh' L c hc.1 hc.2 (a :: R) j
        (by simp only [List.length_cons] at hi; omega)

/-- **`navL_noHalt`**：`|U|+3` 步之内不撞自己的两个出口（`U = u :: U'`，即 `|U| ≥ 1`）。 -/
theorem navL_noHalt (u : ΓL) (U' : List ΓL) (hU : ∀ c ∈ u :: U', c ≠ s ∧ c ≠ x)
    (L : List ΓL) (a : ΓL) (has : a ≠ s) (hax : a ≠ x) (R : List ΓL) :
    ∀ i < (u :: U').length + 3,
      (navL.run i ⟨(0 : Fin 4), (s :: (u :: U')) ++ x :: s :: L, a, R⟩).state ≠ (2 : Fin 4)
      ∧ (navL.run i ⟨(0 : Fin 4), (s :: (u :: U')) ++ x :: s :: L, a, R⟩).state ≠ (3 : Fin 4) := by
  have hu : u ≠ s ∧ u ≠ x := hU u (by simp)
  have hU' : ∀ c ∈ U', c ≠ s ∧ c ≠ x := fun c hc => hU c (by simp [hc])
  intro i hi
  cases i with
  | zero =>
    have hst : (navL.run 0 ⟨(0 : Fin 4), (s :: (u :: U')) ++ x :: s :: L, a, R⟩).state
        = (0 : Fin 4) := rfl
    exact ⟨by rw [hst]; decide, by rw [hst]; decide⟩
  | succ i1 =>
    rw [run_succ_eq]
    rw [show (s :: (u :: U')) ++ x :: s :: L = s :: ((u :: U') ++ x :: s :: L) from rfl]
    rw [show navL.step ⟨(0 : Fin 4), s :: ((u :: U') ++ x :: s :: L), a, R⟩
        = ⟨(0 : Fin 4), (u :: U') ++ x :: s :: L, s, a :: R⟩ from
        navL_step0_ns ((u :: U') ++ x :: s :: L) s a has (R := R)]
    cases i1 with
    | zero =>
      have hst : (navL.run 0 ⟨(0 : Fin 4), (u :: U') ++ x :: s :: L, s, a :: R⟩).state
          = (0 : Fin 4) := rfl
      exact ⟨by rw [hst]; decide, by rw [hst]; decide⟩
    | succ j =>
      rw [run_succ_eq]
      rw [show ((u :: U') ++ x :: s :: L) = u :: (U' ++ x :: s :: L) from rfl]
      rw [show navL.step ⟨(0 : Fin 4), u :: (U' ++ x :: s :: L), s, a :: R⟩
          = ⟨(1 : Fin 4), U' ++ x :: s :: L, u, s :: a :: R⟩ from
          navL_step0_s (U' ++ x :: s :: L) u (a :: R)]
      have hj : j ≤ U'.length + 1 := by
        simp only [List.length_cons] at hi
        omega
      rw [navL_walk_state U' hU' L u hu.1 hu.2 (s :: a :: R) j hj]
      exact ⟨by decide, by decide⟩

/-! ## 2. `writeValue`：`copyRun` 原语（现成） -/

open PvsNP.StepWrite (copyRun copyRun_run)

/-- 写值的那台机就是 `copyRun`（`x | w^pad | s | o^(k+1) | z` → 把 `o^(k+1)` 抄进 `x` 格）。 -/
abbrev writeValue : TM (Fin 10) ΓL := copyRun

theorem writeValue_start : writeValue.start = (0 : Fin 10) := rfl

theorem writeValue_accept : writeValue.accept = (8 : Fin 10) := rfl

/-- 写值的闭式步数。 -/
def writeValueSteps (k pad : ℕ) : ℕ := (k + 1) * (2 * pad + 8) + (pad + 2 * k + 8)

/-- **`writeValue_run`**：入口头 = `x`（`navL` 的落点），把 `o^(k+1)` 写进槽。 -/
theorem writeValue_run (k pad : ℕ) (hpad : k + 2 ≤ pad) (L R : List ΓL) :
    writeValue.run (writeValueSteps k pad)
        ⟨(0 : Fin 10), L, x, List.replicate pad w ++ (s :: (List.replicate (k + 1) o ++ (z :: R)))⟩
      = ⟨(8 : Fin 10), List.replicate (k + 1) o
            ++ (s :: (List.replicate (pad - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩ :=
  copyRun_run k pad L R hpad

/-! ## 3. 整趟：`writeBack = navL ▸ copyRun` -/

/-- **一整趟写回**：左行回槽（`navL`）▸ 把值写进槽（`copyRun`）。 -/
def writeBack : TM (Fin 4 ⊕ Fin 10) ΓL := navL.seq writeValue

theorem writeBack_start : writeBack.start = Sum.inl navL.start := rfl

theorem writeBack_accept : writeBack.accept = Sum.inr writeValue.accept := rfl

/-- 整趟步数：`|U|+3`（左行）+ `1`（交接）+ `copyRun` 的闭式。 -/
def writeBackSteps (W k : ℕ) : ℕ := (W - 1) + 3 + 1 + writeValueSteps k (W - 1)

/-! ## 4. 不停机（左行段） -/

/-- **`writeBack_safe`**：`navL` 那段 `|U|+3` 步内不撞出口（交接之后归 `copyRun` 管）。 -/
theorem writeBack_safe (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    ∀ i < (W - 1) + 3,
      (navL.run i ⟨(0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩).state ≠ (2 : Fin 4)
      ∧ (navL.run i ⟨(0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩).state ≠ (3 : Fin 4) := by
  have hsplit : List.replicate (W - 1) w = w :: List.replicate (W - 2) w := by
    rw [show W - 1 = (W - 2) + 1 from by omega, List.replicate_succ]
  have hU : ∀ c ∈ w :: List.replicate (W - 2) w, c ≠ s ∧ c ≠ x := by
    intro c hc
    rw [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨by decide, by decide⟩
    · rw [List.mem_replicate] at hc
      obtain ⟨-, rfl⟩ := hc
      exact ⟨by decide, by decide⟩
  intro i hi
  have hb : i < (w :: List.replicate (W - 2) w).length + 3 := by
    simp only [List.length_cons, List.length_replicate]
    omega
  have h := navL_noHalt w (List.replicate (W - 2) w) hU L o (by decide) (by decide)
    (List.replicate k o ++ (z :: R)) i hb
  rw [hsplit]
  exact h

/-- **`writeBack_run`**：从「格子区第一格」出发，走 `writeBackSteps W k` 步，
槽（`x w^(W-1)`，其右邻居是 `s` 和源块 `o^(k+1)`）被写上值、头落到 `z`。 -/
theorem writeBack_run (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    writeBack.run (writeBackSteps W k)
        ⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩
      = ⟨writeBack.accept,
          List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ (s :: L))))), z, R⟩ := by
  have hU : ∀ c ∈ List.replicate (W - 1) w, c ≠ s ∧ c ≠ x := by
    intro c hc
    rw [List.mem_replicate] at hc
    obtain ⟨-, rfl⟩ := hc
    exact ⟨by decide, by decide⟩
  rw [show (⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
      List.replicate k o ++ (z :: R)⟩ : Cfg (Fin 4 ⊕ Fin 10) ΓL)
      = ⟨Sum.inl (0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩ from rfl]
  have hnavL := navL_run (List.replicate (W - 1) w) hU L o (by decide) (by decide)
    (List.replicate k o ++ (z :: R))
  rw [List.reverse_replicate] at hnavL
  have hmid : (navL.seq writeValue).run ((W - 1) + 3)
      ⟨Sum.inl (0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩
      = ⟨Sum.inl (2 : Fin 4), s :: L, x,
          List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩ := by
    have hrun := TM.seq_run_inl_from navL writeValue
      (⟨(0 : Fin 4), (s :: List.replicate (W - 1) w) ++ x :: s :: L, o,
        List.replicate k o ++ (z :: R)⟩ : Cfg (Fin 4) ΓL)
      ((W - 1) + 3) (writeBack_safe W k hW L R)
    rw [List.length_replicate] at hnavL
    exact hrun.trans (by rw [hnavL])
  have hstep : (navL.seq writeValue).run 1 ⟨Sum.inl (2 : Fin 4), s :: L, x,
      List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩
      = ⟨Sum.inr (0 : Fin 10), s :: L, x,
          List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩ := by
    have hnot := TM.seq_step_accept (M := navL) (N := writeValue) (l := s :: L) (a := x)
      (r := List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R)))
    rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ_eq]
    exact hnot
  have hcopy : writeValue.run (writeValueSteps k (W - 1))
      ⟨(0 : Fin 10), s :: L, x,
        List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩
      = ⟨(8 : Fin 10),
          List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ (s :: L))))), z, R⟩ := by
    have hcongr : List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))
        = List.replicate (W - 1) w
          ++ (s :: (List.replicate (k + 1) o ++ (z :: R))) := by
      rw [List.replicate_succ]
      simp only [List.cons_append]
    rw [hcongr]
    exact writeValue_run k (W - 1) hW (s :: L) R
  have hS : (navL.seq writeValue).run (writeBackSteps W k)
      ⟨Sum.inl (0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩
      = ⟨Sum.inr (8 : Fin 10),
          List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ (s :: L))))), z, R⟩ := by
    rw [writeBackSteps, writeValueSteps,
      show (W - 1) + 3 + 1 + ((k + 1) * (2 * (W - 1) + 8) + ((W - 1) + 2 * k + 8))
        = ((W - 1) + 3) + (1 + ((k + 1) * (2 * (W - 1) + 8)
            + ((W - 1) + 2 * k + 8))) from by omega]
    rw [TM.run_add, hmid]
    rw [TM.run_add, hstep]
    rw [PvsNP.EnumLoop.seq_run_inr_any navL writeValue rfl
      ⟨(0 : Fin 10), s :: L, x,
        List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩
      ((k + 1) * (2 * (W - 1) + 8) + ((W - 1) + 2 * k + 8))]
    rw [show (k + 1) * (2 * (W - 1) + 8) + ((W - 1) + 2 * k + 8)
        = writeValueSteps k (W - 1) from rfl, hcopy]
  exact hS

/-! ## 5. 小例（`decide` 真跑） -/

-- `navL`：`W = 4`（槽 `x w w w`），`6` 步停在 `x` 上
theorem navL_ex : navL.run 6 ⟨(0 : Fin 4), [s, w, w, w, x, s], o, []⟩
    = ⟨(2 : Fin 4), [s], x, [w, w, w, s, o]⟩ := by decide

-- 值 `0`（`k = 0`, `pad = 2`）：`22` 步
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem writeValue_ex0 : writeValue.run 22 ⟨(0 : Fin 10), [], x, [w, w, s, o, z]⟩
    = ⟨(8 : Fin 10), [o, s, w, x, o], z, []⟩ := by decide

-- 值 `1`（`k = 1`, `pad = 3`）：`41` 步
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem writeValue_ex1 : writeValue.run 41 ⟨(0 : Fin 10), [], x, [w, w, w, s, o, o, z]⟩
    = ⟨(8 : Fin 10), [o, o, s, w, x, o, o], z, []⟩ := by decide

end WriteBack
end PvsNP
