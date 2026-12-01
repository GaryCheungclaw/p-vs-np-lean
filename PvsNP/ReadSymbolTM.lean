import PvsNP.InterpStepTM

/-!
# S2-N105 · 「这一步写什么符号」从参数变成从带上读出来

前置 `PvsNP/InterpStepTM.lean`（`chain5`，HEAD `3390184`）、`PvsNP/StateMoveTM.lean`
（`Qmv.back` 先例）、`PvsNP/OnTapeProgram.lean`（`fetchM` 与 §7 的不可能性论证）。

缺口：`chain5 (a' : Sym) …` 把「要写什么符号」当外部参数 ⇒ 解释器是一族
`MachineCode × Sym → TM`，不是一台 `MachineCode → TM`。本文件：§1 `readSymM`（读出进状态，
2 步精确，带子逐字不动）；§2 `readChain5`（**构造里没有 `Sym` 参数**：状态 `run a q` 里的 `a`
由第 1 步从带上读出，之后逐字模拟 `chain5 a`）；§3 接口（喂给 `chain5` 的 `a'` 恰是读出的符号）。

三条诚实边界：
1. 状态集带一个字母表槽位（`Qrc.run (a : Sym) (q : Q5 …)`），与 `Qmv.back (c : Sym)` 同理：
   `Sym` 无限、无 `Fintype`，有限状态集存不下任意符号。`|Q|` 依赖 `Sym`、**不依赖 `cfg`/`c`**；
   是否是常数——`OnTapeProgram §7` 论证了**不可能**（不是本文偷懒）。
2. 「读出」不是「搬走」：`δ` 只写回读到的符号（`readSymM_noWrite` 等）⇒ 带子逐字不变。
3. 「按读出的符号跳到对应子程序」= 状态带 `a`、每步查 `a` 索引的 δ 表（`readChain5_delta_run`）；
   子程序入口恰与 `a` 无关，真正的分叉在之后每次转移的查表里。

零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace ReadSymbolTM

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.InterpStep
open PvsNP.InterpComposite
open PvsNP.WalkTM
open PvsNP.StateMoveTM
open PvsNP.FixedStateBlock
open PvsNP.InterpStepTM

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 800000

/-! ## §1 读出机 `readSymM`（`idle → hold a → halt`，2 步精确） -/

/-- `idle`：未读；`hold a`：读到了 `a`；`halt`：停机。 -/
inductive Qrs where
  | idle
  | hold (a : Sym)
  | halt
  deriving DecidableEq, Repr

/-- **读出机**：把读头下的符号存进状态，然后停机。签名里没有符号参数。 -/
def readSymM : TM Qrs Sym where
  start := .idle
  accept := .halt
  reject := .halt
  blank := Sym.data 0
  inp b := Sym.data (if b then 1 else 0)
  δ s a :=
    match s with
    | .idle => (.hold a, a, Dir.stay)
    | .hold _ => (.halt, a, Dir.stay)
    | .halt => (.halt, a, Dir.stay)

/-- `idle` 读到 `a`：状态变 `hold a`，写回 `a`，头不动。 -/
theorem readSymM_step_idle (l r : List Sym) (a : Sym) :
    readSymM.step ⟨Qrs.idle, l, a, r⟩ = ⟨Qrs.hold a, l, a, r⟩ := by
  simp [TM.step, TM.halted, readSymM, TM.move]

/-- `hold _` 读到 `a`：进停机态，写回 `a`，头不动。 -/
theorem readSymM_step_hold (l r : List Sym) (s a : Sym) :
    readSymM.step ⟨Qrs.hold s, l, a, r⟩ = ⟨Qrs.halt, l, a, r⟩ := by
  simp [TM.step, TM.halted, readSymM, TM.move]

/-- 停机态是不动点。 -/
theorem readSymM_step_halt (l r : List Sym) (a : Sym) :
    readSymM.step ⟨Qrs.halt, l, a, r⟩ = ⟨Qrs.halt, l, a, r⟩ := by
  simp [TM.step, TM.halted, readSymM]

/-- **只读不写**：`δ` 的输出符号永远等于读到的符号（`fetch_noWrite` 的同型）。 -/
theorem readSymM_noWrite (s : Qrs) (a : Sym) : (readSymM.δ s a).2.1 = a := by
  cases s <;> rfl

/-- 恰 `1` 步：符号进状态。 -/
theorem readSymM_run_one (l r : List Sym) (a : Sym) :
    readSymM.run 1 ⟨Qrs.idle, l, a, r⟩ = ⟨Qrs.hold a, l, a, r⟩ :=
  readSymM_step_idle l r a

/-- 恰 `2` 步：读出并停机（`k = 2` 的闭式）。 -/
theorem readSymM_run_two (l r : List Sym) (a : Sym) :
    readSymM.run 2 ⟨Qrs.idle, l, a, r⟩ = ⟨Qrs.halt, l, a, r⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (M := readSymM) 1 1, readSymM_run_one]
  exact readSymM_step_hold l r a a

/-- 卡要的 `readSymM_run`：任意入口格局（状态 `idle`）恰 `2` 步后带子/头逐字不变。 -/
theorem readSymM_run (c : Cfg Qrs Sym) (h : c.state = Qrs.idle) :
    readSymM.run 2 c = ⟨Qrs.halt, c.left, c.head, c.right⟩ := by
  obtain ⟨s, l, a, r⟩ := c
  cases h
  exact readSymM_run_two l r a

/-- 单步带子不动。 -/
theorem readSymM_step_tape (c : Cfg Qrs Sym) :
    tapeOf (readSymM.step c) = tapeOf c := by
  obtain ⟨s, l, a, r⟩ := c
  cases s with
  | idle => rw [readSymM_step_idle]; rfl
  | hold s => rw [readSymM_step_hold]; rfl
  | halt => rw [readSymM_step_halt]

/-- **带子逐字不变（所有步数）**：读出不是搬走，一格没写。 -/
theorem readSymM_tape (t : ℕ) (c : Cfg Qrs Sym) :
    tapeOf (readSymM.run t c) = tapeOf c := by
  induction t generalizing c with
  | zero => rfl
  | succ n ih => rw [TM.run_succ, readSymM_step_tape]; exact ih c

/-- `2` 步里不进停机态。 -/
theorem readSymM_noHalt (l r : List Sym) (a : Sym) :
    ∀ i < 2, ¬ readSymM.halted (readSymM.run i ⟨Qrs.idle, l, a, r⟩) := by
  intro i hi
  interval_cases i
  · rintro (h | h) <;> exact Qrs.noConfusion h
  · rw [readSymM_run_one]
    rintro (h | h) <;> exact Qrs.noConfusion h

/-! ## §2 读-派发机 `readChain5`（一台机器，`a'` 槽位由读入填充）

`idle → read a → run a q → done`。签名 `(n width k' : ℕ) (d : Dir) → TM (Qrc n width) Sym`
**没有 `Sym` 参数**；`a'` 只作为状态槽位 `Qrc.run (a : Sym) (q : Q5 n width)` 出现。 -/

/-- `chain5` 的状态类型（与 `a'`、`k'`、`d` 无关）。 -/
abbrev Q5 (n width : ℕ) : Type :=
  (((((Ctrl ⊕ CarryCtrl) ⊕ Qrw n) ⊕ Qst width) ⊕ Qwk) ⊕ Qmv)

/-- 读-派发机的控制。 -/
inductive Qrc (n width : ℕ) where
  | idle : Qrc n width
  | read (a : Sym) : Qrc n width
  | run (a : Sym) (q : Q5 n width) : Qrc n width
  | done : Qrc n width
  deriving DecidableEq, Repr

/-- **读-派发机**：读出 `a` 后，在 `run a q` 相里逐字模拟 `chain5 a`。 -/
def readChain5 (n width k' : ℕ) (d : Dir) : TM (Qrc n width) Sym where
  start := .idle
  accept := .done
  reject := .done
  blank := (chain5 (Sym.data 0) n width k' d).blank
  inp := (chain5 (Sym.data 0) n width k' d).inp
  δ s a :=
    match s with
    | .idle => (.read a, a, Dir.stay)
    | .read s => (.run s (chain5 s n width k' d).start, a, Dir.stay)
    | .run s q =>
        if q = (chain5 s n width k' d).accept ∨ q = (chain5 s n width k' d).reject then
          (.done, a, Dir.stay)
        else
          let t := (chain5 s n width k' d).δ q a
          (.run s t.1, t.2.1, t.2.2)
    | .done => (.done, a, Dir.stay)

/-- `run a q` 相的 δ = `chain5 a` 的 δ，外加停机判定（后面的 `_of` 给它消掉）。 -/
theorem readChain5_delta_run (n width k' : ℕ) (d : Dir) (s : Sym) (q : Q5 n width) (a : Sym) :
    (readChain5 n width k' d).δ (Qrc.run s q) a
      = (if q = (chain5 s n width k' d).accept ∨ q = (chain5 s n width k' d).reject then
          (Qrc.done, a, Dir.stay)
        else
          (Qrc.run s ((chain5 s n width k' d).δ q a).1,
            ((chain5 s n width k' d).δ q a).2.1, ((chain5 s n width k' d).δ q a).2.2)) := rfl

/-- 未停机时 `run a q` 相就是 `chain5 a` 的 δ（**按 `a` 索引的那张表**）。 -/
theorem readChain5_delta_run_of (n width k' : ℕ) (d : Dir) (s : Sym) (q : Q5 n width)
    (a : Sym) (h1 : q ≠ (chain5 s n width k' d).accept) (h2 : q ≠ (chain5 s n width k' d).reject) :
    (readChain5 n width k' d).δ (Qrc.run s q) a
      = (Qrc.run s ((chain5 s n width k' d).δ q a).1,
          ((chain5 s n width k' d).δ q a).2.1, ((chain5 s n width k' d).δ q a).2.2) := by
  rw [readChain5_delta_run, if_neg]
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- `chain5` 的接受态 = `Sum.inr Qmv.fin`，与 `a'` 等一切无关（接口骨架）。 -/
theorem chain5_accept (n width k' : ℕ) (d : Dir) (s : Sym) :
    (chain5 s n width k' d).accept = Sum.inr Qmv.fin := rfl

/-- `readChain5` 的停机 ⇔ 状态是 `done`。 -/
theorem readChain5_halted_iff (n width k' : ℕ) (d : Dir) (c : Cfg (Qrc n width) Sym) :
    (readChain5 n width k' d).halted c ↔ c.state = Qrc.done := by
  obtain ⟨s, l, a, r⟩ := c
  cases s <;> simp [TM.halted, readChain5]

/-- 把子程序 `chain5 a` 的格局包进 `run a ·`。 -/
def cfgMap (n width : ℕ) (a : Sym) (c : Cfg (Q5 n width) Sym) : Cfg (Qrc n width) Sym :=
  ⟨Qrc.run a c.state, c.left, c.head, c.right⟩

/-- 头移动与 `cfgMap` 可交换。 -/
theorem move_cfgMap (n width k' : ℕ) (d : Dir) (a : Sym) (q : Q5 n width)
    (l r : List Sym) (hd : Sym) (dir : Dir) :
    TM.move (M := readChain5 n width k' d) (Qrc.run a q) l hd r dir
      = cfgMap n width a (TM.move (M := chain5 a n width k' d) q l hd r dir) := by
  cases dir <;> cases l <;> cases r <;> rfl

/-! ### §2a 前三步与链相 -/

theorem readChain5_step_idle (n width k' : ℕ) (d : Dir) (l r : List Sym) (a : Sym) :
    (readChain5 n width k' d).step ⟨Qrc.idle, l, a, r⟩ = ⟨Qrc.read a, l, a, r⟩ := by
  simp [TM.step, TM.halted, readChain5, TM.move]

theorem readChain5_step_read (n width k' : ℕ) (d : Dir) (l r : List Sym) (s a : Sym) :
    (readChain5 n width k' d).step ⟨Qrc.read s, l, a, r⟩
      = ⟨Qrc.run s (chain5 s n width k' d).start, l, a, r⟩ := by
  simp [TM.step, TM.halted, readChain5, TM.move]

/-- **第 1 步：读出**——状态里就是入口头下的符号，带子逐字不动。 -/
theorem readChain5_reads (n width k' : ℕ) (d : Dir) (l r : List Sym) (a : Sym) :
    (readChain5 n width k' d).run 1 ⟨Qrc.idle, l, a, r⟩ = ⟨Qrc.read a, l, a, r⟩ :=
  readChain5_step_idle n width k' d l r a

/-- **第 2 步：派发**——跳进 `chain5 a` 的入口；被喂的 `a'` 恰是上一步读出的符号。 -/
theorem readChain5_run_two (n width k' : ℕ) (d : Dir) (l r : List Sym) (a : Sym) :
    (readChain5 n width k' d).run 2 ⟨Qrc.idle, l, a, r⟩
      = ⟨Qrc.run a (chain5 a n width k' d).start, l, a, r⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (M := readChain5 n width k' d) 1 1,
    readChain5_reads]
  exact readChain5_step_read n width k' d l r a a

/-- **单步模拟**：`chain5 a` 在 `q` 上没停 ⇒ `readChain5` 的单步 = 把 `chain5 a` 的单步包进 `run a ·`。 -/
theorem readChain5_step_run (n width k' : ℕ) (d : Dir) (l r : List Sym) (s : Sym)
    (q : Q5 n width) (a : Sym)
    (h : ¬ (chain5 s n width k' d).halted ⟨q, l, a, r⟩) :
    (readChain5 n width k' d).step ⟨Qrc.run s q, l, a, r⟩
      = cfgMap n width s ((chain5 s n width k' d).step ⟨q, l, a, r⟩) := by
  have hne : ¬ (readChain5 n width k' d).halted ⟨Qrc.run s q, l, a, r⟩ := by
    rintro (hh | hh) <;> cases hh
  have h1 : q ≠ (chain5 s n width k' d).accept := fun hq => h (Or.inl hq)
  have h2 : q ≠ (chain5 s n width k' d).reject := fun hq => h (Or.inr hq)
  rw [TM.step, if_neg hne, readChain5_delta_run_of n width k' d s q a h1 h2]
  rw [TM.step, if_neg h]
  dsimp only
  have hm := move_cfgMap n width k' d s ((chain5 s n width k' d).δ q a).1 l r
    ((chain5 s n width k' d).δ q a).2.1 ((chain5 s n width k' d).δ q a).2.2
  simpa using hm

/-- **`t` 步模拟**（前提：`chain5 a` 在这 `t` 步里不停）。 -/
theorem readChain5_run_run (n width k' : ℕ) (d : Dir) (s : Sym) (q : Q5 n width)
    (l r : List Sym) (a : Sym) (t : ℕ)
    (h : ∀ i < t, ¬ (chain5 s n width k' d).halted
      ((chain5 s n width k' d).run i ⟨q, l, a, r⟩)) :
    (readChain5 n width k' d).run t ⟨Qrc.run s q, l, a, r⟩
      = cfgMap n width s ((chain5 s n width k' d).run t ⟨q, l, a, r⟩) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [TM.run_succ, TM.run_succ, ih (fun i hi => h i (by omega))]
      set e := (chain5 s n width k' d).run t ⟨q, l, a, r⟩ with he
      have hstep := readChain5_step_run n width k' d e.left e.right s e.state e.head (by
        rw [he]; exact h t (by omega))
      simpa [cfgMap] using hstep

/-! ### §2b 相位、精确步数、不停机 -/

/-- 跑 `2 + j` 步后在子程序第 `j` 步的状态上（`j ≤ T`，链未停）。 -/
theorem readChain5_state_phase (n width k' : ℕ) (d : Dir) (l r : List Sym) (a : Sym)
    (T : ℕ)
    (h : ∀ i < T, ¬ (chain5 a n width k' d).halted
      ((chain5 a n width k' d).run i ⟨(chain5 a n width k' d).start, l, a, r⟩))
    (j : ℕ) (hj : j ≤ T) :
    ((readChain5 n width k' d).run (2 + j) ⟨Qrc.idle, l, a, r⟩).state
      = Qrc.run a ((chain5 a n width k' d).run j
          ⟨(chain5 a n width k' d).start, l, a, r⟩).state := by
  rw [TM.run_add (M := readChain5 n width k' d) 2 j, readChain5_run_two,
    readChain5_run_run n width k' d a (chain5 a n width k' d).start l r a j
      (fun i hi => h i (by omega))]
  rfl

/-- `2 + t` 步后带子 = 子程序跑 `t` 步后的带子（读出/派发不改带子）。 -/
theorem readChain5_tape_phase (n width k' : ℕ) (d : Dir) (l r : List Sym) (a : Sym)
    (T : ℕ)
    (h : ∀ i < T, ¬ (chain5 a n width k' d).halted
      ((chain5 a n width k' d).run i ⟨(chain5 a n width k' d).start, l, a, r⟩))
    (t : ℕ) (ht : t ≤ T) :
    tapeOf ((readChain5 n width k' d).run (2 + t) ⟨Qrc.idle, l, a, r⟩)
      = tapeOf ((chain5 a n width k' d).run t
          ⟨(chain5 a n width k' d).start, l, a, r⟩) := by
  rw [TM.run_add (M := readChain5 n width k' d) 2 t, readChain5_run_two,
    readChain5_run_run n width k' d a (chain5 a n width k' d).start l r a t
      (fun i hi => h i (by omega))]
  rfl

/-- **主定理**：`chain5 a` 在 `T` 步里不停、第 `T` 步到接受态 ⇒ `readChain5` 恰
`2 + T + 1` 步到 `done`，带子 = `chain5 a` 的出口带子。这里的 `a` 不是参数，是入口头下的符号。 -/
theorem readChain5_run (n width k' : ℕ) (d : Dir) (l r : List Sym) (a : Sym) (T : ℕ)
    (h : ∀ i < T, ¬ (chain5 a n width k' d).halted
      ((chain5 a n width k' d).run i ⟨(chain5 a n width k' d).start, l, a, r⟩))
    (hacc : ((chain5 a n width k' d).run T
        ⟨(chain5 a n width k' d).start, l, a, r⟩).state = (chain5 a n width k' d).accept) :
    (readChain5 n width k' d).run (2 + T + 1) ⟨Qrc.idle, l, a, r⟩
      = ⟨Qrc.done, ((chain5 a n width k' d).run T
            ⟨(chain5 a n width k' d).start, l, a, r⟩).left,
          ((chain5 a n width k' d).run T ⟨(chain5 a n width k' d).start, l, a, r⟩).head,
          ((chain5 a n width k' d).run T
            ⟨(chain5 a n width k' d).start, l, a, r⟩).right⟩ := by
  set cT := (chain5 a n width k' d).run T ⟨(chain5 a n width k' d).start, l, a, r⟩ with hcT
  have hstep : (readChain5 n width k' d).step (cfgMap n width a cT)
      = ⟨Qrc.done, cT.left, cT.head, cT.right⟩ := by
    have hn : ¬ (readChain5 n width k' d).halted
        ⟨Qrc.run a cT.state, cT.left, cT.head, cT.right⟩ := by
      rintro (hh | hh) <;> cases hh
    have hδ : (readChain5 n width k' d).δ (Qrc.run a cT.state) cT.head
        = (Qrc.done, cT.head, Dir.stay) := by
      rw [readChain5_delta_run, if_pos (Or.inl (by rw [hcT]; exact hacc))]
    rw [show cfgMap n width a cT = ⟨Qrc.run a cT.state, cT.left, cT.head, cT.right⟩ from rfl,
      TM.step, if_neg hn, hδ]
    rfl
  rw [show 2 + T + 1 = 2 + (T + 1) from by omega,
    TM.run_add (M := readChain5 n width k' d) 2 (T + 1),
    readChain5_run_two n width k' d l r a, TM.run_succ,
    readChain5_run_run n width k' d a (chain5 a n width k' d).start l r a T h]
  simpa [cfgMap, hcT] using hstep

/-- **中途不停机**：`2 + T + 1` 步里只最后一步到 `done`。 -/
theorem readChain5_noHalt (n width k' : ℕ) (d : Dir) (l r : List Sym) (a : Sym) (T : ℕ)
    (h : ∀ i < T, ¬ (chain5 a n width k' d).halted
      ((chain5 a n width k' d).run i ⟨(chain5 a n width k' d).start, l, a, r⟩)) :
    ∀ i < 2 + T + 1, ¬ (readChain5 n width k' d).halted
      ((readChain5 n width k' d).run i ⟨Qrc.idle, l, a, r⟩) := by
  intro i hi
  rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · interval_cases i
    · rintro (hh | hh) <;> cases hh
    · rw [readChain5_reads]
      rintro (hh | hh) <;> cases hh
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 + j := ⟨i - 2, by omega⟩
    have hj : j ≤ T := by omega
    rw [readChain5_halted_iff, readChain5_state_phase n width k' d l r a T h j hj]
    exact fun hh => by cases hh

/-! ## §3 接口：喂给 `chain5` 的 `a'` 恰是读出的符号（`chain5` 签名没动，`4L+2w+20 → +23` 只多 3 步） -/

theorem readChain5_steps (L width : ℕ) :
    2 + (4 * L + 2 * width + 20) + 1 = 4 * L + 2 * width + 23 := by omega

/-- **接口定理（右移）**：`chain5` 的入口喂给 `readChain5`，`4|left| + 2·width + 23` 步后
到 `done`，出口带子与 `chain5` 的出口**逐字相同**。这里的 `a' = Sym.data cfg.head` 是
第 1 步从带上读出的符号——`readChain5` 的构造里没有 `a'`、`cfg`、`MachineCode`。 -/
theorem readChain5_run_right (c : MachineCode) (cfg : SimCfg) (width k' : ℕ) (w : Sym)
    (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS') (r1 : ℕ) (rs : List ℕ)
    (hr : cfg.right = r1 :: rs) :
    (readChain5 (cfg.left.length + width + 2) width k' Dir.right).run
        (4 * cfg.left.length + 2 * width + 23)
        ⟨Qrc.idle, Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
          :: (stateBlock width cfg.state).reverse, Sym.data cfg.head, cfg.right.map Sym.data⟩
      = ⟨Qrc.done, Sym.data cfg.head
            :: (stateBlock width k' ++ Sym.sep :: (cfg.left.map Sym.data)).reverse,
          Sym.mark, cfg.right.map Sym.data⟩ := by
  have hstart : (chain5 (Sym.data cfg.head) (cfg.left.length + width + 2) width k' Dir.right).start
      = (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft))))
          : Q5 (cfg.left.length + width + 2) width) := rfl
  have hmain := readChain5_run (cfg.left.length + width + 2) width k' Dir.right
    (Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse)
    (cfg.right.map Sym.data) (Sym.data cfg.head)
    (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1
      + (cfg.left.length + 2) + 1 + 4)
    (fun i hi => by
      simpa [hstart] using chain5_noHalt_right c cfg (Sym.data cfg.head) width k' w BS' hBS i hi)
    (by
      rw [hstart, chain5_run_right c cfg (Sym.data cfg.head) width k' w BS' hBS r1 rs hr]
      exact (chain5_accept (cfg.left.length + width + 2) width k' Dir.right (Sym.data cfg.head)).symm)
  rw [show 2 + (2 * cfg.left.length + 8 + 1 + (cfg.left.length + width + 2) + 1 + width + 1
      + (cfg.left.length + 2) + 1 + 4) + 1
      = 4 * cfg.left.length + 2 * width + 23 by omega] at hmain
  rw [hstart, chain5_run_right c cfg (Sym.data cfg.head) width k' w BS' hBS r1 rs hr] at hmain
  exact hmain

/-! ## §4 自检（非空前提的实例 + 公理账单） -/

-- 具体数字：`|left| = 3, width = 2 ⇒ 4·3 + 2·2 + 20 = 36`（`chain5_steps`），
-- 加 2（读+派发）+ 1（进 done）⇒ 39
example : 2 + (4 * 3 + 2 * 2 + 20) + 1 = 39 := by norm_num

-- `readSymM` 的 k 闭式（k = 2）
example : readSymM.run 2 ⟨Qrs.idle, [Sym.mark], Sym.data 5, [Sym.data 6]⟩
    = ⟨Qrs.halt, [Sym.mark], Sym.data 5, [Sym.data 6]⟩ :=
  readSymM_run_two [Sym.mark] [Sym.data 6] (Sym.data 5)

#print axioms readSymM_noWrite
#print axioms readSymM_run
#print axioms readSymM_tape
#print axioms readSymM_noHalt
#print axioms readChain5_halted_iff
#print axioms readChain5_step_run
#print axioms readChain5_run_run
#print axioms readChain5_run
#print axioms readChain5_noHalt
#print axioms readChain5_run_right

end ReadSymbolTM
end PvsNP
