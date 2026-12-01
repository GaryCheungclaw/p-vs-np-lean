import PvsNP.FixedStateBlock
import PvsNP.Seq

/-!
# S2-N94 · 把「读相位」和「搬符号」拼成**一台**机器（`TM.seq` 链）

前置：
* `InterpStep.interpBase : TM Ctrl Sym`（4 状态读机，`interpStep_read_exact` / `interpStep_roundtrip`）
* `FixedStateBlock.carryM : TM CarryCtrl Sym`（搬符号，`carrySymbol_run`）
* `Seq.TM.seq` / `seq_step_inl` / `seq_step_inr` / `seq_step_accept`（顺序复合）

## 本文件交什么

`interpAll a' : TM (Ctrl ⊕ CarryCtrl) Sym` —— **一台**机器（一个状态集、一条带、一个 `δ`），
吃「布局好的带子」（`InterpStep.startCfg`），先跑读相位（`|left|+3` 步到 `sep`），
再折回标记（`|left|+2` 步），交接给搬符号相位（1 步），把 `a'` 写到读头那格（2 步）。
总步数 `2|left| + 8`，全程空间一格不涨。

`interpAll_run` 给出**精确**出口（不是界）：带子上那一格已经是 `a'`，状态块与磁带区其余
逐字不动。

## 诚实交代（卡里 §5 要的）

1. **真的是「一台」机器**：`TM.seq` 造的是 `TM (Ctrl ⊕ CarryCtrl) Sym`，`δ` 在一次调用里
   按状态分派 `inl`/`inr`；`run` 是这台机器自己的 `run`。不是「两台机器代价相加」。
2. **还剩两段没拼**：`setStateM`（在 `Sym` 布局里**没有**现成机器，`setState_local` 只是
   数据层算术）和 `moveM`（`TapeLayout.step_local` 同样是数据层）。所以出口是「写好的带子」，
   不等于 `layoutFixed (c.simStep cfg)`——差一次状态块改写 + 一次头移动。
3. **`a'` 是参数**：`carryM` 把「要写的符号」放在**控制里**（`CarryCtrl.scan a'`），
   所以是一族机器 `interpAll ·`，索引集是固定的 `Sym`。真正的「只此一台」还要一个
   「从带上读出 `a'`」的取符号机（等价于码块在带上——本布局里**程序根本不在带上**：
   `startCfg` 里没有 `c`，`interpCtrl` 忽略 `c` 也是同一件事）。这是卡点。

零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace InterpComposite

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.InterpStep
open PvsNP.FixedStateBlock

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## §1 两台机器：字母表都是 `Sym`、`blank` 都是 `Sym.data 0` ⇒ `TM.seq` 直接可用 -/

/-- 搬符号机的一个变体：只把 `start` 换到「带着符号 `a'`」，`δ` 与 `carryM` 逐字相同。
（`Γ` 固定 ⇒ 状态集 `CarryCtrl` 与 `a'` 无关；一族机器的索引集就是字母表 `Sym`。） -/
def carryAt (a' : Sym) : TM CarryCtrl Sym := { carryM with start := CarryCtrl.scan a' }

/-- **一台**复合机：读相位 ▸ 搬符号（同一条带，`δ` 按 `inl`/`inr` 分派）。 -/
def interpAll (a' : Sym) : TM (Ctrl ⊕ CarryCtrl) Sym := interpBase.seq (carryAt a')

/-- 把「读机的一台带子」包成复合机的起始格局（状态进 `inl`）。 -/
def inlCfg (c : Cfg Ctrl Sym) : Cfg (Ctrl ⊕ CarryCtrl) Sym :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 两台的 `blank` 相同（`TM.seq` 的 `hbl` 前提）。 -/
theorem carryAt_blank (a' : Sym) : (carryAt a').blank = interpBase.blank := rfl

/-- `carryAt a'` 的单步与 `carryM` 一样（只有 `start` 不同，而 `step` 不看 `start`）。 -/
theorem carryAt_step (a' : Sym) (c : Cfg CarryCtrl Sym) :
    (carryAt a').step c = carryM.step c := rfl

/-! ## §2 复合机的单步（带上 `inl` 的那半边就是读机的一步） -/

/-- 读机状态 ≠ `ready` 时，复合机一步 = 读机一步（状态包 `inl`）。 -/
theorem comp_step_inl (a' : Sym) (q : Ctrl) (hq : q ≠ Ctrl.ready)
    (l : List Sym) (x : Sym) (r : List Sym) :
    (interpAll a').step ⟨Sum.inl q, l, x, r⟩ =
      ⟨Sum.inl (interpBase.step ⟨q, l, x, r⟩).state, (interpBase.step ⟨q, l, x, r⟩).left,
        (interpBase.step ⟨q, l, x, r⟩).head, (interpBase.step ⟨q, l, x, r⟩).right⟩ :=
  TM.seq_step_inl interpBase (carryAt a') hq hq l x r

theorem comp_step_toLeft_cons (a' : Sym) (l : List Sym) (x b : Sym) (r : List Sym)
    (hx : x ≠ Sym.sep) :
    (interpAll a').step ⟨Sum.inl Ctrl.toLeft, b :: l, x, r⟩
      = ⟨Sum.inl Ctrl.toLeft, l, b, x :: r⟩ := by
  rw [comp_step_inl a' Ctrl.toLeft (by decide) (b :: l) x r, toLeft_step_cons l x b r hx]

theorem comp_step_toLeft_sep (a' : Sym) (l : List Sym) (r : List Sym) :
    (interpAll a').step ⟨Sum.inl Ctrl.toLeft, l, Sym.sep, r⟩
      = ⟨Sum.inl Ctrl.turn, l, Sym.sep, r⟩ := by
  rw [comp_step_inl a' Ctrl.toLeft (by decide) l Sym.sep r, toLeft_step_sep l r]

theorem comp_step_turn_cons (a' : Sym) (l : List Sym) (x b : Sym) (r : List Sym) :
    (interpAll a').step ⟨Sum.inl Ctrl.turn, l, x, b :: r⟩
      = ⟨Sum.inl Ctrl.toMark, x :: l, b, r⟩ := by
  rw [comp_step_inl a' Ctrl.turn (by decide) l x (b :: r), turn_step_cons l x b r]

theorem comp_step_toMark_cons (a' : Sym) (l : List Sym) (x b : Sym) (r : List Sym)
    (hx : x ≠ Sym.mark) :
    (interpAll a').step ⟨Sum.inl Ctrl.toMark, l, x, b :: r⟩
      = ⟨Sum.inl Ctrl.toMark, x :: l, b, r⟩ := by
  rw [comp_step_inl a' Ctrl.toMark (by decide) l x (b :: r), toMark_step_cons l x b r hx]

theorem comp_step_toMark_mark (a' : Sym) (l : List Sym) (r : List Sym) :
    (interpAll a').step ⟨Sum.inl Ctrl.toMark, l, Sym.mark, r⟩
      = ⟨Sum.inl Ctrl.ready, l, Sym.mark, r⟩ := by
  rw [comp_step_inl a' Ctrl.toMark (by decide) l Sym.mark r, toMark_step_mark l r]

/-- `run (k+1)` 先走一步（`run` 的定义就是剥前面）。 -/
theorem comp_run_succ (a' : Sym) (k : ℕ) (c : Cfg (Ctrl ⊕ CarryCtrl) Sym) :
    (interpAll a').run (k + 1) c = (interpAll a').run k ((interpAll a').step c) := rfl

/-- `run 1` 就是走一步。 -/
theorem comp_run_one (a' : Sym) (c : Cfg (Ctrl ⊕ CarryCtrl) Sym) :
    (interpAll a').run 1 c = (interpAll a').step c := rfl

/-- `run 2` 就是走两步（`run` 的定义直接给出）。 -/
theorem comp_run_two (a' : Sym) (c : Cfg (Ctrl ⊕ CarryCtrl) Sym) :
    (interpAll a').run 2 c = (interpAll a').step ((interpAll a').step c) := rfl

/-! ## §3 复合机的读相位（同 `InterpStep.scanL` / `scanR` / `scanR_turn`，但在复合机上）

这几条是**精确**的 `run` 等式：不需要「不停机」前提 —— 每一步都用 `comp_step_*` 直接落地。 -/

/-- 左扫到 `sep`：`|bs| + 2` 步，带子一格不动。 -/
theorem comp_scanL (a' : Sym) (bs : List Sym) (b : Sym) (tail r : List Sym)
    (hb : b ≠ Sym.sep) (hbs : ∀ x ∈ bs, x ≠ Sym.sep) :
    (interpAll a').run (bs.length + 2) ⟨Sum.inl Ctrl.toLeft, bs ++ Sym.sep :: tail, b, r⟩
      = ⟨Sum.inl Ctrl.turn, tail, Sym.sep, bs.reverse ++ b :: r⟩ := by
  induction bs generalizing b r with
  | nil =>
      have h1 : (interpAll a').step ⟨Sum.inl Ctrl.toLeft, Sym.sep :: tail, b, r⟩
          = ⟨Sum.inl Ctrl.toLeft, tail, Sym.sep, b :: r⟩ :=
        comp_step_toLeft_cons a' tail b Sym.sep r hb
      have h2 : (interpAll a').step ⟨Sum.inl Ctrl.toLeft, tail, Sym.sep, b :: r⟩
          = ⟨Sum.inl Ctrl.turn, tail, Sym.sep, b :: r⟩ := comp_step_toLeft_sep a' tail (b :: r)
      show (interpAll a').run 2 ⟨Sum.inl Ctrl.toLeft, Sym.sep :: tail, b, r⟩ = _
      rw [comp_run_two, h1, h2]
      simp
  | cons b' bs' ih =>
      have hb' : b' ≠ Sym.sep := hbs b' (by simp)
      have hbs' : ∀ x ∈ bs', x ≠ Sym.sep := fun x hx => hbs x (by simp [hx])
      have hstep : (interpAll a').step ⟨Sum.inl Ctrl.toLeft, b' :: bs' ++ Sym.sep :: tail, b, r⟩
          = ⟨Sum.inl Ctrl.toLeft, bs' ++ Sym.sep :: tail, b', b :: r⟩ :=
        comp_step_toLeft_cons a' (bs' ++ Sym.sep :: tail) b b' r hb
      have hsplit : (interpAll a').run ((b' :: bs').length + 2)
            ⟨Sum.inl Ctrl.toLeft, b' :: bs' ++ Sym.sep :: tail, b, r⟩
          = (interpAll a').run ((b' :: bs').length + 1)
            ((interpAll a').step ⟨Sum.inl Ctrl.toLeft, b' :: bs' ++ Sym.sep :: tail, b, r⟩) :=
        comp_run_succ a' ((b' :: bs').length + 1) _
      rw [hsplit, hstep]
      have hIH := ih b' (b :: r) hb' hbs'
      simpa [List.reverse_cons, List.append_assoc] using hIH

/-- 右扫到 `mark`（从 `.toMark` 出发，头下的符号 ≠ `mark`）：`|bs| + 2` 步。 -/
theorem comp_scanR (a' : Sym) (l : List Sym) (b : Sym) (bs : List Sym) (tail : List Sym)
    (hb : b ≠ Sym.mark) (hbs : ∀ x ∈ bs, x ≠ Sym.mark) :
    (interpAll a').run (bs.length + 2) ⟨Sum.inl Ctrl.toMark, l, b, bs ++ Sym.mark :: tail⟩
      = ⟨Sum.inl Ctrl.ready, bs.reverse ++ b :: l, Sym.mark, tail⟩ := by
  induction bs generalizing l b with
  | nil =>
      have h1 : (interpAll a').step ⟨Sum.inl Ctrl.toMark, l, b, Sym.mark :: tail⟩
          = ⟨Sum.inl Ctrl.toMark, b :: l, Sym.mark, tail⟩ :=
        comp_step_toMark_cons a' l b Sym.mark tail hb
      have h2 : (interpAll a').step ⟨Sum.inl Ctrl.toMark, b :: l, Sym.mark, tail⟩
          = ⟨Sum.inl Ctrl.ready, b :: l, Sym.mark, tail⟩ := comp_step_toMark_mark a' (b :: l) tail
      show (interpAll a').run 2 ⟨Sum.inl Ctrl.toMark, l, b, Sym.mark :: tail⟩ = _
      rw [comp_run_two, h1, h2]
      simp
  | cons b' bs' ih =>
      have hb' : b' ≠ Sym.mark := hbs b' (by simp)
      have hbs' : ∀ x ∈ bs', x ≠ Sym.mark := fun x hx => hbs x (by simp [hx])
      have hstep : (interpAll a').step ⟨Sum.inl Ctrl.toMark, l, b, b' :: bs' ++ Sym.mark :: tail⟩
          = ⟨Sum.inl Ctrl.toMark, b :: l, b', bs' ++ Sym.mark :: tail⟩ :=
        comp_step_toMark_cons a' l b b' (bs' ++ Sym.mark :: tail) hb
      have hsplit : (interpAll a').run ((b' :: bs').length + 2)
            ⟨Sum.inl Ctrl.toMark, l, b, b' :: bs' ++ Sym.mark :: tail⟩
          = (interpAll a').run ((b' :: bs').length + 1)
            ((interpAll a').step ⟨Sum.inl Ctrl.toMark, l, b, b' :: bs' ++ Sym.mark :: tail⟩) :=
        comp_run_succ a' ((b' :: bs').length + 1) _
      rw [hsplit, hstep]
      have hIH := ih (b :: l) b' hb' hbs'
      simpa [List.reverse_cons, List.append_assoc] using hIH

/-- 从 `.turn`（头在 `sep`）向右扫到 `mark`：`|bs| + 2` 步。 -/
theorem comp_scanR_turn (a' : Sym) (l : List Sym) (bs : List Sym) (tail : List Sym)
    (hbs : ∀ x ∈ bs, x ≠ Sym.mark) :
    (interpAll a').run (bs.length + 2) ⟨Sum.inl Ctrl.turn, l, Sym.sep, bs ++ Sym.mark :: tail⟩
      = ⟨Sum.inl Ctrl.ready, bs.reverse ++ Sym.sep :: l, Sym.mark, tail⟩ := by
  cases bs with
  | nil =>
      have h1 : (interpAll a').step ⟨Sum.inl Ctrl.turn, l, Sym.sep, Sym.mark :: tail⟩
          = ⟨Sum.inl Ctrl.toMark, Sym.sep :: l, Sym.mark, tail⟩ :=
        comp_step_turn_cons a' l Sym.sep Sym.mark tail
      have h2 : (interpAll a').step ⟨Sum.inl Ctrl.toMark, Sym.sep :: l, Sym.mark, tail⟩
          = ⟨Sum.inl Ctrl.ready, Sym.sep :: l, Sym.mark, tail⟩ :=
        comp_step_toMark_mark a' (Sym.sep :: l) tail
      show (interpAll a').run 2 ⟨Sum.inl Ctrl.turn, l, Sym.sep, Sym.mark :: tail⟩ = _
      rw [comp_run_two, h1, h2]
      simp
  | cons b bs' =>
      have hb : b ≠ Sym.mark := hbs b (by simp)
      have hbs' : ∀ x ∈ bs', x ≠ Sym.mark := fun x hx => hbs x (by simp [hx])
      have hstep : (interpAll a').step ⟨Sum.inl Ctrl.turn, l, Sym.sep, b :: bs' ++ Sym.mark :: tail⟩
          = ⟨Sum.inl Ctrl.toMark, Sym.sep :: l, b, bs' ++ Sym.mark :: tail⟩ :=
        comp_step_turn_cons a' l Sym.sep b (bs' ++ Sym.mark :: tail)
      have hsplit : (interpAll a').run ((b :: bs').length + 2)
            ⟨Sum.inl Ctrl.turn, l, Sym.sep, b :: bs' ++ Sym.mark :: tail⟩
          = (interpAll a').run ((b :: bs').length + 1)
            ((interpAll a').step ⟨Sum.inl Ctrl.turn, l, Sym.sep, b :: bs' ++ Sym.mark :: tail⟩) :=
        comp_run_succ a' ((b :: bs').length + 1) _
      rw [hsplit, hstep]
      have hIH := comp_scanR a' (Sym.sep :: l) b bs' tail hb hbs'
      simpa [List.reverse_cons, List.append_assoc] using hIH

/-- **读相位（往返）在复合机上**：`2|left| + 5` 步，停在 `mark` 上，状态 `inl ready`。 -/
theorem comp_roundtrip (a' : Sym) (cfg : SimCfg) :
    (interpAll a').run (2 * cfg.left.length + 5) (inlCfg (startCfg cfg))
      = ⟨Sum.inl Ctrl.ready,
          (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
          Sym.mark, Sym.data cfg.head :: cfg.right.map Sym.data⟩ := by
  have hbs : ∀ x ∈ Sym.mark :: (cfg.left.map Sym.data).reverse, x ≠ Sym.sep := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mark_ne_sep
    · exact map_data_ne_sep cfg.left x (List.mem_reverse.mp hx)
  have h1 := comp_scanL a' (Sym.mark :: (cfg.left.map Sym.data).reverse) (Sym.data cfg.head)
      (List.replicate cfg.state Sym.tick) (cfg.right.map Sym.data) (data_ne_sep cfg.head) hbs
  rw [show (Sym.mark :: (cfg.left.map Sym.data).reverse).length + 2 = cfg.left.length + 3 from by
        simp] at h1
  have h2 := comp_scanR_turn a' (List.replicate cfg.state Sym.tick) (cfg.left.map Sym.data)
      (Sym.data cfg.head :: cfg.right.map Sym.data) (map_data_ne_mark cfg.left)
  rw [show (cfg.left.map Sym.data).length + 2 = cfg.left.length + 2 from by simp] at h2
  rw [show 2 * cfg.left.length + 5 = (cfg.left.length + 3) + (cfg.left.length + 2) from by omega,
    TM.run_add (M := interpAll a') (m := cfg.left.length + 3) (n := cfg.left.length + 2),
    show inlCfg (startCfg cfg) = ⟨Sum.inl Ctrl.toLeft,
        Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
        Sym.data cfg.head, cfg.right.map Sym.data⟩ from rfl, h1]
  rw [show (Sym.mark :: (cfg.left.map Sym.data).reverse).reverse
        = cfg.left.map Sym.data ++ [Sym.mark] from by simp]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact h2

/-! ## §4 交接 + 搬符号相位（复合机的 `inr` 半边） -/

/-- 交接：`inl ready` 一步交给搬符号相位的起始态（同一条带）。 -/
theorem comp_handover (a' : Sym) (l : List Sym) (r : List Sym) :
    (interpAll a').step ⟨Sum.inl Ctrl.ready, l, Sym.mark, r⟩
      = ⟨Sum.inr (CarryCtrl.scan a'), l, Sym.mark, r⟩ :=
  TM.seq_step_accept interpBase (carryAt a') l Sym.mark r

/-- 搬符号相位一步：头下是 `mark` ⇒ 切到 `.toCell` 并右移到读头那格。 -/
theorem comp_step_scan_mark (a' : Sym) (l : List Sym) (b : Sym) (r : List Sym) :
    (interpAll a').step ⟨Sum.inr (CarryCtrl.scan a'), l, Sym.mark, b :: r⟩
      = ⟨Sum.inr (CarryCtrl.toCell a'), Sym.mark :: l, b, r⟩ := by
  show (interpBase.seq (carryAt a')).step ⟨Sum.inr (CarryCtrl.scan a'), l, Sym.mark, b :: r⟩ = _
  rw [TM.seq_step_inr interpBase (carryAt a') (fun h => by cases h)
    (fun h => by cases h) (carryAt_blank a') l Sym.mark (b :: r),
    carryAt_step, step_scan_mark]

/-- 搬符号相位第二步：把 `a'` 写到读头那格，停机。 -/
theorem comp_step_toCell (a' : Sym) (l : List Sym) (b : Sym) (r : List Sym) :
    (interpAll a').step ⟨Sum.inr (CarryCtrl.toCell a'), l, b, r⟩
      = ⟨Sum.inr CarryCtrl.done, l, a', r⟩ := by
  show (interpBase.seq (carryAt a')).step ⟨Sum.inr (CarryCtrl.toCell a'), l, b, r⟩ = _
  rw [TM.seq_step_inr interpBase (carryAt a') (fun h => by cases h)
    (fun h => by cases h) (carryAt_blank a') l b r,
    carryAt_step, step_toCell]

/-- **搬符号相位**：`2` 步把 `a'` 写到读头那格（`|left|` 项在这里是 `0`，因为 `mark` 已在头下）。 -/
theorem comp_carry (a' : Sym) (l : List Sym) (b : Sym) (r : List Sym) :
    (interpAll a').run 2 ⟨Sum.inr (CarryCtrl.scan a'), l, Sym.mark, b :: r⟩
      = ⟨Sum.inr CarryCtrl.done, Sym.mark :: l, a', r⟩ := by
  show (interpAll a').step ((interpAll a').step ⟨Sum.inr (CarryCtrl.scan a'), l, Sym.mark,
    b :: r⟩) = _
  rw [comp_step_scan_mark a' l b r, comp_step_toCell a' (Sym.mark :: l) b r]

/-! ## §5 承重：`interpAll` 跑 `2|left| + 8` 步的**精确**出口 -/

/-- **承重定理**：这台机器（`interpAll a'`）从布局好的带子出发，`2|left| + 8` 步后
带子上那一格变成 `a'`，状态块与磁带区其余逐字不动 —— **一次单机 `run`**。 -/
theorem interpAll_run (c : MachineCode) (cfg : SimCfg) (a' : Sym) :
    (interpAll a').run (2 * cfg.left.length + 8) (inlCfg (startCfg cfg))
      = ⟨Sum.inr CarryCtrl.done,
          Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
            :: List.replicate cfg.state Sym.tick,
          a', cfg.right.map Sym.data⟩ := by
  have h1 := comp_roundtrip a' cfg
  have h3 := comp_carry a' ((cfg.left.map Sym.data).reverse ++ Sym.sep
    :: List.replicate cfg.state Sym.tick) (Sym.data cfg.head) (cfg.right.map Sym.data)
  rw [show 2 * cfg.left.length + 8 = (2 * cfg.left.length + 5) + 3 from by omega,
    TM.run_add (M := interpAll a') (m := 2 * cfg.left.length + 5) (n := 3), h1,
    show (interpAll a').run 3 ⟨Sum.inl Ctrl.ready,
        (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
        Sym.mark, Sym.data cfg.head :: cfg.right.map Sym.data⟩
      = (interpAll a').run 2 ((interpAll a').step ⟨Sum.inl Ctrl.ready,
        (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
        Sym.mark, Sym.data cfg.head :: cfg.right.map Sym.data⟩) from rfl,
    comp_handover]
  exact h3

/-- **摊平的带子**：整条带子 = 原布局，只把「读头那格」换成 `a'` ——
状态块（一元 `tick^state`）和左右带逐字不动。和 `layoutFixed (c.simStep cfg)` 的差
恰好就是「改状态块 + 头按 `dir` 移动」两件事（本文件没拼：`Sym` 布局里没有那两台机器）。 -/
theorem interpAll_tapeOf (c : MachineCode) (cfg : SimCfg) (a' : Sym) :
    InterpStep.tapeOf ((interpAll a').run (2 * cfg.left.length + 8) (inlCfg (startCfg cfg)))
      = List.replicate cfg.state Sym.tick ++ Sym.sep ::
          (cfg.left.map Sym.data ++ [Sym.mark, a'] ++ cfg.right.map Sym.data) := by
  rw [interpAll_run c cfg a']
  simp [InterpStep.tapeOf, List.reverse_append, List.append_assoc]

/-- **空间：不涨**（实际一格都不涨——只改一格、头只挪一格）。 -/
theorem interpAll_space (c : MachineCode) (cfg : SimCfg) (a' : Sym) :
    zLen ((interpAll a').run (2 * cfg.left.length + 8) (inlCfg (startCfg cfg)))
      = zLen (inlCfg (startCfg cfg)) := by
  rw [interpAll_run c cfg a']
  simp only [zLen, inlCfg, startCfg, List.length_append, List.length_reverse, List.length_cons,
    List.length_replicate, List.length_map]

/-! ## §6 停机账：前半程状态永远是 `inl`（复合机的 `accept/reject` 都在 `inr` 半边）

搭一组小不变量：读相位里状态是 `inl q` 且 `q ≠ ready`（= 读机的非停机态）；
交接之后两步是 `inr scan` / `inr toCell`。拼起来就是「中途不误判」。 -/

/-- 读机在 `toLeft` 相位里：`i ≤ |bs|` 步内状态恒 `toLeft`。 -/
theorem toLeft_state (bs : List Sym) (b : Sym) (tail r : List Sym)
    (hb : b ≠ Sym.sep) (hbs : ∀ x ∈ bs, x ≠ Sym.sep) :
    ∀ i, i ≤ bs.length →
      (interpBase.run i ⟨Ctrl.toLeft, bs ++ Sym.sep :: tail, b, r⟩).state = Ctrl.toLeft := by
  intro i
  induction i generalizing bs b r with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      cases bs with
      | nil => exact absurd hi (by simp)
      | cons x xs =>
          have hx : x ≠ Sym.sep := hbs x (by simp)
          have hxs : ∀ y ∈ xs, y ≠ Sym.sep := fun y hy => hbs y (by simp [hy])
          rw [List.cons_append, InterpStep.run_succ i,
            toLeft_step_cons (xs ++ Sym.sep :: tail) b x r hb]
          exact ih xs x (b :: r) hx hxs (by simpa using hi)

/-- 左扫的倒数一步：`|bs| + 1` 步后头正压在 `sep` 上（还是 `toLeft`）。 -/
theorem toLeft_at_sep (bs : List Sym) (b : Sym) (tail r : List Sym)
    (hb : b ≠ Sym.sep) (hbs : ∀ x ∈ bs, x ≠ Sym.sep) :
    interpBase.run (bs.length + 1) ⟨Ctrl.toLeft, bs ++ Sym.sep :: tail, b, r⟩
      = ⟨Ctrl.toLeft, tail, Sym.sep, bs.reverse ++ b :: r⟩ := by
  induction bs generalizing b r with
  | nil =>
      show interpBase.run 1 ⟨Ctrl.toLeft, Sym.sep :: tail, b, r⟩ = _
      exact toLeft_step_cons tail b Sym.sep r hb
  | cons x xs ih =>
      have hx : x ≠ Sym.sep := hbs x (by simp)
      have hxs : ∀ y ∈ xs, y ≠ Sym.sep := fun y hy => hbs y (by simp [hy])
      rw [show (x :: xs).length + 1 = xs.length + 1 + 1 from by simp,
        InterpStep.run_succ (xs.length + 1), List.cons_append,
        toLeft_step_cons (xs ++ Sym.sep :: tail) b x r hb]
      simpa [List.reverse_cons, List.append_assoc] using ih x (b :: r) hx hxs

/-- 读机在 `toMark` 相位里：`i ≤ |bs|` 步内状态恒 `toMark`。 -/
theorem toMark_state (l : List Sym) (b : Sym) (bs tail : List Sym)
    (hb : b ≠ Sym.mark) (hbs : ∀ x ∈ bs, x ≠ Sym.mark) :
    ∀ i, i ≤ bs.length →
      (interpBase.run i ⟨Ctrl.toMark, l, b, bs ++ Sym.mark :: tail⟩).state = Ctrl.toMark := by
  intro i
  induction i generalizing bs b l with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      cases bs with
      | nil => exact absurd hi (by simp)
      | cons y ys =>
          have hy : y ≠ Sym.mark := hbs y (by simp)
          have hys : ∀ z ∈ ys, z ≠ Sym.mark := fun z hz => hbs z (by simp [hz])
          rw [List.cons_append, InterpStep.run_succ i,
            toMark_step_cons l b y (ys ++ Sym.mark :: tail) hb]
          exact ih (b :: l) y ys hy hys (by simpa using hi)

/-- 右扫的倒数一步：`|bs| + 1` 步后头正压在 `mark` 上（还是 `toMark`，下一步才 `ready`）。 -/
theorem toMark_at_mark (l : List Sym) (b : Sym) (bs tail : List Sym)
    (hb : b ≠ Sym.mark) (hbs : ∀ x ∈ bs, x ≠ Sym.mark) :
    interpBase.run (bs.length + 1) ⟨Ctrl.toMark, l, b, bs ++ Sym.mark :: tail⟩
      = ⟨Ctrl.toMark, bs.reverse ++ b :: l, Sym.mark, tail⟩ := by
  induction bs generalizing b l with
  | nil =>
      show interpBase.run 1 ⟨Ctrl.toMark, l, b, Sym.mark :: tail⟩ = _
      exact toMark_step_cons l b Sym.mark tail hb
  | cons y ys ih =>
      have hy : y ≠ Sym.mark := hbs y (by simp)
      have hys : ∀ z ∈ ys, z ≠ Sym.mark := fun z hz => hbs z (by simp [hz])
      rw [show (y :: ys).length + 1 = ys.length + 1 + 1 from by simp,
        InterpStep.run_succ (ys.length + 1), List.cons_append,
        toMark_step_cons l b y (ys ++ Sym.mark :: tail) hb]
      simpa [List.reverse_cons, List.append_assoc] using ih (b :: l) y hy hys

/-- 从 `turn` 出发往右扫：到 `ready` 之前状态一直是 `turn` / `toMark`。 -/
theorem turn_scan_not_ready (bs : List Sym) (tail rest : List Sym)
    (hbs : ∀ x ∈ bs, x ≠ Sym.mark) :
    ∀ s, s ≤ bs.length + 1 →
      (interpBase.run s ⟨Ctrl.turn, tail, Sym.sep, bs ++ Sym.mark :: rest⟩).state ≠ Ctrl.ready := by
  intro s
  induction s generalizing bs tail rest with
  | zero => intro _; simp [TM.run]
  | succ s ih =>
      intro hs
      cases bs with
      | nil =>
          have hs0 : s = 0 := by simpa using hs
          subst hs0
          show (interpBase.run 1 ⟨Ctrl.turn, tail, Sym.sep, Sym.mark :: rest⟩).state ≠ Ctrl.ready
          rw [InterpStep.run_succ 0, turn_step_cons tail Sym.sep Sym.mark rest]
          simp [TM.run, interpBase, TM.step, TM.halted, TM.move]
      | cons y ys =>
          have hy : y ≠ Sym.mark := hbs y (by simp)
          have hys : ∀ z ∈ ys, z ≠ Sym.mark := fun z hz => hbs z (by simp [hz])
          have hs' : s ≤ ys.length + 1 := by simpa [List.length_cons] using hs
          rw [List.cons_append, InterpStep.run_succ s,
            turn_step_cons tail Sym.sep y (ys ++ Sym.mark :: rest)]
          by_cases hlt : s ≤ ys.length
          · rw [toMark_state (Sym.sep :: tail) y ys rest hy hys s hlt]
            simp
          · have hge : s = ys.length + 1 := by omega
            rw [hge, toMark_at_mark (Sym.sep :: tail) y ys rest hy hys]
            simp

/-- **读机不停机**：`2|left| + 5` 步之前状态都不是 `ready`（也就不是 `accept/reject`）。 -/
theorem interpBase_noReady (c : MachineCode) (cfg : SimCfg) :
    ∀ j, j < 2 * cfg.left.length + 5 → (interpBase.run j (startCfg cfg)).state ≠ Ctrl.ready := by
  intro j hj
  have hbs1 : ∀ x ∈ Sym.mark :: (cfg.left.map Sym.data).reverse, x ≠ Sym.sep := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mark_ne_sep
    · exact map_data_ne_sep cfg.left x (List.mem_reverse.mp hx)
  have hread : interpBase.run (cfg.left.length + 3) ⟨Ctrl.toLeft,
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
        :: List.replicate cfg.state Sym.tick, Sym.data cfg.head, cfg.right.map Sym.data⟩
      = ⟨Ctrl.turn, List.replicate cfg.state Sym.tick, Sym.sep,
          cfg.left.map Sym.data ++ [Sym.mark, Sym.data cfg.head] ++ cfg.right.map Sym.data⟩ :=
    interpStep_read_exact c cfg
  have hsep : interpBase.run (cfg.left.length + 2) ⟨Ctrl.toLeft,
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
        :: List.replicate cfg.state Sym.tick, Sym.data cfg.head, cfg.right.map Sym.data⟩
      = ⟨Ctrl.toLeft, List.replicate cfg.state Sym.tick, Sym.sep,
          (Sym.mark :: (cfg.left.map Sym.data).reverse).reverse ++ Sym.data cfg.head
            :: cfg.right.map Sym.data⟩ := by
    have h := toLeft_at_sep (Sym.mark :: (cfg.left.map Sym.data).reverse) (Sym.data cfg.head)
      (List.replicate cfg.state Sym.tick) (cfg.right.map Sym.data) (data_ne_sep cfg.head) hbs1
    simpa using h
  have hstart : startCfg cfg = ⟨Ctrl.toLeft,
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
        :: List.replicate cfg.state Sym.tick, Sym.data cfg.head, cfg.right.map Sym.data⟩ := rfl
  rw [hstart]
  by_cases hj1 : j ≤ cfg.left.length + 1
  · -- 左扫：`toLeft`
    rw [toLeft_state _ _ _ _ (data_ne_sep cfg.head) hbs1 j (by simpa using hj1)]
    exact (fun h => by cases h)
  · by_cases hj2 : j = cfg.left.length + 2
    · -- 刚折回：还在 `toLeft`（下一步才 `turn`）
      rw [hj2, hsep]
      exact (fun h => by cases h)
    · -- 右扫：`s = j - (|left| + 3)`
      obtain ⟨s, hs⟩ : ∃ s, j = (cfg.left.length + 3) + s := ⟨j - (cfg.left.length + 3), by omega⟩
      rw [hs, TM.run_add, hread]
      have hsbound : s ≤ cfg.left.length + 1 := by omega
      have hts := turn_scan_not_ready (cfg.left.map Sym.data) (List.replicate cfg.state Sym.tick)
        (Sym.data cfg.head :: cfg.right.map Sym.data) (map_data_ne_mark cfg.left) s
        (by simpa using hsbound)
      simpa using hts

/-- **中途不误判**：`2|left| + 8` 步之前，复合机从未进入停机态。 -/
theorem interpAll_noHalt (c : MachineCode) (cfg : SimCfg) (a' : Sym) :
    ∀ i, i < 2 * cfg.left.length + 8 →
      ¬ (interpAll a').halted ((interpAll a').run i (inlCfg (startCfg cfg))) := by
  intro i hi
  rcases Nat.lt_or_ge i (2 * cfg.left.length + 5) with hi1 | hi1
  · -- 读相位内：状态是 `inl q`（`q ≠ ready`），永远不是 `inr done`
    have hrun : (interpAll a').run i (inlCfg (startCfg cfg))
        = ⟨Sum.inl (interpBase.run i (startCfg cfg)).state,
            (interpBase.run i (startCfg cfg)).left, (interpBase.run i (startCfg cfg)).head,
            (interpBase.run i (startCfg cfg)).right⟩ :=
      TM.seq_run_inl_from interpBase (carryAt a') (startCfg cfg) i
        (fun k hk => ⟨interpBase_noReady c cfg k (by omega),
          interpBase_noReady c cfg k (by omega)⟩)
    rw [hrun]
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  · rcases Nat.lt_or_ge i ((2 * cfg.left.length + 5) + 1) with hi2 | hi2
    · -- `i = 2|left|+5`：交接前一刻，状态 `inl ready`（不是 `inr done`）
      have hie : i = 2 * cfg.left.length + 5 := by omega
      rw [hie, comp_roundtrip]
      rintro (h | h) <;> exact Sum.inl_ne_inr h
    · -- `i = t+1` 或 `t+2`：`inr scan` / `inr toCell`
      have hun : (interpAll a').run ((2 * cfg.left.length + 5) + 1) (inlCfg (startCfg cfg))
          = ⟨Sum.inr (CarryCtrl.scan a'),
              (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
              Sym.mark, Sym.data cfg.head :: cfg.right.map Sym.data⟩ := by
        rw [TM.run_add (M := interpAll a') (m := 2 * cfg.left.length + 5) (n := 1),
          comp_roundtrip, comp_run_one, comp_handover]
      by_cases hii : i = (2 * cfg.left.length + 5) + 1
      · rw [hii, hun]
        rintro (h | h) <;> exact (fun hh => by cases hh) h
      · have hie : i = (2 * cfg.left.length + 5) + 2 := by omega
        rw [hie, show (2 * cfg.left.length + 5) + 2 = ((2 * cfg.left.length + 5) + 1) + 1 from rfl,
          TM.run_add (M := interpAll a') (m := (2 * cfg.left.length + 5) + 1) (n := 1), hun,
          comp_run_one, comp_step_scan_mark]
        rintro (h | h) <;> exact (fun hh => by cases hh) h

/-! ## 公理自检 -/

#print axioms interpAll_run
#print axioms interpAll_tapeOf
#print axioms interpAll_space
#print axioms interpAll_noHalt

end InterpComposite
end PvsNP
