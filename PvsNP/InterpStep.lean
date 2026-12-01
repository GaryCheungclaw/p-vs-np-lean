import PvsNP.TapeLayout

/-!
# S2-N83 · 单步解释器：固定状态数的读相位 + 空间账 + 卡点量化

前置 `PvsNP/TapeLayout.lean`（`2feab2a`）。卡要「状态数与编码无关的机器，吃布局好
的配置 + 编码，有限步吐出下一步布局」。本文件交：

| 段 | 内容 | 状态 |
|---|---|---|
| §1 | 空间：`step_zLen_le`（任何 TM 一步 ≤ +1）、`simStep_cellsUsed_le`、`interpStep_space` | ✅ |
| §2 | `interpBase`：**不带 `c`** 的固定 4 状态机（读相位）；`interpCtrl_indep`、`interpStateCount_indep` | ✅ |
| §3 | 读相位：恰好 `\|left\|+3` 步到代码分隔符、`\|left\|+2` 步折回标记；往返 `2\|left\|+5` 步，空间 `+0` | ✅ |
| §4 | 卡点量化：写符号 / 改状态为什么做不到（`interp_write_indep`），还差几趟 | ✅（负结果） |

**状态数能不能与编码无关：能（读相位）。** `interpBase : TM Ctrl Sym` 的构造里没有 `c`
（`interpCtrl c := interpBase`），状态集固定 4 个，`δ` 也不会随 `c` 变
（`interpCtrl_indep : interpCtrl c₁ = interpCtrl c₂`，`rfl`）。注意这台机器**只读**：`δ` 不写
任何一格、不查表，「状态数与编码无关」说的是**读相位**（见 `AUDIT6_InterpStep.md` §A）。

**代价是硬的**：`δ` 的写符号被 `(状态, 读符号)` 钉死（`interp_write_indep`），想写
`(lookupRule s a).a'` 就得把 `a'` 搬到读头下（跑一趟代码块再回来）；「改状态」要么把
编码塞进控制（状态数随 `c` 涨，§2 禁止），要么重写带上的一元状态块（`O(k)` 格 + 跑到
最左端）。**反例**：卡里「单步后带长 ≤ 原长 + 2」按 `layout` 字面读是**假的**
（`layout_grow_counterexample`：状态 0→3，带长 3→6），一元状态块是祸首；
该界只在**磁带区**成立（`+1`）。⇒ 下一步该拍板：状态块改定长（`k` 位二进制）。

零 `sorry`；公理只有 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace InterpStep

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

/-! ## §0 记号：整条带子的长度与「摊平」 -/

/-- 带子格数（左带 + 头下一格 + 右带）。 -/
def zLen {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length

/-- 把 zipper 摊平成整条带子（从左到右）。 -/
def tapeOf {Q Γ : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

@[simp] theorem zLen_mk {Q Γ : Type} (q : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    zLen ⟨q, l, a, r⟩ = l.length + 1 + r.length := rfl

/-! ## §1 空间：任何一步最多涨 1 格

`TM.move` 只在「走进空白」时涨格：左边空着往左走、右边空着往右走，各涨 1 格；
其余情况左右挪一格，格数不动。所以**任何** TM 的一步都 `≤ +1`，
与是不是解释器、与编码 `c` 都无关。 -/

theorem move_zLen_le {Q Γ : Type} (M : TM Q Γ) (q : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) : zLen (M.move q l a r d) ≤ l.length + 1 + r.length + 1 := by
  cases d with
  | stay => simp [TM.move, zLen]
  | left =>
      cases l with
      | nil => simp [TM.move, zLen] <;> omega
      | cons b l' => simp [TM.move, zLen]; omega
  | right =>
      cases r with
      | nil => simp [TM.move, zLen] <;> omega
      | cons b r' => simp [TM.move, zLen]; omega

theorem step_zLen_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    zLen (M.step c) ≤ zLen c + 1 := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted ⟨q, l, a, r⟩
  · simp [TM.step, h, zLen]
  · have hstep : M.step ⟨q, l, a, r⟩
        = M.move (M.δ q a).1 l (M.δ q a).2.1 r (M.δ q a).2.2 := by
      simp [TM.step, h]
    rw [hstep, zLen_mk]
    exact move_zLen_le M _ l _ r _

/-- `t` 步最多涨 `t` 格。 -/
theorem run_zLen_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    zLen (M.run t c) ≤ zLen c + t := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
      have h1 : M.run (t + 1) c = M.run t (M.step c) := rfl
      rw [h1]
      have h2 := ih (M.step c)
      have h3 := step_zLen_le M c
      omega

/-- 模拟机的转移主体：一步格数 `≤ 原数 + 1`。 -/
theorem stepCore_cellsUsed_le (c : MachineCode) (g : SimCfg) :
    (c.stepCore g).cellsUsed ≤ g.cellsUsed + 1 := by
  obtain ⟨st, l, hd, rr⟩ := g
  rw [MachineCode.stepCore]
  dsimp only
  cases hh : MachineCode.dirOf (c.lookupRule st hd).dir with
  | stay => simp [SimCfg.cellsUsed]
  | left =>
      cases l with
      | nil => simp [SimCfg.cellsUsed] <;> omega
      | cons b l' => simp [SimCfg.cellsUsed]; omega
  | right =>
      cases rr with
      | nil => simp [SimCfg.cellsUsed] <;> omega
      | cons b r' => simp [SimCfg.cellsUsed]; omega

theorem normalize_cellsUsed (c : MachineCode) (cfg : SimCfg) :
    (c.normalize cfg).cellsUsed = cfg.cellsUsed := rfl

/-- **模拟一步：磁带区最多涨 1 格**（与 `k, m` 无关，不需要 `hk, hm`）。 -/
theorem simStep_cellsUsed_le (c : MachineCode) (cfg : SimCfg) :
    (c.simStep cfg).cellsUsed ≤ cfg.cellsUsed + 1 := by
  rw [MachineCode.simStep]
  dsimp only
  split
  · rw [normalize_cellsUsed]; omega
  · have h := stepCore_cellsUsed_le c (c.normalize cfg)
    rw [normalize_cellsUsed] at h
    omega

/-- **§3 空间（卡里要的形状）：单步后带长 `≤ 原长 + 2`。** 实际是 `+1`。 -/
theorem interpStep_space (c : MachineCode) (cfg : SimCfg) :
    (c.simStep cfg).cellsUsed ≤ cfg.cellsUsed + 2 := by
  have h := simStep_cellsUsed_le c cfg
  omega

/-- 整条布局的长度（状态块 `state` 格 + 分隔符 1 + 左带 + 头标 + 当前 + 右带）。 -/
theorem layout_length (cfg : SimCfg) :
    (TapeLayout.layout cfg).length = cfg.state + 3 + cfg.left.length + cfg.right.length := by
  simp [TapeLayout.layout, List.length_append]
  omega

/-- **（弱）反例：`layout` 长度不是状态的常函数** —— 两个配置 `⟨0,[],0,[]⟩`/`⟨3,[],0,[]⟩`
的布局长度 `3` vs `6`。⚠️ 这两者之间**没有一步也没有多步的转移关系**，所以它**不是**
「单步后带长 ≤ +2」的反例（那只是算术）。真正的一步反例在
`InterpStepFix.layout_grow_one_step`（`simStep` 一步 `3 → 6`，`decide` 机检）。 -/
theorem layout_grow_counterexample :
    ∃ cfg cfg' : SimCfg, (TapeLayout.layout cfg').length > (TapeLayout.layout cfg).length + 2 := by
  refine ⟨⟨0, [], 0, []⟩, ⟨3, [], 0, []⟩, ?_⟩
  rw [layout_length, layout_length]
  simp

/-! ## §2 固定状态数的机器（构造里没有 `c`）

`interpBase` 是一台**固定**的单带机：字母表是 `Sym`（布局那套符号），
状态 4 个（读相位），`δ` 只认 `(状态, 读符号)`。它的语义正是解释器的一个来回：
`.toLeft` 向左扫到 `sep`（代码块的分隔符），`.turn` 掉头，`.toMark` 向右扫回 `mark`，
`.ready` 停住（停机态）。**注意 `δ` 里没有任何 `c`** —— 这就是 §2 的全部内容。 -/

/-- 解释器的有限控制（固定 4 个状态）。

审计 §A 机检：原 `halt`（只为填 `reject` 位）**从未被进入**（`δ` 仅有 `halt→halt` 自环），
已删除；`reject` 复用 `ready`（它本就 `= accept`，停机后 `step` 恒等，语义不变）。 -/
inductive Ctrl where
  | toLeft
  | turn
  | toMark
  | ready
  deriving DecidableEq, Repr

/-- 状态表（用来数状态数、并证明「不多不少就这 4 个」）。 -/
def ctrlList : List Ctrl := [.toLeft, .turn, .toMark, .ready]

/-- 解释器机器。**签名里没有 `MachineCode`** —— 这正是状态数独立性的来源。

⚠️ `blank` / `inp` 是 `TM` 结构的**必填填充物**，本文件零使用（读相位的头永不走出已写区）。
**将来会咬人的坑**：`blank := Sym.data 0`，若日后真让头走进空白，`move` 会往带子插一格
「数据 0」——那是个真符号，不是「空」。要扩展写相位时先定 `blank` 的语义。 -/
def interpBase : TM Ctrl Sym where
  start := .toLeft
  accept := .ready
  reject := .ready
  blank := Sym.data 0
  inp := fun b => Sym.data (if b then 1 else 0)
  δ := fun s a =>
    match s with
    | .toLeft =>
        (if a = Sym.sep then .turn else .toLeft, a,
          if a = Sym.sep then Dir.stay else Dir.left)
    | .turn => (.toMark, a, Dir.right)
    | .toMark =>
        (if a = Sym.mark then .ready else .toMark, a,
          if a = Sym.mark then Dir.stay else Dir.right)
    | .ready => (.ready, a, Dir.stay)

/-- 给定机器编码，解释器机器（忽略 `c`）。 -/
def interpCtrl (_ : MachineCode) : TM Ctrl Sym := interpBase

/-- **§2 承重：解释器机器与编码无关（两个编码给出同一台机器）。** -/
theorem interpCtrl_indep (c₁ c₂ : MachineCode) : interpCtrl c₁ = interpCtrl c₂ := rfl

/-- 解释器的状态数。 -/
def stateCountOf (_ : MachineCode) : ℕ := ctrlList.length

/-- **§2 卡里要的形状（读相位版）：状态数与编码无关。** -/
theorem interpStateCount_indep (c₁ c₂ : MachineCode) :
    stateCountOf c₁ = stateCountOf c₂ := rfl

theorem stateCountOf_eq_four (c : MachineCode) : stateCountOf c = 4 := rfl

/-- 状态集恰是这 4 个（没有藏着编码）。 -/
theorem states_covered (q : Ctrl) : q ∈ ctrlList := by
  cases q <;> simp [ctrlList]

/-- **写符号与编码无关**：`δ` 的写符号只由 `(状态, 读符号)` 决定。 -/
theorem interp_write_indep (c₁ c₂ : MachineCode) (q : Ctrl) (a : Sym) :
    (interpCtrl c₁).δ q a = (interpCtrl c₂).δ q a := by
  rw [interpCtrl_indep]

/-! ## §3 读相位：固定机器跑到代码块、再折回标记（步数精确）

带子符号小工具先来：`data _` 不等于 `sep` / `mark`，`mark` 不等于 `sep`。 -/

theorem data_ne_sep (n : ℕ) : (Sym.data n : Sym) ≠ Sym.sep := by
  intro h; exact Sym.noConfusion h

theorem data_ne_mark (n : ℕ) : (Sym.data n : Sym) ≠ Sym.mark := by
  intro h; exact Sym.noConfusion h

theorem mark_ne_sep : (Sym.mark : Sym) ≠ Sym.sep := by
  intro h; exact Sym.noConfusion h

theorem map_data_ne_sep (xs : List ℕ) : ∀ x ∈ xs.map Sym.data, x ≠ Sym.sep := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨n, _, rfl⟩
  exact data_ne_sep n

theorem map_data_ne_mark (xs : List ℕ) : ∀ x ∈ xs.map Sym.data, x ≠ Sym.mark := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨n, _, rfl⟩
  exact data_ne_mark n

/-! ### §3a 单步小引理（`.toLeft` / `.turn` / `.toMark` 各一条） -/

theorem toLeft_step_cons (l : List Sym) (a b : Sym) (r : List Sym) (ha : a ≠ Sym.sep) :
    interpBase.step ⟨Ctrl.toLeft, b :: l, a, r⟩ = ⟨Ctrl.toLeft, l, b, a :: r⟩ := by
  simp [TM.step, TM.halted, interpBase, ha, TM.move]

theorem toLeft_step_sep (l : List Sym) (r : List Sym) :
    interpBase.step ⟨Ctrl.toLeft, l, Sym.sep, r⟩ = ⟨Ctrl.turn, l, Sym.sep, r⟩ := by
  simp [TM.step, TM.halted, interpBase, TM.move]

theorem turn_step_cons (l : List Sym) (a b : Sym) (r : List Sym) :
    interpBase.step ⟨Ctrl.turn, l, a, b :: r⟩ = ⟨Ctrl.toMark, a :: l, b, r⟩ := by
  simp [TM.step, TM.halted, interpBase, TM.move]

theorem toMark_step_cons (l : List Sym) (a b : Sym) (r : List Sym) (ha : a ≠ Sym.mark) :
    interpBase.step ⟨Ctrl.toMark, l, a, b :: r⟩ = ⟨Ctrl.toMark, a :: l, b, r⟩ := by
  simp [TM.step, TM.halted, interpBase, ha, TM.move]

theorem toMark_step_mark (l : List Sym) (r : List Sym) :
    interpBase.step ⟨Ctrl.toMark, l, Sym.mark, r⟩ = ⟨Ctrl.ready, l, Sym.mark, r⟩ := by
  simp [TM.step, TM.halted, interpBase, TM.move]

/-! ### §3b 左扫到 `sep`：从读头出发，`bs.length + 2` 步停在分隔符上

`bs` 是读头与 `sep` 之间的格子（**不含**读头那格），`tail` 是 `sep` 左边的状态块。 -/

theorem run_succ (k : ℕ) (c : Cfg Ctrl Sym) :
    interpBase.run (k + 1) c = interpBase.run k (interpBase.step c) := rfl

theorem scanL (bs : List Sym) (b : Sym) (tail r : List Sym)
    (hb : b ≠ Sym.sep) (hbs : ∀ x ∈ bs, x ≠ Sym.sep) :
    interpBase.run (bs.length + 2) ⟨Ctrl.toLeft, bs ++ Sym.sep :: tail, b, r⟩
      = ⟨Ctrl.turn, tail, Sym.sep, bs.reverse ++ b :: r⟩ := by
  induction bs generalizing b r with
  | nil =>
      have h1 : interpBase.step ⟨Ctrl.toLeft, Sym.sep :: tail, b, r⟩
          = ⟨Ctrl.toLeft, tail, Sym.sep, b :: r⟩ := toLeft_step_cons tail b Sym.sep r hb
      have h2 : interpBase.step ⟨Ctrl.toLeft, tail, Sym.sep, b :: r⟩
          = ⟨Ctrl.turn, tail, Sym.sep, b :: r⟩ := toLeft_step_sep tail (b :: r)
      simp [TM.run, h1, h2]
  | cons b' bs' ih =>
      have hb' : b' ≠ Sym.sep := hbs b' (by simp)
      have hbs' : ∀ x ∈ bs', x ≠ Sym.sep := fun x hx => hbs x (by simp [hx])
      have hstep : interpBase.step ⟨Ctrl.toLeft, b' :: bs' ++ Sym.sep :: tail, b, r⟩
          = ⟨Ctrl.toLeft, bs' ++ Sym.sep :: tail, b', b :: r⟩ :=
        toLeft_step_cons (bs' ++ Sym.sep :: tail) b b' r hb
      have hsplit : interpBase.run ((b' :: bs').length + 2)
            ⟨Ctrl.toLeft, b' :: bs' ++ Sym.sep :: tail, b, r⟩
          = interpBase.run ((b' :: bs').length + 1)
            (interpBase.step ⟨Ctrl.toLeft, b' :: bs' ++ Sym.sep :: tail, b, r⟩) := by
        simpa using run_succ ((b' :: bs').length + 1) ⟨Ctrl.toLeft, b' :: bs' ++ Sym.sep :: tail, b, r⟩
      rw [hsplit, hstep]
      have hIH := ih b' (b :: r) hb' hbs'
      simpa [List.reverse_cons, List.append_assoc] using hIH

/-! ### §3c 右扫到 `mark`：从 `.toMark` 出发 `bs.length + 2` 步 -/

theorem scanR (l : List Sym) (b : Sym) (bs : List Sym) (tail : List Sym)
    (hb : b ≠ Sym.mark) (hbs : ∀ x ∈ bs, x ≠ Sym.mark) :
    interpBase.run (bs.length + 2) ⟨Ctrl.toMark, l, b, bs ++ Sym.mark :: tail⟩
      = ⟨Ctrl.ready, bs.reverse ++ b :: l, Sym.mark, tail⟩ := by
  induction bs generalizing l b with
  | nil =>
      have h1 : interpBase.step ⟨Ctrl.toMark, l, b, Sym.mark :: tail⟩
          = ⟨Ctrl.toMark, b :: l, Sym.mark, tail⟩ := toMark_step_cons l b Sym.mark tail hb
      have h2 : interpBase.step ⟨Ctrl.toMark, b :: l, Sym.mark, tail⟩
          = ⟨Ctrl.ready, b :: l, Sym.mark, tail⟩ := toMark_step_mark (b :: l) tail
      simp [TM.run, h1, h2]
  | cons b' bs' ih =>
      have hb' : b' ≠ Sym.mark := hbs b' (by simp)
      have hbs' : ∀ x ∈ bs', x ≠ Sym.mark := fun x hx => hbs x (by simp [hx])
      have hstep : interpBase.step ⟨Ctrl.toMark, l, b, b' :: bs' ++ Sym.mark :: tail⟩
          = ⟨Ctrl.toMark, b :: l, b', bs' ++ Sym.mark :: tail⟩ :=
        toMark_step_cons l b b' (bs' ++ Sym.mark :: tail) hb
      have hsplit : interpBase.run ((b' :: bs').length + 2)
            ⟨Ctrl.toMark, l, b, b' :: bs' ++ Sym.mark :: tail⟩
          = interpBase.run ((b' :: bs').length + 1)
            (interpBase.step ⟨Ctrl.toMark, l, b, b' :: bs' ++ Sym.mark :: tail⟩) := by
        simpa using run_succ ((b' :: bs').length + 1) ⟨Ctrl.toMark, l, b, b' :: bs' ++ Sym.mark :: tail⟩
      rw [hsplit, hstep]
      have hIH := ih (b :: l) b' hb' hbs'
      simpa [List.reverse_cons, List.append_assoc] using hIH

/-- 从 `.turn`（刚掉完头，头在 `sep` 上）出发往右扫到 `mark`：`bs.length + 2` 步。
掉头那一步就是右扫的第一步，所以不比 `scanR` 贵。 -/
theorem scanR_turn (l : List Sym) (bs : List Sym) (tail : List Sym)
    (hbs : ∀ x ∈ bs, x ≠ Sym.mark) :
    interpBase.run (bs.length + 2) ⟨Ctrl.turn, l, Sym.sep, bs ++ Sym.mark :: tail⟩
      = ⟨Ctrl.ready, bs.reverse ++ Sym.sep :: l, Sym.mark, tail⟩ := by
  cases bs with
  | nil =>
      have h1 : interpBase.step ⟨Ctrl.turn, l, Sym.sep, Sym.mark :: tail⟩
          = ⟨Ctrl.toMark, Sym.sep :: l, Sym.mark, tail⟩ := turn_step_cons l Sym.sep Sym.mark tail
      have h2 : interpBase.step ⟨Ctrl.toMark, Sym.sep :: l, Sym.mark, tail⟩
          = ⟨Ctrl.ready, Sym.sep :: l, Sym.mark, tail⟩ := toMark_step_mark (Sym.sep :: l) tail
      simp [TM.run, h1, h2]
  | cons b bs' =>
      have hb : b ≠ Sym.mark := hbs b (by simp)
      have hbs' : ∀ x ∈ bs', x ≠ Sym.mark := fun x hx => hbs x (by simp [hx])
      have hstep : interpBase.step ⟨Ctrl.turn, l, Sym.sep, b :: bs' ++ Sym.mark :: tail⟩
          = ⟨Ctrl.toMark, Sym.sep :: l, b, bs' ++ Sym.mark :: tail⟩ :=
        turn_step_cons l Sym.sep b (bs' ++ Sym.mark :: tail)
      have hsplit : interpBase.run ((b :: bs').length + 2)
            ⟨Ctrl.turn, l, Sym.sep, b :: bs' ++ Sym.mark :: tail⟩
          = interpBase.run ((b :: bs').length + 1)
            (interpBase.step ⟨Ctrl.turn, l, Sym.sep, b :: bs' ++ Sym.mark :: tail⟩) := by
        simpa using run_succ ((b :: bs').length + 1) ⟨Ctrl.turn, l, Sym.sep, b :: bs' ++ Sym.mark :: tail⟩
      rw [hsplit, hstep]
      have hIH := scanR (Sym.sep :: l) b bs' tail hb hbs'
      simpa [List.reverse_cons, List.append_assoc] using hIH

/-! ### §3d 解释器的初始配置 = 一条布局好的带子 -/

/-- 解释器读一条布局好的带子时的初始配置：头在读头那格（`data head`），
右手边是右带，左手边依次是头标 `mark`、左带（近到远）、分隔符 `sep`、状态块 `tick^state`。 -/
def startCfg (cfg : SimCfg) : Cfg Ctrl Sym :=
  ⟨Ctrl.toLeft,
    Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
    Sym.data cfg.head,
    cfg.right.map Sym.data⟩

/-- 正序布局：状态块 + `sep` + 正序磁带区（`TapeLayout.tapeFwd`）。

⚠️ 与 `TapeLayout.layout` 的差别只在左带方向：那边左带**反序**（S2-N81 已证反序没法局部移位），
这边是正序 —— 解释器吃的是这一版。 -/
def layoutFwd (cfg : SimCfg) : List Sym :=
  List.replicate cfg.state Sym.tick ++ Sym.sep :: TapeLayout.tapeFwd cfg

/-- **吃的就是布局**：`startCfg` 摊平就是正序布局 `layoutFwd cfg`。 -/
theorem startCfg_tape (cfg : SimCfg) : tapeOf (startCfg cfg) = layoutFwd cfg := by
  unfold tapeOf startCfg layoutFwd TapeLayout.tapeFwd
  simp [List.reverse_append, List.append_assoc]

/-! ### §3e 读相位：精确步数

⚠️ 本小节所有定理（及 `interpStep_*`）的 `c : MachineCode` 都是**白带**：陈述与证明都不用它，
只为对上卡的签名形状（`unusedVariables false` 已关掉相应 linter）。真用 `c` 的是写相位的机器（见 §4）。 -/

/-- **向左走到代码块分隔符：恰好 `|left| + 3` 步**，带子一格不动。 -/
theorem interpStep_read_exact (c : MachineCode) (cfg : SimCfg) :
    interpBase.run (cfg.left.length + 3) (startCfg cfg)
      = ⟨Ctrl.turn, List.replicate cfg.state Sym.tick, Sym.sep,
          cfg.left.map Sym.data ++ [Sym.mark, Sym.data cfg.head] ++ cfg.right.map Sym.data⟩ := by
  have hb : Sym.data cfg.head ≠ Sym.sep := data_ne_sep cfg.head
  have hbs : ∀ x ∈ Sym.mark :: (cfg.left.map Sym.data).reverse, x ≠ Sym.sep := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mark_ne_sep
    · exact map_data_ne_sep cfg.left x (List.mem_reverse.mp hx)
  have h := scanL (Sym.mark :: (cfg.left.map Sym.data).reverse) (Sym.data cfg.head)
      (List.replicate cfg.state Sym.tick) (cfg.right.map Sym.data) hb hbs
  rw [show (Sym.mark :: (cfg.left.map Sym.data).reverse).length + 2 = cfg.left.length + 3 from by simp] at h
  have hstart : startCfg cfg
      = ⟨Ctrl.toLeft,
          Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
          Sym.data cfg.head, cfg.right.map Sym.data⟩ := rfl
  rw [hstart]
  simpa [List.reverse_cons, List.append_assoc] using h

/-- 卡里要的形状（§1）：存在有界步数 `t ≤ T c cfg` 让解释器走到代码块。

⚠️ `c` 白带（`T` 根本不看编码）。 -/
def T (c : MachineCode) (cfg : SimCfg) : ℕ := cfg.left.length + 3

theorem interpStep_read_correct (c : MachineCode) (cfg : SimCfg) :
    ∃ t : ℕ, t ≤ T c cfg ∧
      (interpBase.run t (startCfg cfg)).state = Ctrl.turn ∧
      (interpBase.run t (startCfg cfg)).head = Sym.sep := by
  refine ⟨cfg.left.length + 3, by simp [T], ?_, ?_⟩
  · rw [interpStep_read_exact c cfg]
  · rw [interpStep_read_exact c cfg]

/-- **§1 主结果（往返）：`2|left| + 5` 步回到标记上，带子一格不涨。** -/
theorem interpStep_roundtrip (c : MachineCode) (cfg : SimCfg) :
    interpBase.run (2 * cfg.left.length + 5) (startCfg cfg)
      = ⟨Ctrl.ready,
          (cfg.left.map Sym.data).reverse ++ Sym.sep :: List.replicate cfg.state Sym.tick,
          Sym.mark, Sym.data cfg.head :: cfg.right.map Sym.data⟩ := by
  rw [show 2 * cfg.left.length + 5 = (cfg.left.length + 3) + (cfg.left.length + 2) from by omega]
  rw [TM.run_add, interpStep_read_exact c cfg]
  have hbs : ∀ x ∈ cfg.left.map Sym.data, x ≠ Sym.mark := map_data_ne_mark cfg.left
  have h := scanR_turn (List.replicate cfg.state Sym.tick) (cfg.left.map Sym.data)
      (Sym.data cfg.head :: cfg.right.map Sym.data) hbs
  rw [show (cfg.left.map Sym.data).length + 2 = cfg.left.length + 2 from by simp] at h
  simpa [List.append_assoc] using h

/-- **空间（往返版）：读相位跑完，带子格数一点不涨**（写都没写，也不碰两端）。 -/
theorem interpStep_roundtrip_space (c : MachineCode) (cfg : SimCfg) :
    zLen (interpBase.run (2 * cfg.left.length + 5) (startCfg cfg)) = zLen (startCfg cfg) := by
  rw [interpStep_roundtrip c cfg]
  simp only [zLen, startCfg, List.length_append, List.length_reverse, List.length_cons,
    List.length_replicate, List.length_map]
  omega

/-- 由此直接得到卡里 §3 的形状（`≤ 原长 + 2`，实际 `+0`）。 -/
theorem interpStep_space_roundtrip (c : MachineCode) (cfg : SimCfg) :
    zLen (interpBase.run (2 * cfg.left.length + 5) (startCfg cfg)) ≤ zLen (startCfg cfg) + 2 := by
  rw [interpStep_roundtrip_space c cfg]
  omega

/-! ## §4 卡点量化：还差什么

已证（§3）：固定 4 状态机（读相位），**读**这一半齐了 —— 到代码块再折回标记，`2|left| + 5` 步，
空间 `+0`。差的：

1. **写符号**：`interp_write_indep` ⇒ `δ` 不可能输出 `(lookupRule s a).a'`，所以 `a'`
   得先搬到读头下 —— 又一趟 `2|left| + O(1)`。每模拟步下界 ≈ `3|left|`。
   （不跑也行：把字母表加宽成「符号 × 待写符号」双轨，一趟常数步换 —— 那是改编码。）
2. **改状态**：状态留带上（一元 `tick^state`）= 重写 `O(k)` 格 + 跑到最左端，且状态块
   变长会让整条磁带区搬家（S2-N81 的 `rev_layout_stepRight_shifts` 坑）；状态进控制则
   状态数 = `k`，随 `c` 涨，§2 禁止。**出路**：状态块定长（`k` 位二进制），改状态就是
   `O(log k)` 格定点改写，往返照旧。
3. `interpStep_space` 对磁带区是 `+1`；整条 `layout` 带子因一元状态块破 `+2`
   （`layout_grow_counterexample`）—— 同样指向定长状态块。

⇒ 每模拟步 = `2` 趟读相位 + `1` 趟取 `a'` + 一次定长状态改写 ≈ `3|left| + O(log k)` 步；
差的只是把「搬 `a'`」那台机器写出来（`|Γ|` 个搬运算符，`Γ` 固定 ⇒ 状态数仍与 `c` 无关）。 -/

/-! ## 公理自检 -/

#print axioms simStep_cellsUsed_le
#print axioms interpStep_space
#print axioms interpCtrl_indep
#print axioms interpStateCount_indep
#print axioms stateCountOf_eq_four
#print axioms interp_write_indep
#print axioms scanL
#print axioms scanR
#print axioms scanR_turn
#print axioms startCfg_tape
#print axioms interpStep_read_exact
#print axioms interpStep_read_correct
#print axioms interpStep_roundtrip
#print axioms interpStep_roundtrip_space

end InterpStep
end PvsNP
