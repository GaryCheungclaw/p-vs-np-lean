import PvsNP.InterpStep

/-!
# S2-N96 · 把程序放上带子（第一半：**取符号**）

前置 `PvsNP/InterpStep.lean`（`startCfg` / `tapeOf` / `zLen`）、`PvsNP/TapeLayout.lean`（`Sym`）。
**死结**（`InterpComposite` 自己交代的）：`interpAll (a' : Sym)` 是一族机器 —— 要写什么符号
得从外面告诉它，因为「程序 / 规则表」**不在带上**（`startCfg` 里根本没有 `c`）。
**本文件交什么**：输入格式改成「编码块 ++ 配置块」
`[none, some a', none] ++ map some (tapeOf (startCfg cfg))`，`none` 是新分隔符
（字母表加宽成 `Option Sym`；`TM` 结构一个字没改）。`fetchM : TM FetchCtrl SymE` 是**一台**
2 状态机（构造里没有 `a'` / `cfg` / `MachineCode`）：从读头向左扫 `|left| + state + 2` 格，
撞 `none` 后再左一格，头压在 `some a'` 上停机，总 `|left| + state + 4` 步且**带子逐字不动**。
所以「取符号」= **导航到 `a'`**，不是「搬进控制」——后者为何不可能见 §6/§7。
零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace OnTapeProgram

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.InterpStep

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## §1 字母表加宽 + 取符号机（2 个状态，构造里没有 `a'`） -/

/-- 带新分隔符的字母表：`none` = 块边界；`some s` = 原来的符号 `s`。 -/
abbrev SymE : Type := Option Sym

/-- 取符号机的有限控制：`goL` 左扫，`fin` 停机（头已压在 `a'` 上）。 -/
inductive FetchCtrl where
  | goL
  | fin
  deriving DecidableEq, Repr

/-- 状态表（数状态数、证「不多不少就这 2 个」）。 -/
def fetchCtrlList : List FetchCtrl := [.goL, .fin]

/-- **取符号机**：签名里没有 `a'` / `cfg` / `MachineCode`，状态数 2，固定。
`goL` 见 `none` 就「写回 `none`、左移一格、停机」（`a'` 在分隔符左边一格，格式保证）；
其余见到什么就原样写回、左移（**只读不写**，见 `fetch_noWrite`）。 -/
def fetchM : TM FetchCtrl SymE where
  start := .goL
  accept := .fin
  reject := .fin
  blank := none
  inp := fun b => some (Sym.data (if b then 1 else 0))
  δ := fun s a =>
    match s with
    | .goL => if a = none then (.fin, none, Dir.left) else (.goL, a, Dir.left)
    | .fin => (.fin, a, Dir.stay)

/-- 状态数。 -/
def fetchStateCount : ℕ := fetchCtrlList.length

theorem fetchStateCount_eq_two : fetchStateCount = 2 := rfl

/-- 状态集恰是这 2 个（没有藏着编码 / 没有藏着 `a'`）。 -/
theorem fetch_states_covered (q : FetchCtrl) : q ∈ fetchCtrlList := by
  cases q <;> simp [fetchCtrlList]

/-- 给定机器编码和待取符号，这台机器（二者都被忽略：**一台机器吃所有输入**）。 -/
def fetchOf (_c : MachineCode) (_a' : Sym) : TM FetchCtrl SymE := fetchM

/-- **§1 承重：取符号机与编码、与待取符号都无关。** -/
theorem fetchOf_indep (c₁ c₂ : MachineCode) (a₁ a₂ : Sym) :
    fetchOf c₁ a₁ = fetchOf c₂ a₂ := rfl

/-! ## §2 输入格式：编码块 ++ 配置块（配置块逐字嵌进来） -/

/-- 输入格局：编码块 `none · some a' · none` + 原布局（整体 `some` 嵌入）；头在配置块读头那格。 -/
def encStart (a' : Sym) (cfg : SimCfg) : Cfg FetchCtrl SymE :=
  ⟨.goL, (startCfg cfg).left.map some ++ [none, some a', none],
    some (startCfg cfg).head, (startCfg cfg).right.map some⟩

/-- 输入整条带子 = 编码块 ++ 逐字嵌入的配置块。 -/
theorem encStart_tape (a' : Sym) (cfg : SimCfg) :
    tapeOf (encStart a' cfg) = [none, some a', none] ++ (tapeOf (startCfg cfg)).map some := by
  unfold tapeOf encStart
  simp [List.reverse_append, List.map_append, List.append_assoc]

/-- 配置块在带子上的位置：正好在 3 格编码块之后。 -/
theorem encStart_cfgBlock (a' : Sym) (cfg : SimCfg) :
    (tapeOf (encStart a' cfg)).drop 3 = (tapeOf (startCfg cfg)).map some := by
  rw [encStart_tape]; rfl

/-- 扫过的格子数：左带 `|left|` + 状态块 `state` + 头标 / 分隔符 2 格。 -/
theorem encStart_left_length (a' : Sym) (cfg : SimCfg) :
    ((startCfg cfg).left.map some).length = cfg.left.length + cfg.state + 2 := by
  simp [startCfg, List.length_append]
  omega

/-! ## §3 单步小引理 -/

theorem goL_step_some (l r : List SymE) (b a : SymE) (ha : a ≠ none) :
    fetchM.step ⟨FetchCtrl.goL, b :: l, a, r⟩ = ⟨FetchCtrl.goL, l, b, a :: r⟩ := by
  simp [TM.step, TM.halted, fetchM, ha, TM.move]

theorem goL_step_none (l r : List SymE) (b : SymE) :
    fetchM.step ⟨FetchCtrl.goL, b :: l, none, r⟩ = ⟨FetchCtrl.fin, l, b, none :: r⟩ := by
  simp [TM.step, TM.halted, fetchM, TM.move]

theorem fin_step (l r : List SymE) (a : SymE) :
    fetchM.step ⟨FetchCtrl.fin, l, a, r⟩ = ⟨FetchCtrl.fin, l, a, r⟩ := by
  simp [TM.step, TM.halted, fetchM]

theorem run_succ (k : ℕ) (c : Cfg FetchCtrl SymE) :
    fetchM.run (k + 1) c = fetchM.run k (fetchM.step c) := rfl

/-! ## §4 左扫：`|bs| + 2` 步，头从 `b` 出发、跨过 `bs` 与分隔符，落在 `a'` 上 -/

/-- `map some` 之后没有 `none`（配置块里全是 `some _`）。 -/
theorem map_some_ne_none (l : List Sym) : ∀ x ∈ l.map some, x ≠ (none : SymE) := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
  exact fun h => by cases h

/-- **左扫**：`|bs| + 2` 步后头压在 `some a'` 上、状态 `fin`；整条带子逐字不动。 -/
theorem scanL_none (bs : List SymE) (a' : Sym) (b : SymE) (r : List SymE)
    (hbs : ∀ x ∈ bs, x ≠ (none : SymE)) (hb : b ≠ (none : SymE)) :
    fetchM.run (bs.length + 2) ⟨FetchCtrl.goL, bs ++ [none, some a', none], b, r⟩
      = ⟨FetchCtrl.fin, [none], some a', none :: bs.reverse ++ b :: r⟩ := by
  induction bs generalizing b r with
  | nil =>
      have h1 : fetchM.step ⟨FetchCtrl.goL, [none, some a', none], b, r⟩
          = ⟨FetchCtrl.goL, [some a', none], none, b :: r⟩ :=
        goL_step_some [some a', none] r none b hb
      have h2 : fetchM.step ⟨FetchCtrl.goL, [some a', none], none, b :: r⟩
          = ⟨FetchCtrl.fin, [none], some a', none :: b :: r⟩ :=
        goL_step_none [none] (b :: r) (some a')
      show fetchM.run 2 ⟨FetchCtrl.goL, [none, some a', none], b, r⟩ = _
      rw [show (2 : ℕ) = 1 + 1 from rfl, run_succ 1, h1, show (1 : ℕ) = 0 + 1 from rfl,
        run_succ 0, h2]
      rfl
  | cons x xs ih =>
      have hx : x ≠ (none : SymE) := hbs x (by simp)
      have hxs : ∀ y ∈ xs, y ≠ (none : SymE) := fun y hy => hbs y (by simp [hy])
      have hstep : fetchM.step ⟨FetchCtrl.goL, x :: xs ++ [none, some a', none], b, r⟩
          = ⟨FetchCtrl.goL, xs ++ [none, some a', none], x, b :: r⟩ :=
        goL_step_some (xs ++ [none, some a', none]) r x b hb
      have hsplit : fetchM.run ((x :: xs).length + 2)
            ⟨FetchCtrl.goL, x :: xs ++ [none, some a', none], b, r⟩
          = fetchM.run ((x :: xs).length + 1)
            (fetchM.step ⟨FetchCtrl.goL, x :: xs ++ [none, some a', none], b, r⟩) :=
        run_succ ((x :: xs).length + 1) _
      rw [hsplit, hstep]
      have hIH := ih x (b :: r) hxs hx
      simpa [List.reverse_cons, List.append_assoc] using hIH

/-! ## §5 承重：取符号机跑 `|left| + state + 4` 步的**精确**出口 -/

/-- **承重定理**：从「编码块 ++ 配置块」出发 `|left| + state + 4` 步后头压在 `some a'`
上、状态 `fin`（停机）。**构造里没有 `a'`** —— 它是带上读出来的。 -/
theorem fetch_run (a' : Sym) (cfg : SimCfg) :
    fetchM.run (cfg.left.length + cfg.state + 4) (encStart a' cfg)
      = ⟨FetchCtrl.fin, [none], some a',
          none :: ((startCfg cfg).left.map some).reverse
            ++ some (startCfg cfg).head :: ((startCfg cfg).right.map some)⟩ := by
  have hlen := encStart_left_length a' cfg
  have h := scanL_none ((startCfg cfg).left.map some) a' (some (startCfg cfg).head)
    ((startCfg cfg).right.map some) (map_some_ne_none _) (fun h => by cases h)
  rw [hlen] at h
  exact h

/-- **取到符号**：头下就是 `some a'`（`a'` 从带上读出来的，不是参数搬来的）。 -/
theorem fetch_head (a' : Sym) (cfg : SimCfg) :
    (fetchM.run (cfg.left.length + cfg.state + 4) (encStart a' cfg)).head = some a' := by
  rw [fetch_run]

/-- **配置块逐字不动**：出口整条带子 = 输入整条带子（这台机器只挪头，一格没写）。 -/
theorem fetch_tape_verbatim (a' : Sym) (cfg : SimCfg) :
    tapeOf (fetchM.run (cfg.left.length + cfg.state + 4) (encStart a' cfg))
      = tapeOf (encStart a' cfg) := by
  rw [fetch_run, encStart_tape]
  unfold tapeOf
  simp [List.reverse_append, List.map_append, List.append_assoc]

/-- **配置块内容不变**（只看第 3 格以后那一段）。 -/
theorem fetch_cfgBlock_untouched (a' : Sym) (cfg : SimCfg) :
    (tapeOf (fetchM.run (cfg.left.length + cfg.state + 4) (encStart a' cfg))).drop 3
      = (tapeOf (startCfg cfg)).map some := by
  rw [fetch_tape_verbatim, encStart_cfgBlock]

/-- **空间**：一格不涨（只挪头，不写、不走空白）。 -/
theorem fetch_space (a' : Sym) (cfg : SimCfg) :
    zLen (fetchM.run (cfg.left.length + cfg.state + 4) (encStart a' cfg))
      = zLen (encStart a' cfg) := by
  rw [fetch_run]
  unfold zLen encStart
  simp only [List.length_cons, List.length_nil, List.length_append, List.length_map,
    List.length_reverse]
  omega

/-! ## §6 停机账 + 「为什么只能导航、不能搬运」 -/

/-- `goL` 相位里的状态恒为 `goL`（`bs` 里没有 `none`、头下也不是 `none`）。 -/
theorem goL_state (bs : List SymE) (a' : Sym) (b : SymE) (r : List SymE)
    (hbs : ∀ x ∈ bs, x ≠ (none : SymE)) (hb : b ≠ (none : SymE)) :
    ∀ i, i ≤ bs.length + 1 →
      (fetchM.run i ⟨FetchCtrl.goL, bs ++ [none, some a', none], b, r⟩).state = FetchCtrl.goL := by
  intro i
  induction i generalizing bs b r with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      cases bs with
      | nil =>
          have hi0 : i = 0 := by simpa using hi
          subst hi0
          show (fetchM.run 1 ⟨FetchCtrl.goL, [none, some a', none], b, r⟩).state = FetchCtrl.goL
          rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ 0,
            goL_step_some [some a', none] r none b hb]
          rfl
      | cons x xs =>
          have hx : x ≠ (none : SymE) := hbs x (by simp)
          have hxs : ∀ y ∈ xs, y ≠ (none : SymE) := fun y hy => hbs y (by simp [hy])
          rw [List.cons_append, run_succ i,
            goL_step_some (xs ++ [none, some a', none]) r x b hb]
          exact ih xs x (b :: r) hxs hx (by simpa using hi)

/-- **中途不误判**：`|left| + state + 4` 步之前，这台机器从不进停机态。 -/
theorem fetch_noHalt (a' : Sym) (cfg : SimCfg) :
    ∀ i, i < cfg.left.length + cfg.state + 4 →
      ¬ fetchM.halted (fetchM.run i (encStart a' cfg)) := by
  intro i hi
  have hb : (some (startCfg cfg).head : SymE) ≠ none := fun h => by cases h
  have hstate : (fetchM.run i (encStart a' cfg)).state = FetchCtrl.goL := by
    have hlen := encStart_left_length a' cfg
    have := goL_state ((startCfg cfg).left.map some) a' (some (startCfg cfg).head)
      ((startCfg cfg).right.map some) (map_some_ne_none _) hb i (by rw [hlen]; omega)
    exact this
  intro hhalt
  have hfin : (fetchM.run i (encStart a' cfg)).state = FetchCtrl.fin := by
    rcases hhalt with h | h <;> exact h
  rw [hstate] at hfin
  exact FetchCtrl.noConfusion hfin
/-- **本机只读不写**：`δ` 的输出符号永远等于读到的符号。 -/
theorem fetch_noWrite (s : FetchCtrl) (a : SymE) : (fetchM.δ s a).2.1 = a := by
  cases s with
  | goL => by_cases h : a = none <;> simp [fetchM, h]
  | fin => simp [fetchM]

/- **结论（这就是「不能搬运」的硬理由）**：任何一步写进带子的符号必须是「头下已有的那个」。
要写一个*别处*的 `a'` 到读头那格，`δ` 必须在某个 `(状态, 别的符号)` 上输出 `some a'`；
`fetch_noWrite` 说这台机器做不到 —— 于是「取符号」只能是把**头送到 `a'` 上**（导航），
不能把 `a'` 送进控制或另一格（由 `fetch_head` + `fetch_tape_verbatim` 同一致）。 -/

/-- 机器**真的动了**：入口状态 `goL`、出口状态 `fin`（不是 `rfl` 能吞掉的恒等式）。 -/
theorem fetch_state_changed (a' : Sym) (cfg : SimCfg) :
    (encStart a' cfg).state = FetchCtrl.goL
      ∧ (fetchM.run (cfg.left.length + cfg.state + 4) (encStart a' cfg)).state = FetchCtrl.fin :=
  ⟨rfl, by rw [fetch_run]⟩

/-- 头下的符号**真的换了**：若 `a'` ≠ 配置读头原本的符号，出口头下的符号与入口不同
—— `some a'` 是从编码块**读出来**的，不是 `startCfg` 里本来就在头下的。 -/
theorem fetch_head_changed (a' : Sym) (cfg : SimCfg)
    (h : some a' ≠ (some (startCfg cfg).head : SymE)) :
    (fetchM.run (cfg.left.length + cfg.state + 4) (encStart a' cfg)).head
      ≠ (encStart a' cfg).head := by
  rw [fetch_head]; simp only [encStart]
  exact h

/-- 具体一例（最小的配置）：`|left| = 0, state = 0` ⇒ 4 步。 -/
example : (fetchM.run 4 (encStart (Sym.data 7) ⟨0, [], 0, []⟩)).head = some (Sym.data 7) :=
  fetch_head (Sym.data 7) ⟨0, [], 0, []⟩

/-! ## §7 账 / 卡点（照卡 §3 交的诚实结论）

1. **取符号的代价**：`|left| + state + 4` 步，**单向**从配置块读头走到 `a'`，且必须如此：
   编码块与配置块同带，中间隔着状态块 + 分隔符 + 左带 —— `aⁿbⁿ` 坑的同一件事。
   **每模拟一步的额外账**：取到 `a'` 后写相位还要把头送回读头（再来 `|left| + state + O(1)`）⇒
   一次「查表 + 写符号」≈ `2(|left| + state)` 步搜索；加 `InterpStep` 读相位 `2|left| + 5`，
   每模拟步 ≈ `4|left| + 2·state + O(1)`。
2. **定长块能不能避免**：定长状态块（`FixedStateBlock.stateBlock`）把 `state` 项变成常数 `width`，
   但 `|left|` 项还在——它来自「配置块本身就在带上」，不是编码块长度能消的；消它得换布局（多带/随机访问）。
3. **搬运 vs 导航**（§6）：`fetch_noWrite` 说本机只读不写，只能把**头**送到 `a'`。要真把 `a'` 写进
   读头那格，`δ` 得在 `(状态, 非 a' 符号)` 上输出 `some a'`；被模拟字母表**有限**时可做
   （状态数 ≈ `|Γ|`，仍与 `c` 无关），但本项目 `Sym` 是**无限**字母表（`data n` 任意 `n`），
   有限状态存不下任意 `a'` ⇒ 单带上搬任意符号不可能。这正是「加宽字母表 / 双轨」要付的账：
   要么限定有限子字母表，要么把符号按**相对位置**编码（如 `a' = data k` 用 k 个 tick 的位置），
   否则取符号只能是导航。
-/

/-! ## 公理自检 -/
#print axioms fetch_run
#print axioms fetch_head
#print axioms fetch_tape_verbatim
#print axioms fetch_cfgBlock_untouched
#print axioms fetch_space
#print axioms fetch_noHalt
#print axioms fetch_noWrite
#print axioms fetch_state_changed
#print axioms fetch_head_changed
#print axioms fetchOf_indep
#print axioms fetchStateCount_eq_two
end OnTapeProgram
end PvsNP
