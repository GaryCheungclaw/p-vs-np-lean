/-
# S2-N127 · 逐格局空间账：`space` 随时间线性长

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 诚实登记（先读这一段）

1. **这里数的是「带子格数」**：`Cfg.space c = c.left.length + c.right.length + 1`
   —— 左带格数 + 右带格数 + 头下那一格。**不是**「工作带空间」。
   （`Cfg.space` **不在本文件定义**：它已存在于 `PvsNP/SpaceSim.lean`
   （`left.length + 1 + right.length`），N125 的 `SpaceAccounting` 也已复用它；
   本文件按交接卡要求 **import 复用**，只补一个加法换序的展开式 `space_unfold`。）
   Savitch 定理里的输出机只用 `O(log² n)` 工作带，那是**另一台机器**（把递归二分
   的过程写进一条单独的工作带），它的空间账不在本文件里。
   本文件给的是：**某个具体非确定机跑 `t` 步，它自己的带子最多铺开多少格**。
   这个数就是 `CfgCode.encCfg_lt` 里那个 `nS`（编码界里的「总格数上界」）。
2. 本文件**不含** Savitch 的空间模拟，也不含 `NP ⊆ PSPACE` 的任何声称。
3. 增长是**精确的**：单步 `≤ +1`，且「恰好 `+1`」只发生在把头移出已写区域、
   在尽头补 `blank` 的时候（见 §2 的五条等式：停在原地、在区域内左右走都不长，
   只有左端/右端越界才长一格）。
4. 边界已机检（§6）：`t = 0`（`space` 不变）、空输入 `x = []`（`init.space = 1`）、
   `stepN` 返回空表（死路：`NRun (t+1) = []`，定理的前件不可满足 ⇒ 真空成立）、
   左端越界（`move` 补 `blank`，空间 `+1`）。

## 1. 结论清单

| 定理 | 内容 |
|---|---|
| `Cfg.space`（复用 `SpaceSim`） | 带子格数 `= 左长 + 右长 + 1` |
| `space_move_stay` / `..._left_nil` / `..._left_cons` / `..._right_nil` / `..._right_cons` | 单步的**精确**空间公式（不涨 / 涨 1） |
| `space_move_eq_or_succ` | 单步：`= space` 或 `= space + 1`（二选一） |
| `space_move_le` | 单步 `≤ space + 1` |
| `space_succ_le` | 同一条，写成卡上的 `stepN` 成员形式 |
| `space_nstep_le` | `NStep` 的每个后继：`≤ space + 1` |
| `space_nrun_le` | `t` 步后：`≤ 初值 + t` |
| `space_le_init_add_steps` | 同上，起点取 `M.init x` |
| `space_le_of_budget` | 恰好 `2^k` 步：`≤ init.space + 2^k` |
| `space_le_of_time_le` | 步数 `t ≤ 2^k`：`≤ init.space + 2^k` |
| `space_le_of_budget_abs` | 绝对形式：`≤ |x| + 1 + 2^k` |
| `init_space_nil` / `init_space_cons` / `init_space_le` | 初始格局的空间：`1` / `|x|` / `≤ |x| + 1` |

## 2. 与 `CfgCode` / `SpaceAccounting` 的接口

`CfgCode.encCfg_lt` / `encCfg_lt_nS` 的界用的是 `c.left.length + c.right.length + 1`，
正是 `Cfg.space`（`CfgCode` 里是展开写的；N125 的 `SpaceAccounting.log2_encCfg_le`
已经把它当 `nS` 用）。于是「跑 `t` 步后 `space ≤ |x| + 1 + t`」直接翻译成
「编码 `encCfg c < |Q| * (cellBase ^ (|x| + 1 + t) + 1)`」——`encCfg_lt_nS`
的 `hS` 前提从此有了供给者。本文件只提供这条供给（逐步账），
不重复 N125 的 `log₂` 算术。
-/
import PvsNP.NondetTM
import PvsNP.SpaceSim
import Mathlib.Tactic

namespace PvsNP

/-! ## §1 空间（复用 `SpaceSim.Cfg.space`，不重定义） -/

/-- `Cfg.space` 的展开式（`SpaceSim` 里是 `left.length + 1 + right.length`；
这里换成加法次序，便于 `omega` 统一处理）。
⚠️ 这是「这台机器的带子上写了多少格」，不是「工作带空间」。 -/
theorem space_unfold {Q Γ : Type} (c : Cfg Q Γ) :
    Cfg.space c = c.left.length + c.right.length + 1 := by
  simp [Cfg.space]
  omega

namespace NTM

/-! ## §2 单步的精确空间公式

`move` 只有三个分支，逐个算清楚：

* `stay`：什么都不动，空间不变；
* `left`：左带有内容就左移进区域（空间不变），左带空就在右边补 `blank`（`+1`）；
* `right`：对称。

所以「单步 `≤ +1`」不是估出来的，是**五个等式**拼出来的。 -/

section Move

variable {Q Γ : Type}

/-- 停在原地：空间**不变**。 -/
theorem space_move_stay (M : NTM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.move s l a r Dir.stay).space = (⟨s, l, a, r⟩ : Cfg Q Γ).space := rfl

/-- 左移到左带之外（左带空）：右带补一格，空间**恰好 `+1`**。 -/
theorem space_move_left_nil (M : NTM Q Γ) (s : Q) (a : Γ) (r : List Γ) :
    (M.move s [] a r Dir.left).space = (⟨s, [], a, r⟩ : Cfg Q Γ).space + 1 := by
  rw [space_unfold, space_unfold]
  simp only [NTM.move, List.length_cons, List.length_nil]
  omega

/-- 左移进左带（左带非空）：空间**不变**。 -/
theorem space_move_left_cons (M : NTM Q Γ) (s : Q) (b : Γ) (l' : List Γ) (a : Γ)
    (r : List Γ) :
    (M.move s (b :: l') a r Dir.left).space = (⟨s, b :: l', a, r⟩ : Cfg Q Γ).space := by
  rw [space_unfold, space_unfold]
  simp only [NTM.move, List.length_cons]
  omega

/-- 右移到右带之外（右带空）：左带补一格，空间**恰好 `+1`**。 -/
theorem space_move_right_nil (M : NTM Q Γ) (s : Q) (l : List Γ) (a : Γ) :
    (M.move s l a [] Dir.right).space = (⟨s, l, a, []⟩ : Cfg Q Γ).space + 1 := by
  cases l with
  | nil =>
    rw [space_unfold, space_unfold]
    simp [NTM.move]
  | cons b l' =>
    rw [space_unfold, space_unfold]
    simp only [NTM.move, List.length_cons, List.length_nil]

/-- 右移进右带（右带非空）：空间**不变**。 -/
theorem space_move_right_cons (M : NTM Q Γ) (s : Q) (l : List Γ) (a : Γ) (b : Γ)
    (r' : List Γ) :
    (M.move s l a (b :: r') Dir.right).space = (⟨s, l, a, b :: r'⟩ : Cfg Q Γ).space := by
  rw [space_unfold, space_unfold]
  simp only [NTM.move, List.length_cons]
  omega

/-- **二选一的紧版**：单步之后，空间要么不变，要么恰好 `+1`。
（`≤ +1` 是它的推论；这比「估一个上界」强。） -/
theorem space_move_eq_or_succ (M : NTM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) :
    (M.move s l a r d).space = (⟨s, l, a, r⟩ : Cfg Q Γ).space ∨
      (M.move s l a r d).space = (⟨s, l, a, r⟩ : Cfg Q Γ).space + 1 := by
  cases d with
  | stay => exact Or.inl (space_move_stay M s l a r)
  | left =>
    cases l with
    | nil => exact Or.inr (space_move_left_nil M s a r)
    | cons b l' => exact Or.inl (space_move_left_cons M s b l' a r)
  | right =>
    cases r with
    | nil => exact Or.inr (space_move_right_nil M s l a)
    | cons b r' => exact Or.inl (space_move_right_cons M s l a b r')

/-- **单步增长 `≤ +1`**（由 §2 的五个等式直接得到）。 -/
theorem space_move_le (M : NTM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M.move s l a r d).space ≤ (⟨s, l, a, r⟩ : Cfg Q Γ).space + 1 := by
  rcases space_move_eq_or_succ M s l a r d with h | h <;> omega

/-- 卡上的形状：`stepN` 给出的任一后继 `p`，移动后的空间 `≤ 原空间 + 1`。
（`h` 只是把结论对准「真正的转移」；测度本身只依赖 `move`。） -/
theorem space_succ_le (M : NTM Q Γ) (c : Cfg Q Γ) (p : Q × Γ × Dir)
    (_h : p ∈ M.stepN c.state c.head) :
    (M.move p.1 c.left p.2.1 c.right p.2.2).space ≤ c.space + 1 :=
  space_move_le M p.1 c.left p.2.1 c.right p.2.2

end Move

/-! ## §3 走 `t` 步：`space ≤ 初值 + t` -/

section Run

variable {Q Γ : Type} [DecidableEq Q]

/-- `NStep` 的每个后继：空间 `≤` 原空间 `+ 1`。
（接受态自环的后继是自己，`+1` 也成立，只是松了一格。） -/
theorem space_nstep_le (M : NTM Q Γ) {c d : Cfg Q Γ} (h : d ∈ M.NStep c) :
    d.space ≤ c.space + 1 := by
  by_cases hacc : c.state = M.accept
  · rw [NTM.nstep_accept M hacc] at h
    obtain rfl : d = c := by simpa using h
    omega
  · rw [NTM.nstep_not_accept M hacc] at h
    obtain ⟨p, -, hp⟩ := List.mem_map.1 h
    rw [← hp]
    exact space_move_le M p.1 c.left p.2.1 c.right p.2.2

/-- **累积账**：走后 `t` 步落在后继集里的格局，空间 `≤ 初值 + t`。
（对 `t` 归纳；每步用 `space_nstep_le`。） -/
theorem space_nrun_le (M : NTM Q Γ) (t : ℕ) {c₀ c : Cfg Q Γ}
    (h : c ∈ M.NRun t c₀) : c.space ≤ c₀.space + t := by
  induction t generalizing c with
  | zero =>
    obtain rfl : c = c₀ := by simpa [NTM.NRun] using h
    omega
  | succ t ih =>
    rw [show M.NRun (t + 1) c₀ = (M.NRun t c₀).flatMap M.NStep from rfl] at h
    obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 h
    have h1 : e.space ≤ c₀.space + t := ih he
    have h2 : c.space ≤ e.space + 1 := space_nstep_le M hd
    omega

/-- `t = 0` 的边界：空间**不变**（等号，不是 `≤`）。 -/
theorem space_nrun_zero (M : NTM Q Γ) {c₀ c : Cfg Q Γ} (h : c ∈ M.NRun 0 c₀) :
    c.space = c₀.space := by
  obtain rfl : c = c₀ := by simpa [NTM.NRun] using h
  rfl

/-- 起点取初始格局：`t` 步后 `space ≤ init.space + t`。 -/
theorem space_le_init_add_steps (M : NTM Q Γ) (x : List Bool) (t : ℕ) {c : Cfg Q Γ}
    (h : c ∈ M.NRun t (M.init x)) : c.space ≤ (M.init x).space + t :=
  space_nrun_le M t h

end Run

/-! ## §4 初始格局的空间（`x = []` 与 `x = b :: bs`） -/

section Init

variable {Q Γ : Type}

/-- 空输入：`init []` 的左带、右带都空，`space = 1`。 -/
theorem init_space_nil (M : NTM Q Γ) : (M.init ([] : List Bool)).space = 1 := by
  simp [NTM.init, Cfg.space]

/-- 非空输入：头下是第一格输入，右带是其余 `|x| - 1` 格，`space = |x|`。 -/
theorem init_space_cons (M : NTM Q Γ) (b : Bool) (bs : List Bool) :
    (M.init (b :: bs)).space = bs.length + 1 := by
  simp [NTM.init, Cfg.space, List.length_map]
  omega

/-- 统一上界：`init.space ≤ |x| + 1`（空输入时取等，非空时多松一格）。 -/
theorem init_space_le (M : NTM Q Γ) (x : List Bool) :
    (M.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => rw [init_space_nil]; simp
  | cons b bs => rw [init_space_cons]; simp

end Init

/-! ## §5 与时间预算接上（Savitch「时间换空间」的另一半账） -/

section Budget

variable {Q Γ : Type} [DecidableEq Q]

/-- 恰好 `2^k` 步：`space ≤ init.space + 2^k`。 -/
theorem space_le_of_budget (M : NTM Q Γ) (x : List Bool) (k : ℕ) {c : Cfg Q Γ}
    (h : c ∈ M.NRun (2 ^ k) (M.init x)) :
    c.space ≤ (M.init x).space + 2 ^ k :=
  space_le_init_add_steps M x (2 ^ k) h

/-- 步数 `t ≤ 2^k` 的版本（不必恰好走满）：同样 `≤ init.space + 2^k`。 -/
theorem space_le_of_time_le (M : NTM Q Γ) (x : List Bool) {t k : ℕ} (ht : t ≤ 2 ^ k)
    {c : Cfg Q Γ} (h : c ∈ M.NRun t (M.init x)) :
    c.space ≤ (M.init x).space + 2 ^ k := by
  have h1 := space_le_init_add_steps M x t h
  omega

/-- **绝对形式**：步数 `≤ 2^k` ⇒ `space ≤ |x| + 1 + 2^k`。
这就是「空间 `= |x| + O(时间)`」在单指数时间预算下的落地句。 -/
theorem space_le_of_budget_abs (M : NTM Q Γ) (x : List Bool) {t k : ℕ} (ht : t ≤ 2 ^ k)
    {c : Cfg Q Γ} (h : c ∈ M.NRun t (M.init x)) :
    c.space ≤ x.length + 1 + 2 ^ k := by
  have h1 := space_le_init_add_steps M x t h
  have h2 := init_space_le M x
  omega

end Budget

/-! ## §6 边界自检（逐条 `example` 钉住） -/

section Boundary

/-- 一个 `stepN` 恒空、`accept ≠ start` 的死路机。 -/
def deadMachine : NTM Bool Bool where
  start := false
  accept := true
  blank := false
  inp := id
  stepN := fun _ _ => []

/-- 边界 1：`t = 0`，空间不变（等号）。 -/
example : ∀ (c : Cfg Bool Bool) (_ : c ∈ deadMachine.NRun 0 (deadMachine.init [])),
    c.space = (deadMachine.init []).space :=
  fun _ h => space_nrun_zero deadMachine h

/-- 边界 2：空输入 `x = []`，`init.space = 1`。 -/
example : (deadMachine.init []).space = 1 := init_space_nil deadMachine

/-- 边界 3：死路 —— `NStep` 空 ⇒ 一步之后后继集为空。 -/
example : deadMachine.NRun 1 (deadMachine.init []) = [] := by
  simp [NTM.NRun, NTM.NStep, deadMachine, NTM.init]

/-- 边界 3'：`③` 的前件在这样的机上不可满足，所以定理**真空成立**。 -/
example (c : Cfg Bool Bool) (h : c ∈ deadMachine.NRun 1 (deadMachine.init [])) :
    c.space ≤ (deadMachine.init []).space + 1 :=
  space_le_init_add_steps deadMachine [] 1 h

/-- 边界 4：左端越界 —— `move` 补 `blank`，空间恰好 `+1`，且落点是新格。 -/
example : (NTM.move (M := deadMachine) false [] true [] Dir.left).space =
    (⟨false, [], true, []⟩ : Cfg Bool Bool).space + 1 :=
  space_move_left_nil deadMachine false true []

/-- 边界 4'：同一步的具体数值：`1 → 2`。 -/
example : (NTM.move (M := deadMachine) false [] true [] Dir.left).space = 2 := by
  rw [space_move_left_nil deadMachine false true []]
  simp [Cfg.space]

/-- 边界 4''：右端越界同理。 -/
example : (NTM.move (M := deadMachine) false [] true [] Dir.right).space = 2 := by
  rw [space_move_right_nil deadMachine false [] true]
  simp [Cfg.space]

/-- 边界 5：区域内部左右走**不涨**（左带非空 / 右带非空）。 -/
example : (NTM.move (M := deadMachine) false [true] false [] Dir.left).space =
    (⟨false, [true], false, []⟩ : Cfg Bool Bool).space :=
  space_move_left_cons deadMachine false true [] false []

/-- 边界 6：`2^k` 步预算 + 空输入 ⇒ `space ≤ 1 + 2^k`（绝对式取 `|x| = 0`）。 -/
example (k : ℕ) (c : Cfg Bool Bool) (h : c ∈ deadMachine.NRun (2 ^ k) (deadMachine.init [])) :
    c.space ≤ 0 + 1 + 2 ^ k :=
  space_le_of_budget_abs (M := deadMachine) (x := []) (t := 2 ^ k) (k := k) le_rfl h

end Boundary

/-! ## §7 公理自证 -/

#print axioms space_move_eq_or_succ
#print axioms space_move_le
#print axioms space_nstep_le
#print axioms space_nrun_le
#print axioms space_nrun_zero
#print axioms space_le_init_add_steps
#print axioms init_space_nil
#print axioms init_space_cons
#print axioms init_space_le
#print axioms space_le_of_budget
#print axioms space_le_of_time_le
#print axioms space_le_of_budget_abs

end NTM

end PvsNP
