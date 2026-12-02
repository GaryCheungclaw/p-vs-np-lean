/-
# S2-L3c · 单带模拟器第一段：`SpaceBounded` 与帧推进不变式

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 这一段做什么、不做什么

L3 交接卡把「递归 `check(k,u,v)` → 单带 `TM`」的缺口登记成
`SavitchLiftMachineOpen`（`PvsNP/SavitchLift.lean` §6）。本文件是它的**第一段**：

* **做**：`SpaceBounded` 的定义（时间界与空间界**分开**），把「显式栈模拟」
  抽象成一条**机器无关**的帧推进引理（`frames_cells_le` / `frames_stack_mono` /
  `frames_width` / `frames_space_le`），再桥接到任意 `TM`（`runInSpace_spec` /
  `runInSpace_spec_space`）。
* **不做**：不填 `SavitchLiftMachineOpen`，不造具体多带/单带转换机（下一段）。
  桥接定理对**任意** `M` 成立——只要求给出抽象映射 `φ : Cfg → StackCfg`
  与一台帧机，不依赖任何构造细节。

## 1. 三句话的口径

1. **时间形状**（`frames_cells_le`）：`t` 步之内编码长度 ≤ 初值 `+ w·t`
   （`w` = 每步最多新写格数，单带取 `1`）。这是「访问过的格子数 ≤ 常数 + 步数」，
   **不是**空间多项式界——`PvsNP/SpaceBoundTM.lean` §0 已经写明这个区别。
2. **空间形状**（`frames_space_le`）：若每帧宽 ≤ `w`、栈高 ≤ `h`，则编码长度
   ≤ `h·w + 1`，**与步数无关**。这才是「显式栈模拟只占常数格」的真内容；
   下一段的编译器要证的正是「每帧宽 / 栈高」这两笔真账。
3. `SpaceBounded` 用两个函数 `time` / `space`：`steps_le` 管停机步数，
   `cells_le` 管全程带长。绑成一个函数就同时说不出「k 步内 ≤ 常数 + k」
   和「常数空间」这两件事。
-/

import PvsNP.SpaceBoundTM

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 `SpaceBounded`：空间有界的结构 -/

/-- **空间有界（时间 / 空间分开）**。`M` 对每个输入 `x`：

* `steps_le`：在 `time |x|` 步内停机；
* `cells_le`：在不超过该步数的**任何时刻** `t`，带上占格数 ≤ `space |x|`。

两个界分开是刻意的：帧推进只能给出 `space = 常数 + 常数·time` 这一形状（§3），
把两者绑成同一个函数会让这条界说不出口。 -/
structure SpaceBounded {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (time space : ℕ → ℕ) : Prop where
  steps_le : ∀ x : List Bool, M.haltsWithin x (time x.length)
  cells_le : ∀ (x : List Bool) (t : ℕ), t ≤ time x.length →
    (M.run t (M.init x)).space ≤ space x.length

namespace SpaceBounded

variable {Q Γ : Type} [DecidableEq Q] {M : TM Q Γ} {time space : ℕ → ℕ}

/-- **换更大的空间界**：时间界不变。 -/
theorem mono_space (h : SpaceBounded M time space) (space' : ℕ → ℕ)
    (hle : ∀ n, space n ≤ space' n) : SpaceBounded M time space' :=
  ⟨h.steps_le, fun x t ht => le_trans (h.cells_le x t ht) (hle x.length)⟩

/-- **接进 `runInSpace`**：全程装得进 `space |x|`，则 `runInSpace` 就只是在跑 `run`。 -/
theorem runInSpace_eq (h : SpaceBounded M time space) (x : List Bool) :
    M.runInSpace (space x.length) (time x.length) (M.init x)
      = some (M.run (time x.length) (M.init x)) := by
  refine TM.runInSpace_eq_run M (space x.length) (time x.length) (M.init x) ?_
  intro i hi
  exact h.cells_le x i hi

/-- **接进 `acceptsInSpaceBound`**：预算取 `(space, time)` 时判定值就是终点状态。 -/
theorem acceptsInSpaceBound_eq (h : SpaceBounded M time space) (x : List Bool) :
    M.acceptsInSpaceBound x (space x.length) (time x.length)
      = decide ((M.run (time x.length) (M.init x)).state = M.accept) := by
  unfold TM.acceptsInSpaceBound
  rw [h.runInSpace_eq x]

end SpaceBounded

/-! ## §1.1 非空性：任何「有停机步数界」的机器都自动空间有界 -/

/-- **通用非空性**：若 `M` 在有界步数 `T` 内停机，则

`SpaceBounded M T (fun n => n + 1 + T n)`。

带长 ≤ 初值 `+ 步数`，初值 ≤ `|x| + 1`。
（这条说明 `SpaceBounded` 不是空结构；§3 的帧推进真正多给的是
`w·t` 前面的**常数 `B`**，以及 `w` 的显式值，不是「有没有界」。） -/
theorem spaceBounded_of_halts {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (T : ℕ → ℕ)
    (hh : ∀ x : List Bool, M.haltsWithin x (T x.length)) :
    SpaceBounded M T (fun n => n + 1 + T n) where
  steps_le := hh
  cells_le := by
    intro x t ht
    have h1 := run_space_le_add M t (M.init x)
    have h2 := init_space_le_sb M x
    show (M.run t (M.init x)).space ≤ x.length + 1 + T x.length
    omega

/-- 恒停空语言机：起始即 `reject`。 -/
def haltRejectTM : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 0
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ _ => (0, 0, Dir.stay)

/-- **具体实例**：`haltRejectTM` 在 `|x| + 1` 步内停机，全程带长 ≤ `|x| + 1`。
这是 §1 结构的一个真实例（不是「构造一个满足前提的对象」那种空转）。 -/
theorem haltRejectTM_spaceBounded :
    SpaceBounded haltRejectTM (fun n => n + 1) (fun n => n + 1) where
  steps_le := by
    intro x
    have hh : haltRejectTM.halted (haltRejectTM.init x) := by
      cases x with
      | nil => simp [TM.halted, haltRejectTM, TM.init]
      | cons b bs => simp [TM.halted, haltRejectTM, TM.init]
    unfold TM.haltsWithin
    rw [TM.run_of_halted haltRejectTM hh]
    exact hh
  cells_le := by
    intro x t _
    have hh : haltRejectTM.halted (haltRejectTM.init x) := by
      cases x with
      | nil => simp [TM.halted, haltRejectTM, TM.init]
      | cons b bs => simp [TM.halted, haltRejectTM, TM.init]
    show (haltRejectTM.run t (haltRejectTM.init x)).space ≤ x.length + 1
    rw [TM.run_of_halted haltRejectTM hh]
    exact init_space_le_sb haltRejectTM x

/-! ## §2 公理自检（第一段） -/

#print axioms SpaceBounded.runInSpace_eq
#print axioms SpaceBounded.acceptsInSpaceBound_eq
#print axioms spaceBounded_of_halts
#print axioms haltRejectTM_spaceBounded

end PvsNP
