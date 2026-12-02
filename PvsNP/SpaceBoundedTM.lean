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

/-! ## §2 抽象栈机：编码长度 `space` 与栈高 `height` -/

/-- 抽象栈机格局：控制状态 + 帧栈（每帧是一串符号）。 -/
structure StackCfg (σ : Type) where
  ctrl : σ
  stack : List (List σ)

namespace StackCfg

variable {σ : Type}

/-- **编码长度**：所有帧长度之和 + 1（控制位）。这是「带子占用格数」的抽象版。 -/
def space (c : StackCfg σ) : ℕ := (c.stack.map List.length).sum + 1

/-- **栈高**：帧数。 -/
def height (c : StackCfg σ) : ℕ := c.stack.length

@[simp] theorem space_mk (s : σ) (st : List (List σ)) :
    space ⟨s, st⟩ = (st.map List.length).sum + 1 := rfl

@[simp] theorem height_mk (s : σ) (st : List (List σ)) :
    height ⟨s, st⟩ = st.length := rfl

/-- 压一帧：编码长度加该帧长度（控制位不变）。 -/
theorem space_cons (s s' : σ) (fr : List σ) (st : List (List σ)) :
    space ⟨s', fr :: st⟩ = space ⟨s, st⟩ + fr.length := by
  simp only [space_mk, List.map_cons, List.sum_cons]
  omega

/-- **帧宽 × 栈高 ⇒ 编码长度**：每帧 ≤ `w`、栈高 ≤ `h`，则编码长度 ≤ `h·w + 1`。
这是「常数空间」的算术核心，与步数、机器都无关。 -/
theorem space_le_of_frames {c : StackCfg σ} {w h : ℕ}
    (hw : ∀ fr ∈ c.stack, fr.length ≤ w) (hh : c.height ≤ h) :
    c.space ≤ h * w + 1 := by
  have hsum : ∀ st : List (List σ), (∀ fr ∈ st, fr.length ≤ w) →
      (st.map List.length).sum ≤ st.length * w := by
    intro st
    induction st with
    | nil => intro _; simp
    | cons fr st ih =>
      intro hmem
      have h1 : fr.length ≤ w := hmem fr (by simp)
      have h2 : ∀ g ∈ st, g.length ≤ w := fun g hg => hmem g (by simp [hg])
      have h3 := ih h2
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hsp := hsum c.stack hw
  have hlen : c.stack.length ≤ h := by simpa [height] using hh
  have hfin := Nat.mul_le_mul_right w hlen
  simp only [space]
  omega

end StackCfg

/-! ## §3 帧推进机：常数 `w`（每步新写格数）与 `h`（栈高上限） -/

/-- **帧推进机**：一个抽象 `step`，配显式常数 `w`、`h` 与三条账。

* `space_step`：一步之内编码长度最多涨 `w` 格（时间形状的引擎，无前提）；
* `height_step`：栈高 ≤ `h` 的格局，一步后栈高仍 ≤ `h`（**不变式**）；
* `width_step`：每帧宽 ≤ `w` 的格局，一步后每帧仍 ≤ `w`（**不变式**）。

后两条只在前提成立时保持，不是对任意格局的绝对断言——`idleFrameMachine`
（`w = h = 0`）就是这种「只在空栈上成立」的例子。 -/
structure FrameMachine (σ : Type) where
  step : StackCfg σ → StackCfg σ
  w : ℕ
  h : ℕ
  space_step : ∀ c : StackCfg σ, (step c).space ≤ c.space + w
  height_step : ∀ c : StackCfg σ, c.height ≤ h → (step c).height ≤ h
  width_step : ∀ c : StackCfg σ, (∀ fr ∈ c.stack, fr.length ≤ w) →
    ∀ fr ∈ (step c).stack, fr.length ≤ w

namespace FrameMachine

variable {σ : Type} (F : FrameMachine σ)

/-- 跑 `t` 步。 -/
def run (F : FrameMachine σ) : ℕ → StackCfg σ → StackCfg σ
  | 0, c => c
  | n + 1, c => run F n (F.step c)

/-- **`frames_cells_le`（访问格子上界）**：`t` 步之内编码长度 ≤ 初值 `+ w·t`。

`w` 是显式常数：单带 TM 移植时取 `1`（每步至多新写一格）。
这就是「k 步内访问过的格子数 ≤ 常数 + k」，常数 = 初值编码长度。 -/
theorem frames_cells_le (t : ℕ) (c : StackCfg σ) :
    (F.run t c).space ≤ c.space + F.w * t := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih =>
    rw [show F.run (t + 1) c = F.run t (F.step c) from rfl, Nat.mul_succ]
    calc (F.run t (F.step c)).space ≤ (F.step c).space + F.w * t := ih (F.step c)
      _ ≤ (c.space + F.w) + F.w * t := by
            have := F.space_step c
            omega
      _ = c.space + (F.w * t + F.w) := by omega

/-- **`frames_stack_mono`（栈高界）**：从栈高 ≤ `h` 的格局出发，任何步数后栈高仍 ≤ `h`。
（帧机可以压栈/弹栈，所以这里给的是**不变式上界**，不是逐点单调。） -/
theorem frames_stack_mono (t : ℕ) (c : StackCfg σ) (hc : c.height ≤ F.h) :
    (F.run t c).height ≤ F.h := by
  induction t generalizing c with
  | zero => simpa [run] using hc
  | succ t ih =>
    exact ih (F.step c) (F.height_step c hc)

/-- **`frames_width`（每帧宽界）**：每帧 ≤ `w` 的不变式沿 `run` 保持。 -/
theorem frames_width (t : ℕ) (c : StackCfg σ)
    (hw : ∀ fr ∈ c.stack, fr.length ≤ F.w) :
    ∀ fr ∈ (F.run t c).stack, fr.length ≤ F.w := by
  induction t generalizing c with
  | zero => simpa [run] using hw
  | succ t ih =>
    exact ih (F.step c) (F.width_step c hw)

/-- **`frames_space_le`（常数空间）**：栈高 ≤ `h` 且每帧 ≤ `w` ⇒ 编码长度 ≤ `h·w + 1`，
**与步数无关**。这是「显式栈模拟只占常数格」的真内容；下一段的编译器
要证的正是 `h`/`w` 这两笔真账。 -/
theorem frames_space_le (t : ℕ) (c : StackCfg σ) (hc : c.height ≤ F.h)
    (hw : ∀ fr ∈ c.stack, fr.length ≤ F.w) :
    (F.run t c).space ≤ F.h * F.w + 1 :=
  StackCfg.space_le_of_frames (frames_width F t c hw) (frames_stack_mono F t c hc)

/-- 原地机：`step = id`，`w = h = 0`（不变式只在空栈上成立）。 -/
def idleFrameMachine : FrameMachine Unit where
  step := id
  w := 0
  h := 0
  space_step := by intro c; simp
  height_step := by intro c hc; simpa using hc
  width_step := by intro c hw; simpa using hw

/-- 整帧重写机：每步把栈换成**恰好一帧、宽 1**，故 `w = h = 1`，
编码长度恒 ≤ `1·1 + 1 = 2`。它演示了「每步重写整帧」也只需常数空间。 -/
def rewriteFrameMachine : FrameMachine Unit where
  step := fun _ => ⟨(), [List.replicate 1 ()]⟩
  w := 1
  h := 1
  space_step := by
    intro c
    have hnn : 0 ≤ (c.stack.map List.length).sum := Nat.zero_le _
    simp only [StackCfg.space, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_replicate]
    omega
  height_step := by
    intro c _
    simp [StackCfg.height]
  width_step := by
    intro c _ fr hfr
    have hfr' : fr = List.replicate 1 () := by simpa using hfr
    subst hfr'
    simp

/-- 原地机：`w = 0` 的访问格界（一步都不涨）。 -/
example (c : StackCfg Unit) (t : ℕ) :
    (idleFrameMachine.run t c).space ≤ c.space + 0 * t :=
  idleFrameMachine.frames_cells_le t c

/-- 整帧重写机：从空栈出发，任何步数后带长恒 ≤ 2。 -/
example (t : ℕ) : (rewriteFrameMachine.run t ⟨(), []⟩).space ≤ 2 := by
  have h := rewriteFrameMachine.frames_space_le t ⟨(), []⟩
    (by simp [StackCfg.height]) (by simp)
  have h2 : rewriteFrameMachine.h * rewriteFrameMachine.w + 1 = 2 := rfl
  omega

/-- 两帧、每帧宽 1：编码长度恰为 `2·1 + 1 = 3`（`space_le_of_frames` 取等）。 -/
example : (⟨(), [List.replicate 1 (), List.replicate 1 ()]⟩ : StackCfg Unit).space = 3 := by
  simp [StackCfg.space]

end FrameMachine

/-! ## §4 桥到单带 `TM`：抽象映射 `φ` + 两台机器步的交换 -/

/-- **交换性**：若 `φ` 把 `M` 的一步翻译成帧机的一步，则 `t` 步同步。 -/
theorem frame_comm {Q Γ σ : Type} [DecidableEq Q]
    (M : TM Q Γ) (F : FrameMachine σ) (φ : Cfg Q Γ → StackCfg σ)
    (hstep : ∀ c : Cfg Q Γ, φ (M.step c) = F.step (φ c)) :
    ∀ (t : ℕ) (c : Cfg Q Γ), φ (M.run t c) = F.run t (φ c) := by
  intro t
  induction t with
  | zero => intro c; simp [TM.run, FrameMachine.run]
  | succ t ih =>
    intro c
    simp only [TM.run, FrameMachine.run, ih, hstep]

/-- **带长受帧机控制**：`φ` 与步交换、且带长不超编码长度 ⇒ TM 的带长 ≤ 帧机的带长。 -/
theorem run_space_le_of_frame {Q Γ σ : Type} [DecidableEq Q]
    (M : TM Q Γ) (F : FrameMachine σ) (φ : Cfg Q Γ → StackCfg σ)
    (hstep : ∀ c : Cfg Q Γ, φ (M.step c) = F.step (φ c))
    (hspace : ∀ c : Cfg Q Γ, c.space ≤ (φ c).space)
    (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).space ≤ (φ c).space + F.w * t := by
  have hcomm := frame_comm M F φ hstep t c
  calc (M.run t c).space ≤ (φ (M.run t c)).space := hspace _
    _ = (F.run t (φ c)).space := by rw [hcomm]
    _ ≤ (φ c).space + F.w * t := F.frames_cells_le t (φ c)

/-- **`runInSpace_spec`（时间形状的 `SpaceBounded` 字段）**：

给定抽象映射 `φ`（与 `M.step` 交换、带长不超编码长度）、初值编码 ≤ `B |x|`、
停机步数界 `time`，得到

`SpaceBounded M time (fun n => B n + w·time n)`。

即：**空间界 = 初值常数 + 每步新写常数 × 步数**——帧推进能给的最强形状。 -/
theorem runInSpace_spec {Q Γ σ : Type} [DecidableEq Q]
    (M : TM Q Γ) (F : FrameMachine σ) (φ : Cfg Q Γ → StackCfg σ)
    (B time : ℕ → ℕ)
    (hstep : ∀ c : Cfg Q Γ, φ (M.step c) = F.step (φ c))
    (hspace : ∀ c : Cfg Q Γ, c.space ≤ (φ c).space)
    (hinit : ∀ x : List Bool, (φ (M.init x)).space ≤ B x.length)
    (hhalt : ∀ x : List Bool, M.haltsWithin x (time x.length)) :
    SpaceBounded M time (fun n => B n + F.w * time n) where
  steps_le := hhalt
  cells_le := by
    intro x t ht
    have h1 := run_space_le_of_frame M F φ hstep hspace t (M.init x)
    have h2 := hinit x
    have h3 : F.w * t ≤ F.w * time x.length := Nat.mul_le_mul_left F.w ht
    show (M.run t (M.init x)).space ≤ B x.length + F.w * time x.length
    omega

/-- **`runInSpace_spec_space`（常数空间）**：栈高 ≤ `h`、每帧 ≤ `w` 时，
TM 的带长在整个运行中 ≤ `h·w + 1`，**与步数无关**。 -/
theorem runInSpace_spec_space {Q Γ σ : Type} [DecidableEq Q]
    (M : TM Q Γ) (F : FrameMachine σ) (φ : Cfg Q Γ → StackCfg σ)
    (hstep : ∀ c : Cfg Q Γ, φ (M.step c) = F.step (φ c))
    (hspace : ∀ c : Cfg Q Γ, c.space ≤ (φ c).space)
    (hH : ∀ x : List Bool, (φ (M.init x)).height ≤ F.h)
    (hW : ∀ x : List Bool, ∀ fr ∈ (φ (M.init x)).stack, fr.length ≤ F.w)
    (x : List Bool) (t : ℕ) :
    (M.run t (M.init x)).space ≤ F.h * F.w + 1 := by
  have hcomm := frame_comm M F φ hstep t (M.init x)
  calc (M.run t (M.init x)).space ≤ (φ (M.run t (M.init x))).space := hspace _
    _ = (F.run t (φ (M.init x))).space := by rw [hcomm]
    _ ≤ F.h * F.w + 1 := F.frames_space_le t (φ (M.init x)) (hH x) (hW x)

/-- **常数空间版收口**：把 `runInSpace_spec_space` 包成 `SpaceBounded` 字段形状
（空间界与步数无关）。 -/
theorem spaceBounded_const_of_frame {Q Γ σ : Type} [DecidableEq Q]
    (M : TM Q Γ) (F : FrameMachine σ) (φ : Cfg Q Γ → StackCfg σ)
    (time : ℕ → ℕ)
    (hstep : ∀ c : Cfg Q Γ, φ (M.step c) = F.step (φ c))
    (hspace : ∀ c : Cfg Q Γ, c.space ≤ (φ c).space)
    (hH : ∀ x : List Bool, (φ (M.init x)).height ≤ F.h)
    (hW : ∀ x : List Bool, ∀ fr ∈ (φ (M.init x)).stack, fr.length ≤ F.w)
    (hhalt : ∀ x : List Bool, M.haltsWithin x (time x.length)) :
    SpaceBounded M time (fun _ => F.h * F.w + 1) where
  steps_le := hhalt
  cells_le := by
    intro x t _
    exact runInSpace_spec_space M F φ hstep hspace hH hW x t

/-! ## §5 公理自检 -/

#print axioms SpaceBounded.runInSpace_eq
#print axioms SpaceBounded.acceptsInSpaceBound_eq
#print axioms spaceBounded_of_halts
#print axioms haltRejectTM_spaceBounded
#print axioms StackCfg.space_cons
#print axioms StackCfg.space_le_of_frames
#print axioms FrameMachine.frames_cells_le
#print axioms FrameMachine.frames_stack_mono
#print axioms FrameMachine.frames_width
#print axioms FrameMachine.frames_space_le
#print axioms frame_comm
#print axioms run_space_le_of_frame
#print axioms runInSpace_spec
#print axioms runInSpace_spec_space
#print axioms spaceBounded_const_of_frame

end PvsNP
