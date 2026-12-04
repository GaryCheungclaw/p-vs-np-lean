/-
# E38：交合成（`MachineAndCombine`）的**具体实例** —— 乘积构造

## 0. 前提（必须先说）

E25（`PvsNP/PolyNTIMEClosure.lean`）**源码当前不编译**：它 `open PvsNP.NondetTMReal`
并依赖 `NondetTM` 的 `nQ/nΓ/stepN` 字段、`C`、`run`、`Halted`、4 参 `AcceptsWithin`。
现行 `PvsNP/NondetTMReal.lean` 的 `NondetTM (Q Γ)` 是另一套 API
（`δ : Q → Γ → Finset`、`reach`、3 参 `AcceptsWithin`），且 `namespace PvsNP.NondetTMReal`
根本不存在。所以 E25 的 `MachineAndCombine` 只活在**过期 olean** 里
（编译日志见 `/tmp/pnp3/RESULT_E38.md`）。本文件直接对**现行 API** 造同一个数学对象。

## 1. 构造（乘积构造：状态对 × 共用一条带）

单带模型里「两台机各自独立带子」写不进 `Cfg Q Γ`（只有一条带）。但对
**只读、且头同步**的机器，共用一条带是**精确**的：两台机都不写带，带内容恒等于
输入编码；只要两台机每步走同一方向，单头就同时是两台机的头。本文件两台机都走
`right, stay`，所以乘积机的带子就是两台机共同的带子 —— 不需要编码/模拟层。

* 状态 = 状态对 `(q₁,q₂)`（`Fin 4 × Fin 4`，**不加编码**，无 `div/mod` 引理）；
* 单步 = 同时步进两台机（`δ` 各一次），方向取共同方向；
* 接受 = `(3,3)`（**两台都接受才算接受**）；拒绝 = `(2,2)`；
* 停机 = 两台都无出边（终态 `δ = ∅`）；
* 界 = `max T₁ T₂ = 2`。

## 2. 两台具体机（同字母表 `Fin 3`：`0` 空白，`1` = false，`2` = true）

* `M1` 认「首符号是 true」：第 1 步把首符号记进状态（1 是 / 2 否）；
* `M2` 认「第二个符号是 true」：第 1 步无条件右移，第 2 步读第二格判定。

交集 = `{x | x₀ = true ∧ x₁ = true}`：**非空**（`[true,true]`），且是两边的
**真子集**（`[true] ∈ L1 \ L2`，`[false,true] ∈ L2 \ L1`）。

## 3. 边界（降级清单见报告）

* 本文件证的是**这一对具体机器**的交合成（逐输入 `decide` 机检），
  不是 E25 的全称 `MachineAndCombine`；一般输入上的接受刻画与全称版都未证。
* 零 `sorry` / `admit` / 新增 `axiom`。
-/

import PvsNP.NTMonotone
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace PvsNP.PolyNTIMEAndInstance

open PvsNP

/-! ## 1. 字母表与状态字面值 -/

def bitSym (b : Bool) : Fin 3 := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩
def a0 : Fin 3 := ⟨0, by omega⟩
def a1 : Fin 3 := ⟨1, by omega⟩
def a2 : Fin 3 := ⟨2, by omega⟩
def f0 : Fin 4 := ⟨0, by omega⟩
def f1 : Fin 4 := ⟨1, by omega⟩
def f2 : Fin 4 := ⟨2, by omega⟩
def f3 : Fin 4 := ⟨3, by omega⟩

theorem bitSym_true : bitSym true = a2 := rfl
theorem bitSym_false : bitSym false = a1 := rfl

/-! ## 2. 两台具体机器 -/

/-- `M1` 认「首符号是 true」。0 读 `a`：`a=2` → 1，否则 → 2（右移）；
状态 1 → 3（接受）；状态 2 停机（拒绝）。 -/
def M1 : NondetTM (Fin 4) (Fin 3) where
  start := f0
  accept := f3
  reject := f2
  blank := a0
  inp := bitSym
  δ := fun q a =>
    if (q : Nat) = 0 then
      (if (a : Nat) = 2 then {(a, Dir.right, f1)} else {(a, Dir.right, f2)})
    else if (q : Nat) = 1 then {(a, Dir.stay, f3)}
    else ∅

/-- `M2` 认「第二个符号是 true」。0 无条件右移；状态 1 读 `a`：`a=2` → 3，否则 → 2。 -/
def M2 : NondetTM (Fin 4) (Fin 3) where
  start := f0
  accept := f3
  reject := f2
  blank := a0
  inp := bitSym
  δ := fun q a =>
    if (q : Nat) = 0 then {(a, Dir.right, f1)}
    else if (q : Nat) = 1 then
      (if (a : Nat) = 2 then {(a, Dir.stay, f3)} else {(a, Dir.stay, f2)})
    else ∅

/-! ## 3. 乘积机（状态对，共用一条带） -/

/-- 乘积机 `andM`：状态 `(q₁,q₂)`；三个**活**状态，其余无出边（停机）。 -/
def andM : NondetTM (Fin 4 × Fin 4) (Fin 3) where
  start := (f0, f0)
  accept := (f3, f3)
  reject := (f2, f2)
  blank := a0
  inp := bitSym
  δ := fun q a =>
    if q.1 = f0 ∧ q.2 = f0 then
      {(a, Dir.right, (if (a : Nat) = 2 then f1 else f2, f1))}
    else if q.1 = f1 ∧ q.2 = f1 then
      {(a, Dir.stay, (f3, if (a : Nat) = 2 then f3 else f2))}
    else if q.1 = f2 ∧ q.2 = f1 then
      {(a, Dir.stay, (f2, if (a : Nat) = 2 then f3 else f2))}
    else ∅

/-! ## 4. 机检桥：接受 = 某步的后继集里出现接受态 -/

/-- 显式路径 ⇒ `AcceptsWithin`。 -/
theorem accepts_of_mem {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {M : NondetTM Q Γ} {x : List Bool} {n : ℕ} {c : Cfg Q Γ}
    (hc : c ∈ M.reach n (M.init x)) (h : c.state = M.accept) :
    M.AcceptsWithin x n :=
  ⟨n, le_rfl, c, hc, h⟩

/-- 三步以内都没有接受态 ⇒ 不在 2 步内接受。 -/
theorem not_accepts_two {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {M : NondetTM Q Γ} {x : List Bool}
    (h0 : (M.reach 0 (M.init x)).filter (fun c => c.state = M.accept) = ∅)
    (h1 : (M.reach 1 (M.init x)).filter (fun c => c.state = M.accept) = ∅)
    (h2 : (M.reach 2 (M.init x)).filter (fun c => c.state = M.accept) = ∅) :
    ¬ M.AcceptsWithin x 2 := by
  rintro ⟨k, hk, c, hc, hacc⟩
  interval_cases k
  · have hm : c ∈ (M.reach 0 (M.init x)).filter (fun c => c.state = M.accept) := by
      simp [hc, hacc]
    rw [h0] at hm; simp at hm
  · have hm : c ∈ (M.reach 1 (M.init x)).filter (fun c => c.state = M.accept) := by
      simp [hc, hacc]
    rw [h1] at hm; simp at hm
  · have hm : c ∈ (M.reach 2 (M.init x)).filter (fun c => c.state = M.accept) := by
      simp [hc, hacc]
    rw [h2] at hm; simp at hm

/-! ## 5. 逐输入机检（全部 `decide`，无手工转移表） -/

/-- `M1` 接受 `[true,true]`（首符号 true）。 -/
theorem m1_accepts_tt : NondetTM.AcceptsWithin M1 [true, true] 2 :=
  accepts_of_mem (M := M1) (n := 2) (c := (⟨f3, [a2], a2, []⟩ : Cfg (Fin 4) (Fin 3)))
    (by decide) rfl

theorem m1_accepts_t : NondetTM.AcceptsWithin M1 [true] 2 :=
  accepts_of_mem (M := M1) (n := 2) (c := (⟨f3, [a2], a0, []⟩ : Cfg (Fin 4) (Fin 3)))
    (by decide) rfl

theorem m1_rejects_f : ¬ NondetTM.AcceptsWithin M1 [false] 2 :=
  not_accepts_two (M := M1) (x := [false]) (by decide) (by decide) (by decide)

/-- `M2` 接受 `[true,true]`（第二位 true）。 -/
theorem m2_accepts_tt : NondetTM.AcceptsWithin M2 [true, true] 2 :=
  accepts_of_mem (M := M2) (n := 2) (c := (⟨f3, [a2], a2, []⟩ : Cfg (Fin 4) (Fin 3)))
    (by decide) rfl

theorem m2_accepts_ft : NondetTM.AcceptsWithin M2 [false, true] 2 :=
  accepts_of_mem (M := M2) (n := 2) (c := (⟨f3, [a1], a2, []⟩ : Cfg (Fin 4) (Fin 3)))
    (by decide) rfl

/-- `M2` 拒绝 `[true]`（没有第二位）。 -/
theorem m2_rejects_t : ¬ NondetTM.AcceptsWithin M2 [true] 2 :=
  not_accepts_two (M := M2) (x := [true]) (by decide) (by decide) (by decide)

/-- `M2` 拒绝空输入。 -/
theorem m2_rejects_nil : ¬ NondetTM.AcceptsWithin M2 [] 2 :=
  not_accepts_two (M := M2) (x := []) (by decide) (by decide) (by decide)

/-- 乘积机接受 `[true,true]`（两台都接受）。 -/
theorem and_accepts_tt : NondetTM.AcceptsWithin andM [true, true] 2 :=
  accepts_of_mem (M := andM) (n := 2)
    (c := (⟨(f3, f3), [a2], a2, []⟩ : Cfg (Fin 4 × Fin 4) (Fin 3))) (by decide) rfl

/-- 乘积机拒绝 `[true]`（`M2` 拒绝 → AND 拒绝）。 -/
theorem and_rejects_t : ¬ NondetTM.AcceptsWithin andM [true] 2 :=
  not_accepts_two (M := andM) (x := [true]) (by decide) (by decide) (by decide)

/-- 乘积机拒绝 `[false,true]`（`M1` 拒绝 → AND 拒绝）。 -/
theorem and_rejects_ft : ¬ NondetTM.AcceptsWithin andM [false, true] 2 :=
  not_accepts_two (M := andM) (x := [false, true]) (by decide) (by decide) (by decide)

/-- 乘积机拒绝空输入。 -/
theorem and_rejects_nil : ¬ NondetTM.AcceptsWithin andM [] 2 :=
  not_accepts_two (M := andM) (x := []) (by decide) (by decide) (by decide)

/-! ## 6. 防退化：交集非空且真子集 -/

/-- 交集非空：`[true,true]` 被两台同时接受，也被乘积机接受。 -/
theorem inter_nonempty :
    NondetTM.AcceptsWithin M1 [true, true] 2 ∧
      NondetTM.AcceptsWithin M2 [true, true] 2 ∧
      NondetTM.AcceptsWithin andM [true, true] 2 :=
  ⟨m1_accepts_tt, m2_accepts_tt, and_accepts_tt⟩

/-- 真子集一：`[true]` 被 `M1` 接受、被 `M2` 与乘积机拒绝。 -/
theorem strict_subset_M2 :
    NondetTM.AcceptsWithin M1 [true] 2 ∧
      ¬ NondetTM.AcceptsWithin M2 [true] 2 ∧
      ¬ NondetTM.AcceptsWithin andM [true] 2 :=
  ⟨m1_accepts_t, m2_rejects_t, and_rejects_t⟩

/-- 真子集二：`[false,true]` 被 `M2` 接受、被 `M1` 与乘积机拒绝。 -/
theorem strict_subset_M1 :
    ¬ NondetTM.AcceptsWithin M1 [false, true] 2 ∧
      NondetTM.AcceptsWithin M2 [false, true] 2 ∧
      ¬ NondetTM.AcceptsWithin andM [false, true] 2 :=
  ⟨not_accepts_two (M := M1) (x := [false, true]) (by decide) (by decide) (by decide),
    m2_accepts_ft, and_rejects_ft⟩

/-- 空输入两台都拒绝（乘积机也拒绝，见 `and_rejects_nil`）。 -/
theorem nil_both_reject :
    ¬ NondetTM.AcceptsWithin M1 [] 2 ∧ ¬ NondetTM.AcceptsWithin M2 [] 2 :=
  ⟨not_accepts_two (M := M1) (x := []) (by decide) (by decide) (by decide),
   not_accepts_two (M := M2) (x := []) (by decide) (by decide) (by decide)⟩

end PvsNP.PolyNTIMEAndInstance

#print axioms PvsNP.PolyNTIMEAndInstance.accepts_of_mem
#print axioms PvsNP.PolyNTIMEAndInstance.not_accepts_two
#print axioms PvsNP.PolyNTIMEAndInstance.inter_nonempty
#print axioms PvsNP.PolyNTIMEAndInstance.strict_subset_M1
#print axioms PvsNP.PolyNTIMEAndInstance.strict_subset_M2
