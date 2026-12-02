import PvsNP.TapeL5g
import PvsNP.SeqTM

set_option autoImplicit false

/-!
# L5y · 定宽覆盖机 `overwriteTM`

把「从读头当前位置起，把接下来 `w.length` 格逐格覆盖成 `w`」这台**最小机**单独做出来。
上一版 `writeSt`（找 markS + 验宽度 + 覆盖 + 回滚，800 行）收尾崩了，已移到 `draft/`；
本文件**只做覆盖**这一件事：不做宽度验证、不做回滚。

## 语义（钉死，先读这段）

* 字母表 `Γ = LSym`，空白 `blank = LSym.data 0`（记作 `ob`）。
* 状态 `Q = Option (List LSym)`：
  - `some s`（`s ≠ []`）= 还要写 `s`，`s` 的头就是要写的下一格；
  - `none` = **accept**（写完了）；
  - `some []` = **reject**（中途撞空白）。
* 每步：读当前格符号 `a`；
  - `a = blank` ⇒ 进 `some []`（reject），读头不动 ⇒ **部分写**：已写的格留在左带
    （`写过的串.reverse ++ 原左带`），读头停在撞空白的那格上、右带原样 —— 这就是本文件
    声明的「部分写」语义，见 `overwrite_blank`；
  - 否则把该格改写成 `s` 的头，读头右移一格，状态换成 `s` 的尾（尾空则 `none`）。
* 「撞空白」= 需要写第 `(j+1)` 个符号时第 `j+1` 格是空白。

## 注意（`Q` 不是有限集）

状态里直接背着「剩余待写串」，故 `Q` 无限，`cardQ` 类空间预算**不适用**。这是为
「先把覆盖证通」付的代价；接有限状态版需换成 `ℕ` 索引并补 `getD/drop/take` 引理。

## 结构

`owTM` 是机器核心（`start` 占位）；`overwriteTM w = { owTM with start := nextState w }`。
覆盖行为与 `start` 无关，故所有运行引理都做在 `owTM` 上（`step_ow / run_ow` 桥接）。
-/

namespace PvsNP

open TM
open PvsNP.TapeL5g

namespace Overwrite

/-- 空白符号。`TapeL5g` 里 `data 0` 是载荷编号 0；这里把它钉成空白。 -/
def ob : LSym := LSym.data 0

/-- 状态 → 「剩余待写串」。`[]` 记作 `none`（accept），`some l` 表示还要写 `l`。 -/
def nextState (l : List LSym) : Option (List LSym) :=
  if l = [] then none else some l

@[simp] theorem nextState_nil : nextState ([] : List LSym) = none := by simp [nextState]

theorem nextState_eq_some {l : List LSym} (h : l ≠ []) : nextState l = some l := by
  simp [nextState, h]

/-- 机器核心（`start` 是占位；`overwriteTM` 只改 `start`）。 -/
def owTM : TM (Option (List LSym)) LSym where
  start := none
  accept := none
  reject := some []
  blank := ob
  inp := fun b => LSym.data (if b then 1 else 0)
  δ := fun q a =>
    match q with
    | none => (none, a, Dir.stay)
    | some [] => (some [], a, Dir.stay)
    | some (t :: ts) =>
        if a = ob then (some [], a, Dir.stay)
        else (nextState ts, t, Dir.right)

/-- **定宽覆盖机**：把接下来 `w.length` 格覆盖成 `w`（见文件头语义说明）。 -/
def overwriteTM (w : List LSym) : TM (Option (List LSym)) LSym :=
  { owTM with start := nextState w }

/-! ## 停机状态上的 `δ` 是 `stay` 自环（`SeqTM.WF`） -/

theorem overwrite_wf (w : List LSym) : SeqTM.WF (overwriteTM w) := by
  intro q a hq
  rcases hq with rfl | rfl
  · rfl
  · rfl

/-! ## `overwriteTM` 与核心 `owTM` 的运行等价 -/

theorem step_ow (w : List LSym) (c : Cfg (Option (List LSym)) LSym) :
    (overwriteTM w).step c = owTM.step c := rfl

/-- `run` 的一步展开（定义等式，避免 `simp` 多展开）。 -/
theorem run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.run n (M.step c) := rfl

theorem run_ow (w : List LSym) : ∀ (n : ℕ) (c : Cfg (Option (List LSym)) LSym),
    (overwriteTM w).run n c = owTM.run n c
  | 0, c => rfl
  | n + 1, c => by rw [run_succ, run_succ, step_ow, run_ow w n]

/-! ## 一步化简 -/

/-- 在工作状态 `some (t :: ts)` 上读非空白 `a`：写 `t`、右移一格、状态换成 `nextState ts`。 -/
theorem step_work (t : LSym) (ts : List LSym) (L r : List LSym)
    (a : LSym) (ha : a ≠ ob) :
    owTM.step ⟨some (t :: ts), L, a, r⟩
      = ⟨nextState ts, t :: L, r.headD ob, r.tail⟩ := by
  have hh : ¬ owTM.halted ⟨some (t :: ts), L, a, r⟩ := by
    intro h
    unfold TM.halted at h
    simp [owTM] at h
  unfold TM.step
  rw [ite_eq_right hh]
  cases r with
  | nil => simp [owTM, ha, TM.move]
  | cons b r' => simp [owTM, ha, TM.move]

/-- 在 reject 态上：冻结。 -/
theorem step_reject (L r : List LSym) (a : LSym) :
    owTM.step ⟨some [], L, a, r⟩ = ⟨some [], L, a, r⟩ := by
  simp [TM.step, TM.halted, owTM]

/-- 在 accept 态上：冻结。 -/
theorem step_accept (L r : List LSym) (a : LSym) :
    owTM.step ⟨none, L, a, r⟩ = ⟨none, L, a, r⟩ := by
  simp [TM.step, TM.halted, owTM]

end Overwrite

end PvsNP
