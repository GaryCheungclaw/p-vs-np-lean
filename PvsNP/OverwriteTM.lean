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

/-! ## 主运行引理：走过 `pre` 这一段（全部非空白） -/

/-- 从「还剩 `a ++ b` 要写」出发，走 `pre.length + 1` 步（覆盖读头格 + `pre` 各格，
全部非空白）：左带多出 `a.reverse`，状态剩 `b`（空则 accept），读头/右带取自 `rest`。 -/
theorem run_cells (a b : List LSym) (L : List LSym) :
    ∀ (x : LSym) (pre rest : List LSym), a.length = pre.length + 1 →
      x ≠ ob → (∀ c ∈ pre, c ≠ ob) →
      owTM.run (pre.length + 1) ⟨some (a ++ b), L, x, pre ++ rest⟩
        = ⟨nextState b, a.reverse ++ L, rest.headD ob, rest.tail⟩ := by
  intro x pre
  induction pre generalizing a L x with
  | nil =>
      intro rest hlen hx _
      obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hns : some ([t] ++ b) = (some (t :: b) : Option (List LSym)) := by simp
      rw [hns]
      simp only [List.nil_append, List.length_nil]
      rw [run_succ]
      rw [step_work (t := t) (ts := b) (L := L) (r := rest) (a := x) hx]
      rfl
  | cons c cs ih =>
      intro rest hlen hx hpre
      rcases a with _ | ⟨t, a'⟩
      · simp at hlen
      · have hlen' : a'.length = cs.length + 1 := by simpa using hlen
        have ha'ne : a' ≠ [] := by
          intro h; rw [h] at hlen'; simp at hlen'
        have hc : c ≠ ob := hpre c (by simp)
        have hcs : ∀ y ∈ cs, y ≠ ob := fun y hy => hpre y (by simp [hy])
        have hns2 : nextState (a' ++ b) = some (a' ++ b) :=
          nextState_eq_some (fun h => ha'ne (List.append_eq_nil_iff.mp h).1)
        simp only [List.cons_append]
        rw [run_succ]
        rw [step_work (t := t) (ts := a' ++ b) (L := L)
          (r := c :: (cs ++ rest)) (a := x) hx]
        simp only [List.length_cons, List.headD_cons, List.tail_cons]
        rw [hns2]
        rw [ih (a := a') (L := t :: L) (x := c) (rest := rest) hlen' hc hcs]
        simp [List.reverse_cons, List.append_assoc]

/-! ## 定理 1：正常覆盖 -/

/-- 左带+读头+右带的总格数（含读头格）。`SeqTM.cells` 不含读头格，故另记。 -/
def tapeLen (c : Cfg (Option (List LSym)) LSym) : ℕ := c.left.length + 1 + c.right.length

/-- **正常覆盖**：起点右带恰好 `pre`（`pre.length + 1 = w.length`）且整段非空白，
走 `w.length` 步后：状态 accept、左带 = `w.reverse ++ L`、读头落回空白、右带清空。 -/
theorem overwrite_run (w : List LSym) (L : List LSym) (x : LSym) (pre : List LSym)
    (hlen : pre.length + 1 = w.length) (hx : x ≠ ob) (hpre : ∀ c ∈ pre, c ≠ ob) :
    (overwriteTM w).run w.length ⟨nextState w, L, x, pre⟩
      = ⟨none, w.reverse ++ L, ob, []⟩ := by
  have hne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  rw [run_ow, show w.length = pre.length + 1 from by omega]
  rw [nextState_eq_some hne]
  simpa using
    run_cells (a := w) (b := []) (L := L) (x := x) (pre := pre) (rest := [])
      (by omega) hx hpre

/-- **定理 2a：覆盖区宽度不变**。整条带子（`left.reverse ++ head :: right`）在覆盖后
就是 `L ++ w ++ [ob]` —— 原区域 `L ++ [x] ++ pre` 被逐格改写成 `L ++ w`，一格不多一格不少。 -/
theorem overwrite_content (w : List LSym) (L : List LSym) (x : LSym) (pre : List LSym)
    (hlen : pre.length + 1 = w.length) (hx : x ≠ ob) (hpre : ∀ c ∈ pre, c ≠ ob) :
    (overwriteTM w).run w.length ⟨nextState w, L, x, pre⟩
      = ⟨none, w.reverse ++ L, ob, []⟩ :=
  overwrite_run w L x pre hlen hx hpre

/-- **定理 2：格数不增不减**（读头格计入）。

注意精确式子：`tapeLen = tapeLen 初 + 1` —— 那 `+1` 是读头向右跨出原区域后落在的
**新空白格**（单带机的标准语义，不是插入）。覆盖区本身宽度 `|w| = |pre| + 1` 不变。 -/
theorem overwrite_tape_len (w : List LSym) (L : List LSym) (x : LSym) (pre : List LSym)
    (hlen : pre.length + 1 = w.length) (hx : x ≠ ob) (hpre : ∀ c ∈ pre, c ≠ ob) :
    tapeLen ((overwriteTM w).run w.length ⟨nextState w, L, x, pre⟩)
      = tapeLen ⟨nextState w, L, x, pre⟩ + 1 := by
  rw [overwrite_run w L x pre hlen hx hpre]
  simp only [tapeLen, List.length_append, List.length_reverse, List.length_nil]
  omega

/-! ## 定理 3：撞空白 ⇒ reject（部分写语义） -/

/-- **撞空白**：要写 `a ++ b`，其中 `a` 这段（`a.length = pre.length + 1`）能写下去，
下一格却是空白 ⇒ 走 `pre.length + 2` 步后进 reject（`some []`）。

**部分写**：已写的 `a` 留在左带（`a.reverse ++ L`），读头停在撞空白那格上（`head = ob`），
右带 `post` 原样保留 —— 没有回滚，也没有擦除。 -/
theorem overwrite_blank (a b : List LSym) (L : List LSym) (x : LSym)
    (pre post : List LSym) (hlen : a.length = pre.length + 1) (hb : b ≠ [])
    (hx : x ≠ ob) (hpre : ∀ c ∈ pre, c ≠ ob) :
    (overwriteTM (a ++ b)).run (pre.length + 2) ⟨nextState (a ++ b), L, x, pre ++ ob :: post⟩
      = ⟨some [], a.reverse ++ L, ob, post⟩ := by
  have hane : a ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hns : nextState (a ++ b) = some (a ++ b) :=
    nextState_eq_some (fun h => hane (List.append_eq_nil_iff.mp h).1)
  rw [run_ow, hns]
  rw [show pre.length + 2 = (pre.length + 1) + 1 from rfl, TM.run_add, run_succ, TM.run]
  rw [run_cells (a := a) (b := b) (L := L) (x := x) (pre := pre) (rest := ob :: post)
    hlen hx hpre]
  rw [nextState_eq_some hb]
  rcases b with _ | ⟨u, us⟩
  · exact absurd rfl hb
  · simp [TM.step, TM.halted, owTM]

/-! ## 小测（`decide`） -/

/-- 正常覆盖：`[d1,d2]` 覆盖读头格 + 下一格，左带变 `[d2,d1]`，accept。 -/
example :
    (overwriteTM [LSym.data 1, LSym.data 2]).run 2
        ⟨nextState [LSym.data 1, LSym.data 2], [], LSym.data 5, [LSym.data 6]⟩
      = ⟨none, [LSym.data 2, LSym.data 1], ob, []⟩ := by
  decide

/-- 撞空白（部分写）：写第 2 格时撞空白 ⇒ reject，已写的 `d1` 留在左带。 -/
example :
    (overwriteTM [LSym.data 1, LSym.data 2, LSym.data 3]).run 2
        ⟨nextState [LSym.data 1, LSym.data 2, LSym.data 3], [], LSym.data 7, [ob]⟩
      = ⟨some [], [LSym.data 1], ob, []⟩ := by
  decide

end Overwrite

end PvsNP
