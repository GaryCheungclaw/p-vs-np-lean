import PvsNP.AskHang

/-!
# F3 · 写回答案位（第三段）：子机结果 → 查询编码的答案位，再回一个可续状态

`NOTES_F1_ASK.md` §1 第三段 / `NOTES_F2_HANG.md`：`hang` 在 `Ctl.after` 上是不动点，
带子是「子机 `b` 步后的带子」，头停在子机交还的位置。本文件做两件事：

1. `writeAns ans blank`：一台 **1 步机**——把当前头格写成 `ans`，然后进状态 `1`
   （不动点、不是 accept/reject ⇒ **可续**）。带子只改一格，查询块不动 ⇒ 可重入。
2. `askAnswer_run`：**整段合成**——检测（`t+1+(k+2)`）▸ 交接 + 跑子机 + 收尾（`1+b+1`）
   ▸ 写回（`1`）。出口形显式：`⟨Ctl.after, [], blank, r'⟩` 接 `⟨1, [], ans, r'⟩`，
   `r'` 里仍是原查询块。

## 写回目标格（F1 交接卡的约定，逐字执行）

`pending` 时刻的带子是 `⟨[], M.blank, r'⟩`（`scan_run` 的产物）：头格就是「答案格」，
右带 `r'` 的第一格是查询块原头。所以写回 = **写当前头格**，前提是子机跑完**归位**
（`hrest`：带子原样交还、头仍在答案格）。这条前提同时兑现 F1 §2 第 2 条规则
（查询块写回后原样留在带上）。

## 关于 accept / reject → 1 / 0

`hang` 把「子机接受」和「子机拒绝」都收敛到 `Ctl.after`（带子不动，见 `step_finish` /
`step_reject`），**没有把那一比特带进状态**。所以本文件把该比特交给调用方：
`hang_run_st` 的 `st` 参数 + `hst : st = S.accept ∨ st = S.reject` 决定终端态，
`askAnswer_run` 再吃一个字母 `ans : Γ`。于是

* 子机接受（`st = S.accept`）⇒ 传 `ans = 1 字母`；
* 子机拒绝（`st = S.reject`）⇒ 传 `ans = 0 字母`。

两条路径的带子演化逐字相同（`step_finish` / `step_reject` 都是「一步 stay 到 after」），
差别只在 `ans`。若要把比特**从状态里读出来**，得让 `hang` 的 `after` 承载一比特——
那是改 F2 文件（本棒不许），故此处按「调用方按 `hst` 选字母」处理，并在 NOTES 里记账。

## 步数

写回段 `1` 步（`writeAns_run`：`run (m+1)` 恒等于出口形，即常数步 + 可续任意 `m` 步）。
整段：`(t + 1 + (k + 2) + (1 + b + 1)) + 1`。
-/

namespace PvsNP

namespace AskWriteBack

open TM

/-! ## 1. 写回机：1 步写一格，然后停在可续态 -/

/-- 写回机（状态：`0 = 写`、`1 = 可续（不动点）`、`2 = accept`、`3 = reject`）。
`δ 0 c = (1, ans, stay)`：只改头格一个字母，不动带子其余部分。 -/
def writeAns {Γ : Type} (ans : Γ) (blank : Γ) : TM (Fin 4) Γ where
  start := 0
  accept := 2
  reject := 3
  blank := blank
  inp := fun b => if b then ans else blank
  δ q c := if q = 0 then (1, ans, Dir.stay) else (1, c, Dir.stay)

section WriteAns

variable {Γ : Type} (ans blank : Γ)

/-- 单步：写 `ans`、进状态 `1`、头不动。 -/
theorem writeAns_step (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAns ans blank).step ⟨(0 : Fin 4), l, a, r⟩ = ⟨1, l, ans, r⟩ := by
  have hnh : ¬ (writeAns ans blank).halted ⟨(0 : Fin 4), l, a, r⟩ := by
    simp only [TM.halted, writeAns]
    decide
  rw [TM.step, if_neg hnh]
  simp [writeAns, TM.move]

/-- 状态 `1` 是不动点（可续）。 -/
theorem writeAns_step_fixed (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAns ans blank).step ⟨(1 : Fin 4), l, a, r⟩ = ⟨1, l, a, r⟩ := by
  have hnh : ¬ (writeAns ans blank).halted ⟨(1 : Fin 4), l, a, r⟩ := by
    simp only [TM.halted, writeAns]
    decide
  rw [TM.step, if_neg hnh]
  simp [writeAns, TM.move]

/-- 从可续态起跑任意步：原地不动。 -/
theorem writeAns_run_fixed (m : ℕ) (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAns ans blank).run m ⟨(1 : Fin 4), l, a, r⟩ = ⟨1, l, a, r⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [AskHang.run_succ, ih, writeAns_step_fixed]

/-- **写回主引理**：从 `0` 起、`m+1` 步（任意 `m ≥ 0`）后必在 `⟨1, l, ans, r⟩`。
即「常数 1 步 + 之后停住」。 -/
theorem writeAns_run (m : ℕ) (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAns ans blank).run (m + 1) ⟨(0 : Fin 4), l, a, r⟩ = ⟨1, l, ans, r⟩ := by
  induction m with
  | zero =>
    show (writeAns ans blank).step ⟨(0 : Fin 4), l, a, r⟩ = _
    exact writeAns_step ans blank l a r
  | succ m _ =>
    rw [show m + 1 + 1 = m + 2 by omega]
    show (writeAns ans blank).run (m + 1) ((writeAns ans blank).step ⟨(0 : Fin 4), l, a, r⟩) = _
    rw [writeAns_step ans blank l a r]
    exact writeAns_run_fixed ans blank (m + 1) l ans r

/-- **不停机**：写回机在整段（任意步）都不落在自己的 accept/reject。 -/
theorem writeAns_noHalt (m : ℕ) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (writeAns ans blank).halted
        ((writeAns ans blank).run m ⟨(0 : Fin 4), l, a, r⟩) := by
  cases m with
  | zero =>
    show ¬ (writeAns ans blank).halted ⟨(0 : Fin 4), l, a, r⟩
    simp only [TM.halted, writeAns]
    decide
  | succ m =>
    rw [writeAns_run ans blank m l a r]
    show ¬ (writeAns ans blank).halted ⟨(1 : Fin 4), l, ans, r⟩
    simp only [TM.halted, writeAns]
    decide

end WriteAns

/-! ## 2. 整段合成：检测 ▸ 挂子机 ▸ 写回 -/

section Compose

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)

/-- 子机「归位」规格（写回段吃的东西）：跑 `b` 步后停在终端态 `st`，且把带子**原样**交还
（头仍停在答案格、查询块不动）。F1 §2 第 2 条规则的 Lean 形。 -/
def Restores (S : TM Qs Γ) (b : ℕ) (blank : Γ) (st : Qs) : Prop :=
  ∀ r', S.run b ⟨S.start, [], blank, r'⟩ = ⟨st, [], blank, r'⟩

/-- 通用收尾版 `hang_run`：终端态是 `st`（`st = S.accept` 或 `= S.reject`），
带子逐字是子机 `b` 步后的带子。accept 直接退化成 `AskHang.hang_run`。 -/
theorem hang_run_st (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (st : Qs) (hst : st = S.accept ∨ st = S.reject)
    (hterm : ∀ r' : List Γ, (S.run b ⟨S.start, [], M.blank, r'⟩).state = st) :
    ∃ r' : List Γ,
      (AskHang.hang M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
          ((AskHang.hang M ask S).init x)
        = ⟨Sum.inr AskHang.Ctl.after, (S.run b ⟨S.start, [], M.blank, r'⟩).left,
            (S.run b ⟨S.start, [], M.blank, r'⟩).head,
            (S.run b ⟨S.start, [], M.blank, r'⟩).right⟩ := by
  obtain ⟨r', hpre⟩ := AskHang.hang_pre_run M ask S x t k h hask hacc hrej hbuf hlen hhead
  refine ⟨r', ?_⟩
  rw [show t + 1 + (k + 2) + (1 + b + 1) = (t + 1 + (k + 2)) + (1 + b + 1) by omega,
    TM.run_add, hpre]
  rw [show 1 + b + 1 = (1 + b) + 1 by omega, AskHang.run_succ (M := AskHang.hang M ask S) (1 + b),
    AskHang.run_dispatch_sub M ask S hbl r' b (hb r')]
  simp only [hterm r']
  rcases hst with h1 | h1
  · rw [h1]; exact AskHang.step_finish M ask S _ _ _
  · rw [h1]; exact AskHang.step_reject M ask S _ _ _

/-- **整段合成（主定理）**：

前提 = `hang_pre_run` 的前提 + `hbl` + 子机界内不撞 accept/reject + **子机归位**
（`hrest`：跑 `b` 步后带子原样交还、终端态 `st`、头仍在答案格）。

结论 = `∃ r'`（= 原查询块），整段 `t+1+(k+2)+(1+b+1)` 步后落 `⟨after, [], blank, r'⟩`，
再 1 步写回得 `⟨1, [], ans, r'⟩`——答案格 = `ans`，查询块 `r'` 原封不动，状态 `1` 可续。 -/
theorem askAnswer_run (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (st : Qs) (hst : st = S.accept ∨ st = S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨st, [], M.blank, r'⟩)
    (ans : Γ) :
    ∃ r' : List Γ,
      (AskHang.hang M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
          ((AskHang.hang M ask S).init x)
        = ⟨Sum.inr AskHang.Ctl.after, [], M.blank, r'⟩ ∧
      (writeAns ans M.blank).run 1 ⟨(0 : Fin 4), [], M.blank, r'⟩
        = ⟨1, [], ans, r'⟩ := by
  obtain ⟨r', hrun⟩ := hang_run_st M ask S x t k b h hask hacc hrej hbuf hlen hhead hbl hb
    st hst (fun r' => by simpa using congrArg Cfg.state (hrest r'))
  exact ⟨r', by simpa only [hrest r'] using hrun,
    by simpa using writeAns_run ans M.blank 0 [] M.blank r'⟩

set_option linter.unusedSectionVars false in
/-- 出口后继续跑（可续性）：从写回出口 `⟨1, [], ans, r'⟩` 再走任意 `m` 步原样。 -/
theorem askAnswer_continue (r' : List Γ) (ans : Γ) (m : ℕ) :
    (writeAns ans M.blank).run m ⟨1, [], ans, r'⟩ = ⟨1, [], ans, r'⟩ :=
  writeAns_run_fixed ans M.blank m [] ans r'

/-- 挂接段（`pending` 之后）不撞 `hang` 的 halt；写回段不撞写回机的 halt。 -/
theorem askAnswer_noHalt (hbl : M.blank = S.blank) (r' : List Γ) (b : ℕ) (ans : Γ) :
    (∀ i ≤ 1 + b + 1,
        ¬ (AskHang.hang M ask S).halted
            ((AskHang.hang M ask S).run i ⟨Sum.inr AskHang.Ctl.pending, [], M.blank, r'⟩)) ∧
      (∀ i, ¬ (writeAns ans M.blank).halted
            ((writeAns ans M.blank).run i ⟨(0 : Fin 4), [], M.blank, r'⟩)) :=
  ⟨AskHang.hang_noHalt M ask S hbl r' b, fun i => writeAns_noHalt ans M.blank i [] M.blank r'⟩

end Compose

/-! ## 3. 小例（`decide`）：两层机都最简，整段真跑一遍 -/

namespace Smoke
/-- 最简子机（接受）：`start = accept = 0` ⇒ 带子原样、立刻接受（`Vb = 0`）。 -/
def idleAcc : TM (Fin 3) Bool where
  start := 0
  accept := 0
  reject := 1
  blank := false
  inp := id
  δ := fun _ a => (0, a, Dir.stay)

/-- 最简子机（拒绝）：`start = reject = 0`（`Vb = 0`）。 -/
def idleRej : TM (Fin 3) Bool where
  start := 0
  accept := 1
  reject := 0
  blank := false
  inp := id
  δ := fun _ a => (0, a, Dir.stay)

/-- 整段（`oneAsk`，`t=1`、`k=0`、`b=0`）：检测 4 + 交接 1 + 子机 0 + 收尾 1 = 6 步到 `after`。 -/
example : (AskHang.hang AskDevice.Smoke.oneAsk 2 idleAcc).run 6
    ((AskHang.hang AskDevice.Smoke.oneAsk 2 idleAcc).init [true])
      = (⟨Sum.inr AskHang.Ctl.after, [], false, [true]⟩ :
          Cfg (Fin 4 ⊕ AskHang.Ctl (Fin 3)) Bool) := by
  decide

/-- 接上写回（接受 ⇒ 答案位写 `true`）：1 步 → `⟨1, [], true, [true]⟩`。 -/
example : (writeAns true false).run 1 ⟨(0 : Fin 4), [], false, [true]⟩
    = ⟨1, [], true, [true]⟩ := by
  decide

/-- 拒绝侧：整段后带子同样原样（`6` 步），写回 `false` 得答案位 `0`。 -/
example : (AskHang.hang AskDevice.Smoke.oneAsk 2 idleRej).run 6
    ((AskHang.hang AskDevice.Smoke.oneAsk 2 idleRej).init [true])
      = (⟨Sum.inr AskHang.Ctl.after, [], false, [true]⟩ :
          Cfg (Fin 4 ⊕ AskHang.Ctl (Fin 3)) Bool) := by
  decide

/-- 出口可续：从 `⟨1, [], true, [true]⟩` 再跑 4 步原样。 -/
example : (writeAns true false).run 4 ⟨(1 : Fin 4), [], true, [true]⟩
    = ⟨1, [], true, [true]⟩ := by
  decide

/-- 写回机整段不停机（`decide` 版）。 -/
example : ¬ (writeAns true false).halted
    ((writeAns true false).run 3 ⟨(0 : Fin 4), [], false, [true]⟩) := by
  decide

end Smoke

end AskWriteBack

end PvsNP

#print axioms PvsNP.AskWriteBack.writeAns_step
#print axioms PvsNP.AskWriteBack.writeAns_run
#print axioms PvsNP.AskWriteBack.writeAns_noHalt
#print axioms PvsNP.AskWriteBack.hang_run_st
#print axioms PvsNP.AskWriteBack.askAnswer_run
#print axioms PvsNP.AskWriteBack.askAnswer_noHalt
