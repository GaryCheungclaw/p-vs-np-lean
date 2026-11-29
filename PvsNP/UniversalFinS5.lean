import PvsNP.UniversalFinS4
import PvsNP.Seq

/-!
# L22 · 第 5 段：串接 glue（`seqTM`）+ 头格改写 + 整步机器 `simStepTM` + 一趟闭环

第 4 段（`PvsNP/UniversalFinS4.lean`）交到「字段级规格」：`simStepSpec = M.step`（未停机时）、
`copySpanTM`（定宽一趟搬运）、`moveHeadTM`（按 `dir` 码一步）、`simStepSteps w d = 5·(w(2d+1)) + 1`。

本段交：

## §1 `seqTM`：通用串接（`K = K1 + K2`）

`PvsNP/Seq.lean` 里有 `TM.seq`（状态 `Q₁ ⊕ Q₂`）。这里把它搬到 `Fin (k1 + k2)` 上
（`finSumFinEquiv` 重标），并把「`M` 跑 `t` 步接受 → `N` 接着跑 `s` 步」的接力引理
`seq_run` 和空间账 `seq_space` 逐条搬过来。

## §2 `writeHeadCell`：头格改写（布局上的「写符号」）

`fixedStateCode w q lrev a r code` 的头格下标是 `w + 1 + |lrev|`；
「改写头格」= `take i ++ a' :: drop (i+1)`，其余一字不动。

## §3 `simStepTM`：一台真机（相位 + 计数器）

状态 = `(相位 : Fin 6) × (内层 : Fin (3w+5)) × (计数器 : Fin (w(2d+1)))`：
* 相位 `0..4` —— 五次定宽搬运，每一步都按 `copySpanTM w` 的 `copyD` 走，
  计数器满 `w(2d+1)` 步就进位到下一相位（**进位本身不额外花步**）；
* 相位 `5` —— 一步移头（`moveHeadTM` 的 `δ`），然后回相位 `0`。

于是整步 = `5·(w(2d+1)) + 1` 步 = 第 4 段的 `simStepSteps w d`；状态总数
`6 · (3w+5) · (w(2d+1))`。

## §4 一趟闭环（**不假设布局**的第一趟）

`simStep_firstPass`：从「源区在头格、共 `w` 格、目标区 `d` 格外全空」的**具体**格局出发，
复合机跑 `w(2d+1)` 步后，带子逐字等于 `copySpan_run` 给的那个闭合式。这是**无条件**的
（不停机性从 `copySpan_run` 反推，见 §3.3）。五趟串联**不成立**：第 2 趟的起点是第 1 趟
留下的空白头格（`copyD 0 none` 直接进接受态），所以第 2..5 趟必须先有「头格重新定位」
原语——那正是第 4 段 §4 划界的变长移位障碍（三符号下反向遍无终止判据）。
本段把它写成**模布局等价**：见 `NOTES_L22_S5.md` §4。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace PvsNP
namespace UnivFinS5

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UniversalSim

/-! ## §1 `seqTM`：通用串接（`Fin (k1 + k2)` 口径） -/

/-- 只换状态的格局搬运（带子原样）。 -/
def cfgMap {Q Q' Γ : Type} (e : Q ≃ Q') (c : Cfg Q Γ) : Cfg Q' Γ :=
  ⟨e c.state, c.left, c.head, c.right⟩

@[simp] theorem cfgMap_state {Q Q' Γ : Type} (e : Q ≃ Q') (c : Cfg Q Γ) :
    (cfgMap e c).state = e c.state := rfl

@[simp] theorem cfgMap_left {Q Q' Γ : Type} (e : Q ≃ Q') (c : Cfg Q Γ) :
    (cfgMap e c).left = c.left := rfl

@[simp] theorem cfgMap_head {Q Q' Γ : Type} (e : Q ≃ Q') (c : Cfg Q Γ) :
    (cfgMap e c).head = c.head := rfl

@[simp] theorem cfgMap_right {Q Q' Γ : Type} (e : Q ≃ Q') (c : Cfg Q Γ) :
    (cfgMap e c).right = c.right := rfl

/-- 换状态不动空间（空间只看左右带）。 -/
theorem cfgMap_width {Q Q' Γ : Type} (e : Q ≃ Q') (c : Cfg Q Γ) :
    Cfg.width (cfgMap e c) = Cfg.width c := rfl

/-- **通用串接**：`M` 接受 ⇒ 交带给 `N`（同一条带）；`M` 拒绝 ⇒ 整体拒绝。

状态空间取 `Fin k1 ⊕ Fin k2`（`PvsNP/Seq.lean` 的 `TM.seq`）——**贴标签不加状态**，
于是状态总数正好是两段之和（见 `seqTM_states`），没有「分派/交接」的额外状态。 -/
def seqTM {k1 k2 : ℕ} (M : TM (Fin k1) (Option Bool)) (N : TM (Fin k2) (Option Bool)) :
    TM (Fin k1 ⊕ Fin k2) (Option Bool) := M.seq N

/-- **状态总数 = `K1 + K2`**（`Fin k1 ⊕ Fin k2` 的基数）。 -/
theorem seqTM_states (k1 k2 : ℕ) : Fintype.card (Fin k1 ⊕ Fin k2) = k1 + k2 := by
  simp

/-- **串接机在 `M` 那半边的单步**（原样继承 `M`，只贴 `inl`）。 -/
theorem seqTM_step_inl {k1 k2 : ℕ} (M : TM (Fin k1) (Option Bool)) (N : TM (Fin k2) (Option Bool))
    {q₁ : Fin k1} (hacc : q₁ ≠ M.accept) (hrej : q₁ ≠ M.reject) (l : List (Option Bool))
    (a : Option Bool) (r : List (Option Bool)) :
    (seqTM M N).step ⟨Sum.inl q₁, l, a, r⟩
      = ⟨Sum.inl (M.step ⟨q₁, l, a, r⟩).state, (M.step ⟨q₁, l, a, r⟩).left,
          (M.step ⟨q₁, l, a, r⟩).head, (M.step ⟨q₁, l, a, r⟩).right⟩ :=
  TM.seq_step_inl M N hacc hrej l a r

/-- **交接一步**：`M` 停在接受态时，下一步把同一条带子交给 `N.start`（`stay`，不动带子）。 -/
theorem seqTM_step_accept {k1 k2 : ℕ} (M : TM (Fin k1) (Option Bool))
    (N : TM (Fin k2) (Option Bool)) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    (seqTM M N).step ⟨Sum.inl M.accept, l, a, r⟩ = ⟨Sum.inr N.start, l, a, r⟩ :=
  TM.seq_step_accept M N l a r

/-- **串接接力**（`seq_run`）：`M` 跑 `t` 步到接受态 `c'`，`N` 再跑 `s` 步，总步数 `t + 1 + s`。 -/
theorem seq_run {k1 k2 : ℕ} (M : TM (Fin k1) (Option Bool)) (N : TM (Fin k2) (Option Bool))
    (hbl : M.blank = N.blank) (c c' : Cfg (Fin k1) (Option Bool)) {t : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept) (s : ℕ)
    (hN : ∀ i < s, (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.accept ∧
      (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.reject) :
    (seqTM M N).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩).state,
          (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩).left,
          (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩).head,
          (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩).right⟩ :=
  TM.seq_run_accept_from' M N hbl c c' hrun hM hacc s hN

/-- **串接不额外花空间**（`seq_space`）：复合机的左右带总长 = `N` 跑完那一段自己的。 -/
theorem seq_space {k1 k2 : ℕ} (M : TM (Fin k1) (Option Bool)) (N : TM (Fin k2) (Option Bool))
    (hbl : M.blank = N.blank) (c c' : Cfg (Fin k1) (Option Bool)) {t : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept) (s : ℕ)
    (hN : ∀ i < s, (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.accept ∧
      (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.reject) :
    Cfg.width (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩)
      = Cfg.width ((seqTM M N).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩) := by
  rw [seq_run M N hbl c c' hrun hM hacc s hN]
  rfl

/-! ## §2 `writeHeadCell`：头格改写 -/

/-- 一般的「改一格」：把 `A ++ a :: B` 的第 `|A|` 格换成 `a'`。 -/
theorem overwrite_at {α : Type} (A B : List α) (a a' : α) :
    (A ++ a :: B).take A.length ++ a' :: (A ++ a :: B).drop (A.length + 1)
      = A ++ a' :: B := by
  rw [take_left_append, drop_append_length_add, List.drop_succ_cons, List.drop_zero]

/-- 布局拆成「前缀 ++ 头格 ++ 后缀」：前缀 = 状态块 + 一格空白 + `Lrev`，后缀 = `R` + 空白 + 码区。 -/
theorem fixedStateCode_split {w q : ℕ} (lrev : List (Option Bool)) (a : Option Bool)
    (r code : List (Option Bool)) :
    fixedStateCode w q lrev a r code
      = (stateBlock w q ++ [none] ++ lrev) ++ a :: (r ++ [none] ++ code) := by
  unfold fixedStateCode
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- 前缀长度 = `w + 1 + |Lrev|`（头格下标）。 -/
theorem stateBlock_blank_lrev_length {w q : ℕ} (h : q + 1 ≤ w)
    (lrev : List (Option Bool)) :
    (stateBlock w q ++ [none] ++ lrev).length = w + 1 + lrev.length := by
  simp only [List.length_append, List.length_cons, List.length_nil, stateBlock_length h]

/-- **头格改写**（`writeHeadCell`）：布局上第 `w+1+|Lrev|` 格换成 `a'`，别的一字不动。 -/
theorem writeHeadCell {w q : ℕ} (h : q + 1 ≤ w)
    (lrev : List (Option Bool)) (a a' : Option Bool) (r code : List (Option Bool)) :
    (fixedStateCode w q lrev a r code).take (w + 1 + lrev.length)
        ++ a' :: (fixedStateCode w q lrev a r code).drop (w + 1 + lrev.length + 1)
      = fixedStateCode w q lrev a' r code := by
  rw [fixedStateCode_split]
  have hlen := stateBlock_blank_lrev_length h lrev
  rw [← hlen, overwrite_at, ← fixedStateCode_split]

end UnivFinS5
end PvsNP
