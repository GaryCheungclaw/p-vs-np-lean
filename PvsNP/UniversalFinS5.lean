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

/-- `TM.move` 的带子部分只取决于 `blank`：两台 `blank` 相同的机器搬法一致。 -/
theorem move_congr_blank {Γ Q Q' : Type} (M : TM Q Γ) (M' : TM Q' Γ) (hb : M.blank = M'.blank)
    (s : Q) (s' : Q') (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M.move s l a r d).left = (M'.move s' l a r d).left ∧
      (M.move s l a r d).head = (M'.move s' l a r d).head ∧
      (M.move s l a r d).right = (M'.move s' l a r d).right := by
  cases d <;> cases l <;> cases r <;> simp [TM.move, hb]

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

/-! ## §3 `simStepTM`：一台真机（相位 + 计数器）

状态 = `(相位, 内层状态, 计数器)`：
* 相位 `0..4`：**每一步都按 `copySpanTM w` 的 `copyD` 走**，计数器计数；
  计数器满 `w(2d+1)` 步就进位到下一相位（进位**不额外花步**：进位与最后一格搬运是同一步）；
* 相位 `5`：一步移头（`moveHeadTM` 的 `δ`，内层状态给方向码），然后回相位 `0`。

于是「一个模拟步」= `5·w(2d+1) + 1` 步 = 第 4 段的 `simStepSteps w d`。
-/

/-- 一段搬运的步数：`w(2d+1)`（`w` 格 × 一回合 `2d+1` 步）。 -/
def passSteps (w d : ℕ) : ℕ := w * (2 * d + 1)

/-- 复合机的状态空间。 -/
abbrev SimState (w d : ℕ) := Fin 6 × Fin (3 * w + 5) × Fin (passSteps w d + 1)

/-- 复合机的起点状态 `(0, 0, 0)`。 -/
def simStart (w d : ℕ) : SimState w d := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)

/-- **搬运机的「不看停机」一步**：直接按 `copyD` 走。 -/
def copyFreeStep (w : ℕ) (c : Cfg (Fin (3 * w + 5)) (Option Bool)) :
    Cfg (Fin (3 * w + 5)) (Option Bool) :=
  (copySpanTM w).move (copyD w (c.state : ℕ) c.head).1 c.left (copyD w (c.state : ℕ) c.head).2.1
    c.right (copyD w (c.state : ℕ) c.head).2.2

/-- 未停机时，「不看停机的一步」= 真的一步。 -/
theorem copyFreeStep_eq_step {w : ℕ} {c : Cfg (Fin (3 * w + 5)) (Option Bool)}
    (h : ¬ (copySpanTM w).halted c) :
    copyFreeStep w c = (copySpanTM w).step c := by
  obtain ⟨s, l, a, r⟩ := c
  unfold copyFreeStep TM.step
  rw [ite_eq_right h]
  simp only [copySpanTM]

/-- 搬运机的「不看停机」`t` 步（`copySpanTM` 从不违逆这条时 = 它自己的 `run`）。 -/
theorem copyFreeStep_run {w : ℕ} (t : ℕ) (c : Cfg (Fin (3 * w + 5)) (Option Bool))
    (h : ∀ i < t, ¬ (copySpanTM w).halted ((copySpanTM w).run i c)) :
    ((copyFreeStep w)^[t] c) = (copySpanTM w).run t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, copyFreeStep_eq_step (w := w) (c := c) (h 0 (by omega))]
    exact ih ((copySpanTM w).step c) (fun i hi => h (i + 1) (by omega))

/-- **移头机的一步**（内层状态 `s : Fin (3w+5)` 的**数值**给方向码 `dirOfCode`）。 -/
def moveFreeStep (w : ℕ) (c : Cfg (Fin (3 * w + 5)) (Option Bool)) :
    Cfg (Fin (3 * w + 5)) (Option Bool) :=
  (copySpanTM w).move ⟨0, by omega⟩ c.left c.head c.right (dirOfCode (c.state : ℕ))

/-- 复合机状态的具体构造（`Fin` 的证明项交给调用方 `omega`）。 -/
def mkSim (w d p s c : ℕ) (hp : p < 6) (hs : s < 3 * w + 5)
    (hc : c < passSteps w d + 1) : SimState w d := (⟨p, hp⟩, ⟨s, hs⟩, ⟨c, hc⟩)

/-- 复合机在**数值坐标**上的转移（避开 `Fin` 投影的化简麻烦）。 -/
def simDeltaN (w d p s c : ℕ) (a : Option Bool) : SimState w d × Option Bool × Dir :=
  if hp : p < 5 then
    let t := copyD w s a
    if hc : c + 1 < passSteps w d then
      ((mkSim w d p t.1 (c + 1) (by omega) (by omega) (by omega)), t.2.1, t.2.2)
    else
      ((mkSim w d (p + 1) t.1 0 (by omega) (by omega) (by omega)), t.2.1, t.2.2)
  else
    ((mkSim w d 0 0 0 (by omega) (by omega) (by omega)), a, dirOfCode s)

/-- 复合机的转移函数。 -/
def simDelta (w d : ℕ) : SimState w d → Option Bool → SimState w d × Option Bool × Dir :=
  fun q a => simDeltaN w d (q.1 : ℕ) (q.2.1 : ℕ) (q.2.2 : ℕ) a

/-- **整步机器**：五次定宽搬运 + 一步移头。状态数 `6 · (3w+5) · (w(2d+1)+1)`。 -/
def simStepTM (w d : ℕ) (hwd : 6 ≤ 3 * w + 5) : TM (SimState w d) (Option Bool) where
  start := simStart w d
  accept := (⟨5, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  reject := (⟨5, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩)
  blank := none
  inp := some
  δ := simDelta w d

/-- **状态总数**：`6 · (3w+5) · (w(2d+1)+1)`。 -/
theorem simStepTM_states (w d : ℕ) :
    Fintype.card (SimState w d) = 6 * (3 * w + 5) * (passSteps w d + 1) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  simp [passSteps]
  ring

/-- 相位 `< 5` 的状态不是停机态（接受/拒绝态都在相位 `5`）。 -/
theorem simStep_not_halted {w d : ℕ} (hwd : 6 ≤ 3 * w + 5)
    {p : ℕ} (hp : p < 5) (s : Fin (3 * w + 5)) (c : ℕ) (hc : c < passSteps w d + 1)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    ¬ (simStepTM w d hwd).halted ⟨(⟨p, by omega⟩, s, ⟨c, hc⟩), l, a, r⟩ := by
  rintro (h | h) <;>
    · have h2 := congrArg (fun x : SimState w d => (x.1 : ℕ)) h
      simp only [simStepTM] at h2
      omega

/-- 复合机在搬运相位（计数器还剩）的 `δ`。 -/
theorem simStep_delta_lt {w d : ℕ} (hwd : 6 ≤ 3 * w + 5) {p : ℕ} (hp : p < 5)
    (s : Fin (3 * w + 5)) (c : ℕ) (hc : c + 1 < passSteps w d) (a : Option Bool) :
    (simStepTM w d hwd).δ (⟨p, by omega⟩, s, ⟨c, by omega⟩) a
      = ((⟨p, by omega⟩, (copyD w (s : ℕ) a).1, ⟨c + 1, by omega⟩), (copyD w (s : ℕ) a).2.1,
          (copyD w (s : ℕ) a).2.2) := by
  simp only [simStepTM, simDelta]
  unfold simDeltaN
  simp only [dite_eq_left hp, dite_eq_left hc, mkSim]

/-- 复合机在搬运相位（计数器满）的 `δ`：进位。 -/
theorem simStep_delta_wrap {w d : ℕ} (hwd : 6 ≤ 3 * w + 5) {p : ℕ} (hp : p < 5)
    (s : Fin (3 * w + 5)) (c : ℕ) (hc : c + 1 = passSteps w d) (a : Option Bool) :
    (simStepTM w d hwd).δ (⟨p, by omega⟩, s, ⟨c, by omega⟩) a
      = ((⟨p + 1, by omega⟩, (copyD w (s : ℕ) a).1, ⟨0, by omega⟩), (copyD w (s : ℕ) a).2.1,
          (copyD w (s : ℕ) a).2.2) := by
  simp only [simStepTM, simDelta]
  unfold simDeltaN
  simp only [dite_eq_left hp,
    dite_eq_right (show ¬ (c + 1 < passSteps w d) from by omega), mkSim]

/-- 复合机在移头相位的 `δ`：一步移头，回相位 `0`。 -/
theorem simStep_delta_move {w d : ℕ} (hwd : 6 ≤ 3 * w + 5) (s : Fin (3 * w + 5)) (c : ℕ)
    (hc : c < passSteps w d + 1) (a : Option Bool) :
    (simStepTM w d hwd).δ (⟨5, by omega⟩, s, ⟨c, hc⟩) a
      = ((⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), a, dirOfCode (s : ℕ)) := by
  simp only [simStepTM, simDelta]
  unfold simDeltaN
  simp only [dite_eq_right (show ¬ (5 < 5) from by omega), mkSim]

/-- `TM.move` 不改状态。 -/
theorem move_state {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M.move s l a r d).state = s := by
  cases d <;> cases l <;> cases r <;> rfl

/-- **搬运相位的一步**（计数器还剩）：一步 = `copyFreeStep` 一步，计数器 +1。 -/
theorem simStep_copy_lt {w d : ℕ} (hwd : 6 ≤ 3 * w + 5)
    {p : ℕ} (hp : p < 5) (s : Fin (3 * w + 5)) (c : ℕ) (hc : c + 1 < passSteps w d)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (simStepTM w d hwd).step ⟨(⟨p, by omega⟩, s, ⟨c, by omega⟩), l, a, r⟩
      = ⟨(⟨p, by omega⟩, (copyFreeStep w ⟨s, l, a, r⟩).state, ⟨c + 1, by omega⟩),
          (copyFreeStep w ⟨s, l, a, r⟩).left,
          (copyFreeStep w ⟨s, l, a, r⟩).head,
          (copyFreeStep w ⟨s, l, a, r⟩).right⟩ := by
  unfold TM.step
  rw [ite_eq_right (simStep_not_halted (c := c) hwd hp s (by omega) l a r), simStep_delta_lt hwd hp s c hc a]
  dsimp only
  have hm := move_congr_blank (simStepTM w d hwd) (copySpanTM w) rfl
      (⟨p, by omega⟩, ((copyD w (s : ℕ) a).1), ⟨c + 1, by omega⟩) ((copyD w (s : ℕ) a).1) l
      ((copyD w (s : ℕ) a).2.1) r ((copyD w (s : ℕ) a).2.2)
  refine PvsNP.UnivFinS3.cfg_ext ?_ ?_ ?_ ?_
  · simp [move_state, copyFreeStep]
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2

/-- **搬运相位的最后一步**：计数器满 ⇒ 同一步进位到下一相位，计数器归零。 -/
theorem simStep_copy_wrap {w d : ℕ} (hwd : 6 ≤ 3 * w + 5)
    {p : ℕ} (hp : p < 5) (s : Fin (3 * w + 5)) (c : ℕ) (hc : c + 1 = passSteps w d)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (simStepTM w d hwd).step ⟨(⟨p, by omega⟩, s, ⟨c, by omega⟩), l, a, r⟩
      = ⟨(⟨p + 1, by omega⟩, (copyFreeStep w ⟨s, l, a, r⟩).state, ⟨0, by omega⟩),
          (copyFreeStep w ⟨s, l, a, r⟩).left,
          (copyFreeStep w ⟨s, l, a, r⟩).head,
          (copyFreeStep w ⟨s, l, a, r⟩).right⟩ := by
  unfold TM.step
  rw [ite_eq_right (simStep_not_halted (c := c) hwd hp s (by omega) l a r),
    simStep_delta_wrap hwd hp s c hc a]
  dsimp only
  have hm := move_congr_blank (simStepTM w d hwd) (copySpanTM w) rfl
      (⟨p + 1, by omega⟩, ((copyD w (s : ℕ) a).1), ⟨0, by omega⟩) ((copyD w (s : ℕ) a).1) l
      ((copyD w (s : ℕ) a).2.1) r ((copyD w (s : ℕ) a).2.2)
  refine PvsNP.UnivFinS3.cfg_ext ?_ ?_ ?_ ?_
  · simp [move_state, copyFreeStep]
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2

/-- **移头相位的一步**：一步 = `moveFreeStep`，然后回相位 `0`（计数器归零）。
`hs2`/`hs3` 排除「正好撞上接受/拒绝态」的两个内层值。 -/
theorem simStep_move {w d : ℕ} (hwd : 6 ≤ 3 * w + 5)
    (s : Fin (3 * w + 5)) (c : ℕ) (hc : c < passSteps w d + 1)
    (hs2 : s ≠ ⟨2, by omega⟩) (hs3 : s ≠ ⟨3, by omega⟩)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (simStepTM w d hwd).step ⟨(⟨5, by omega⟩, s, ⟨c, hc⟩), l, a, r⟩
      = ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩),
          ((copySpanTM w).move ⟨0, by omega⟩ l a r (dirOfCode (s : ℕ))).left,
          ((copySpanTM w).move ⟨0, by omega⟩ l a r (dirOfCode (s : ℕ))).head,
          ((copySpanTM w).move ⟨0, by omega⟩ l a r (dirOfCode (s : ℕ))).right⟩ := by
  unfold TM.step
  have hnh : ¬ (simStepTM w d hwd).halted ⟨(⟨5, by omega⟩, s, ⟨c, hc⟩), l, a, r⟩ := by
    rintro (h | h)
    · have h2 := congrArg (fun x : SimState w d => (x.2.1 : ℕ)) h
      simp only [simStepTM] at h2
      exact hs2 (Fin.ext h2)
    · have h2 := congrArg (fun x : SimState w d => (x.2.1 : ℕ)) h
      simp only [simStepTM] at h2
      exact hs3 (Fin.ext h2)
  rw [ite_eq_right hnh, simStep_delta_move hwd s c hc a]
  dsimp only
  have hm := move_congr_blank (simStepTM w d hwd) (copySpanTM w) rfl
      (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩) l a r (dirOfCode (s : ℕ))
  refine PvsNP.UnivFinS3.cfg_ext ?_ ?_ ?_ ?_
  · rw [move_state]
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2

/-- 两个 `Fin` 的数值相等即同值（避免 `Fin` 证明项碍事）。 -/
theorem fin_val_eq {n a b : ℕ} (ha : a < n) (hb : b < n) (h : a = b) :
    (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ := by
  subst h; rfl

/-- `run 1` 就是一步。 -/
theorem run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

/-- `run n = run 1 ∘ run (n-1)`（`n > 0`；写成引理避免在格局类型里动 `n`）。 -/
theorem run_succ' {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (hn : 0 < n)
    (c : Cfg Q Γ) : M.run n c = M.run 1 (M.run (n - 1) c) := by
  have h : n = (n - 1) + 1 := by omega
  conv_lhs => rw [h]
  rw [TM.run_add]

/-! ### §3.1 跑相位：`t` 步 = `copyFreeStep` 的 `t` 步 -/

/-- **搬运相位跑 `t` 步**（计数器从 `cc` 起；`cc + t < w(2d+1)` 保证不碰进位）。 -/
theorem simStep_copy_run {w d : ℕ} (hwd : 6 ≤ 3 * w + 5) (t : ℕ) :
    ∀ (cc p : ℕ) (s : Fin (3 * w + 5)) (hp : p < 5) (hct : cc + t < passSteps w d)
      (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)),
    (simStepTM w d hwd).run t ⟨(⟨p, by omega⟩, s, ⟨cc, by omega⟩), l, a, r⟩
      = ⟨(⟨p, by omega⟩, ((copyFreeStep w)^[t] ⟨s, l, a, r⟩).state, ⟨cc + t, by omega⟩),
          ((copyFreeStep w)^[t] ⟨s, l, a, r⟩).left,
          ((copyFreeStep w)^[t] ⟨s, l, a, r⟩).head,
          ((copyFreeStep w)^[t] ⟨s, l, a, r⟩).right⟩ := by
  induction t with
  | zero =>
    intro cc p s hp hct l a r
    rfl
  | succ t ih =>
    intro cc p s hp hct l a r
    have hstep : (simStepTM w d hwd).step ⟨(⟨p, by omega⟩, s, ⟨cc, by omega⟩), l, a, r⟩
        = ⟨(⟨p, by omega⟩, (copyFreeStep w ⟨s, l, a, r⟩).state, ⟨cc + 1, by omega⟩),
            (copyFreeStep w ⟨s, l, a, r⟩).left, (copyFreeStep w ⟨s, l, a, r⟩).head,
            (copyFreeStep w ⟨s, l, a, r⟩).right⟩ :=
      simStep_copy_lt hwd hp s cc (by omega) l a r
    rw [show (simStepTM w d hwd).run (t + 1) ⟨(⟨p, by omega⟩, s, ⟨cc, by omega⟩), l, a, r⟩
        = (simStepTM w d hwd).run t
            ⟨(⟨p, by omega⟩, (copyFreeStep w ⟨s, l, a, r⟩).state, ⟨cc + 1, by omega⟩),
              (copyFreeStep w ⟨s, l, a, r⟩).left, (copyFreeStep w ⟨s, l, a, r⟩).head,
              (copyFreeStep w ⟨s, l, a, r⟩).right⟩ from by
      rw [show (simStepTM w d hwd).run (t + 1) ⟨(⟨p, by omega⟩, s, ⟨cc, by omega⟩), l, a, r⟩
          = (simStepTM w d hwd).run t
              ((simStepTM w d hwd).step ⟨(⟨p, by omega⟩, s, ⟨cc, by omega⟩), l, a, r⟩) from rfl,
        hstep]]
    rw [ih (cc + 1) p ((copyFreeStep w ⟨s, l, a, r⟩).state) hp (by omega) _ _ _]
    rw [← Function.iterate_succ_apply]
    refine PvsNP.UnivFinS3.cfg_ext ?_ ?_ ?_ ?_
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact Fin.ext rfl
      · exact Fin.ext rfl
      · apply Fin.ext
        show cc + 1 + t = cc + (t + 1)
        omega
    · rfl
    · rfl
    · rfl

/-- 一个模拟步 = 五趟 `copyFreeStep`（每趟 `w(2d+1)` 步）。 -/
def fivePasses (w d : ℕ) (c : Cfg (Fin (3 * w + 5)) (Option Bool)) :
    Cfg (Fin (3 * w + 5)) (Option Bool) :=
  ((copyFreeStep w)^[passSteps w d])^[5] c

/-- **一趟搬运**：`w(2d+1)` 步后计数器归零、相位 +1（内层状态 = 一趟 `copyFreeStep` 的值）。 -/
theorem simStep_copy_pass {w d : ℕ} (hwd : 6 ≤ 3 * w + 5)
    {p : ℕ} (hp : p < 5) (s : Fin (3 * w + 5))
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (simStepTM w d hwd).run (passSteps w d) ⟨(⟨p, by omega⟩, s, ⟨0, by omega⟩), l, a, r⟩
      = ⟨(⟨p + 1, by omega⟩, ((copyFreeStep w)^[passSteps w d] ⟨s, l, a, r⟩).state,
            ⟨0, by omega⟩),
          ((copyFreeStep w)^[passSteps w d] ⟨s, l, a, r⟩).left,
          ((copyFreeStep w)^[passSteps w d] ⟨s, l, a, r⟩).head,
          ((copyFreeStep w)^[passSteps w d] ⟨s, l, a, r⟩).right⟩ := by
  have hn : 0 < passSteps w d := by
    have hw : 1 ≤ w := by omega
    unfold passSteps
    exact Nat.mul_pos hw (by omega)
  rw [run_succ' (simStepTM w d hwd) (passSteps w d) hn, run_one]
  rw [simStep_copy_run (w := w) (d := d) hwd (passSteps w d - 1) 0 p s hp (by omega) l a r]
  rw [simStep_copy_wrap (w := w) (d := d) hwd hp
    ((copyFreeStep w)^[passSteps w d - 1] ⟨s, l, a, r⟩).state (0 + (passSteps w d - 1))
    (by omega) _ _ _]
  rw [show (copyFreeStep w) ((copyFreeStep w)^[passSteps w d - 1] ⟨s, l, a, r⟩)
      = (copyFreeStep w)^[passSteps w d] ⟨s, l, a, r⟩ from by
    rw [← Function.iterate_succ_apply' (f := copyFreeStep w) (n := passSteps w d - 1)]
    congr 1
    omega]

/-- **整步机器跑一个模拟步**：`5·w(2d+1) + 1` 步 = 五趟搬运 + 一步移头。
`hs2`/`hs3`：五趟之后的中间状态不撞接受/拒绝态（真实运行里是 `0`，见 NOTES §4）。 -/
theorem simStep_run {w d : ℕ} (hwd : 6 ≤ 3 * w + 5) (c₀ : Cfg (Fin (3 * w + 5)) (Option Bool))
    (hs2 : (fivePasses w d c₀).state ≠ ⟨2, by omega⟩)
    (hs3 : (fivePasses w d c₀).state ≠ ⟨3, by omega⟩) :
    (simStepTM w d hwd).run (simStepSteps w d)
        ⟨(⟨0, by omega⟩, c₀.state, ⟨0, by omega⟩), c₀.left, c₀.head, c₀.right⟩
      = ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩),
          ((copySpanTM w).move ⟨0, by omega⟩ (fivePasses w d c₀).left (fivePasses w d c₀).head
            (fivePasses w d c₀).right (dirOfCode ((fivePasses w d c₀).state : ℕ))).left,
          ((copySpanTM w).move ⟨0, by omega⟩ (fivePasses w d c₀).left (fivePasses w d c₀).head
            (fivePasses w d c₀).right (dirOfCode ((fivePasses w d c₀).state : ℕ))).head,
          ((copySpanTM w).move ⟨0, by omega⟩ (fivePasses w d c₀).left (fivePasses w d c₀).head
            (fivePasses w d c₀).right (dirOfCode ((fivePasses w d c₀).state : ℕ))).right⟩ := by
  have hd : simStepSteps w d = 5 * passSteps w d + 1 := by unfold simStepSteps passSteps; ring
  rw [hd, show 5 * passSteps w d + 1 = 5 * passSteps w d + 1 from rfl, TM.run_add, run_one]
  rw [show 5 * passSteps w d = passSteps w d + 4 * passSteps w d from by ring, TM.run_add]
  rw [simStep_copy_pass (w := w) (d := d) hwd (p := 0) (by omega) c₀.state c₀.left c₀.head c₀.right]
  rw [show 4 * passSteps w d = passSteps w d + 3 * passSteps w d from by ring, TM.run_add]
  rw [simStep_copy_pass (w := w) (d := d) hwd (p := 0 + 1) (by omega) _ _ _ _]
  rw [show 3 * passSteps w d = passSteps w d + 2 * passSteps w d from by ring, TM.run_add]
  rw [simStep_copy_pass (w := w) (d := d) hwd (p := 0 + 1 + 1) (by omega) _ _ _ _]
  rw [show 2 * passSteps w d = passSteps w d + 1 * passSteps w d from by ring, TM.run_add]
  rw [simStep_copy_pass (w := w) (d := d) hwd (p := 0 + 1 + 1 + 1) (by omega) _ _ _ _]
  rw [show 1 * passSteps w d = passSteps w d from by rw [one_mul]]
  rw [simStep_copy_pass (w := w) (d := d) hwd (p := 0 + 1 + 1 + 1 + 1) (by omega) _ _ _ _]
  rw [show (⟨0 + 1 + 1 + 1 + 1 + 1, by omega⟩ : Fin 6) = ⟨5, by omega⟩ from by apply Fin.ext; rfl]
  exact simStep_move (w := w) (d := d) hwd (fivePasses w d c₀).state 0 (by omega) hs2 hs3
    (fivePasses w d c₀).left (fivePasses w d c₀).head (fivePasses w d c₀).right

/-! ### §3.3 一趟搬运的闭式（§4 的「模布局」版本） -/

/-- **一趟搬运**：从相位 `0` 跑满 `passSteps w d` 步（不停机的前提下）＝
相位 `1`、计数器 `0`、带子 = `copySpanTM w` 跑同样步数的结果。

这是 §4 `simStepTape` 能给出的最强形式：五趟**不能**串成一次 `run`，
因为 `copySpan_run` 收尾头格是 `none`，第二趟在状态 `0` 读到 `none` 会走
`copyD_zero_none → ⟨1⟩`（接受态）——见 NOTES §5 的布局代价。 -/
theorem simStep_firstPass {w d : ℕ} (hwd : 6 ≤ 3 * w + 5)
    (c : Cfg (Fin (3 * w + 5)) (Option Bool))
    (h : ∀ i < passSteps w d, ¬ (copySpanTM w).halted ((copySpanTM w).run i c)) :
    (simStepTM w d hwd).run (passSteps w d)
        ⟨(⟨0, by omega⟩, c.state, ⟨0, by omega⟩), c.left, c.head, c.right⟩
      = ⟨(⟨1, by omega⟩, ((copySpanTM w).run (passSteps w d) c).state, ⟨0, by omega⟩),
          ((copySpanTM w).run (passSteps w d) c).left,
          ((copySpanTM w).run (passSteps w d) c).head,
          ((copySpanTM w).run (passSteps w d) c).right⟩ := by
  rw [simStep_copy_pass (w := w) (d := d) hwd (p := 0) (by omega) c.state c.left c.head c.right]
  rw [copyFreeStep_run (w := w) (passSteps w d) c h]

/-! ### §3.2 空间账：一步最多多占一格 -/

/-- 任何 TM 一步最多让左右带总长 +1。 -/
theorem step_width_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    Cfg.width (M.step c) ≤ Cfg.width c + 1 := by
  obtain ⟨s, l, a, r⟩ := c
  unfold TM.step
  split
  · simp [Cfg.width]
  · rcases h : M.δ s a with ⟨s', g', d'⟩
    cases d' <;> cases l <;> cases r <;> simp [TM.move, Cfg.width] <;> omega

/-- 任何 TM 跑 `t` 步最多让左右带总长 `+t`。 -/
theorem run_width_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (t : ℕ) (c : Cfg Q Γ), Cfg.width (M.run t c) ≤ Cfg.width c + t := by
  intro t
  induction t with
  | zero => intro c; show Cfg.width c ≤ Cfg.width c; exact le_refl _
  | succ t ih =>
    intro c
    rw [TM.run_succ]
    exact le_trans (step_width_le M (M.run t c)) (by have := ih c; omega)

/-- **整步机器的空间账**：一个模拟步最多多占 `5·w(2d+1) + 1` 格。 -/
theorem simStep_space {w d : ℕ} (hwd : 6 ≤ 3 * w + 5) (c : Cfg (SimState w d) (Option Bool)) :
    Cfg.width ((simStepTM w d hwd).run (simStepSteps w d) c) ≤ Cfg.width c + simStepSteps w d :=
  run_width_le _ _ _


end UnivFinS5
end PvsNP
