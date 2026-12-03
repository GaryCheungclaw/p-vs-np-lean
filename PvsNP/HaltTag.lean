import PvsNP.PtrData

/-!
# N43 独立 halt tag：让「编码格局」能表达「还没停」

## 为什么必须改编码

`BlockLapTM.lean` 的 `encOf` 把「模拟机是不是 accept」编进 `N` 的**外状态**
（`stateTag qa N.accept N.reject q`），而本仓库的 `TM.halted` 就是
`c.state = M.accept ∨ c.state = M.reject`。于是**每个**编码格局都是 `N` 的停机格局：
`N.run i (encOf …) = encOf …`（`encOf_halting`），`hlap` 就退化成
「编码格局一步不动」，任何在预算内从「未接受」翻到「接受」的判定器都不可能满足它
（`not_forall_lapTMData`）。这不是工艺问题，是编码的表达力不够。

## 修法：第三值 halt tag

内部编码 `encH` 的状态是 `(tag, q)`，`tag : Fin 3` 三值：

* `0` = **run**（模拟机还在跑）——此时 `(0, q)` **不是** `simM` 的停机态；
* `1` = **halt-accept**——`(1, M.accept) = (simM M).accept`；
* `2` = **halt-reject**——`(2, M.reject) = (simM M).reject`。

`simM M` 的 `δ`：`tag = 0` 时**照抄** `M.δ`（并把下一状态重新打 tag），否则定住。
带面原封不动地抄过去（同一个字母表 `Fin m`）。于是：

* 逐字共轭：`(simM M).step (encH M c) = encH M (M.step c)`（§3，除 `hne` 外无假设）；
* `(simM M).halted (encH M c) ↔ M.halted c`（`encH_halted_iff`）——
  **编码能表达「未停」**，这是 `encOf` 做不到的；
* 旧接口的死穴消失：编码格局会真的动（§6 的 `≠` 与 `#eval` 数字）。

`VerdictSimulates` 要求状态空间是 `Fin K`，所以 §4 把 `HTag × Fin k` 通过一个等价
`stEq : HTag × Fin k ≃ Fin (3*k)` 搬到 `Fin (3*k)`（搬运用 `Fintype.equivFinOfCardEq`，
只影响状态的编号，不影响任何引理）。

## 接口

`StepData s`（§7）把 `BlockLapGap` 里关于 `N` 的账按新编码重写，`N` 被 `simMT s.M`
**唯一确定**（不再有「换一台机器」的自由度）。`verdictSimulates_of_stepData` 给出
`StepData s → VerdictSimulates s`，链条 `StepData → VerdictSimulates → PSPACE ⊆ DSPACEStrict` 就通了。

## 非平凡实例（硬规则：新 Prop 接口先证实例）

`pickM`（§6）：3 态 2 符号，读头符号 `0` 走 accept、`1` 走 reject，都 `stay`。
它不是退化机（不是 `start = accept = reject`），而且**判定随输入变**：
`[]` 接受、`[true]` 拒绝。`#eval` 报出 tag 序列 `[0,1,1,1]` 与 `[0,2,2,2]`：
第 0 步是 `run`，第 1 步分别翻成 halt-accept / halt-reject。
并且在旧接口下 `¬ Nonempty (LapTMData pickDec)`，在新接口下 `Nonempty (StepData pickDec)`
—— 同一个判定器，换编码就从「不可能」变「可满足」。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

noncomputable section

variable {k m : ℕ}

/-! ## §1 三值 tag -/

/-- 三值 halt tag：`0 = run`、`1 = halt-accept`、`2 = halt-reject`。 -/
abbrev HTag : Type := Fin 3

/-- 把「模拟机的状态 `q` 属于哪一档」读成 tag。`accept` 优先于 `reject`
（`accept = reject` 的退化机也不会出错，只是永远不会给出 `2`）。 -/
def htTagOf (M : TM (Fin k) (Fin m)) (q : Fin k) : HTag :=
  if q = M.accept then 1 else if q = M.reject then 2 else 0

/-- 状态是接受态时 tag 是 `1`。 -/
theorem htTagOf_accept (M : TM (Fin k) (Fin m)) : htTagOf M M.accept = 1 := by
  simp [htTagOf]

/-- 状态既非接受也非拒绝时 tag 是 `0`（**这一条就是「能表达未停」**）。 -/
theorem htTagOf_eq_zero_iff (M : TM (Fin k) (Fin m)) (q : Fin k) :
    htTagOf M q = 0 ↔ q ≠ M.accept ∧ q ≠ M.reject := by
  unfold htTagOf
  by_cases ha : q = M.accept
  · rw [if_pos ha]
    exact ⟨fun h => absurd h (by decide), fun h => absurd ha h.1⟩
  · rw [if_neg ha]
    by_cases hr : q = M.reject
    · rw [if_pos hr]
      exact ⟨fun h => absurd h (by decide), fun h => absurd hr h.2⟩
    · rw [if_neg hr]
      exact ⟨fun _ => ⟨ha, hr⟩, fun _ => rfl⟩

/-- 停机状态 ⇒ tag 不是 `0`。 -/
theorem htTagOf_ne_zero_of_halted (M : TM (Fin k) (Fin m)) {q : Fin k}
    (h : q = M.accept ∨ q = M.reject) : htTagOf M q ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := (htTagOf_eq_zero_iff M q).1 h0
  exact h.elim h1 h2

/-- 拒绝态（且 `reject ≠ accept`）时 tag 是 `2`。 -/
theorem htTagOf_reject (M : TM (Fin k) (Fin m)) (hne : M.reject ≠ M.accept) :
    htTagOf M M.reject = 2 := by
  unfold htTagOf
  rw [if_neg hne, if_pos rfl]

/-! ## §2 内部编码 `encH` 与模拟机 `simM`（状态 `HTag × Fin k`） -/

/-- **内部编码**：状态 = `(tag, 原状态)`，带面原封不动。
tag / 状态 / 头位置（原格局的 zipper 就是指针）/ 数据，全在格局里，tag 是**独立的一档**。 -/
def encH (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) : Cfg (HTag × Fin k) (Fin m) :=
  ⟨(htTagOf M c.state, c.state), c.left, c.head, c.right⟩

/-- 编码不改变带面长度。 -/
theorem encH_space (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    (encH M c).space = c.space := rfl

/-- 编码的 tag 就是 `htTagOf`（逐字）。 -/
theorem encH_tag (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    (encH M c).state.1 = htTagOf M c.state := rfl

/-- **模拟机**：`tag = 0` 时照抄 `M.δ`（重打 tag），否则定住。
它和 `M` 用同一个字母表 `Fin m`，状态空间撑成 `3 × k`。 -/
def simM (M : TM (Fin k) (Fin m)) : TM (HTag × Fin k) (Fin m) where
  start := (htTagOf M M.start, M.start)
  accept := (1, M.accept)
  reject := (2, M.reject)
  blank := M.blank
  inp := M.inp
  δ := fun s a =>
    if s.1 = 0 then
      let r := M.δ s.2 a
      ((htTagOf M r.1, r.1), r.2.1, r.2.2)
    else (s, a, Dir.stay)

/-- 编码的外状态是 `accept` 当且仅当原状态是接受态（**不需要** `hne`）。 -/
theorem encH_state_accept_iff (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    (encH M c).state = (simM M).accept ↔ c.state = M.accept := by
  show (htTagOf M c.state, c.state) = (1, M.accept) ↔ c.state = M.accept
  constructor
  · intro h; exact (Prod.ext_iff.1 h).2
  · intro h; exact Prod.ext_iff.2 ⟨by rw [h, htTagOf_accept], h⟩

/-! ## §3 逐字共轭：`encH` 与 `M.step` 一致（`hne` 之外无假设） -/

/-- **`halted` 的往返**：编码格局停机 ⟺ 原格局停机。这是「能表达未停」的精确形式。 -/
theorem encH_halted_iff (M : TM (Fin k) (Fin m)) (hne : M.reject ≠ M.accept)
    (c : Cfg (Fin k) (Fin m)) :
    (simM M).halted (encH M c) ↔ M.halted c := by
  show (encH M c).state = (simM M).accept ∨ (encH M c).state = (simM M).reject ↔
    (c.state = M.accept ∨ c.state = M.reject)
  constructor
  · rintro (h | h)
    · exact Or.inl (Prod.ext_iff.1 h).2
    · exact Or.inr (Prod.ext_iff.1 h).2
  · rintro (h | h)
    · exact Or.inl (show (htTagOf M c.state, c.state) = ((1 : Fin 3), M.accept) by
        rw [h, htTagOf_accept])
    · by_cases ha : c.state = M.accept
      · exact Or.inl (show (htTagOf M c.state, c.state) = ((1 : Fin 3), M.accept) by
          rw [ha, htTagOf_accept])
      · exact Or.inr (show (htTagOf M c.state, c.state) = ((2 : Fin 3), M.reject) by
          rw [h, htTagOf_reject M hne])

/-- 「还没停」在编码里看得见：未停机 ⇒ tag 是 `0`。 -/
theorem encH_tag_zero_of_not_halted (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m))
    (h : ¬ M.halted c) : (encH M c).state.1 = 0 :=
  (htTagOf_eq_zero_iff M c.state).2
    ⟨fun hq => h (Or.inl hq), fun hq => h (Or.inr hq)⟩

/-- `simM` 的 move 就是 `M` 的 move 加上 tag（逐字，三方向、两端越界全含）。 -/
theorem simM_move (M : TM (Fin k) (Fin m)) (s : Fin k) (l : List (Fin m)) (a : Fin m)
    (r : List (Fin m)) (d : Dir) :
    (simM M).move (htTagOf M s, s) l a r d = encH M (M.move s l a r d) := by
  cases d with
  | stay => rfl
  | left => cases l with
    | nil => rfl
    | cons b l' => rfl
  | right => cases r with
    | nil => rfl
    | cons b r' => rfl

/-- `simM` 在「tag = run」的编码格局上的 δ，就是 `M.δ` 重打 tag。 -/
theorem simM_delta_encH (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m))
    (q' : Fin k) (a' : Fin m) (d : Dir) (hδ : M.δ c.state c.head = (q', a', d))
    (h0 : htTagOf M c.state = 0) :
    (simM M).δ (encH M c).state (encH M c).head = ((htTagOf M q', q'), a', d) := by
  unfold simM encH
  dsimp only
  rw [h0, if_pos rfl, hδ]

/-- **tag 演进与 `M.step` 一致**：`simM` 一步 = `M` 一步（编码逐字往返）。 -/
theorem encH_step (M : TM (Fin k) (Fin m)) (hne : M.reject ≠ M.accept)
    (c : Cfg (Fin k) (Fin m)) :
    (simM M).step (encH M c) = encH M (M.step c) := by
  by_cases hh : M.halted c
  · rw [TM.step_of_halted _ ((encH_halted_iff M hne c).2 hh), TM.step_of_halted M hh]
  · have hnh : ¬ (simM M).halted (encH M c) := fun h => hh ((encH_halted_iff M hne c).1 h)
    have htag : htTagOf M c.state = 0 := encH_tag_zero_of_not_halted M c hh
    obtain ⟨q', a', d, hδ⟩ : ∃ q' a' d, M.δ c.state c.head = (q', a', d) :=
      ⟨_, _, _, rfl⟩
    have hstepc : M.step c = M.move q' c.left a' c.right d := by
      unfold TM.step
      rw [if_neg hh, hδ]
    have hdelta := simM_delta_encH M c q' a' d hδ htag
    rw [hstepc]
    unfold TM.step
    rw [if_neg hnh, hdelta]
    exact simM_move M q' c.left a' c.right d

/-- `n` 步共轭。 -/
theorem encH_run (M : TM (Fin k) (Fin m)) (hne : M.reject ≠ M.accept) (n : ℕ)
    (c : Cfg (Fin k) (Fin m)) :
    (simM M).run n (encH M c) = encH M (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      show (simM M).run n ((simM M).step (encH M c)) = encH M (M.run n (M.step c))
      rw [encH_step M hne c, ih (M.step c)]

/-- 初始格局对齐（逐字，无需假设）。 -/
theorem simM_init (M : TM (Fin k) (Fin m)) (x : List Bool) :
    (simM M).init x = encH M (M.init x) := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-- tag 的 `n` 步读出。 -/
theorem encH_tag_run (M : TM (Fin k) (Fin m)) (hne : M.reject ≠ M.accept) (n : ℕ)
    (c : Cfg (Fin k) (Fin m)) :
    ((simM M).run n (encH M c)).state.1 = htTagOf M (M.run n c).state := by
  rw [encH_run M hne n c]
  rfl

/-- 只要 `M` 在 `n` 步内没停，编码格局的 tag 就是 `run`。 -/
theorem encH_tag_run_of_not_halted (M : TM (Fin k) (Fin m)) (hne : M.reject ≠ M.accept)
    (n : ℕ) (c : Cfg (Fin k) (Fin m)) (h : ¬ M.halted (M.run n c)) :
    ((simM M).run n (encH M c)).state.1 = 0 := by
  rw [encH_tag_run M hne n c]
  exact encH_tag_zero_of_not_halted M _ h

/-! ## §4 把状态空间搬到 `Fin (3*k)`：只是改编号

`VerdictSimulates`/`HaltsInSpace` 都要求 `TM (Fin K) (Fin M')`，所以给一个等价
`e : HTag × Fin k ≃ Fin (3*k)`，把状态经 `e` 搬运。搬运只碰 `state` 字段，
带面照抄；所有引理都是 `e` 的往返（`e.symm_apply_apply`）。
-/

section Transport

variable (e : (HTag × Fin k) ≃ Fin (3 * k))

/-- 把格局的状态经 `e` 重编号（带面不动）。 -/
def cfgMap (c : Cfg (HTag × Fin k) (Fin m)) : Cfg (Fin (3 * k)) (Fin m) :=
  ⟨e c.state, c.left, c.head, c.right⟩

/-- 搬运后的模拟机。 -/
def simMG (M : TM (Fin k) (Fin m)) : TM (Fin (3 * k)) (Fin m) where
  start := e (simM M).start
  accept := e (simM M).accept
  reject := e (simM M).reject
  blank := (simM M).blank
  inp := (simM M).inp
  δ := fun s a =>
    let r := (simM M).δ (e.symm s) a
    (e r.1, r.2.1, r.2.2)

theorem cfgMap_space (c : Cfg (HTag × Fin k) (Fin m)) :
    (cfgMap (m := m) e c).space = c.space := rfl

/-- 搬运的停机判定不变。 -/
theorem simMG_halted_iff (M : TM (Fin k) (Fin m)) (c : Cfg (HTag × Fin k) (Fin m)) :
    (simMG e M).halted (cfgMap e c) ↔ (simM M).halted c := by
  show e c.state = e (simM M).accept ∨ e c.state = e (simM M).reject ↔
    (c.state = (simM M).accept ∨ c.state = (simM M).reject)
  rw [e.injective.eq_iff, e.injective.eq_iff]

/-- 搬运的 move 不变。 -/
theorem simMG_move (M : TM (Fin k) (Fin m)) (s : HTag × Fin k) (l : List (Fin m))
    (a : Fin m) (r : List (Fin m)) (d : Dir) :
    (simMG e M).move (e s) l a r d = cfgMap e ((simM M).move s l a r d) := by
  cases d with
  | stay => rfl
  | left => cases l with
    | nil => rfl
    | cons b l' => rfl
  | right => cases r with
    | nil => rfl
    | cons b r' => rfl

/-- 搬运的 δ 不变（`e.symm ∘ e = id`）。 -/
theorem simMG_delta (M : TM (Fin k) (Fin m)) (s : HTag × Fin k) (a : Fin m) :
    (simMG e M).δ (e s) a
      = (let r := (simM M).δ s a; (e r.1, r.2.1, r.2.2)) := by
  show (let r := (simM M).δ (e.symm (e s)) a; (e r.1, r.2.1, r.2.2)) = _
  rw [e.symm_apply_apply]

/-- **搬运算子与 `simM` 的一步**。 -/
theorem simMG_step (M : TM (Fin k) (Fin m)) (c : Cfg (HTag × Fin k) (Fin m)) :
    (simMG e M).step (cfgMap e c) = cfgMap e ((simM M).step c) := by
  by_cases hh : (simM M).halted c
  · rw [TM.step_of_halted _ ((simMG_halted_iff e M c).2 hh), TM.step_of_halted (simM M) hh]
  · have hnh : ¬ (simMG e M).halted (cfgMap e c) := fun h => hh ((simMG_halted_iff e M c).1 h)
    obtain ⟨s', a', d, hδ⟩ : ∃ s' a' d, (simM M).δ c.state c.head = (s', a', d) :=
      ⟨_, _, _, rfl⟩
    have hstepc : (simM M).step c = (simM M).move s' c.left a' c.right d := by
      unfold TM.step
      rw [if_neg hh, hδ]
    have hdelta : (simMG e M).δ (cfgMap e c).state (cfgMap e c).head = (e s', a', d) := by
      have := simMG_delta e M c.state c.head
      rw [hδ] at this
      exact this
    rw [hstepc]
    unfold TM.step
    rw [if_neg hnh, hdelta]
    exact simMG_move e M s' c.left a' c.right d

/-- 搬运的 `n` 步。 -/
theorem simMG_run (M : TM (Fin k) (Fin m)) (n : ℕ) (c : Cfg (HTag × Fin k) (Fin m)) :
    (simMG e M).run n (cfgMap e c) = cfgMap e ((simM M).run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      show (simMG e M).run n ((simMG e M).step (cfgMap e c))
        = cfgMap e ((simM M).run n ((simM M).step c))
      rw [simMG_step e M c, ih ((simM M).step c)]

/-- 搬运的初始格局。 -/
theorem simMG_init (M : TM (Fin k) (Fin m)) (x : List Bool) :
    (simMG e M).init x = cfgMap e ((simM M).init x) := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

end Transport

/-- 状态空间 `HTag × Fin k` 的编号（`Fin (3*k)`）。 -/
def stEq (k : ℕ) : (HTag × Fin k) ≃ Fin (3 * k) :=
  Fintype.equivFinOfCardEq (by simp)

/-- **新编码（对外）**：`encH` 再把状态编号搬到 `Fin (3*k)`。 -/
abbrev encF (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) : Cfg (Fin (3 * k)) (Fin m) :=
  cfgMap (stEq k) (encH M c)

/-- **模拟机（对外）**。 -/
abbrev simMT (M : TM (Fin k) (Fin m)) : TM (Fin (3 * k)) (Fin m) :=
  simMG (stEq k) M

theorem encF_halted_iff (M : TM (Fin k) (Fin m)) (hne : M.reject ≠ M.accept)
    (c : Cfg (Fin k) (Fin m)) :
    (simMT M).halted (encF M c) ↔ M.halted c :=
  (simMG_halted_iff (stEq k) M (encH M c)).trans (encH_halted_iff M hne c)

theorem encF_state_accept_iff (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    (encF M c).state = (simMT M).accept ↔ c.state = M.accept := by
  show (stEq k) (encH M c).state = (stEq k) (simM M).accept ↔ _
  rw [(stEq k).injective.eq_iff]
  exact encH_state_accept_iff M c

theorem encF_run (M : TM (Fin k) (Fin m)) (hne : M.reject ≠ M.accept) (n : ℕ)
    (c : Cfg (Fin k) (Fin m)) :
    (simMT M).run n (encF M c) = encF M (M.run n c) :=
  (simMG_run (stEq k) M n (encH M c)).trans (by rw [encH_run M hne n c])

theorem encF_init (M : TM (Fin k) (Fin m)) (x : List Bool) :
    (simMT M).init x = encF M (M.init x) :=
  (simMG_init (stEq k) M x).trans (by rw [simM_init])

/-- 未停机时对外编码的 tag 是 `run`（`HTag` 值读出来是 `0`）。 -/
theorem encF_tag_zero_of_not_halted (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m))
    (h : ¬ M.halted c) : ((stEq k).symm (encF M c).state).1 = 0 := by
  have hst : (stEq k).symm (encF M c).state = (encH M c).state := by
    show (stEq k).symm ((stEq k) (encH M c).state) = (encH M c).state
    exact (stEq k).symm_apply_apply _
  rw [hst]
  exact encH_tag_zero_of_not_halted M c h

/-! ## §5 具体非平凡实例：`pickM`（判定随输入变，tag 从 run 翻到 halt）

状态：`0 = start`、`1 = accept`、`2 = reject`；字母表 `{0,1}`、`blank = 0`、
`inp false = 0`、`inp true = 1`。`δ 0 a`：`a = 0` 去 accept、`a = 1` 去 reject（都 `stay`）；
其余状态定住（本来就是停机态）。

于是：`[]` 上第 1 步接受；`[true]` 上第 1 步拒绝。**判定随输入变**，不是常真/常假。
-/

/-- 读头符号决定答案的 3 态 2 符号判定器。 -/
def pickM : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a =>
    if q = 0 then (if a = 0 then (1, a, Dir.stay) else (2, a, Dir.stay))
    else (q, a, Dir.stay)

/-- `pickM` 的接受态与拒绝态互异。 -/
theorem pickM_hne : pickM.reject ≠ pickM.accept := by decide

/-- `pickM` 的每一步都是 `stay`。 -/
theorem pickM_delta_stay (q : Fin 3) (a : Fin 2) : (pickM.δ q a).2.2 = Dir.stay := by
  unfold pickM
  dsimp only
  split
  · split <;> rfl
  · rfl

/-- 一步不改变带长。 -/
theorem pickM_step_space (c : Cfg (Fin 3) (Fin 2)) : (pickM.step c).space = c.space := by
  by_cases hh : pickM.halted c
  · rw [TM.step_of_halted pickM hh]
  · unfold TM.step
    rw [if_neg hh]
    dsimp only
    obtain ⟨q', a', d, hδ⟩ : ∃ q' a' d, pickM.δ c.state c.head = (q', a', d) :=
      ⟨_, _, _, rfl⟩
    have hd : d = Dir.stay := by
      have h2 := pickM_delta_stay c.state c.head
      rw [hδ] at h2
      exact h2
    simp only [hδ, hd]
    rfl

/-- 任意步数都不改变带长。 -/
theorem pickM_run_space (n : ℕ) (c : Cfg (Fin 3) (Fin 2)) :
    (pickM.run n c).space = c.space := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      show (pickM.run n (pickM.step c)).space = c.space
      rw [ih, pickM_step_space]

/-- 一步之后 `pickM` 已停机（状态必落 `1` 或 `2`）。 -/
theorem pickM_halted_run_one (c : Cfg (Fin 3) (Fin 2)) : pickM.halted (pickM.run 1 c) := by
  show pickM.halted (pickM.step c)
  by_cases hh : pickM.halted c
  · rw [TM.step_of_halted pickM hh]; exact hh
  · have h0 : c.state = 0 := by
      have h1 : c.state ≠ (1 : Fin 3) := fun h => hh (Or.inl h)
      have h2 : c.state ≠ (2 : Fin 3) := fun h => hh (Or.inr h)
      omega
    have hδ0 : pickM.δ c.state c.head
        = (if c.head = 0 then (1, c.head, Dir.stay) else (2, c.head, Dir.stay)) := by
      unfold pickM
      dsimp only
      rw [h0, if_pos rfl]
    unfold TM.step
    rw [if_neg hh, hδ0]
    dsimp only
    by_cases hc : c.head = 0
    · rw [if_pos hc]
      exact Or.inl rfl
    · rw [if_neg hc]
      exact Or.inr rfl

/-- `pickM` 从任何格局出发，`n ≥ 1` 步后已停机。 -/
theorem pickM_halted_run (n : ℕ) (hn : 1 ≤ n) (c : Cfg (Fin 3) (Fin 2)) :
    pickM.halted (pickM.run n c) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  show pickM.halted (pickM.run n' (pickM.step c))
  rw [show pickM.step c = pickM.run 1 c from rfl,
    TM.run_of_halted pickM (pickM_halted_run_one c) n']
  exact pickM_halted_run_one c

/-- 实例判定器（空间预算 `|x| + 1`，`d = 1`）。 -/
def pickDec : SpaceDecider := ⟨3, 2, pickM, 1⟩

/-- 初始带长 `≤ |x| + 1`。 -/
theorem pickDec_init_space_le (x : List Bool) : (pickM.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => simp [TM.init, pickM, Cfg.space]
  | cons b bs =>
      simp only [TM.init, Cfg.space, List.length_cons, List.length_map, List.length_nil]
      omega

/-! ### `#eval`：tag 的数字序列（第 0 步 run，第 1 步 halt） -/

-- `[]` 上：tag = 0 → 1（halt-accept）
#eval ("pick [] tag@0", (encH pickM (pickM.run 0 (pickM.init []))).state.1.val)
#eval ("pick [] tag@1", (encH pickM (pickM.run 1 (pickM.init []))).state.1.val)
-- `[true]` 上：tag = 0 → 2（halt-reject）
#eval ("pick [t] tag@0", (encH pickM (pickM.run 0 (pickM.init [true]))).state.1.val)
#eval ("pick [t] tag@1", (encH pickM (pickM.run 1 (pickM.init [true]))).state.1.val)
-- 完整 tag 序列（0..3 步）：应是 [0,1,1,1] 与 [0,2,2,2]
#eval ("pick [] seq", List.map (fun n => (encH pickM (pickM.run n (pickM.init []))).state.1.val)
  [0, 1, 2, 3])
#eval ("pick [t] seq", List.map (fun n => (encH pickM (pickM.run n (pickM.init [true]))).state.1.val)
  [0, 1, 2, 3])
-- 带长 / 模拟机状态数
#eval ("space init []", (encH pickM (pickM.init [])).space)
#eval ("N states", 3 * pickDec.k)

/-- **编码真的动了**（旧 `encOf` 在这里是不动点）：一步之后格局不相等。 -/
theorem encH_moves_pick :
    (simM pickM).run 1 (encH pickM (pickM.init [])) ≠ encH pickM (pickM.init []) := by
  decide

/-- **tag 从 run 翻到 halt**（两侧都翻：accept 与 reject）。 -/
theorem pickM_tag_flip :
    (encH pickM (pickM.run 0 (pickM.init []))).state.1 = 0 ∧
    (encH pickM (pickM.run 1 (pickM.init []))).state.1 = 1 ∧
    (encH pickM (pickM.run 0 (pickM.init [true]))).state.1 = 0 ∧
    (encH pickM (pickM.run 1 (pickM.init [true]))).state.1 = 2 := by
  decide

/-! ## §6 新接口 `StepData`：字段形状按新编码

`N` 由 `s.M` 唯一确定（`simMT s.M`），所以接口里只剩「一步一格局」的账：
`hlap`（step 对齐）、`hfit`（计数预算）、`hhalt`（末刻停机）、`hover`（溢出拒绝），
外加 `hspaceLap`（趟内不超 `W`，`W` 是多项式宽度）。
-/

/-- 新编码下的机器账。 -/
structure StepData (s : SpaceDecider) where
  /-- 接受/拒绝互异（`encF_halted_iff` 与 `encF_run` 需要） -/
  hne : s.M.reject ≠ s.M.accept
  /-- 模拟器的空间指数 -/
  d' : ℕ
  hd : s.d ≤ d'
  /-- 定宽（多项式） -/
  W : List Bool → ℕ
  hW : ∀ x : List Bool, W x ≤ x.length ^ d' + d'
  /-- 一步 `s.M` 用几步 `simMT s.M` -/
  L : List Bool → ℕ
  hL : ∀ x : List Bool, 0 < L x
  /-- 计数停机预算 -/
  hfit : ∀ x : List Bool, Tbudget s x * L x ≤ configCount (3 * s.k) s.m (W x)
  /-- **一趟 = 一步**（按新编码 `encF`） -/
  hlap : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
    (simMT s.M).run (L x) (encF s.M (s.M.run t (s.M.init x)))
      = encF s.M (s.M.step (s.M.run t (s.M.init x)))
  /-- 趟内不超定宽 -/
  hspaceLap : ∀ (x : List Bool) (t i : ℕ), t ≤ Tbudget s x → i ≤ L x →
    ((simMT s.M).run i (encF s.M (s.M.run t (s.M.init x)))).space ≤ W x
  /-- 末刻停机 -/
  hhalt : ∀ x : List Bool,
    (simMT s.M).halted (encF s.M (s.M.run (Tbudget s x) (s.M.init x)))
  /-- 溢出 ⇒ 末态不是接受态 -/
  hover : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (encF s.M (s.M.run (Tbudget s x) (s.M.init x))).state ≠ (simMT s.M).accept

/-! ## §7 `StepData` 的轨迹与 `VerdictSimulates` -/

/-- 轨迹由「一趟 = 一步」归纳出来。 -/
theorem stepData_trace {s : SpaceDecider} (D : StepData s) :
    ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
      (simMT s.M).run (t * D.L x) ((simMT s.M).init x)
        = encF s.M (s.M.run t (s.M.init x)) := by
  intro x t ht
  induction t with
  | zero => rw [Nat.zero_mul, encF_init]; rfl
  | succ j ih =>
      have hj : j ≤ Tbudget s x := by omega
      rw [show (j + 1) * D.L x = j * D.L x + D.L x from by ring,
        TM.run_add, ih hj, D.hlap x j hj, tm_run_succ s.M j (s.M.init x)]

/-- **`StepData ⇒ VerdictSimulates`**（与 `verdictSimulates_of_blockLapGap` 同一骨架，
但编码换成 `encF`，`hacc` 由 `encF_state_accept_iff` 无条件给出）。 -/
theorem verdictSimulates_of_stepData {s : SpaceDecider} (D : StepData s) :
    VerdictSimulates s := by
  have htrace := stepData_trace D
  have hfit' : ∀ x : List Bool,
      Tbudget s x * D.L x ≤ configCount (3 * s.k) s.m (x.length ^ D.d' + D.d') := by
    intro x
    exact le_trans (D.hfit x) (configCount_mono (D.hW x))
  have hhalt' : ∀ x : List Bool,
      (simMT s.M).halted ((simMT s.M).run (Tbudget s x * D.L x) ((simMT s.M).init x)) := by
    intro x
    rw [htrace x (Tbudget s x) le_rfl]
    exact D.hhalt x
  have hspace : ∀ (x : List Bool) (i : ℕ), i ≤ Tbudget s x * D.L x →
      ((simMT s.M).run i ((simMT s.M).init x)).space ≤ x.length ^ D.d' + D.d' := by
    intro x i hi
    obtain ⟨t, r, ht, hr, he⟩ := exists_split_le_mul (D.hL x) (Tbudget s x) i hi
    rw [he, TM.run_add, htrace x t ht]
    exact le_trans (D.hspaceLap x t r ht hr) (D.hW x)
  refine ⟨3 * s.k, s.m, simMT s.M, D.d', ?_, ?_⟩
  · intro x
    exact haltsInSpace_of_haltsInTime (simMT s.M) x (hfit' x) (hhalt' x)
      (fun i hi => hspace x i hi)
  · intro x
    have hspN : ∀ i ≤ configCount (3 * s.k) s.m (x.length ^ D.d' + D.d'),
        ((simMT s.M).run i ((simMT s.M).init x)).space ≤ x.length ^ D.d' + D.d' := by
      intro i hi
      by_cases hle : i ≤ Tbudget s x * D.L x
      · exact hspace x i hle
      · rw [TM.run_stable (simMT s.M) (hhalt' x) (by omega)]
        exact hspace x _ le_rfl
    have haccN : acceptsInSpace (simMT s.M) x (x.length ^ D.d' + D.d')
        = decide (((simMT s.M).run (configCount (3 * s.k) s.m (x.length ^ D.d' + D.d'))
            ((simMT s.M).init x)).state = (simMT s.M).accept) :=
      acceptsInSpace_eq_state (simMT s.M) x (x.length ^ D.d' + D.d')
        (configCount (3 * s.k) s.m (x.length ^ D.d' + D.d')) le_rfl hspN
    have hrunN : (simMT s.M).run (configCount (3 * s.k) s.m (x.length ^ D.d' + D.d'))
          ((simMT s.M).init x)
        = (simMT s.M).run (Tbudget s x * D.L x) ((simMT s.M).init x) :=
      TM.run_stable (simMT s.M) (hhalt' x) (hfit' x)
    by_cases hov : ∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x
    · have haccM : acceptsInSpace s.M x (x.length ^ s.d + s.d)
          = decide ((s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept) :=
        acceptsInSpace_eq_state s.M x (Mbudget s x) (Tbudget s x) le_rfl hov
      rw [haccN, haccM, hrunN, htrace x (Tbudget s x) le_rfl]
      rw [decide_eq_true_iff, decide_eq_true_iff]
      exact encF_state_accept_iff s.M _
    · have hfalseM : acceptsInSpace s.M x (x.length ^ s.d + s.d) = false :=
        acceptsInSpace_false_of_overflow s.M x (Mbudget s x) hov
      have hfalseN : acceptsInSpace (simMT s.M) x (x.length ^ D.d' + D.d') = false := by
        rw [haccN, hrunN, htrace x (Tbudget s x) le_rfl, decide_eq_false_iff_not]
        exact D.hover x hov
      rw [hfalseM, hfalseN]

/-- 若每个判定器都有 `StepData`，则 `PSPACE ⊆ DSPACEStrict`。 -/
theorem pspace_subset_dspaceStrict_of_stepData
    (h : ∀ s : SpaceDecider, Nonempty (StepData s)) : PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_verdictSim
    (fun s => (h s).elim fun D => verdictSimulates_of_stepData D)

/-! ## §8 非空性：`StepData pickDec` 真可满足

取 `d' = 1`、`W x = |x| + 1`、`L ≡ 1`。所有账都由 `pickM` 的「一步就停、带长不变」给出。
-/

/-- **`StepData pickDec` 非空**（新接口不是空缺口；对比 `pickDec_no_lapTMData`）。 -/
theorem pickDec_stepData : Nonempty (StepData pickDec) := by
  refine ⟨{
    hne := pickM_hne
    d' := 1
    hd := le_rfl
    W := fun x => x.length + 1
    hW := ?_
    L := fun _ => 1
    hL := ?_
    hfit := ?_
    hlap := ?_
    hspaceLap := ?_
    hhalt := ?_
    hover := ?_ }⟩
  · intro x; simp
  · intro x; omega
  · intro x
    show configCount 3 2 (x.length ^ 1 + 1) * 1 ≤ configCount (3 * 3) 2 (x.length + 1)
    rw [Nat.mul_one, show x.length ^ 1 = x.length from by simp]
    unfold configCount
    calc 3 * ((x.length + 1) + 1) * (2 + 1) ^ (x.length + 1) + 1
        = 3 * (((x.length + 1) + 1) * (2 + 1) ^ (x.length + 1)) + 1 := by ring
      _ ≤ 9 * (((x.length + 1) + 1) * (2 + 1) ^ (x.length + 1)) + 1 := by
          have := Nat.mul_le_mul_right (((x.length + 1) + 1) * (2 + 1) ^ (x.length + 1))
            (by norm_num : (3 : ℕ) ≤ 9)
          omega
      _ = 9 * ((x.length + 1) + 1) * (2 + 1) ^ (x.length + 1) + 1 := by ring
  · intro x t ht
    show (simMT pickM).run 1 (encF pickM (pickM.run t (pickM.init x)))
        = encF pickM (pickM.step (pickM.run t (pickM.init x)))
    have := encF_run pickM pickM_hne 1 (pickM.run t (pickM.init x))
    rw [this]
    rfl
  · intro x t i ht hi
    show ((simMT pickM).run i (encF pickM (pickM.run t (pickM.init x)))).space ≤ x.length + 1
    rw [encF_run pickM pickM_hne, cfgMap_space, encH_space, pickM_run_space, pickM_run_space]
    exact pickDec_init_space_le x
  · intro x
    exact (encF_halted_iff pickM pickM_hne _).2
      (pickM_halted_run _ (one_le_Tbudget pickDec x) _)
  · intro x hov
    exact absurd (fun i hi => by
      show (pickM.run i (pickM.init x)).space ≤ Mbudget pickDec x
      rw [pickM_run_space, show Mbudget pickDec x = x.length + 1 from by
        simp [Mbudget, pickDec]]
      have h := pickDec_init_space_le x
      omega) hov

/-- **端到端（实例层面）**：`pickDec` 满足 `VerdictSimulates`。 -/
theorem pickDec_verdictSimulates : VerdictSimulates pickDec :=
  pickDec_stepData.elim fun D => verdictSimulates_of_stepData D

/-! ### 对照：同一个判定器在旧接口下**不可能**

`pickDec` 在 `[]` 上：`t = 0` 未接受、`t = 1` 接受，且 `1 ≤ Tbudget`。
正是 `PtrData.no_lapTMData_of_accept_flip` 的形状 ⇒ 旧 `LapTMData` 对它是空缺口。
-/

/-- `pickDec` 在 `[]` 上一步到接受。 -/
theorem pickDec_accept_one : (pickM.run 1 (pickM.init [])).state = pickM.accept := by decide

/-- `pickDec` 在 `[]` 上初始不接受。 -/
theorem pickDec_not_accept_zero : (pickM.run 0 (pickM.init [])).state ≠ pickM.accept := by
  decide

/-- **旧接口对 `pickDec` 不可能**（`encOf` 冻结的直接后果）。 -/
theorem pickDec_no_lapTMData : ¬ Nonempty (LapTMData pickDec) := by
  refine no_lapTMData_of_accept_flip (s := pickDec) [] ?_ ?_
  · exact pickDec_not_accept_zero
  · show (pickM.run (Tbudget pickDec []) (pickM.init [])).state = pickM.accept
    rw [TM.run_stable pickM (Or.inl pickDec_accept_one) (one_le_Tbudget pickDec [])]
    exact pickDec_accept_one

/-- **同一个判定器：旧接口不可能、新接口可满足**。 -/
theorem pickDec_contrast :
    ¬ Nonempty (LapTMData pickDec) ∧ Nonempty (StepData pickDec) :=
  ⟨pickDec_no_lapTMData, pickDec_stepData⟩

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.htTagOf_eq_zero_iff
#print axioms PvsNP.encH_halted_iff
#print axioms PvsNP.encH_step
#print axioms PvsNP.encH_run
#print axioms PvsNP.encF_halted_iff
#print axioms PvsNP.encF_run
#print axioms PvsNP.encH_moves_pick
#print axioms PvsNP.pickM_tag_flip
#print axioms PvsNP.verdictSimulates_of_stepData
#print axioms PvsNP.pickDec_stepData
#print axioms PvsNP.pickDec_contrast
#print axioms PvsNP.pspace_subset_dspaceStrict_of_stepData
