/-
# E17：`GuessWrapper` 真机构造（猜证书 + 跑检查机）

E14（`PvsNP/NondetTMReal.lean`）只把 `GuessWrapper` 写成**结构类型**，没有实例，
所以 `NP_subset_PolyNTIME_of_guessWrapper` 是条件式。本文件把机器补上。

## 带子布局（本文件的接口约定）

猜相把证书写在输入**左侧**，布局是

    ⟨空白填充⟩ ++ 证书位 ++ [分隔符] ++ 输入

`⟨空白填充⟩` 用空白符补齐到恰好 `k` 个符号（所以 `|证书| ≤ k` 可以通过
「猜满 `k` 个符号」实现，不需要「提前停机」分支，`run` 的刻画因此是干净的）；
分隔符 `⟨3⟩` 把证书和输入分开，检查机据此知道证书在哪里结束。

## 结构

1. `guessWrapper k Cm`（§3）：真机，状态 = `Fin (k + Cm.M.nQ + 4)`，
   转移表逐条写死；`0` 左移、`1` 写分隔符、`2 … k+1` 猜位、`k+2` 切相、
   `k+3+j` 逐字复用检查机状态 `j`。
2. `run_guess` / `run_check`（§5）：猜相/检查相的运行集**精确刻画**。
3. `guessWrapper_sound` / `guessWrapper_complete` / `guessWrapper_accepts_iff`（§5）：
   接受 ⟺ 存在长度 `k` 的前缀，使检查机在 `t-(k+3)` 步内接受。
   步数账：`k` 步猜 + `3` 步（左移、写分隔符、切相）+ `T` 步检查。
4. `guessWrapper_steps_ge`：接受 ⇒ `k + 3 ≤ t`（硬下界，防退化）。
5. `CheckTape`（§6）：检查机的编译接口（带子形状 + `strip` 解码 + 总性）。
6. `NP_subset_PolyNTIMEfam_of_checkTape`（§8）：语义 `NP` ⇒ **按长度分族**的
   多项式时间非确定类。单机化缺口在 §8.4 明写。
7. `assignCheck` 的落地（§9）：接受 ⇒ 见证长度 `= bound f`；于是包装机接受
   `enc f` 时必须跑 `≥ bound f + 3` 步。

零 `sorry` / `admit` / 新增 `axiom`；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/

import PvsNP.NondetTMReal

set_option autoImplicit false

namespace PvsNP.GuessWrapperTM

open PvsNP.NondetTMReal
open PvsNP.CoNPReal
open PvsNP.ProofSystemReal

/-! ## 1. 从任意构型出发的接受谓词 -/

/-- 从构型 `c0` 出发、在 `t` 步内停机并接受。 -/
def AcceptsFrom (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (c0 : C M) (t : Nat) : Prop :=
  ∃ s, s ≤ t ∧ ∃ c : C M, c ∈ run M s c0 ∧ Halted M c ∧ acc c.state = true

theorem acceptsFrom_mono (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (c0 : C M)
    {t t' : Nat} (h : t ≤ t') (hacc : AcceptsFrom M acc c0 t) :
    AcceptsFrom M acc c0 t' := by
  obtain ⟨s, hs, c, hc, hh, ha⟩ := hacc
  exact ⟨s, le_trans hs h, c, hc, hh, ha⟩

theorem acceptsFrom_init_iff (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool)
    (x : List Bool) (t : Nat) :
    AcceptsFrom M acc (init M x) t ↔ AcceptsWithin M acc x t := Iff.rfl

/-- 时间界放大不改变接受事件（原界时刻所有活分支已停机）。 -/
theorem acceptsFrom_of_le_of_total (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool)
    (c0 : C M) {t t' : Nat}
    (htot : ∀ c ∈ run M t c0, Halted M c) (_ht : t ≤ t')
    (h : AcceptsFrom M acc c0 t') : AcceptsFrom M acc c0 t := by
  obtain ⟨s, hs, c, hc, hh, ha⟩ := h
  have hsle : s ≤ t := by
    by_contra hlt
    push Not at hlt
    have hnil : run M (t + 1 + (s - (t + 1))) c0 = [] :=
      run_nil_of_all_halted M c0 htot (s - (t + 1))
    have heq : t + 1 + (s - (t + 1)) = s := by omega
    rw [heq] at hnil
    rw [hnil] at hc
    exact absurd hc (by simp)
  exact ⟨s, hsle, c, hc, hh, ha⟩

theorem step_eq_nil_iff (M : NondetTM) (c : C M) : step M c = [] ↔ Halted M c := by
  simp [step, Halted]

/-! ## 2. 检查机的外壳：字母表约定 -/

/-- 带字母表约定的检查机：`blank = 0`、至少 4 个符号、输入位不落在空白上。 -/
structure Chk where
  /-- 检查机本体。 -/
  M : NondetTM
  /-- 字母表至少 4 个符号（`0` 空白、`1` 假、`2` 真、`3` 分隔）。 -/
  h4 : 4 ≤ M.nΓ
  /-- 空白符固定为 `0`。 -/
  hblank : M.blank = (⟨0, Nat.succ_pos M.nΓ⟩ : Fin (M.nΓ + 1))
  /-- 输入位映射到非空白符号。 -/
  hinp : ∀ b : Bool, M.inp b ≠ M.blank

namespace Chk

variable (Cm : Chk)

/-- 证书符号「假」。 -/
def symF : Fin (Cm.M.nΓ + 1) := ⟨1, by have := Cm.h4; omega⟩

/-- 证书符号「真」。 -/
def symT : Fin (Cm.M.nΓ + 1) := ⟨2, by have := Cm.h4; omega⟩

/-- 证书分隔符（证书与输入的分界）。 -/
def symStop : Fin (Cm.M.nΓ + 1) := ⟨3, by have := Cm.h4; omega⟩

/-- 数据位对应的带符号。 -/
def dataSym (b : Bool) : Fin (Cm.M.nΓ + 1) := if b then symT Cm else symF Cm

theorem symF_ne_stop : symF Cm ≠ symStop Cm := by
  simp [symF, symStop, Fin.ext_iff]

theorem symT_ne_stop : symT Cm ≠ symStop Cm := by
  simp [symT, symStop, Fin.ext_iff]

theorem symF_ne_blank : symF Cm ≠ Cm.M.blank := by
  simp [symF, Cm.hblank, Fin.ext_iff]

theorem symT_ne_blank : symT Cm ≠ Cm.M.blank := by
  simp [symT, Cm.hblank, Fin.ext_iff]

theorem symStop_ne_blank : symStop Cm ≠ Cm.M.blank := by
  simp [symStop, Cm.hblank, Fin.ext_iff]

theorem symF_ne_symT : symF Cm ≠ symT Cm := by
  intro h
  have hv := congrArg Fin.val h
  simp [symF, symT] at hv

theorem dataSym_ne_stop (b : Bool) : dataSym Cm b ≠ symStop Cm := by
  cases b <;> simp [dataSym, symF_ne_stop, symT_ne_stop]

theorem dataSym_ne_blank (b : Bool) : dataSym Cm b ≠ Cm.M.blank := by
  cases b <;> simp [dataSym, symF_ne_blank, symT_ne_blank]

theorem dataSym_inj {b b' : Bool} (h : dataSym Cm b = dataSym Cm b') : b = b' := by
  cases b with
  | false =>
      cases b' with
      | false => rfl
      | true => exact absurd h (by simp [dataSym, symF_ne_symT Cm])
  | true =>
      cases b' with
      | false => exact absurd h.symm (by simp [dataSym, symF_ne_symT Cm])
      | true => rfl

/-- 检查机在「数据前面那个空白格」上的标准起点。 -/
@[reducible] def startOn (ts : List (Fin (Cm.M.nΓ + 1))) : Cfg Cm.M.nQ Cm.M.nΓ :=
  ⟨Cm.M.start, [], Cm.M.blank, ts⟩

end Chk

/-! ## 3. 猜证书的机器：`guessWrapper k Cm` -/

/-- 复合机的状态类型：`k+3` 个猜相状态（`0 … k+2`）+ 检查机的全部状态。 -/
abbrev St (k : Nat) (Cm : Chk) : Type := Fin (k + Cm.M.nQ + 4)

/-- 复合机的转移表（按状态编号写死，不引用任何「任意函数」）。 -/
def stepAux (k : Nat) (Cm : Chk) (q : St k Cm) (a : Fin (Cm.M.nΓ + 1)) :
    List (St k Cm × Fin (Cm.M.nΓ + 1) × Dir) :=
  if _hq : (q : Nat) < k + 3 then
    if h0 : (q : Nat) = 0 then
      (if _hb : a = Cm.M.blank then [(⟨1, by omega⟩, a, Dir.stay)]
       else [(⟨1, by omega⟩, a, Dir.left)])
    else if h1 : (q : Nat) = 1 then
      [(⟨2, by omega⟩, Cm.symStop, Dir.left)]
    else if hi : (q : Nat) ≤ k + 1 then
      [(⟨(q : Nat) + 1, by omega⟩, Cm.symF, Dir.left),
       (⟨(q : Nat) + 1, by omega⟩, Cm.symT, Dir.left),
       (⟨(q : Nat) + 1, by omega⟩, Cm.M.blank, Dir.left)]
    else
      [(⟨k + 3 + (Cm.M.start : Nat), by have := Cm.M.start.isLt; omega⟩, a, Dir.stay)]
  else
    (Cm.M.stepN ⟨(q : Nat) - (k + 3), by omega⟩ a).map
      (fun p => (⟨k + 3 + (p.1 : Nat), by have := p.1.isLt; omega⟩, p.2.1, p.2.2))

/-- 「猜证书 + 跑检查机」的复合机。 -/
@[reducible] def guessWrapper (k : Nat) (Cm : Chk) : NondetTM where
  nQ := k + Cm.M.nQ + 3
  nΓ := Cm.M.nΓ
  start := ⟨0, Nat.succ_pos _⟩
  blank := Cm.M.blank
  inp := Cm.M.inp
  stepN := stepAux k Cm

@[simp] theorem guessWrapper_nQ (k : Nat) (Cm : Chk) :
    (guessWrapper k Cm).nQ = k + Cm.M.nQ + 3 := rfl

@[simp] theorem guessWrapper_nΓ (k : Nat) (Cm : Chk) :
    (guessWrapper k Cm).nΓ = Cm.M.nΓ := rfl

@[simp] theorem guessWrapper_blank (k : Nat) (Cm : Chk) :
    (guessWrapper k Cm).blank = Cm.M.blank := rfl

@[simp] theorem guessWrapper_inp (k : Nat) (Cm : Chk) :
    (guessWrapper k Cm).inp = Cm.M.inp := rfl

@[simp] theorem guessWrapper_start (k : Nat) (Cm : Chk) :
    (guessWrapper k Cm).start = (⟨0, Nat.succ_pos _⟩ : St k Cm) := rfl

@[simp] theorem guessWrapper_stepN (k : Nat) (Cm : Chk) :
    (guessWrapper k Cm).stepN = stepAux k Cm := rfl

/-- 状态上界搬到 `(guessWrapper k Cm).nQ + 1`。 -/
theorem st_lt (k : Nat) (Cm : Chk) {i : Nat} (h : i < k + Cm.M.nQ + 4) :
    i < (guessWrapper k Cm).nQ + 1 := by
  simp only [guessWrapper_nQ]; omega

/-- 猜相：状态 `0` 且读到空白（输入为空）——原地切到状态 1。 -/
theorem stepAux_zero_blank (k : Nat) (Cm : Chk) (hp : 0 < k + Cm.M.nQ + 4) :
    stepAux k Cm ⟨0, hp⟩ Cm.M.blank
      = [(⟨1, by omega⟩, Cm.M.blank, Dir.stay)] := by
  unfold stepAux
  rw [dif_pos (by omega : (0 : Nat) < k + 3), dif_pos rfl, dif_pos rfl]

/-- 猜相：状态 `0` 且读到非空白——左移一格，越到输入左侧。 -/
theorem stepAux_zero_nonblank (k : Nat) (Cm : Chk) (a : Fin (Cm.M.nΓ + 1))
    (hp : 0 < k + Cm.M.nQ + 4) (ha : a ≠ Cm.M.blank) :
    stepAux k Cm ⟨0, hp⟩ a = [(⟨1, by omega⟩, a, Dir.left)] := by
  unfold stepAux
  rw [dif_pos (by omega : (0 : Nat) < k + 3), dif_pos rfl, dif_neg ha]

/-- 猜相：状态 `1` 写分隔符并左移。 -/
theorem stepAux_one (k : Nat) (Cm : Chk) (a : Fin (Cm.M.nΓ + 1))
    (hp : 1 < k + Cm.M.nQ + 4) :
    stepAux k Cm ⟨1, hp⟩ a = [(⟨2, by omega⟩, Cm.symStop, Dir.left)] := by
  have h0 : ¬ (1 : Nat) = 0 := by omega
  unfold stepAux
  rw [dif_pos (by omega : (1 : Nat) < k + 3), dif_neg h0, dif_pos rfl]

/-- 猜相：状态 `q`（`2 ≤ q ≤ k+1`）写一个符号并左移。 -/
theorem stepAux_guess (k : Nat) (Cm : Chk) (q : Nat) (hq2 : 2 ≤ q) (hq : q ≤ k + 1)
    (a : Fin (Cm.M.nΓ + 1)) (hp : q < k + Cm.M.nQ + 4) :
    stepAux k Cm ⟨q, hp⟩ a
      = [(⟨q + 1, by omega⟩, Cm.symF, Dir.left),
         (⟨q + 1, by omega⟩, Cm.symT, Dir.left),
         (⟨q + 1, by omega⟩, Cm.M.blank, Dir.left)] := by
  have hlt : (q : Nat) < k + 3 := by omega
  have h0 : ¬ (q : Nat) = 0 := by omega
  have h1 : ¬ (q : Nat) = 1 := by omega
  unfold stepAux
  rw [dif_pos hlt, dif_neg h0, dif_neg h1, dif_pos hq]

/-- 猜相：状态 `k+2` 原地切到检查相。 -/
theorem stepAux_switch (k : Nat) (Cm : Chk) (a : Fin (Cm.M.nΓ + 1))
    (hp : k + 2 < k + Cm.M.nQ + 4) :
    stepAux k Cm ⟨k + 2, hp⟩ a
      = [(⟨k + 3 + (Cm.M.start : Nat), by have := Cm.M.start.isLt; omega⟩, a, Dir.stay)] := by
  have hlt : (k + 2 : Nat) < k + 3 := by omega
  have h0 : ¬ (k + 2 : Nat) = 0 := by omega
  have h1 : ¬ (k + 2 : Nat) = 1 := by omega
  have hk : ¬ (k + 2 : Nat) ≤ k + 1 := by omega
  unfold stepAux
  rw [dif_pos hlt, dif_neg h0, dif_neg h1, dif_neg hk]

/-- 猜相：状态 `2 + k`（猜满后的状态）原地切到检查相。 -/
theorem stepAux_switch_two (k : Nat) (Cm : Chk) (a : Fin (Cm.M.nΓ + 1))
    (hp : 2 + k < k + Cm.M.nQ + 4) :
    stepAux k Cm ⟨2 + k, hp⟩ a
      = [(⟨k + 3 + (Cm.M.start : Nat), by have := Cm.M.start.isLt; omega⟩, a, Dir.stay)] := by
  have hlt : (2 + k : Nat) < k + 3 := by omega
  have h0 : ¬ (2 + k : Nat) = 0 := by omega
  have h1 : ¬ (2 + k : Nat) = 1 := by omega
  have hk : ¬ (2 + k : Nat) ≤ k + 1 := by omega
  unfold stepAux
  rw [dif_pos hlt, dif_neg h0, dif_neg h1, dif_neg hk]

/-- 检查相的转移表：逐字复用 `Cm.M.stepN`，状态加 `k+3` 偏移。 -/
theorem stepAux_check (k : Nat) (Cm : Chk) (j : Fin (Cm.M.nQ + 1))
    (a : Fin (Cm.M.nΓ + 1)) (hp : k + 3 + (j : Nat) < k + Cm.M.nQ + 4) :
    stepAux k Cm ⟨k + 3 + (j : Nat), hp⟩ a
      = (Cm.M.stepN j a).map
          (fun p => (⟨k + 3 + (p.1 : Nat), by have := p.1.isLt; omega⟩,
            p.2.1, p.2.2)) := by
  have hq : ¬ (k + 3 + (j : Nat) : Nat) < k + 3 := by omega
  unfold stepAux
  rw [dif_neg hq]
  have harg : (⟨(k + 3 + (j : Nat)) - (k + 3), by omega⟩ : Fin (Cm.M.nQ + 1)) = j :=
    Fin.ext (by simp only [Fin.val_mk]; omega)
  rw [harg]

/-- 检查相的状态注入。 -/
@[reducible] def ccfg (k : Nat) (Cm : Chk) (c : Cfg Cm.M.nQ Cm.M.nΓ) : C (guessWrapper k Cm) :=
  ⟨⟨k + 3 + (c.state : Nat), st_lt k Cm (by have := c.state.isLt; omega)⟩,
   c.left, c.head, c.right⟩

@[simp] theorem ccfg_left (k : Nat) (Cm : Chk) (c : Cfg Cm.M.nQ Cm.M.nΓ) :
    (ccfg k Cm c).left = c.left := rfl

@[simp] theorem ccfg_head (k : Nat) (Cm : Chk) (c : Cfg Cm.M.nQ Cm.M.nΓ) :
    (ccfg k Cm c).head = c.head := rfl

@[simp] theorem ccfg_right (k : Nat) (Cm : Chk) (c : Cfg Cm.M.nQ Cm.M.nΓ) :
    (ccfg k Cm c).right = c.right := rfl

/-- 检查相里 `move` 与注入交换。 -/
theorem move_ccfg (k : Nat) (Cm : Chk) (c : Cfg Cm.M.nQ Cm.M.nΓ) (d : Dir) :
    move (guessWrapper k Cm) (ccfg k Cm c).state c.left c.head c.right d
      = ccfg k Cm (move Cm.M c.state c.left c.head c.right d) := by
  obtain ⟨s, l, a, r⟩ := c
  cases d <;> cases l <;> cases r <;> rfl

/-- 检查相的单步 = 检查机单步逐点注入。 -/
theorem step_ccfg (k : Nat) (Cm : Chk) (c : Cfg Cm.M.nQ Cm.M.nΓ) :
    step (guessWrapper k Cm) (ccfg k Cm c) = (step Cm.M c).map (ccfg k Cm) := by
  obtain ⟨s, l, a, r⟩ := c
  show (stepAux k Cm ⟨k + 3 + (s : Nat), st_lt k Cm (by have := s.isLt; omega)⟩ a).map
      (fun p => move (guessWrapper k Cm) p.1 l p.2.1 r p.2.2)
    = ((Cm.M.stepN s a).map (fun p => move Cm.M p.1 l p.2.1 r p.2.2)).map (ccfg k Cm)
  rw [stepAux_check k Cm s a (st_lt k Cm (by have := s.isLt; omega)),
    List.map_map, List.map_map]
  congr 1
  funext p
  exact move_ccfg k Cm ⟨p.1, l, p.2.1, r⟩ p.2.2

/-- 检查相走 `m` 步 = 检查机走 `m` 步逐点注入。 -/
theorem run_ccfg (k : Nat) (Cm : Chk) (c : Cfg Cm.M.nQ Cm.M.nΓ) :
    ∀ m : Nat, run (guessWrapper k Cm) m (ccfg k Cm c) = (run Cm.M m c).map (ccfg k Cm) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [run_succ, ih, run_succ, List.flatMap_map]
      simp only [step_ccfg]
      rw [List.map_flatMap]

theorem halted_ccfg (k : Nat) (Cm : Chk) (c : Cfg Cm.M.nQ Cm.M.nΓ) :
    Halted (guessWrapper k Cm) (ccfg k Cm c) ↔ Halted Cm.M c := by
  obtain ⟨s, l, a, r⟩ := c
  show stepAux k Cm ⟨k + 3 + (s : Nat), st_lt k Cm (by have := s.isLt; omega)⟩ a = [] ↔
    Cm.M.stepN s a = []
  rw [stepAux_check k Cm s a (st_lt k Cm (by have := s.isLt; omega)), List.map_eq_nil_iff]

/-- 检查相的接受集：只认检查机的接受集，猜相一律拒绝。 -/
def accW (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool) : St k Cm → Bool :=
  fun q => if _h : (q : Nat) < k + 3 then false
    else accC ⟨(q : Nat) - (k + 3), by have := q.isLt; omega⟩

theorem accW_guess (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (q : St k Cm) (h : (q : Nat) < k + 3) : accW k Cm accC q = false := by
  simp [accW, h]

theorem accW_check (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (j : Fin (Cm.M.nQ + 1)) :
    accW k Cm accC ⟨k + 3 + (j : Nat), st_lt k Cm (by have := j.isLt; omega)⟩ = accC j := by
  have h : ¬ (k + 3 + (j : Nat) : Nat) < k + 3 := by omega
  simp only [accW, dif_neg h]
  congr 1
  exact Fin.ext (by simp only [Fin.val_mk]; omega)

/-- 注入构型的接受值与检查机一致。 -/
theorem accW_ccfg (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (c : Cfg Cm.M.nQ Cm.M.nΓ) :
    accW k Cm accC (ccfg k Cm c).state = accC c.state := by
  show accW k Cm accC ⟨k + 3 + (c.state : Nat),
    st_lt k Cm (by have := c.state.isLt; omega)⟩ = _
  rw [accW_check]

/-! ## 4. 猜相的可达前缀：`allGuess` -/

/-- 所有长度 `n` 的「证书字母表」串（假 / 真 / 空白补齐）。 -/
def allGuess (Cm : Chk) : Nat → List (List (Fin (Cm.M.nΓ + 1)))
  | 0 => [[]]
  | n + 1 => (allGuess Cm n).flatMap
      (fun t => [Cm.symF :: t, Cm.symT :: t, Cm.M.blank :: t])

/-- 证书字母表谓词：假 / 真 / 空白。 -/
def GuessSym (Cm : Chk) (a : Fin (Cm.M.nΓ + 1)) : Prop :=
  a = Cm.symF ∨ a = Cm.symT ∨ a = Cm.M.blank

theorem guessSym_iff (Cm : Chk) (a : Fin (Cm.M.nΓ + 1)) :
    GuessSym Cm a ↔ a = Cm.symF ∨ a = Cm.symT ∨ a = Cm.M.blank := Iff.rfl

theorem guessSym_ne_stop (Cm : Chk) {a : Fin (Cm.M.nΓ + 1)} (h : GuessSym Cm a) :
    a ≠ Cm.symStop := by
  rcases h with rfl | rfl | rfl
  · exact Chk.symF_ne_stop Cm
  · exact Chk.symT_ne_stop Cm
  · exact (Chk.symStop_ne_blank Cm).symm

/-- `allGuess` 的刻画：长度对 + 每个符号都在证书字母表里。 -/
theorem mem_allGuess (Cm : Chk) : ∀ {n : Nat} {t : List (Fin (Cm.M.nΓ + 1))},
    t ∈ allGuess Cm n ↔ t.length = n ∧ ∀ a ∈ t, GuessSym Cm a := by
  intro n
  induction n with
  | zero =>
      intro t
      constructor
      · intro h
        simp only [allGuess, List.mem_singleton] at h
        subst h
        simp
      · rintro ⟨h, -⟩
        simp [allGuess, List.eq_nil_of_length_eq_zero h]
  | succ n ih =>
      intro t
      constructor
      · intro h
        simp only [allGuess, List.mem_flatMap, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at h
        obtain ⟨u, hu, rfl | rfl | rfl⟩ := h
        · obtain ⟨hlen, hall⟩ := (ih (t := u)).mp hu
          exact ⟨by simp [hlen], by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact Or.inl rfl
            · exact hall a ha⟩
        · obtain ⟨hlen, hall⟩ := (ih (t := u)).mp hu
          exact ⟨by simp [hlen], by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact Or.inr (Or.inl rfl)
            · exact hall a ha⟩
        · obtain ⟨hlen, hall⟩ := (ih (t := u)).mp hu
          exact ⟨by simp [hlen], by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact Or.inr (Or.inr rfl)
            · exact hall a ha⟩
      · rintro ⟨hlen, hall⟩
        cases t with
        | nil => simp at hlen
        | cons a t =>
            have ha : GuessSym Cm a := hall a (by simp)
            have hlen' : t.length = n := by simp at hlen; omega
            have hall' : ∀ b ∈ t, GuessSym Cm b := fun b hb => hall b (by simp [hb])
            have ht : t ∈ allGuess Cm n := (ih (t := t)).mpr ⟨hlen', hall'⟩
            rcases ha with rfl | rfl | rfl
            · simp only [allGuess, List.mem_flatMap, List.mem_cons, List.mem_singleton,
                List.not_mem_nil, or_false]
              exact ⟨t, ht, Or.inl rfl⟩
            · simp only [allGuess, List.mem_flatMap, List.mem_cons, List.mem_singleton,
                List.not_mem_nil, or_false]
              exact ⟨t, ht, Or.inr (Or.inl rfl)⟩
            · simp only [allGuess, List.mem_flatMap, List.mem_cons, List.mem_singleton,
                List.not_mem_nil, or_false]
              exact ⟨t, ht, Or.inr (Or.inr rfl)⟩

theorem allGuess_sym (Cm : Chk) {n : Nat} {t : List (Fin (Cm.M.nΓ + 1))}
    (h : t ∈ allGuess Cm n) : ∀ a ∈ t, GuessSym Cm a :=
  (mem_allGuess Cm).mp h |>.2

theorem allGuess_length (Cm : Chk) {n : Nat} {t : List (Fin (Cm.M.nΓ + 1))}
    (h : t ∈ allGuess Cm n) : t.length = n :=
  (mem_allGuess Cm).mp h |>.1

/-- 猜相的构型：状态 `2+i`、左带空、头在最左空白格、
右带 = 前缀 `++ 分隔符 ++ 输入`。 -/
@[reducible] def gcfg (k : Nat) (Cm : Chk) (i : Nat) (hi : i ≤ k)
    (t : List (Fin (Cm.M.nΓ + 1))) (x : List Bool) : C (guessWrapper k Cm) :=
  ⟨⟨2 + i, st_lt k Cm (by omega)⟩, [], Cm.M.blank, t ++ [Cm.symStop] ++ x.map Cm.M.inp⟩

@[simp] theorem gcfg_left (k : Nat) (Cm : Chk) (i : Nat) (hi : i ≤ k)
    (t : List (Fin (Cm.M.nΓ + 1))) (x : List Bool) : (gcfg k Cm i hi t x).left = [] := rfl

@[simp] theorem gcfg_right (k : Nat) (Cm : Chk) (i : Nat) (hi : i ≤ k)
    (t : List (Fin (Cm.M.nΓ + 1))) (x : List Bool) :
    (gcfg k Cm i hi t x).right = t ++ [Cm.symStop] ++ x.map Cm.M.inp := rfl

@[simp] theorem gcfg_head (k : Nat) (Cm : Chk) (i : Nat) (hi : i ≤ k)
    (t : List (Fin (Cm.M.nΓ + 1))) (x : List Bool) :
    (gcfg k Cm i hi t x).head = Cm.M.blank := rfl

/-- 两步设置（左移 + 写分隔符）。 -/
theorem run_two (k : Nat) (Cm : Chk) (x : List Bool) :
    run (guessWrapper k Cm) 2 (init (guessWrapper k Cm) x)
      = [gcfg k Cm 0 (by omega) [] x] := by
  cases x with
  | nil =>
      simp only [run_succ, run_zero, List.flatMap_cons, List.flatMap_nil, init, guessWrapper,
        guessWrapper_start, guessWrapper_blank, guessWrapper_inp, step, guessWrapper_stepN,
        stepAux_zero_blank, List.map_cons, List.map_nil]
      simp only [step, guessWrapper_stepN, stepAux_one, List.map_cons, List.map_nil,
        move, gcfg, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  | cons b bs =>
      have hb : Cm.M.inp b ≠ Cm.M.blank := Cm.hinp b
      simp only [run_succ, run_zero, List.flatMap_cons, List.flatMap_nil, init, guessWrapper,
        guessWrapper_start, guessWrapper_blank, guessWrapper_inp, step, guessWrapper_stepN,
        stepAux_zero_nonblank k Cm (Cm.M.inp b) (st_lt k Cm (by omega)) hb,
        List.map_cons, List.map_nil]
      simp only [step, guessWrapper_stepN, stepAux_one, List.map_cons, List.map_nil,
        move, gcfg, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
        List.singleton_append]

/-- 猜相一个构型的后继：写三个符号之一并左移。 -/
theorem step_gcfg (k : Nat) (Cm : Chk) (i : Nat) (hi : i < k)
    (t : List (Fin (Cm.M.nΓ + 1))) (x : List Bool) :
    step (guessWrapper k Cm) (gcfg k Cm i (by omega) t x)
      = [gcfg k Cm (i + 1) (by omega) (Cm.symF :: t) x,
         gcfg k Cm (i + 1) (by omega) (Cm.symT :: t) x,
         gcfg k Cm (i + 1) (by omega) (Cm.M.blank :: t) x] := by
  show (stepAux k Cm ⟨2 + i, st_lt k Cm (by omega)⟩ Cm.M.blank).map
      (fun p => move (guessWrapper k Cm) p.1 [] p.2.1 (t ++ [Cm.symStop] ++ x.map Cm.M.inp) p.2.2) = _
  rw [stepAux_guess k Cm (2 + i) (by omega) (by omega) Cm.M.blank
    (st_lt k Cm (by omega))]
  simp [move, gcfg]
  omega

/-- 猜满 `k` 位：切相，落到检查机的 `startOn`。 -/
theorem step_gcfg_switch (k : Nat) (Cm : Chk)
    (t : List (Fin (Cm.M.nΓ + 1))) (x : List Bool) :
    step (guessWrapper k Cm) (gcfg k Cm k (by omega) t x)
      = [ccfg k Cm (Cm.startOn (t ++ [Cm.symStop] ++ x.map Cm.M.inp))] := by
  show (stepAux k Cm ⟨2 + k, st_lt k Cm (by omega)⟩ Cm.M.blank).map
      (fun p => move (guessWrapper k Cm) p.1 [] p.2.1 (t ++ [Cm.symStop] ++ x.map Cm.M.inp) p.2.2) = _
  rw [stepAux_switch_two k Cm Cm.M.blank (st_lt k Cm (by omega))]
  simp only [List.map_cons, List.map_nil, move, ccfg, Chk.startOn]

/-! ## 5. 协议定理 -/

/-- **猜相运行刻画**：`2+i` 步后，所有分支恰是长度 `i` 的全部前缀。 -/
theorem run_guess (k : Nat) (Cm : Chk) (x : List Bool) :
    ∀ i : Nat, ∀ (hi : i ≤ k),
      run (guessWrapper k Cm) (2 + i) (init (guessWrapper k Cm) x)
        = (allGuess Cm i).map (fun t => gcfg k Cm i hi t x) := by
  intro i
  induction i with
  | zero =>
      intro hi
      simpa [allGuess] using run_two k Cm x
  | succ i ih =>
      intro hi
      have hik : i < k := by omega
      rw [show 2 + (i + 1) = (2 + i) + 1 from by omega, run_succ, ih (by omega)]
      simp only [List.flatMap_map, step_gcfg k Cm i hik, allGuess,
        List.map_flatMap, List.map_cons, List.map_nil]

/-- **检查相运行刻画**。 -/
theorem run_check (k : Nat) (Cm : Chk) (x : List Bool) (m : Nat) :
    run (guessWrapper k Cm) (k + 3 + m) (init (guessWrapper k Cm) x)
      = (allGuess Cm k).flatMap
          (fun t => (run Cm.M m (Cm.startOn (t ++ [Cm.symStop] ++ x.map Cm.M.inp))).map
            (ccfg k Cm)) := by
  induction m with
  | zero =>
      rw [show k + 3 + 0 = (2 + k) + 1 from by omega, run_succ,
        run_guess k Cm x k (by omega)]
      simp only [List.flatMap_map, step_gcfg_switch, run_zero, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil]
  | succ m ih =>
      rw [show k + 3 + (m + 1) = (k + 3 + m) + 1 from by omega, run_succ, ih]
      simp only [List.flatMap_assoc, List.flatMap_map, List.map_flatMap, step_ccfg, run_succ]

/-- 猜相（含切相）的转移表非空。 -/
theorem stepAux_ne_nil_guess (k : Nat) (Cm : Chk) (i : Nat) (hi : i ≤ k)
    (a : Fin (Cm.M.nΓ + 1)) : stepAux k Cm ⟨2 + i, st_lt k Cm (by omega)⟩ a ≠ [] := by
  by_cases hg : (2 + i : Nat) ≤ k + 1
  · intro hnil
    have h1 := stepAux_guess k Cm (2 + i) (by omega) hg a (st_lt k Cm (by omega))
    rw [h1] at hnil
    simp at hnil
  · have hk : (2 + i : Nat) = k + 2 := by omega
    have hst : (⟨2 + i, st_lt k Cm (by omega)⟩ : St k Cm)
        = ⟨k + 2, st_lt k Cm (by omega)⟩ := Fin.ext hk
    rw [hst]
    intro hnil
    have h1 := stepAux_switch k Cm a (hp := st_lt k Cm (by omega))
    rw [h1] at hnil
    simp at hnil

/-- 猜相（含切相）的状态都不会停机。 -/
theorem gcfg_not_halted (k : Nat) (Cm : Chk) (i : Nat) (hi : i ≤ k)
    (t : List (Fin (Cm.M.nΓ + 1))) (x : List Bool) :
    ¬ Halted (guessWrapper k Cm) (gcfg k Cm i hi t x) := by
  intro h
  exact stepAux_ne_nil_guess k Cm i hi Cm.M.blank (by simpa [Halted, gcfg] using h)

/-- 猜相的状态都不是接受态。 -/
theorem gcfg_not_acc (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (i : Nat) (hi : i ≤ k) (t : List (Fin (Cm.M.nΓ + 1))) (x : List Bool) :
    accW k Cm accC (gcfg k Cm i hi t x).state = false := by
  have h : ((gcfg k Cm i hi t x).state : Nat) < k + 3 := by
    show 2 + i < k + 3
    omega
  exact accW_guess k Cm accC _ h

/-- 状态 `0` 的初始构型不是接受态。 -/
theorem init_not_acc (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (x : List Bool) :
    accW k Cm accC (init (guessWrapper k Cm) x).state = false := by
  cases x with
  | nil => exact accW_guess k Cm accC _ (by show (0 : Nat) < k + 3; omega)
  | cons b bs => exact accW_guess k Cm accC _ (by show (0 : Nat) < k + 3; omega)

/-- 一步之后状态是 `1`（唯一分支）。 -/
theorem run_one_state (k : Nat) (Cm : Chk) (x : List Bool) :
    ∀ c ∈ run (guessWrapper k Cm) 1 (init (guessWrapper k Cm) x), (c.state : Nat) = 1 := by
  intro c hc
  cases x with
  | nil =>
      simp only [run_succ, run_zero, List.flatMap_cons, List.flatMap_nil, init, guessWrapper,
        guessWrapper_start, guessWrapper_blank, guessWrapper_inp, step, guessWrapper_stepN,
        stepAux_zero_blank, List.map_cons, List.map_nil, move, List.mem_singleton,
        List.append_nil] at hc
      subst hc
      rfl
  | cons b bs =>
      have hb : Cm.M.inp b ≠ Cm.M.blank := Cm.hinp b
      simp only [run_succ, run_zero, List.flatMap_cons, List.flatMap_nil, init, guessWrapper,
        guessWrapper_start, guessWrapper_blank, guessWrapper_inp, step, guessWrapper_stepN,
        stepAux_zero_nonblank k Cm (Cm.M.inp b) (st_lt k Cm (by omega)) hb,
        List.map_cons, List.map_nil, move, List.mem_singleton, List.append_nil] at hc
      subst hc
      rfl

/-- 猜相里（`t < k+3`）不可能接受。 -/
theorem not_accept_small (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (x : List Bool) {t : Nat} (ht : t < k + 3) :
    ¬ AcceptsFrom (guessWrapper k Cm) (accW k Cm accC) (init (guessWrapper k Cm) x) t := by
  rintro ⟨s, hs, c, hc, _hh, ha⟩
  have hs2 : s ≤ k + 2 := by omega
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    rw [run_zero] at hc
    have hc' : c = init (guessWrapper k Cm) x := by simpa using hc
    subst hc'
    rw [init_not_acc k Cm accC x] at ha
    exact absurd ha (by simp)
  · rcases Nat.lt_or_ge s 2 with hlt2 | hge2
    · have hs1 : s = 1 := by omega
      subst hs1
      have hst : (c.state : Nat) = 1 := run_one_state k Cm x c hc
      have hfalse : accW k Cm accC c.state = false := accW_guess k Cm accC c.state (by omega)
      rw [hfalse] at ha
      exact absurd ha (by simp)
    · obtain ⟨i, rfl⟩ : ∃ i, s = 2 + i := ⟨s - 2, by omega⟩
      have hik : i ≤ k := by omega
      rw [run_guess k Cm x i hik] at hc
      obtain ⟨t', _ht', rfl⟩ := List.mem_map.mp hc
      rw [gcfg_not_acc k Cm accC i hik t' x] at ha
      exact absurd ha (by simp)

/-- **声**：复合机接受 ⇒ 存在长度 `k` 的前缀，检查机在 `t-(k+3)` 步内接受。 -/
theorem guessWrapper_sound (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (x : List Bool) (t : Nat)
    (h : AcceptsFrom (guessWrapper k Cm) (accW k Cm accC) (init (guessWrapper k Cm) x) t) :
    ∃ t' : List (Fin (Cm.M.nΓ + 1)), t' ∈ allGuess Cm k ∧
      AcceptsFrom Cm.M accC (Cm.startOn (t' ++ [Cm.symStop] ++ x.map Cm.M.inp))
        (t - (k + 3)) := by
  obtain ⟨s, hs, c, hc, hh, ha⟩ := h
  have hbig : k + 3 ≤ s := by
    by_contra hlt
    push Not at hlt
    exact not_accept_small k Cm accC x hlt ⟨s, le_rfl, c, hc, hh, ha⟩
  obtain ⟨m, rfl⟩ : ∃ m, s = k + 3 + m := ⟨s - (k + 3), by omega⟩
  rw [run_check k Cm x m] at hc
  obtain ⟨t', ht', hc'⟩ := List.mem_flatMap.mp hc
  obtain ⟨c', hc'run, rfl⟩ := List.mem_map.mp hc'
  refine ⟨t', ht', m, by omega, c', hc'run, (halted_ccfg k Cm c').mp hh, ?_⟩
  rw [accW_ccfg] at ha
  exact ha

/-- **全**：检查机在前缀 `t'` 上接受 ⇒ 复合机在 `T + k + 3` 步内接受。 -/
theorem guessWrapper_complete (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (x : List Bool) (t' : List (Fin (Cm.M.nΓ + 1))) (ht' : t' ∈ allGuess Cm k) (T : Nat)
    (h : AcceptsFrom Cm.M accC (Cm.startOn (t' ++ [Cm.symStop] ++ x.map Cm.M.inp)) T) :
    AcceptsFrom (guessWrapper k Cm) (accW k Cm accC) (init (guessWrapper k Cm) x)
      (T + k + 3) := by
  obtain ⟨m, hm, c', hc', hh, ha⟩ := h
  refine ⟨k + 3 + m, by omega, ccfg k Cm c', ?_, ?_, ?_⟩
  · rw [run_check k Cm x m]
    exact List.mem_flatMap.mpr ⟨t', ht', List.mem_map.mpr ⟨c', hc', rfl⟩⟩
  · exact (halted_ccfg k Cm c').mpr hh
  · rw [accW_ccfg]
    exact ha

/-- **协议定理（带步数账）**：`k+3 ≤ t` 时，

接受 ⟺ 存在长度恰为 `k` 的带前缀 `t'`，检查机在 `t-(k+3)` 步内接受。

步数：`k` 步猜 + `3` 步（左移 / 写分隔符 / 切相）+ `T` 步检查。 -/
theorem guessWrapper_accepts_iff (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (x : List Bool) (t : Nat) (ht : k + 3 ≤ t) :
    AcceptsFrom (guessWrapper k Cm) (accW k Cm accC) (init (guessWrapper k Cm) x) t ↔
      ∃ t' : List (Fin (Cm.M.nΓ + 1)), t' ∈ allGuess Cm k ∧
        AcceptsFrom Cm.M accC (Cm.startOn (t' ++ [Cm.symStop] ++ x.map Cm.M.inp))
          (t - (k + 3)) := by
  constructor
  · intro h
    exact guessWrapper_sound k Cm accC x t h
  · rintro ⟨t', ht', hacc⟩
    have hle : t - (k + 3) + k + 3 ≤ t := by
      rw [show t - (k + 3) + k + 3 = t - (k + 3) + (k + 3) from by omega,
        Nat.sub_add_cancel ht]
    exact acceptsFrom_mono (guessWrapper k Cm) (accW k Cm accC) _ hle
      (guessWrapper_complete k Cm accC x t' ht' (t - (k + 3)) hacc)

/-- **防退化（硬步数下界）**：猜 `k` 位至少要 `k + 3` 步。 -/
theorem guessWrapper_steps_ge (k : Nat) (Cm : Chk) (accC : Fin (Cm.M.nQ + 1) → Bool)
    (x : List Bool) (t : Nat)
    (h : AcceptsFrom (guessWrapper k Cm) (accW k Cm accC) (init (guessWrapper k Cm) x) t) :
    k + 3 ≤ t := by
  obtain ⟨s, hs, c, hc, hh, ha⟩ := h
  have hbig : k + 3 ≤ s := by
    by_contra hlt
    push Not at hlt
    exact not_accept_small k Cm accC x hlt ⟨s, le_rfl, c, hc, hh, ha⟩
  omega

/-! ## 6. 带子解码：`readW` / `strip`

证书区（前缀）形状：`空白^a ++ 数据位 ++ [分隔符]`。
`strip` 跳过前导空白，读到分隔符为止 —— 这正好是「证书」。 -/

/-- 读到分隔符为止的数据位。 -/
def readW (Cm : Chk) : List (Fin (Cm.M.nΓ + 1)) → List Bool
  | [] => []
  | a :: t => if a = Cm.symStop then [] else decide (a = Cm.symT) :: readW Cm t

/-- 跳过前导空白后读证书（读到分隔符为止）。 -/
def strip (Cm : Chk) : List (Fin (Cm.M.nΓ + 1)) → List Bool
  | [] => []
  | a :: t => if a = Cm.M.blank then strip Cm t else readW Cm (a :: t)

/-- `strip` 的「规范形」：跳过前导空白、其余按「是否 `symT`」解码。 -/
def decode (Cm : Chk) (t : List (Fin (Cm.M.nΓ + 1))) : List Bool :=
  (t.dropWhile (fun a => a = Cm.M.blank)).map (fun a => decide (a = Cm.symT))

theorem readW_length_le (Cm : Chk) (t : List (Fin (Cm.M.nΓ + 1))) :
    (readW Cm t).length ≤ t.length := by
  induction t with
  | nil => simp [readW]
  | cons a t ih =>
      by_cases h : a = Cm.symStop
      · simp [readW, h]
      · simp [readW, h]
        omega

theorem readW_stop_le (Cm : Chk) (t : List (Fin (Cm.M.nΓ + 1))) :
    (readW Cm (t ++ [Cm.symStop])).length ≤ t.length := by
  induction t with
  | nil => simp [readW]
  | cons a t ih =>
      by_cases h : a = Cm.symStop
      · simp [readW, h]
      · simp only [List.cons_append, readW, h, if_false, List.length_cons]
        omega

theorem strip_stop_le (Cm : Chk) (t : List (Fin (Cm.M.nΓ + 1))) :
    (strip Cm (t ++ [Cm.symStop])).length ≤ t.length := by
  induction t with
  | nil => simp [strip, Cm.symStop_ne_blank, readW]
  | cons a t ih =>
      by_cases h : a = Cm.M.blank
      · simp only [List.cons_append, strip, h, if_true, List.length_cons]
        omega
      · simp only [List.cons_append, strip, h, if_false, List.length_cons]
        exact readW_stop_le Cm (a :: t)

theorem readW_data (Cm : Chk) (w : List Bool) :
    readW Cm (w.map Cm.dataSym ++ [Cm.symStop]) = w := by
  induction w with
  | nil => simp [readW]
  | cons b w ih =>
      have hne : Cm.dataSym b ≠ Cm.symStop := Cm.dataSym_ne_stop b
      have hbit : decide (Cm.dataSym b = Cm.symT) = b := by
        cases b <;> simp [Chk.dataSym, Chk.symF_ne_symT Cm]
      simp only [List.map_cons, List.cons_append, readW, hne, if_false, hbit, ih]

/-- 补齐后的规范前缀，`strip` 正好还原证书。 -/
theorem strip_pad (Cm : Chk) (a : Nat) (w : List Bool) :
    strip Cm (List.replicate a Cm.M.blank ++ w.map Cm.dataSym ++ [Cm.symStop]) = w := by
  induction a with
  | zero =>
      simp only [List.replicate_zero, List.nil_append]
      -- 首符号是数据位或分隔符，都不是空白
      cases w with
      | nil => simp [strip, Cm.symStop_ne_blank, readW]
      | cons b w =>
          have hne : Cm.dataSym b ≠ Cm.M.blank := Cm.dataSym_ne_blank b
          simp only [List.map_cons, List.cons_append, strip, hne, if_false]
          exact readW_data Cm (b :: w)
  | succ a ih =>
      simp only [List.replicate_succ, List.cons_append, strip]
      rw [if_pos trivial]
      exact ih

/-! ## 7. 检查机的编译接口 -/

/-- 检查机的「编译」契约：在带子 `ts ++ 输入` 上跑 `≤ T` 步，
接受 ⟺ 存在 `f` 使 `enc f = x` 且 `check f (dec (strip ts)) = true`。

`witEnc` / `dec` 把抽象见证类型与带子上的比特串互相翻译（`dec ∘ witEnc = id`），
这样 `Verifier.W` 不必是 `List Bool`。 -/
structure CheckTape (Cm : Chk) (W : Type) (check : Formula → W → Bool)
    (enc : Formula → List Bool) where
  /-- 见证 → 带子比特串。 -/
  witEnc : W → List Bool
  /-- 带子比特串 → 见证。 -/
  dec : List Bool → W
  /-- 编解码互逆（只要求回得来）。 -/
  dec_witEnc : ∀ w : W, dec (witEnc w) = w
  acc : Fin (Cm.M.nQ + 1) → Bool
  T : Nat → Nat → Nat
  decides : ∀ (ts : List (Fin (Cm.M.nΓ + 1))) (x : List Bool),
    AcceptsFrom Cm.M acc (Cm.startOn ts) (T x.length ts.length) ↔
      ∃ f : Formula, enc f = x ∧ check f (dec (strip Cm ts)) = true
  halts : ∀ (ts : List (Fin (Cm.M.nΓ + 1))) (x : List Bool),
    ∀ c ∈ run Cm.M (T x.length ts.length) (Cm.startOn ts), Halted Cm.M c

/-! ## 8. 桥接 E13 的语义 `NP`：按长度分族的 `PolyNTIME`

单台固定机器无法猜无界长的证书（`k` 必须随输入长度增长），所以这里给出
**按长度分族**的机器（`M : Nat → NondetTM`）。单机化缺口见 §8.4。 -/

/-- 双参数多项式上界：检查机时间随「输入长度」与「带子长度」增长。 -/
def Poly2 (T : Nat → Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n m : Nat, T n m ≤ c * (n + m + 1) ^ k

/-- 按长度分族的非确定时间类：每个长度允许一台机器（非一致）。 -/
def NTIMEfam (f : Nat → Nat) (L : Lang) : Prop :=
  ∃ (M : Nat → NondetTM) (acc : ∀ n : Nat, Fin ((M n).nQ + 1) → Bool),
    (∀ (n : Nat) (x : List Bool), x.length = n →
      ∀ c ∈ run (M n) (f n) (init (M n) x), Halted (M n) c) ∧
    (∀ (n : Nat) (x : List Bool), x.length = n →
      (L x ↔ AcceptsWithin (M n) (acc n) x (f n)))

/-- 分族多项式时间非确定类。 -/
def PolyNTIMEfam (L : Lang) : Prop := ∃ c k : Nat, NTIMEfam (fun n => c * (n + 1) ^ k) L

/-- 时间界放大不改变分族类。 -/
theorem NTIMEfam_mono {f g : Nat → Nat} (hfg : ∀ n, f n ≤ g n) {L : Lang}
    (hL : NTIMEfam f L) : NTIMEfam g L := by
  obtain ⟨M, acc, htot, hmem⟩ := hL
  refine ⟨M, acc, ?_, ?_⟩
  · intro n x hx c hc
    by_cases hle : g n = f n
    · rw [hle] at hc
      exact htot n x hx c hc
    · have hlt : f n + 1 ≤ g n := by
        rcases lt_or_eq_of_le (hfg n) with h | h
        · omega
        · exact absurd h.symm hle
      have hnil : run (M n) (f n + 1 + (g n - (f n + 1))) (init (M n) x) = [] :=
        run_nil_of_all_halted (M n) (init (M n) x) (htot n x hx) (g n - (f n + 1))
      have heq : f n + 1 + (g n - (f n + 1)) = g n := by omega
      rw [heq] at hnil
      rw [hnil] at hc
      exact absurd hc (by simp)
  · intro n x hx
    constructor
    · intro hxL
      exact acceptsWithin_mono (M n) (acc n) x (hfg n) ((hmem n x hx).mp hxL)
    · intro hacc
      exact (hmem n x hx).mpr
        (acceptsWithin_of_le_of_total (M n) (acc n) x (htot n x hx) (hfg n) hacc)

/-- 证书长度界：`PolyWitnessBound` 与编码规模合成后的多项式。 -/
def witBound (cE kE cW : Nat) (n : Nat) : Nat := (cE * (n + 1) ^ kE + 1) ^ cW + cW

theorem poly_witBound (cE kE cW : Nat) : Poly (witBound cE kE cW) := by
  refine ⟨(cE + 1) ^ cW + cW, kE * cW, fun n => ?_⟩
  have hbase : cE * (n + 1) ^ kE + 1 ≤ (cE + 1) * (n + 1) ^ kE := by
    have h1 : (1 : Nat) ≤ (n + 1) ^ kE := Nat.one_le_pow _ _ (by omega)
    calc cE * (n + 1) ^ kE + 1 ≤ cE * (n + 1) ^ kE + (n + 1) ^ kE :=
          Nat.add_le_add_left h1 _
      _ = (cE + 1) * (n + 1) ^ kE := by rw [Nat.add_mul, Nat.one_mul]
  have hpow : (cE * (n + 1) ^ kE + 1) ^ cW ≤ ((cE + 1) ^ cW) * (n + 1) ^ (kE * cW) := by
    calc (cE * (n + 1) ^ kE + 1) ^ cW
        ≤ ((cE + 1) * (n + 1) ^ kE) ^ cW := Nat.pow_le_pow_left hbase cW
      _ = (cE + 1) ^ cW * ((n + 1) ^ kE) ^ cW := Nat.mul_pow ..
      _ = (cE + 1) ^ cW * (n + 1) ^ (kE * cW) := by rw [← Nat.pow_mul]
  have hcW : cW ≤ cW * (n + 1) ^ (kE * cW) := by
    have h1 : (1 : Nat) ≤ (n + 1) ^ (kE * cW) := Nat.one_le_pow _ _ (by omega)
    calc cW = cW * 1 := (Nat.mul_one cW).symm
      _ ≤ cW * (n + 1) ^ (kE * cW) := Nat.mul_le_mul_left _ h1
  unfold witBound
  calc (cE * (n + 1) ^ kE + 1) ^ cW + cW
      ≤ (cE + 1) ^ cW * (n + 1) ^ (kE * cW) + cW * (n + 1) ^ (kE * cW) :=
        Nat.add_le_add hpow hcW
    _ = ((cE + 1) ^ cW + cW) * (n + 1) ^ (kE * cW) := by rw [Nat.add_mul]

/-- 总时间仍是多项式：`q n`（证书界）+ 3 + 检查机时间。 -/
theorem poly_total (cE kE cW : Nat) (T : Nat → Nat → Nat) (hT : Poly2 T) :
    Poly (fun n => witBound cE kE cW n + 3 + T n (witBound cE kE cW n + n + 1)) := by
  obtain ⟨cW', kW, hWb⟩ := poly_witBound cE kE cW
  obtain ⟨cT, kT, hTb⟩ := hT
  refine ⟨(cW' + 4) + cT * (cW' + 4) ^ kT, max (max kW 1) ((max kW 1) * kT), fun n => ?_⟩
  have hW : witBound cE kE cW n ≤ cW' * (n + 1) ^ kW := hWb n
  have hm : (1 : Nat) ≤ (n + 1) ^ max kW 1 := Nat.one_le_pow _ _ (by omega)
  have hm' : (1 : Nat) ≤ (n + 1) ^ (max kW 1 * kT) := Nat.one_le_pow _ _ (by omega)
  have hMle : (n + 1) ^ kW ≤ (n + 1) ^ max kW 1 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hn : n ≤ (n + 1) ^ max kW 1 := by
    calc n ≤ n + 1 := by omega
      _ = (n + 1) ^ 1 := by rw [Nat.pow_one]
      _ ≤ (n + 1) ^ max kW 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hW' : witBound cE kE cW n ≤ cW' * (n + 1) ^ max kW 1 :=
    le_trans hW (Nat.mul_le_mul_left _ hMle)
  have harg : n + (witBound cE kE cW n + n + 1) + 1 ≤ (cW' + 4) * (n + 1) ^ max kW 1 := by
    have h2 : (2 : Nat) ≤ 2 * (n + 1) ^ max kW 1 := by
      calc (2 : Nat) = 2 * 1 := (Nat.mul_one 2).symm
        _ ≤ 2 * (n + 1) ^ max kW 1 := Nat.mul_le_mul_left _ hm
    have hnn : n + n ≤ (n + 1) ^ max kW 1 + (n + 1) ^ max kW 1 := Nat.add_le_add hn hn
    have key : (n + n) + witBound cE kE cW n + 2 ≤
        ((n + 1) ^ max kW 1 + (n + 1) ^ max kW 1) + cW' * (n + 1) ^ max kW 1 +
          2 * (n + 1) ^ max kW 1 := by
      exact Nat.add_le_add (Nat.add_le_add hnn hW') h2
    have heq : n + (witBound cE kE cW n + n + 1) + 1
        = (n + n) + witBound cE kE cW n + 2 := by omega
    have hfin : ((n + 1) ^ max kW 1 + (n + 1) ^ max kW 1) +
        cW' * (n + 1) ^ max kW 1 + 2 * (n + 1) ^ max kW 1
        = (cW' + 4) * (n + 1) ^ max kW 1 := by ring
    rw [heq]
    exact le_trans key (le_of_eq hfin)
  have hTle : T n (witBound cE kE cW n + n + 1) ≤
      cT * (cW' + 4) ^ kT * (n + 1) ^ (max kW 1 * kT) := by
    calc T n (witBound cE kE cW n + n + 1)
        ≤ cT * (n + (witBound cE kE cW n + n + 1) + 1) ^ kT := hTb n _
      _ ≤ cT * ((cW' + 4) * (n + 1) ^ max kW 1) ^ kT :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg kT)
      _ = cT * (cW' + 4) ^ kT * (n + 1) ^ (max kW 1 * kT) := by
            rw [Nat.mul_pow, ← Nat.pow_mul]
            ring
  have hD : (n + 1) ^ max kW 1 ≤ (n + 1) ^ max (max kW 1) ((max kW 1) * kT) :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hD' : (n + 1) ^ (max kW 1 * kT) ≤ (n + 1) ^ max (max kW 1) ((max kW 1) * kT) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hW3 : witBound cE kE cW n + 3 ≤ (cW' + 4) * (n + 1) ^ max kW 1 := by
    have h3 : (3 : Nat) ≤ 3 * (n + 1) ^ max kW 1 := by
      calc (3 : Nat) = 3 * 1 := (Nat.mul_one 3).symm
        _ ≤ 3 * (n + 1) ^ max kW 1 := Nat.mul_le_mul_left _ hm
    have key : witBound cE kE cW n + 3 ≤ cW' * (n + 1) ^ max kW 1 + 3 * (n + 1) ^ max kW 1 :=
      Nat.add_le_add hW' h3
    have hfin : cW' * (n + 1) ^ max kW 1 + 3 * (n + 1) ^ max kW 1
        = (cW' + 3) * (n + 1) ^ max kW 1 := by rw [Nat.add_mul]
    -- (cW'+3) ≤ (cW'+4)
    have hle : (cW' + 3) * (n + 1) ^ max kW 1 ≤ (cW' + 4) * (n + 1) ^ max kW 1 :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans (le_trans key (le_of_eq hfin)) hle
  have hstep1 : (cW' + 4) * (n + 1) ^ max kW 1 ≤
      (cW' + 4) * (n + 1) ^ max (max kW 1) ((max kW 1) * kT) :=
    Nat.mul_le_mul_left _ hD
  have hstep2 : cT * (cW' + 4) ^ kT * (n + 1) ^ (max kW 1 * kT) ≤
      cT * (cW' + 4) ^ kT * (n + 1) ^ max (max kW 1) ((max kW 1) * kT) :=
    Nat.mul_le_mul_left _ hD'
  calc witBound cE kE cW n + 3 + T n (witBound cE kE cW n + n + 1)
      ≤ (cW' + 4) * (n + 1) ^ max kW 1 +
          cT * (cW' + 4) ^ kT * (n + 1) ^ (max kW 1 * kT) := Nat.add_le_add hW3 hTle
    _ ≤ (cW' + 4) * (n + 1) ^ max (max kW 1) ((max kW 1) * kT) +
          cT * (cW' + 4) ^ kT * (n + 1) ^ max (max kW 1) ((max kW 1) * kT) :=
        Nat.add_le_add hstep1 hstep2
    _ = ((cW' + 4) + cT * (cW' + 4) ^ kT) *
          (n + 1) ^ max (max kW 1) ((max kW 1) * kT) := by ring

/-- 分隔符后的内容不影响证书解码。 -/
theorem readW_append_stop (Cm : Chk) (u : List (Fin (Cm.M.nΓ + 1)))
    (v : List (Fin (Cm.M.nΓ + 1))) :
    readW Cm (u ++ Cm.symStop :: v) = readW Cm (u ++ [Cm.symStop]) := by
  induction u with
  | nil => simp [readW]
  | cons a u ih =>
      by_cases h : a = Cm.symStop
      · simp [readW, h]
      · simp only [List.cons_append, readW, h, if_false]
        rw [ih]

theorem strip_append_stop (Cm : Chk) (u : List (Fin (Cm.M.nΓ + 1)))
    (v : List (Fin (Cm.M.nΓ + 1))) :
    strip Cm (u ++ Cm.symStop :: v) = strip Cm (u ++ [Cm.symStop]) := by
  induction u with
  | nil => simp [strip, readW, Chk.symStop_ne_blank]
  | cons a u ih =>
      by_cases h : a = Cm.M.blank
      · simp only [List.cons_append, strip, h, if_true]
        exact ih
      · by_cases hs : a = Cm.symStop
        · subst hs
          simp [strip, h, readW, Chk.symStop_ne_blank Cm]
        · simp only [List.cons_append, strip, h, if_false, readW, hs]
          rw [readW_append_stop Cm u v]

/-- 证书字母表里的串，其 `strip` 长度不超过串长。 -/
theorem strip_allGuess_length_le (Cm : Chk) {n : Nat} {t : List (Fin (Cm.M.nΓ + 1))}
    (ht : t ∈ allGuess Cm n) : (strip Cm (t ++ [Cm.symStop])).length ≤ n := by
  have hlen : t.length = n := allGuess_length Cm ht
  calc (strip Cm (t ++ [Cm.symStop])).length ≤ t.length := strip_stop_le Cm t
    _ = n := hlen

/-- **主桥接定理**：语义 `NP` + 检查机能编译（`CheckTape`）+ 编码规模多项式
⇒ 编码语言落在**分族**多项式时间非确定类里。 -/
theorem NP_subset_PolyNTIMEfam_of_checkTape
    (enc : Formula → List Bool)
    (hEnc : ∃ cE kE : Nat, ∀ f : Formula, Formula.size f ≤ cE * ((enc f).length + 1) ^ kE)
    (hCT : ∀ (V : Verifier), PolyWitnessBound V →
      ∃ (Cm : Chk) (CT : CheckTape Cm V.W V.check enc),
        (∀ w : V.W, (CT.witEnc w).length ≤ V.wlen w) ∧ Poly2 CT.T)
    (L : Language) (hL : NP L) : PolyNTIMEfam (EncodedLang enc L) := by
  obtain ⟨V, hsound, hcomplete, hbound⟩ := hL
  obtain ⟨cE, kE, hEnc'⟩ := hEnc
  obtain ⟨cW, hWb⟩ := hbound
  obtain ⟨Cm, CT, hWL, hTpoly⟩ := hCT V ⟨cW, hWb⟩
  have hpoly := poly_total cE kE cW CT.T hTpoly
  obtain ⟨cP, kP, hP⟩ := hpoly
  refine ⟨cP, kP, NTIMEfam_mono (fun n => hP n) ?_⟩
  refine ⟨(fun n => guessWrapper (witBound cE kE cW n) Cm),
    (fun n => accW (witBound cE kE cW n) Cm CT.acc), ?_, ?_⟩
  · -- 总性
    intro n x hx c hc
    rw [run_check (witBound cE kE cW n) Cm x (CT.T n (witBound cE kE cW n + n + 1))] at hc
    obtain ⟨t', _ht', hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨c', hc'run, rfl⟩ := List.mem_map.mp hc'
    have hlen2 : (t' ++ [Cm.symStop] ++ x.map Cm.M.inp).length
        = witBound cE kE cW n + n + 1 := by
      rw [List.length_append, List.length_append, List.length_map, List.length_singleton]
      have hlen' := allGuess_length Cm _ht'
      rw [hlen']
      omega
    have hh := CT.halts (t' ++ [Cm.symStop] ++ x.map Cm.M.inp) x c'
    rw [show x.length = n from hx, hlen2] at hh
    exact (halted_ccfg (witBound cE kE cW n) Cm c').mpr (hh hc'run)
  · -- 正确性
    intro n x hx
    have hq : witBound cE kE cW n = witBound cE kE cW n := rfl
    constructor
    · -- `x ∈ EncodedLang` ⇒ 接受
      rintro ⟨f, hf, hLf⟩
      obtain ⟨w, hw⟩ := hcomplete f hLf
      have hwb : (CT.witEnc w).length ≤ witBound cE kE cW n := by
        have h1 : V.wlen w ≤ (Formula.size f + 1) ^ cW + cW := hWb f w hw
        have hsz : Formula.size f ≤ cE * (n + 1) ^ kE := by
          have h2 := hEnc' f
          rw [hf] at h2
          rw [hx] at h2
          exact h2
        have h3 : (Formula.size f + 1) ^ cW ≤ (cE * (n + 1) ^ kE + 1) ^ cW :=
          Nat.pow_le_pow_left (by omega) cW
        have h4 := hWL w
        unfold witBound
        omega
      have hmem : (List.replicate (witBound cE kE cW n - (CT.witEnc w).length) Cm.M.blank ++
          (CT.witEnc w).map Cm.dataSym) ∈ allGuess Cm (witBound cE kE cW n) := by
        rw [mem_allGuess]
        refine ⟨?_, ?_⟩
        · rw [List.length_append, List.length_replicate, List.length_map]
          omega
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
            exact Or.inr (Or.inr rfl)
          · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
            cases b with
            | false => exact Or.inl rfl
            | true => exact Or.inr (Or.inl rfl)
      have hstrip : strip Cm ((List.replicate (witBound cE kE cW n - (CT.witEnc w).length)
          Cm.M.blank ++ (CT.witEnc w).map Cm.dataSym) ++ [Cm.symStop] ++ x.map Cm.M.inp)
          = CT.witEnc w := by
        have hassoc : (List.replicate (witBound cE kE cW n - (CT.witEnc w).length)
            Cm.M.blank ++ (CT.witEnc w).map Cm.dataSym) ++ [Cm.symStop] ++ x.map Cm.M.inp
            = (List.replicate (witBound cE kE cW n - (CT.witEnc w).length)
              Cm.M.blank ++ (CT.witEnc w).map Cm.dataSym) ++ Cm.symStop :: x.map Cm.M.inp := by
          simp
        rw [hassoc, strip_append_stop]
        exact strip_pad Cm _ (CT.witEnc w)
      have hdec := (CT.decides ((List.replicate (witBound cE kE cW n - (CT.witEnc w).length)
        Cm.M.blank ++ (CT.witEnc w).map Cm.dataSym) ++ [Cm.symStop] ++ x.map Cm.M.inp) x).mpr
        ⟨f, hf, by rw [hstrip, CT.dec_witEnc]; exact hw⟩
      have hlen2 : ((List.replicate (witBound cE kE cW n - (CT.witEnc w).length)
          Cm.M.blank ++ (CT.witEnc w).map Cm.dataSym) ++ [Cm.symStop] ++ x.map Cm.M.inp).length
          = witBound cE kE cW n + n + 1 := by
        simp only [List.length_append, List.length_replicate, List.length_map,
          List.length_singleton, List.length_cons, List.length_nil]
        omega
      rw [show x.length = n from hx, hlen2] at hdec
      have hcomp := guessWrapper_complete (witBound cE kE cW n) Cm CT.acc x _ hmem
        (CT.T n (witBound cE kE cW n + n + 1)) hdec
      have heqt : CT.T n (witBound cE kE cW n + n + 1) + witBound cE kE cW n + 3
          = witBound cE kE cW n + 3 + CT.T n (witBound cE kE cW n + n + 1) := by omega
      rw [heqt] at hcomp
      exact hcomp
    · -- 接受 ⇒ `x ∈ EncodedLang`
      intro hacc
      obtain ⟨t', ht', hsound'⟩ := guessWrapper_sound (witBound cE kE cW n) Cm CT.acc x
        (witBound cE kE cW n + 3 + CT.T n (witBound cE kE cW n + n + 1)) hacc
      have hsub : witBound cE kE cW n + 3 +
            CT.T n (witBound cE kE cW n + n + 1) - (witBound cE kE cW n + 3)
            = CT.T n (witBound cE kE cW n + n + 1) := by omega
      rw [hsub] at hsound'
      have hlen2 : (t' ++ [Cm.symStop] ++ x.map Cm.M.inp).length
          = witBound cE kE cW n + n + 1 := by
        simp only [List.length_append, List.length_map, List.length_singleton, List.length_cons,
          List.length_nil]
        have hlen' := allGuess_length Cm ht'
        omega
      have hdec2 := (CT.decides (t' ++ [Cm.symStop] ++ x.map Cm.M.inp) x)
      rw [show x.length = n from hx, hlen2] at hdec2
      obtain ⟨f, hf, hck⟩ := hdec2.mp hsound'
      exact ⟨f, hf, hsound f (CT.dec (strip Cm (t' ++ [Cm.symStop] ++ x.map Cm.M.inp))) hck⟩

/-! ### 8.4 缺口（诚实账）

上面的桥接给出的是**分族**（每长度一台机器 `M n`）结论。E14 的
`NTIME` / `PolyNTIME` 要求**单台**机器：一个固定的 `nQ` 必须对所有长度成立，
而证书长度 `witBound n` 随 `n` 增长，所以 `guessWrapper (witBound n)` 的
状态数也随 `n` 增长 —— 不存在单一的 `k`。要把分族结果单机化，需要让机器
在带子上自己**计算并存储** `witBound n`（扫输入计数 / 重复复制），这是
标准但冗长的构造（约数百行转移表），本文件未做。E14 的条件式
`NP_subset_PolyNTIME_of_guessWrapper` 因此仍然只被**具体化**到分族版本，
没有被完全消解。 -/

/-! ## 9. E13 `assignCheck` 的落地：见证长度硬约束 -/

/-- `assignCheck` 接受 ⇒ 见证长度恰为 `Formula.bound f`。 -/
theorem assignCheck_witness_len {f : Formula} {w : List Bool}
    (h : assignCheck f w = true) : w.length = Formula.bound f := by
  unfold assignCheck at h
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

/-- **包装机的硬步数下界（`assignCheck` 版）**：若 `CheckTape` 把
`assignCheck` 编译到机器上，那么包装机接受 `enc f` 时必须先猜到长度
`bound f` 的证书 —— 于是至少跑 `bound f + 3` 步。

这就是「`k` 必须 ≥ `bound f`」的形式化版本：证书长度界不能比公式的
赋值数更小。`hTle` 是「包装机确实把检查机跑到契约允许的时间」这一前提。 -/
theorem assignCheck_wrapper_steps_ge
    (Cm : Chk) (enc : Formula → List Bool) (CT : CheckTape Cm (List Bool) assignCheck enc)
    (henc : Function.Injective enc) (hdecI : ∀ l : List Bool, CT.dec l = l)
    (f : Formula) (k t : Nat)
    (hTle : t - (k + 3) ≤ CT.T (enc f).length ((enc f).length + k + 1))
    (hacc : AcceptsFrom (guessWrapper k Cm) (accW k Cm CT.acc) (init (guessWrapper k Cm) (enc f)) t) :
    Formula.bound f + 3 ≤ t := by
  obtain ⟨t', ht', hsound⟩ := guessWrapper_sound k Cm CT.acc (enc f) t hacc
  have hlen' : t'.length = k := allGuess_length Cm ht'
  -- `strip` 的长度 ≤ `k`
  have hstrip_eq : strip Cm (t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp)
      = strip Cm (t' ++ [Cm.symStop]) := by
    have hassoc : t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp
        = t' ++ Cm.symStop :: (enc f).map Cm.M.inp := by simp
    rw [hassoc, strip_append_stop]
  have hstrip_len : (strip Cm (t' ++ [Cm.symStop])).length ≤ k := by
    calc (strip Cm (t' ++ [Cm.symStop])).length ≤ t'.length := strip_stop_le Cm t'
      _ = k := hlen'
  -- 带子长度 = `|enc f| + k + 1`
  have hlen_eq : (t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp).length
      = (enc f).length + k + 1 := by
    simp only [List.length_append, List.length_map, List.length_singleton, List.length_cons,
      List.length_nil]
    omega
  -- 把包装机的接受搬成「检查机在契约时间 `T` 内接受」
  have hTle' : t - (k + 3) ≤
      CT.T (enc f).length ((t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp).length) := by
    rw [hlen_eq]
    exact hTle
  have haccT : AcceptsFrom Cm.M CT.acc
      (Cm.startOn (t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp))
      (CT.T (enc f).length ((t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp).length)) :=
    acceptsFrom_mono Cm.M CT.acc _ hTle' hsound
  -- 契约 ⟹ 存在公式与证书
  obtain ⟨f', hf', hck⟩ := (CT.decides (t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp) (enc f)).mp haccT
  have hck' : assignCheck f' (strip Cm (t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp)) = true := by
    simpa only [hdecI (strip Cm (t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp))] using hck
  have hwlen : (strip Cm (t' ++ [Cm.symStop] ++ (enc f).map Cm.M.inp)).length = Formula.bound f' :=
    assignCheck_witness_len hck'
  have hbound_le : Formula.bound f' ≤ k := by
    rw [← hwlen, hstrip_eq]
    exact hstrip_len
  have hff : f' = f := henc hf'
  rw [hff] at hwlen hbound_le
  have hsteps : k + 3 ≤ t := guessWrapper_steps_ge k Cm CT.acc (enc f) t hacc
  omega

/-- **反退化（语义层）**：若某个编码下 `bound` 相对 `|enc f|` 不是多项式有界的，
则**包装机型式**的任何多项式时间族都不可能用它判定该语言：族里的第 `n` 台
机器至少需要 `bound f + 3` 步，而 `bound f` 超多项式。
（只陈述包装机下界；一般机器可以绕开「猜证书」，故不能由本定理直接否定。） -/
theorem assignCheck_superpoly_blocks_wrapper
    (Cm : Chk) (enc : Formula → List Bool) (CT : CheckTape Cm (List Bool) assignCheck enc)
    (henc : Function.Injective enc) (hdecI : ∀ l : List Bool, CT.dec l = l)
    (f : Formula) (k t : Nat)
    (hTle : t - (k + 3) ≤ CT.T (enc f).length ((enc f).length + k + 1))
    (hacc : AcceptsFrom (guessWrapper k Cm) (accW k Cm CT.acc) (init (guessWrapper k Cm) (enc f)) t)
    (hsuper : ∀ c j : Nat, c * ((enc f).length + 1) ^ j < Formula.bound f) :
    ∀ c j : Nat, c * ((enc f).length + 1) ^ j < t := by
  intro c j
  have h1 := assignCheck_wrapper_steps_ge Cm enc CT henc hdecI f k t hTle hacc
  have h2 := hsuper c j
  omega

/-! ## 10. 公理审计 -/

#print axioms guessWrapper_accepts_iff
#print axioms guessWrapper_steps_ge
#print axioms NP_subset_PolyNTIMEfam_of_checkTape
#print axioms assignCheck_wrapper_steps_ge

end PvsNP.GuessWrapperTM
