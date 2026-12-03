import PvsNP.PSPACEHalting

/-!
# N45 计数器模拟机：一台**自己按格数递减、自己停机**的二进制倒计数器

`StepData` / `LapTMData` 两条路线都死在「字段只谈 `s.M` 自己的停机」上
（`not_forall_stepData`、`not_forall_lapTMData`）。正确的义务必须让**新造的 `N` 自己停**。
本文件造这台机器的核心零件：一个**带固定成本趟**的二进制倒计数器。

## 机器（单一 `δ`，逐条写死）

字母表 `CAlpha`：`b0`（位 0）、`b1`（位 1）、`sep`（右端界）、`mark`（左端界）。
带面：`[mark] ++ bits ++ [sep]`，读头从 `mark` 出发；`bits` 是二进制数，**最低位在最左**
（紧挨 `mark`）。状态：

* `go`：读到 `mark`，右移进入位区；
* `at`：进位扫描——读 `b0` 写 `b1` 继续右移；读 `b1` 写 `b0` 转 `copy`；读 `sep` 转 `underU`；
* `copy`：把余下的位原样抄过（不改变值），读到 `sep` 转 `ret`；
* `ret`：一路左行，读到 `mark` 转 `go`（一趟结束，可接下一趟）；
* `underU`：下溢趟的回程（左行到 `mark`），然后转 `under`（**停机态**）；
* `under`：拒绝态；`ok`：接受态（本机器永不进入，仅作 `accept` 占位）。

**关键：每一趟都恰好 `2B+3` 步**（`B = bits.length`），与进位长度无关——因为
`at` 扫到第一个 `b1` 之后，`copy` 仍把余下的位全部走一遍。所以趟成本是**闭式常数**，
不是「平均摊销」，这正是后面拼 `T` 趟时 `lap_iterate_const` 要的「同一个 `L`」。

## 证了什么（逐字）与没证什么

已证（本文件内，全部无 sorry）：
* `decSyms` / `decN` 的语义：长度保持、值每趟减一、下溢时值不足趟数；
* 各相位的单步引理与带精确成本的多步引理
  （`ctr_at_scan`、`ctr_at_hit`、`ctr_copy_bits`、`ctr_ret_run`、`ctr_under_run`、`ctr_after_go`）；
* **一趟成功** `ctr_tick_some`：`decSyms xs = some ys` ⇒ 恰好 `2·|xs|+3` 步回到 `cfg ys` 且未停机；
* **一趟下溢** `ctr_tick_none`：全 `b0` ⇒ 恰好 `2·|xs|+3` 步后 `under` 停机；
* **自己停机** `ctr_halt_of_val`：值为 `n` 的计数器跑 `n+1` 趟（`(n+1)·(2·|xs|+3)` 步）后必停；
* `acceptsInSpace` 的两支语义（到 `accept` ⇒ 真；从未停机 ⇒ 假）。

**未证（明确记录，不声明）**：
* 整条轨迹的空间恒等式（只证了单步 `space` 单调不降的既有引理，未证本机每步恰好不变）；
* 整机 `N s`：`s.M` 的一步如何与计数器一趟同步、越界如何映射到 `under`；
* 判定等价两条（预算内接受 ⇒ 接受；预算内不停机/拒绝 ⇒ 拒绝）；
* `StepSimGap` 接线与 `PSPACE ⊆ DSPACEStrict`。

两条硬障碍：
1. `StepTraceLoose.L : ℕ` 是与输入无关的常数，而计数器位宽 `B(x)` 随 `|x|` 增长；
   逐趟扣计数器要求 `L ≥ 2·B(x)+3`，常数 `L` 不可能——接口必须改成 `L : List Bool → ℕ`。
2. `ptrM` 没有越界墙：数据区外扩会写坏右端 `sep`，`ptr_dn` 永远扫不到界；
   要做整机 `N s` 必须另造带墙的指针布局，并把越界映射到 `under`（本文件未做）。

零 sorry / 零 admit / 零新增 axiom；只新建本文件，不改任何既有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace PvsNP

noncomputable section

namespace Ctr

/-! ## §1 字母表、状态、转移表 -/

/-- 字母表：位 0、位 1、右端界、左端界。 -/
inductive CAlpha where
  | b0 | b1 | sep | mark
  deriving DecidableEq, Repr

/-- 状态。`under` 是拒绝停机态，`ok` 是接受态（永不进入）。 -/
inductive CState where
  | go | at | copy | ret | underU | under | ok
  deriving DecidableEq, Repr

/-- 转移表（逐条写死）。 -/
def cDelta : CState → CAlpha → CState × CAlpha × Dir
  | .go, .mark => (.at, .mark, .right)
  | .at, .b0 => (.at, .b1, .right)
  | .at, .b1 => (.copy, .b0, .right)
  | .at, .sep => (.underU, .sep, .left)
  | .copy, .b0 => (.copy, .b0, .right)
  | .copy, .b1 => (.copy, .b1, .right)
  | .copy, .sep => (.ret, .sep, .left)
  | .ret, .b0 => (.ret, .b0, .left)
  | .ret, .b1 => (.ret, .b1, .left)
  | .ret, .mark => (.go, .mark, .stay)
  | .underU, .b0 => (.underU, .b0, .left)
  | .underU, .b1 => (.underU, .b1, .left)
  | .underU, .mark => (.under, .mark, .stay)
  | _, c => (.under, c, .stay)

/-- 倒计数器本体。 -/
def ctrM : TM CState CAlpha where
  start := .go
  accept := .ok
  reject := .under
  blank := .b0
  inp := fun _ => .b0
  δ := cDelta

/-- 读空带时的默认符号。 -/
abbrev dft : CAlpha := .b0

/-- 一位的符号。 -/
def bitSym (b : Bool) : CAlpha := if b then .b1 else .b0

/-- 位串 → 符号串。 -/
def bits (bs : List Bool) : List CAlpha := bs.map bitSym

@[simp] theorem bits_nil : bits [] = [] := rfl
@[simp] theorem bits_cons (b : Bool) (bs : List Bool) :
    bits (b :: bs) = bitSym b :: bits bs := rfl

theorem bits_append (bs cs : List Bool) : bits (bs ++ cs) = bits bs ++ bits cs := by
  simp [bits]

@[simp] theorem bits_false_replicate (z : ℕ) :
    bits (List.replicate z false) = List.replicate z .b0 := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ, ih, bitSym]

@[simp] theorem bits_true_replicate (z : ℕ) :
    bits (List.replicate z true) = List.replicate z .b1 := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ, ih, bitSym]

/-- 趟首格局：`[mark] ++ bits ++ [sep]`，读头在 `mark`。 -/
def cfg (xs : List CAlpha) : Cfg CState CAlpha := ⟨.go, [], .mark, xs ++ [.sep]⟩

@[simp] theorem cfg_state (xs : List CAlpha) : (cfg xs).state = .go := rfl
@[simp] theorem cfg_left (xs : List CAlpha) : (cfg xs).left = [] := rfl
@[simp] theorem cfg_head (xs : List CAlpha) : (cfg xs).head = .mark := rfl
@[simp] theorem cfg_right (xs : List CAlpha) : (cfg xs).right = xs ++ [.sep] := rfl

/-- 趟首格数：`B + 2`。 -/
theorem cfg_space (xs : List CAlpha) : (cfg xs).space = xs.length + 2 := by
  simp only [Cfg.space, cfg, List.length_nil, List.length_append, List.length_cons,
    List.length_nil]
  omega

/-! ## §2 语义层：`decSyms`（一趟的位串变换） -/

/-- 倒计一趟：找到第一个 `.b1`，把它置 `.b0`，之前的 `.b0` 全置 `.b1`。
全 `.b0`（下溢）时返回 `none`。 -/
def decSyms : List CAlpha → Option (List CAlpha)
  | [] => none
  | .b0 :: xs => (decSyms xs).map (fun r => .b1 :: r)
  | .b1 :: xs => some (.b0 :: xs)
  | _ => none

@[simp] theorem decSyms_b0 (xs : List CAlpha) :
    decSyms (.b0 :: xs) = (decSyms xs).map (fun r => .b1 :: r) := rfl
@[simp] theorem decSyms_b1 (xs : List CAlpha) :
    decSyms (.b1 :: xs) = some (.b0 :: xs) := rfl
@[simp] theorem decSyms_sep (xs : List CAlpha) :
    decSyms (.sep :: xs) = none := rfl
@[simp] theorem decSyms_mark (xs : List CAlpha) :
    decSyms (.mark :: xs) = none := rfl

/-- 只含位符号的串（保证机器不会撞上 `mark`/`sep`）。 -/
def OnlyBits (xs : List CAlpha) : Prop := ∀ x ∈ xs, x = .b0 ∨ x = .b1

theorem onlyBits_tail {x : CAlpha} {xs : List CAlpha} (h : OnlyBits (x :: xs)) :
    OnlyBits xs := fun y hy => h y (List.mem_cons_of_mem x hy)

theorem onlyBits_b0 (z : ℕ) : OnlyBits (List.replicate z .b0) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact Or.inl rfl

theorem onlyBits_b1 (z : ℕ) : OnlyBits (List.replicate z .b1) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact Or.inr rfl

theorem onlyBits_bits (bs : List Bool) : OnlyBits (bits bs) := by
  intro x hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem onlyBits_left {a b : List CAlpha} (h : OnlyBits (a ++ b)) : OnlyBits a :=
  fun x hx => h x (List.mem_append_left b hx)

theorem onlyBits_right {a b : List CAlpha} (h : OnlyBits (a ++ b)) : OnlyBits b :=
  fun x hx => h x (List.mem_append_right a hx)

theorem onlyBits_append {xs ys : List CAlpha} (h1 : OnlyBits xs) (h2 : OnlyBits ys) :
    OnlyBits (xs ++ ys) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact h1 x h
  · exact h2 x h

/-- `decSyms` 保持长度（成功分支）。 -/
theorem decSyms_length (xs : List CAlpha) (ys : List CAlpha) (h : decSyms xs = some ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [decSyms] at h
  | cons x xs ih =>
    cases x with
    | b0 =>
      rw [decSyms_b0] at h
      cases hd : decSyms xs with
      | none => rw [hd] at h; simp at h
      | some r =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst ys
        simp only [List.length_cons]
        rw [ih r hd]
    | b1 => rw [decSyms_b1] at h; simp only [Option.some.injEq] at h; subst ys; simp
    | sep => simp [decSyms] at h
    | mark => simp [decSyms] at h

/-- `decSyms` 的像仍是位符号串。 -/
theorem onlyBits_of_decSyms (xs ys : List CAlpha) (hb : OnlyBits xs)
    (h : decSyms xs = some ys) : OnlyBits ys := by
  induction xs generalizing ys with
  | nil => simp [decSyms] at h
  | cons x xs ih =>
    have ht := onlyBits_tail hb
    cases x with
    | b0 =>
      rw [decSyms_b0] at h
      cases hd : decSyms xs with
      | none => rw [hd] at h; simp at h
      | some r =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst ys
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact Or.inr rfl
        · exact ih r ht hd y hy'
    | b1 =>
      rw [decSyms_b1] at h
      simp only [Option.some.injEq] at h
      subst ys
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact Or.inl rfl
      · exact ht y hy'
    | sep => simp [decSyms] at h
    | mark => simp [decSyms] at h

/-- 全部是 `.b0` ⟺ `decSyms` 下溢（在位符号串上）。 -/
theorem decSyms_none_iff {xs : List CAlpha} (h : OnlyBits xs) :
    decSyms xs = none ↔ ∀ x ∈ xs, x = .b0 := by
  induction xs with
  | nil => simp [decSyms]
  | cons x xs ih =>
    have ht := onlyBits_tail h
    rcases h x (by simp) with rfl | rfl
    · rw [decSyms_b0]
      cases hd : decSyms xs with
      | none =>
        simp only [decSyms_b0, hd, Option.map_none]
        constructor
        · intro _ y hy
          rcases List.mem_cons.1 hy with rfl | hy'
          · rfl
          · exact (ih ht).1 hd y hy'
        · intro _; trivial
      | some r =>
        simp only [decSyms_b0, hd, Option.map_some]
        constructor
        · intro hc; exact absurd hc (by simp)
        · intro hall
          have hall' : ∀ y ∈ xs, y = .b0 :=
            fun y hy => hall y (List.mem_cons_of_mem _ hy)
          have hz := (ih ht).2 hall'
          rw [hd] at hz
          exact absurd hz (by simp)
    · rw [decSyms_b1]
      constructor
      · intro hc; exact absurd hc (by simp)
      · intro hall
        exact absurd (hall _ (List.mem_cons_self ..)) (by decide)

/-- 二进制数值（最低位在最左）。 -/
def cval : List CAlpha → ℕ
  | [] => 0
  | .b0 :: xs => 2 * cval xs
  | .b1 :: xs => 2 * cval xs + 1
  | _ => 0

/-- 成功一趟：值恰好减一。 -/
theorem cval_decSyms (xs ys : List CAlpha) (h : decSyms xs = some ys) :
    cval xs = cval ys + 1 := by
  induction xs generalizing ys with
  | nil => simp [decSyms] at h
  | cons x xs ih =>
    cases x with
    | b0 =>
      rw [decSyms_b0] at h
      cases hd : decSyms xs with
      | none => rw [hd] at h; simp at h
      | some r =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst ys
        have h1 := ih r hd
        simp only [cval]
        omega
    | b1 =>
      rw [decSyms_b1] at h
      simp only [Option.some.injEq] at h
      subst ys
      simp only [cval]
    | sep => simp [decSyms] at h
    | mark => simp [decSyms] at h

/-- 下溢一趟：值为 0。 -/
theorem cval_eq_zero_of_decSyms_none {xs : List CAlpha} (h : OnlyBits xs)
    (hn : decSyms xs = none) : cval xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := onlyBits_tail h
    rcases h x (by simp) with rfl | rfl
    · have hx : decSyms xs = none := by
        rw [decSyms_b0] at hn
        cases hd : decSyms xs with
        | none => rfl
        | some r => rw [hd] at hn; simp at hn
      simp only [cval]
      rw [ih ht hx]
    · simp at hn

/-- `n` 趟的语义。 -/
def decN : ℕ → List CAlpha → Option (List CAlpha)
  | 0, xs => some xs
  | n + 1, xs =>
      match decSyms xs with
      | none => none
      | some ys => decN n ys

theorem decN_some_length (n : ℕ) (xs ys : List CAlpha) (h : decN n xs = some ys) :
    ys.length = xs.length := by
  induction n generalizing xs with
  | zero => simp [decN] at h; subst h; rfl
  | succ n ih =>
    cases hd : decSyms xs with
    | none => simp [decN, hd] at h
    | some r =>
      simp only [decN, hd] at h
      rw [ih r h, decSyms_length xs r hd]

theorem decN_some_val (n : ℕ) (xs ys : List CAlpha) (h : decN n xs = some ys) :
    cval xs = cval ys + n := by
  induction n generalizing xs with
  | zero => simp [decN] at h; subst h; omega
  | succ n ih =>
    cases hd : decSyms xs with
    | none => simp [decN, hd] at h
    | some r =>
      simp only [decN, hd] at h
      have h1 := cval_decSyms xs r hd
      have h2 := ih r h
      omega

theorem decN_none_val (n : ℕ) (xs : List CAlpha) (hb : OnlyBits xs)
    (h : decN n xs = none) : cval xs < n := by
  induction n generalizing xs with
  | zero => simp [decN] at h
  | succ n ih =>
    cases hd : decSyms xs with
    | none =>
      have hz := cval_eq_zero_of_decSyms_none hb hd
      omega
    | some r =>
      simp only [decN, hd] at h
      have h1 := cval_decSyms xs r hd
      have hb' := onlyBits_of_decSyms xs r hb hd
      have h2 := ih r hb' h
      omega


/-! ## §3 单步引理（逐相位） -/

theorem ctr_go_step (xs : List CAlpha) :
    ctrM.run 1 (cfg xs) =
      ⟨CState.at, [CAlpha.mark], (xs ++ [CAlpha.sep]).headD dft, (xs ++ [CAlpha.sep]).tail⟩ := by
  cases xs <;> simp [TM.run, ctrM, cDelta, TM.step, TM.halted, TM.move, cfg]

theorem ctr_at_b0 (acc : List CAlpha) (x : CAlpha) (xs : List CAlpha) :
    ctrM.step ⟨.at, acc, .b0, x :: xs⟩ = ⟨.at, .b1 :: acc, x, xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_at_b1 (acc : List CAlpha) (x : CAlpha) (xs : List CAlpha) :
    ctrM.step ⟨.at, acc, .b1, x :: xs⟩ = ⟨.copy, .b0 :: acc, x, xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_at_b1_nil (acc : List CAlpha) :
    ctrM.step ⟨.at, acc, .b1, []⟩ = ⟨.copy, .b0 :: acc, dft, []⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_at_b0_any (acc : List CAlpha) (cs : List CAlpha) :
    ctrM.step ⟨.at, acc, .b0, cs⟩ = ⟨.at, .b1 :: acc, cs.headD dft, cs.tail⟩ := by
  cases cs <;> simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_at_b1_any (acc : List CAlpha) (cs : List CAlpha) :
    ctrM.step ⟨.at, acc, .b1, cs⟩ = ⟨.copy, .b0 :: acc, cs.headD dft, cs.tail⟩ := by
  cases cs <;> simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_at_sep_nil :
    ctrM.step ⟨.at, [], .sep, []⟩ = ⟨CState.underU, [], dft, [CAlpha.sep]⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_at_sep_cons (b : CAlpha) (acc : List CAlpha) :
    ctrM.step ⟨.at, b :: acc, .sep, []⟩ = ⟨CState.underU, acc, b, [CAlpha.sep]⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_copy_b0 (acc : List CAlpha) (x : CAlpha) (xs : List CAlpha) :
    ctrM.step ⟨.copy, acc, .b0, x :: xs⟩ = ⟨.copy, .b0 :: acc, x, xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_copy_b1 (acc : List CAlpha) (x : CAlpha) (xs : List CAlpha) :
    ctrM.step ⟨.copy, acc, .b1, x :: xs⟩ = ⟨.copy, .b1 :: acc, x, xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_copy_b0_any (acc : List CAlpha) (cs : List CAlpha) :
    ctrM.step ⟨.copy, acc, .b0, cs⟩ = ⟨.copy, .b0 :: acc, cs.headD dft, cs.tail⟩ := by
  cases cs <;> simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_copy_b1_any (acc : List CAlpha) (cs : List CAlpha) :
    ctrM.step ⟨.copy, acc, .b1, cs⟩ = ⟨.copy, .b1 :: acc, cs.headD dft, cs.tail⟩ := by
  cases cs <;> simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_copy_sep_nil :
    ctrM.step ⟨.copy, [], .sep, []⟩ = ⟨CState.ret, [], dft, [CAlpha.sep]⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_copy_sep_cons (b : CAlpha) (acc : List CAlpha) :
    ctrM.step ⟨.copy, b :: acc, .sep, []⟩ = ⟨CState.ret, acc, b, [CAlpha.sep]⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_ret_b0 (b : CAlpha) (acc : List CAlpha) (xs : List CAlpha) :
    ctrM.step ⟨.ret, b :: acc, .b0, xs⟩ = ⟨.ret, acc, b, .b0 :: xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_ret_b1 (b : CAlpha) (acc : List CAlpha) (xs : List CAlpha) :
    ctrM.step ⟨.ret, b :: acc, .b1, xs⟩ = ⟨.ret, acc, b, .b1 :: xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_ret_mark (xs : List CAlpha) :
    ctrM.step ⟨.ret, [], .mark, xs⟩ = ⟨CState.go, [], CAlpha.mark, xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_under_b0 (b : CAlpha) (acc : List CAlpha) (xs : List CAlpha) :
    ctrM.step ⟨.underU, b :: acc, .b0, xs⟩ = ⟨.underU, acc, b, .b0 :: xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_under_b1 (b : CAlpha) (acc : List CAlpha) (xs : List CAlpha) :
    ctrM.step ⟨.underU, b :: acc, .b1, xs⟩ = ⟨.underU, acc, b, .b1 :: xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]

theorem ctr_under_mark (xs : List CAlpha) :
    ctrM.step ⟨.underU, [], .mark, xs⟩ = ⟨CState.under, [], CAlpha.mark, xs⟩ := by
  simp [ctrM, cDelta, TM.step, TM.halted, TM.move]



@[simp] theorem ctr_run_one (c : Cfg CState CAlpha) : ctrM.run 1 c = ctrM.step c := rfl


@[simp] theorem ctr_run_zero (c : Cfg CState CAlpha) : ctrM.run 0 c = c := rfl

@[simp] theorem ctr_run_succ (n : ℕ) (c : Cfg CState CAlpha) :
    ctrM.run (n + 1) c = ctrM.run n (ctrM.step c) := rfl

theorem replicate_append_singleton (n : ℕ) (x : CAlpha) :
    List.replicate n x ++ [x] = x :: List.replicate n x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

theorem replicate_append_cons (n : ℕ) (x : CAlpha) (acc : List CAlpha) :
    List.replicate n x ++ x :: acc = x :: (List.replicate n x ++ acc) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

/-! ## §4 多步相位引理（带精确成本） -/

/-- `at` 相位：`pre` 全是 `.b0`，读头在第一个 `.b0`，扫过 `pre` 后再扫掉第一个 `.b1`。
`cs` 是 `.b1` 之后带面上的全部格子（位 + 末尾 `sep`）。 -/
theorem ctr_at_scan (acc : List CAlpha) (pre : List CAlpha)
    (hpre : ∀ x ∈ pre, x = .b0) (cs : List CAlpha) :
    ctrM.run (pre.length + 2)
      ⟨.at, acc, .b0, pre ++ .b1 :: cs⟩
    = ⟨.copy, .b0 :: List.replicate (pre.length + 1) CAlpha.b1 ++ acc,
        cs.headD dft, cs.tail⟩ := by
  induction pre generalizing acc with
  | nil =>
    simp only [List.length_nil, List.nil_append]
    rw [show (2 : ℕ) = 1 + 1 by omega]
    rw [ctr_run_succ]
    rw [ctr_at_b0_any]
    simp only [List.headD_cons, List.tail_cons]
    rw [ctr_run_succ]
    rw [ctr_at_b1_any]
    simp [List.replicate_succ]
  | cons x pre' ih =>
    have hx : x = .b0 := hpre x (by simp)
    subst hx
    simp only [List.length_cons, List.cons_append]
    rw [show pre'.length + 1 + 2 = (pre'.length + 2) + 1 by omega]
    rw [ctr_run_succ]
    rw [ctr_at_b0_any]
    simp only [List.headD_cons, List.tail_cons]
    rw [ih (.b1 :: acc) (fun y hy => hpre y (List.mem_cons_of_mem _ hy))]
    simp [List.replicate_succ, replicate_append_cons, List.append_assoc]

/-- `at` 相位（首格就是 `.b1`）：一步进 `copy`。 -/
theorem ctr_at_hit (acc : List CAlpha) (cs : List CAlpha) :
    ctrM.run 1 ⟨.at, acc, .b1, cs⟩
      = ⟨.copy, .b0 :: acc, cs.headD dft, cs.tail⟩ := by
  rw [show (1 : ℕ) = 0 + 1 by omega, ctr_run_succ]
  rw [ctr_at_b1_any]
  simp

/-- `copy` 相位：把 `cs` 原样抄过（`cs` 之后紧跟 `sep`）。
左带非空（`b :: acc`）——在我们的轨迹里恒有 `mark` 垫底。 -/
theorem ctr_copy_bits (b : CAlpha) (acc : List CAlpha) (cs : List CAlpha)
    (hb : b = .b0 ∨ b = .b1) (hcs : OnlyBits cs) :
    ctrM.run cs.length
      ⟨.copy, b :: acc, (cs ++ [CAlpha.sep]).headD dft, (cs ++ [CAlpha.sep]).tail⟩
    = ⟨.copy, cs.reverse ++ (b :: acc), .sep, []⟩ := by
  induction cs generalizing b acc with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    simp
  | cons x xs ih =>
    have hx : x = .b0 ∨ x = .b1 := hcs x (by simp)
    simp only [List.length_cons, List.cons_append]
    rw [ctr_run_succ]
    simp only [List.headD_cons, List.tail_cons]
    rcases hx with rfl | rfl
    · rw [ctr_copy_b0_any]
      rw [ih .b0 (b :: acc) (Or.inl rfl) (fun y hy => hcs y (List.mem_cons_of_mem _ hy))]
      simp [List.reverse_cons, List.append_assoc]
    · rw [ctr_copy_b1_any]
      rw [ih CAlpha.b1 (b :: acc) (Or.inr rfl) (fun y hy => hcs y (List.mem_cons_of_mem _ hy))]
      simp [List.reverse_cons, List.append_assoc]



/-- 回程列表恒等式：一趟结束时把「抄过的 `tail` + 已改写的 `pre`（以 `mark` 收尾）」还原。 -/
theorem ctr_copy_ret_ident (pre : List CAlpha) (hpre : pre ≠ []) (tail : List CAlpha) :
    (((tail.reverse ++ pre ++ [CAlpha.mark]).tail.dropLast).reverse
      ++ ((tail.reverse ++ pre ++ [CAlpha.mark]).headD dft) :: [CAlpha.sep])
      = pre.reverse ++ tail ++ [CAlpha.sep] := by
  induction tail generalizing pre with
  | nil =>
    rcases pre with _ | ⟨p, ps⟩
    · exact absurd rfl hpre
    · simp [List.reverse_cons, List.append_assoc]
  | cons t ts ih =>
    simpa [List.reverse_cons, List.append_assoc] using ih (t :: pre) (by simp)



/-- 计数器一趟的「已改写前缀」：`b0 :: b1^z`。 -/
def ctrPre (z : ℕ) : List CAlpha := .b0 :: List.replicate z .b1

/-- `copy` 相位收尾：在 `sep` 上左移一格转 `ret`（左带非空）。 -/
theorem ctr_copy_finish' (L : List CAlpha) (hL : L ≠ []) :
    ctrM.run 1 ⟨.copy, L, .sep, []⟩ = ⟨.ret, L.tail, L.headD dft, [CAlpha.sep]⟩ := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x xs =>
    rw [show ctrM.run 1 ⟨.copy, x :: xs, .sep, []⟩
        = ctrM.run 0 (ctrM.step ⟨.copy, x :: xs, .sep, []⟩) by rfl]
    rw [ctr_copy_sep_cons]
    simp

/-- `ret` 相位：左带 = `acc ++ [mark]`，一路左行到 `mark`，回 `go`。 -/
theorem ctr_ret_run (acc : List CAlpha) (b : CAlpha) (rest : List CAlpha)
    (hacc : ∀ x ∈ acc, x = .b0 ∨ x = .b1) (hb : b = .b0 ∨ b = .b1) :
    ctrM.run (acc.length + 2) ⟨.ret, acc ++ [.mark], b, rest⟩
      = ⟨.go, [], .mark, acc.reverse ++ b :: rest⟩ := by
  induction acc generalizing b rest with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 + 2 : ℕ) = 1 + 1 by omega]
    rw [ctr_run_succ]
    rcases hb with rfl | rfl
    · rw [ctr_ret_b0]
      rw [show ctrM.run 1 ⟨.ret, [], .mark, .b0 :: rest⟩
          = ctrM.run 0 (ctrM.step ⟨.ret, [], .mark, .b0 :: rest⟩) by rfl]
      rw [ctr_ret_mark]
      simp
    · rw [ctr_ret_b1]
      rw [show ctrM.run 1 ⟨.ret, [], .mark, .b1 :: rest⟩
          = ctrM.run 0 (ctrM.step ⟨.ret, [], .mark, .b1 :: rest⟩) by rfl]
      rw [ctr_ret_mark]
      simp
  | cons x xs ih =>
    have hx : x = .b0 ∨ x = .b1 := hacc x (by simp)
    simp only [List.length_cons, List.cons_append]
    rw [show xs.length + 1 + 2 = (xs.length + 2) + 1 by omega]
    rw [ctr_run_succ]
    rcases hb with rfl | rfl
    · rw [ctr_ret_b0]
      rw [ih x (CAlpha.b0 :: rest) (fun y hy => hacc y (List.mem_cons_of_mem _ hy)) hx]
      simp [List.reverse_cons, List.append_assoc]
    · rw [ctr_ret_b1]
      rw [ih x (CAlpha.b1 :: rest) (fun y hy => hacc y (List.mem_cons_of_mem _ hy)) hx]
      simp [List.reverse_cons, List.append_assoc]

/-- `underU` 相位：与 `ret` 同路，但落进 `under`（停机）。 -/
theorem ctr_under_run (acc : List CAlpha) (b : CAlpha) (rest : List CAlpha)
    (hacc : ∀ x ∈ acc, x = .b0 ∨ x = .b1) (hb : b = .b0 ∨ b = .b1) :
    ctrM.run (acc.length + 2) ⟨.underU, acc ++ [.mark], b, rest⟩
      = ⟨.under, [], .mark, acc.reverse ++ b :: rest⟩ := by
  induction acc generalizing b rest with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 + 2 : ℕ) = 1 + 1 by omega]
    rw [ctr_run_succ]
    rcases hb with rfl | rfl
    · rw [ctr_under_b0]
      rw [show ctrM.run 1 ⟨.underU, [], .mark, .b0 :: rest⟩
          = ctrM.run 0 (ctrM.step ⟨.underU, [], .mark, .b0 :: rest⟩) by rfl]
      rw [ctr_under_mark]
      simp
    · rw [ctr_under_b1]
      rw [show ctrM.run 1 ⟨.underU, [], .mark, .b1 :: rest⟩
          = ctrM.run 0 (ctrM.step ⟨.underU, [], .mark, .b1 :: rest⟩) by rfl]
      rw [ctr_under_mark]
      simp
  | cons x xs ih =>
    have hx : x = .b0 ∨ x = .b1 := hacc x (by simp)
    simp only [List.length_cons, List.cons_append]
    rw [show xs.length + 1 + 2 = (xs.length + 2) + 1 by omega]
    rw [ctr_run_succ]
    rcases hb with rfl | rfl
    · rw [ctr_under_b0]
      rw [ih x (CAlpha.b0 :: rest) (fun y hy => hacc y (List.mem_cons_of_mem _ hy)) hx]
      simp [List.reverse_cons, List.append_assoc]
    · rw [ctr_under_b1]
      rw [ih x (CAlpha.b1 :: rest) (fun y hy => hacc y (List.mem_cons_of_mem _ hy)) hx]
      simp [List.reverse_cons, List.append_assoc]

theorem ctr_acc_bits (pre tail : List CAlpha) (hpre : pre ≠ [])
    (hpb : ∀ x ∈ pre, x = .b0 ∨ x = .b1) (ht : ∀ x ∈ tail, x = .b0 ∨ x = .b1) :
    ∀ x ∈ ((tail.reverse ++ pre ++ [CAlpha.mark]).tail.dropLast), x = .b0 ∨ x = .b1 := by
  intro x hx
  have hM : tail.reverse ++ pre ≠ [] := by simp [hpre]
  have hEq : (tail.reverse ++ pre ++ [CAlpha.mark]).tail.dropLast = (tail.reverse ++ pre).tail := by
    rw [List.tail_append_of_ne_nil hM, List.dropLast_concat]
  rw [hEq] at hx
  have hx' : x ∈ tail.reverse ++ pre := List.mem_of_mem_tail hx
  rcases List.mem_append.1 hx' with h | h
  · exact ht x (List.mem_reverse.1 h)
  · exact hpb x h

/-- 回程起点（`L.headD`）是位符号。 -/
theorem ctr_head_bits (pre tail : List CAlpha) (hpre : pre ≠ [])
    (hpb : ∀ x ∈ pre, x = .b0 ∨ x = .b1) (ht : ∀ x ∈ tail, x = .b0 ∨ x = .b1) :
    (tail.reverse ++ pre ++ [CAlpha.mark]).headD dft = .b0 ∨
      (tail.reverse ++ pre ++ [CAlpha.mark]).headD dft = .b1 := by
  have hM : tail.reverse ++ pre ≠ [] := by simp [hpre]
  rcases h : tail.reverse ++ pre with _ | ⟨m, ms⟩
  · simp [h] at hM
  · have hm : m ∈ tail.reverse ++ pre := by rw [h]; simp
    rcases List.mem_append.1 hm with h1 | h2
    · exact ht m (List.mem_reverse.1 h1)
    · exact hpb m h2

/-- 一趟后半段：抄 `tail`、过 `sep`、左行归位，回到 `cfg (b1^z ++ b0 :: tail)`。 -/
theorem headD_append_of_ne (a b : List CAlpha) (d : CAlpha) (ha : a ≠ []) :
    (a ++ b).headD d = a.headD d := by
  cases a with
  | nil => exact absurd rfl ha
  | cons x xs => rfl

theorem ctr_copy_ret (z : ℕ) (tail : List CAlpha) (hb : OnlyBits tail) :
    ctrM.run (tail.length + 1 + (tail.length + z + 2))
      ⟨.copy, ctrPre z ++ [CAlpha.mark],
          (tail ++ [CAlpha.sep]).headD dft, (tail ++ [CAlpha.sep]).tail⟩
      = cfg (List.replicate z .b1 ++ .b0 :: tail) := by
  have hpre_ne : ctrPre z ≠ [] := by simp [ctrPre]
  have hpre_bits : ∀ x ∈ ctrPre z, x = .b0 ∨ x = .b1 := by
    intro x hx
    rw [ctrPre] at hx
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact Or.inl rfl
    · exact onlyBits_b1 z x hx'
  set P : List CAlpha := tail.reverse ++ ctrPre z with hP
  have hPne : P ≠ [] := by rw [hP]; simp [hpre_ne]
  have hcopy : ctrM.run tail.length
      ⟨.copy, ctrPre z ++ [CAlpha.mark], (tail ++ [CAlpha.sep]).headD dft,
        (tail ++ [CAlpha.sep]).tail⟩
      = ⟨.copy, P ++ [CAlpha.mark], .sep, []⟩ := by
    simpa [P, hP, ctrPre, List.append_assoc] using
      (ctr_copy_bits .b0 (List.replicate z .b1 ++ [CAlpha.mark]) tail (Or.inl rfl) hb)
  have hfin : ctrM.run 1 ⟨.copy, P ++ [CAlpha.mark], .sep, []⟩
      = ⟨.ret, (P ++ [CAlpha.mark]).tail, (P ++ [CAlpha.mark]).headD dft, [CAlpha.sep]⟩ :=
    ctr_copy_finish' _ (by simp)
  have htail : (P ++ [CAlpha.mark]).tail = P.tail ++ [CAlpha.mark] :=
    List.tail_append_of_ne_nil hPne
  have hPtail : (P.tail ++ [CAlpha.mark]).dropLast = P.tail := List.dropLast_concat
  have hEqA : (tail.reverse ++ (ctrPre z ++ [CAlpha.mark])).tail.dropLast
      = (tail.reverse ++ ctrPre z).tail := by
    rw [← List.append_assoc, List.tail_append_of_ne_nil hPne, List.dropLast_concat]
  have hacc_bits : ∀ x ∈ P.tail, x = .b0 ∨ x = .b1 := by
    have := ctr_acc_bits (ctrPre z) tail hpre_ne hpre_bits hb
    simpa [hP, hEqA, List.append_assoc] using this
  have hhead_bits : (P ++ [CAlpha.mark]).headD dft = .b0 ∨ (P ++ [CAlpha.mark]).headD dft = .b1 := by
    have := ctr_head_bits (ctrPre z) tail hpre_ne hpre_bits hb
    simpa [hP] using this
  have hlen : P.tail.length = tail.length + z := by
    rw [hP]; simp [ctrPre]
  have hcost : tail.length + 1 + (tail.length + z + 2)
      = tail.length + (1 + (P.tail.length + 2)) := by omega
  rw [hcost, TM.run_add, hcopy]
  rw [TM.run_add, hfin]
  rw [show (⟨.ret, (P ++ [CAlpha.mark]).tail, (P ++ [CAlpha.mark]).headD dft, [CAlpha.sep]⟩
      : Cfg CState CAlpha) = ⟨.ret, P.tail ++ [CAlpha.mark], (P ++ [CAlpha.mark]).headD dft, [CAlpha.sep]⟩ by
    rw [htail]]
  rw [ctr_ret_run P.tail ((P ++ [CAlpha.mark]).headD dft) [CAlpha.sep] hacc_bits hhead_bits]
  have hhead_eq : (P ++ [CAlpha.mark]).headD dft = P.headD dft :=
    headD_append_of_ne P [CAlpha.mark] dft hPne
  have hid := ctr_copy_ret_ident (ctrPre z) hpre_ne tail
  rw [← hP] at hid
  have hPtail' : P.tail = (P ++ [CAlpha.mark]).tail.dropLast := by rw [htail, hPtail]
  rw [hPtail']
  rw [hid]
  simp [cfg, ctrPre, List.append_assoc]



theorem headD_append_sep (tail : List CAlpha) :
    (tail ++ [CAlpha.sep]).headD dft = tail.headD CAlpha.sep := by
  cases tail <;> simp

/-- 一趟前半段：`go` 一步 + 进位扫描，落到 `copy`。 -/
theorem ctr_after_go (z : ℕ) (tail : List CAlpha) :
    ctrM.run (z + 2) (cfg (List.replicate z CAlpha.b0 ++ CAlpha.b1 :: tail))
      = ⟨.copy, CAlpha.b0 :: List.replicate z CAlpha.b1 ++ [CAlpha.mark],
          (tail ++ [CAlpha.sep]).headD dft, (tail ++ [CAlpha.sep]).tail⟩ := by
  cases z with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rw [show (0 + 2 : ℕ) = 1 + 1 by omega]
    rw [TM.run_add]
    rw [ctr_go_step]
    simp only [List.cons_append, List.append_assoc, List.headD_cons, List.tail_cons]
    simpa using ctr_at_hit [CAlpha.mark] (tail ++ [CAlpha.sep])
  | succ z =>
    simp only [List.replicate_succ, List.cons_append]
    rw [show (z + 1 + 2 : ℕ) = 1 + (z + 2) by omega]
    rw [TM.run_add]
    rw [ctr_go_step]
    simp only [List.cons_append, List.append_assoc, List.headD_cons, List.tail_cons]
    simpa [List.replicate_succ, List.append_assoc] using
      (ctr_at_scan [CAlpha.mark] (List.replicate z CAlpha.b0)
        (fun x hx => by rw [List.eq_of_mem_replicate hx]) (tail ++ [CAlpha.sep]))

theorem decSyms_some_decomp (xs ys : List CAlpha) (hb : OnlyBits xs)
    (hd : decSyms xs = some ys) :
    ∃ z tail, xs = List.replicate z .b0 ++ .b1 :: tail ∧
      ys = List.replicate z .b1 ++ .b0 :: tail := by
  induction xs generalizing ys with
  | nil => simp [decSyms] at hd
  | cons x xs ih =>
    have ht := onlyBits_tail hb
    cases x with
    | b0 =>
      rw [decSyms_b0] at hd
      cases hd' : decSyms xs with
      | none => rw [hd'] at hd; simp at hd
      | some r =>
        rw [hd'] at hd
        simp only [Option.map_some, Option.some.injEq] at hd
        subst ys
        obtain ⟨z, tl, hxs, hr⟩ := ih r ht hd'
        refine ⟨z + 1, tl, ?_, ?_⟩
        · rw [hxs]; simp [List.replicate_succ]
        · rw [hr]; simp [List.replicate_succ]
    | b1 =>
      rw [decSyms_b1] at hd
      simp only [Option.some.injEq] at hd
      subst ys
      exact ⟨0, xs, rfl, rfl⟩
    | sep => simp [decSyms] at hd
    | mark => simp [decSyms] at hd

/-- 全 `b0` ⇒ 是 `replicate`。 -/
theorem eq_replicate_of_all_b0 {xs : List CAlpha} (h : ∀ x ∈ xs, x = .b0) :
    xs = List.replicate xs.length CAlpha.b0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = .b0 := h x (by simp)
    subst hx
    rw [List.length_cons, List.replicate_succ]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [List.length_replicate]

/-- 下溢扫描：读头在第一个 `b0`，扫过 `pre` 个 `b0` 后撞 `sep`，落 `underU`。 -/
theorem ctr_at_under (b : CAlpha) (acc : List CAlpha) (pre : List CAlpha)
    (hpre : ∀ x ∈ pre, x = .b0) :
    ctrM.run (pre.length + 2) ⟨.at, b :: acc, .b0, pre ++ [CAlpha.sep]⟩
      = ⟨.underU, (List.replicate (pre.length + 1) CAlpha.b1 ++ (b :: acc)).tail,
          (List.replicate (pre.length + 1) CAlpha.b1 ++ (b :: acc)).headD dft,
          [CAlpha.sep]⟩ := by
  induction pre generalizing b acc with
  | nil =>
    simp only [List.length_nil, List.nil_append]
    rw [show (0 + 2 : ℕ) = 1 + 1 by omega]
    rw [ctr_run_succ]
    rw [ctr_at_b0_any]
    simp only [List.headD_cons, List.tail_cons]
    rw [ctr_run_succ]
    rw [show ctrM.step ⟨.at, CAlpha.b1 :: b :: acc, .sep, []⟩
        = ⟨.underU, b :: acc, CAlpha.b1, [CAlpha.sep]⟩ from ctr_at_sep_cons _ _]
    simp [List.replicate_succ]
  | cons x pre' ih =>
    have hx : x = .b0 := hpre x (by simp)
    subst hx
    simp only [List.length_cons, List.cons_append]
    rw [show pre'.length + 1 + 2 = (pre'.length + 2) + 1 by omega]
    rw [ctr_run_succ]
    rw [ctr_at_b0_any]
    simp only [List.headD_cons, List.tail_cons]
    rw [ih CAlpha.b1 (b :: acc) (fun y hy => hpre y (List.mem_cons_of_mem _ hy))]
    rw [replicate_append_cons]
    simp [List.replicate_succ, List.append_assoc]

/-- 值为 0 ⇒ 下溢（全 `b0`）。 -/
theorem decSyms_none_of_cval_zero {xs : List CAlpha} (hb : OnlyBits xs)
    (h : cval xs = 0) : decSyms xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := onlyBits_tail hb
    rcases hb x (by simp) with rfl | rfl
    · have hx : cval xs = 0 := by
        have hh := h
        simp only [cval] at hh
        omega
      rw [decSyms_b0, ih ht hx]
      simp
    · have hpos : 0 < cval (CAlpha.b1 :: xs) := by
        simp only [cval]
        omega
      omega

/-- 一趟（成功）：`decSyms xs = some ys` ⇒ 恰好 `2B+3` 步回到 `cfg ys`。 -/
theorem ctr_tick_some (xs ys : List CAlpha) (hb : OnlyBits xs)
    (hd : decSyms xs = some ys) :
    ctrM.run (2 * xs.length + 3) (cfg xs) = cfg ys ∧ ¬ ctrM.halted (cfg ys) := by
  obtain ⟨z, tail, hxs, hys⟩ := decSyms_some_decomp xs ys hb hd
  subst hxs
  subst hys
  have htail : OnlyBits tail := by
    have h1 : OnlyBits (CAlpha.b1 :: tail) :=
      onlyBits_right (a := List.replicate z CAlpha.b0) (by simpa using hb)
    exact onlyBits_tail h1
  have hcost : 2 * (List.replicate z CAlpha.b0 ++ CAlpha.b1 :: tail).length + 3
      = (z + 2) + (tail.length + 1 + (tail.length + z + 2)) := by
    simp; omega
  rw [hcost, TM.run_add]
  rw [ctr_after_go]
  constructor
  · exact (by simpa [ctrPre, List.cons_append, headD_append_sep,
      List.append_assoc] using (ctr_copy_ret z tail htail))
  · simp [ctrM, TM.halted]

/-- 一趟（下溢）：全 `b0` ⇒ 恰好 `2B+3` 步停机（`under`）。 -/
theorem ctr_tick_none (xs : List CAlpha) (hb : OnlyBits xs)
    (hd : decSyms xs = none) :
    ctrM.halted (ctrM.run (2 * xs.length + 3) (cfg xs)) := by
  have hall : ∀ x ∈ xs, x = .b0 := (decSyms_none_iff hb).1 hd
  have hxs : xs = List.replicate xs.length CAlpha.b0 := eq_replicate_of_all_b0 hall
  rw [hxs]
  cases hB : (List.replicate xs.length CAlpha.b0).length with
  | zero =>
    -- 空计数器：go + sep + under
    have hlen0 : xs.length = 0 := by simpa using hB
    have hxs0 : List.replicate xs.length CAlpha.b0 = [] := by
      rw [hlen0]; rfl
    rw [hxs0]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    have h1 : ctrM.run 1 (cfg []) = ⟨.at, [CAlpha.mark], CAlpha.sep, []⟩ := by
      simpa using ctr_go_step ([] : List CAlpha)
    have h2 : ctrM.run 1 ⟨.at, [CAlpha.mark], CAlpha.sep, []⟩
        = ⟨.underU, [], CAlpha.mark, [CAlpha.sep]⟩ := by
      simpa [ctr_run_one] using ctr_at_sep_cons CAlpha.mark []
    have h3 : ctrM.run 1 ⟨.underU, [], CAlpha.mark, [CAlpha.sep]⟩
        = ⟨.under, [], CAlpha.mark, [CAlpha.sep]⟩ := by
      simpa [ctr_run_one] using ctr_under_mark ([CAlpha.sep] : List CAlpha)
    rw [show (3 : ℕ) = 1 + (1 + 1) by omega, TM.run_add]
    rw [TM.run_add]
    rw [h1, h2, h3]
    exact Or.inr rfl
  | succ B =>
    have hlen : (List.replicate xs.length CAlpha.b0).length = B + 1 := hB
    have hlen' : xs.length = B + 1 := by simpa using hlen
    have hxs' : List.replicate xs.length CAlpha.b0 = CAlpha.b0 :: List.replicate B CAlpha.b0 := by
      rw [hlen', List.replicate_succ]
    rw [hxs']
    have hcost : 2 * (B + 1) + 3 = 1 + ((B + 2) + (B + 2)) := by omega
    have hgo : ctrM.run 1 (cfg (CAlpha.b0 :: List.replicate B CAlpha.b0))
        = ⟨.at, [CAlpha.mark], CAlpha.b0, List.replicate B CAlpha.b0 ++ [CAlpha.sep]⟩ := by
      simpa using ctr_go_step (CAlpha.b0 :: List.replicate B CAlpha.b0)
    have hsplit1 : ctrM.run (1 + ((B + 2) + (B + 2)))
        (cfg (CAlpha.b0 :: List.replicate B CAlpha.b0))
        = ctrM.run ((B + 2) + (B + 2)) (ctrM.run 1 (cfg (CAlpha.b0 :: List.replicate B CAlpha.b0))) :=
      ctrM.run_add 1 ((B + 2) + (B + 2)) _
    have hsplit2 : ctrM.run ((B + 2) + (B + 2))
        ⟨.at, [CAlpha.mark], CAlpha.b0, List.replicate B CAlpha.b0 ++ [CAlpha.sep]⟩
        = ctrM.run (B + 2) (ctrM.run (B + 2)
            ⟨.at, [CAlpha.mark], CAlpha.b0, List.replicate B CAlpha.b0 ++ [CAlpha.sep]⟩) :=
      ctrM.run_add (B + 2) (B + 2) _
    rw [hcost, hsplit1, hgo, hsplit2]
    have hat : ctrM.run (B + 2)
        ⟨.at, CAlpha.mark :: [], CAlpha.b0, List.replicate B CAlpha.b0 ++ [CAlpha.sep]⟩
        = ⟨.underU, (List.replicate (B + 1) CAlpha.b1 ++ (CAlpha.mark :: [])).tail,
            (List.replicate (B + 1) CAlpha.b1 ++ (CAlpha.mark :: [])).headD dft,
            [CAlpha.sep]⟩ := by
      simpa using ctr_at_under CAlpha.mark [] (List.replicate B CAlpha.b0)
        (fun x hx => by rw [List.eq_of_mem_replicate hx])
    rw [hat]
    have hcfg : (⟨.underU, (List.replicate (B + 1) CAlpha.b1 ++ [CAlpha.mark]).tail,
        (List.replicate (B + 1) CAlpha.b1 ++ [CAlpha.mark]).headD dft, [CAlpha.sep]⟩ : Cfg CState CAlpha)
        = ⟨.underU, List.replicate B CAlpha.b1 ++ [CAlpha.mark], CAlpha.b1, [CAlpha.sep]⟩ := by
      simp [List.replicate_succ]
    rw [hcfg]
    have hu := ctr_under_run (List.replicate B CAlpha.b1) CAlpha.b1 [CAlpha.sep]
        (onlyBits_b1 B) (Or.inr rfl)
    rw [show (List.replicate B CAlpha.b1).length + 2 = B + 2 by simp] at hu
    rw [hu]
    simp [ctrM, TM.halted]
/-- 自己停机：值为 `n` 的计数器跑 `n+1` 趟后必停（第 `n+1` 趟是下溢趟）。 -/
theorem ctr_halt_of_val : ∀ (n : ℕ) (xs : List CAlpha), OnlyBits xs → cval xs = n →
    ctrM.halted (ctrM.run ((n + 1) * (2 * xs.length + 3)) (cfg xs))
  | 0, xs, hb, h => by
    have hn := decSyms_none_of_cval_zero hb h
    simpa using ctr_tick_none xs hb hn
  | n + 1, xs, hb, h => by
    have hnone : decSyms xs ≠ none := by
      intro hd
      have hz := cval_eq_zero_of_decSyms_none hb hd
      omega
    cases hd : decSyms xs with
    | none => exact absurd hd hnone
    | some ys =>
      have hone := ctr_tick_some xs ys hb hd
      have hbY := onlyBits_of_decSyms xs ys hb hd
      have hvY := cval_decSyms xs ys hd
      have hlenY := decSyms_length xs ys hd
      have hcost : (n + 1 + 1) * (2 * xs.length + 3)
          = (2 * xs.length + 3) + (n + 1) * (2 * ys.length + 3) := by
        rw [hlenY]; ring
      rw [hcost, TM.run_add, hone.1]
      exact ctr_halt_of_val n ys hbY (by omega)

/-! ## §4c 趟级合成与两条判定等价（N46 补遗） -/

/-- `T` 趟（成功支）：预算内不下溢 ⇒ 恰好 `T` 趟回到 `cfg (decN T xs)`。 -/
theorem ctr_lap_run_some (n : ℕ) (xs ys : List CAlpha) (hb : OnlyBits xs)
    (h : decN n xs = some ys) :
    ctrM.run (n * (2 * xs.length + 3)) (cfg xs) = cfg ys := by
  induction n generalizing xs with
  | zero =>
    simp only [decN, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    cases hd : decSyms xs with
    | none => exact absurd h (by simp [decN, hd])
    | some r =>
      simp only [decN, hd] at h
      have hlen := decSyms_length xs r hd
      have hb' := onlyBits_of_decSyms xs r hb hd
      have htick := (ctr_tick_some xs r hb hd).1
      have hcost : (n + 1) * (2 * xs.length + 3)
          = (2 * xs.length + 3) + n * (2 * r.length + 3) := by
        rw [hlen]; ring
      rw [hcost, TM.run_add, htick]
      exact ih r hb' h

/-- `T` 趟（下溢支）：预算内下溢 ⇒ 预算内停机。 -/
theorem ctr_lap_run_none (n : ℕ) (xs : List CAlpha) (hb : OnlyBits xs)
    (h : decN n xs = none) :
    ctrM.halted (ctrM.run (n * (2 * xs.length + 3)) (cfg xs)) := by
  induction n generalizing xs with
  | zero => simp [decN] at h
  | succ n ih =>
    cases hd : decSyms xs with
    | none =>
      have htick := ctr_tick_none xs hb hd
      have hcost : (n + 1) * (2 * xs.length + 3)
          = (2 * xs.length + 3) + n * (2 * xs.length + 3) := by ring
      rw [hcost, TM.run_add, TM.run_of_halted ctrM htick]
      exact htick
    | some r =>
      simp only [decN, hd] at h
      have hlen := decSyms_length xs r hd
      have hb' := onlyBits_of_decSyms xs r hb hd
      have htick := (ctr_tick_some xs r hb hd).1
      have hcost : (n + 1) * (2 * xs.length + 3)
          = (2 * xs.length + 3) + n * (2 * r.length + 3) := by
        rw [hlen]; ring
      rw [hcost, TM.run_add, htick]
      exact ih r hb' h

/-- 下溢 ⟺ 值小于趟数（`decN_none_val` 的逆）。 -/
theorem decN_eq_none_iff (n : ℕ) (xs : List CAlpha) (hb : OnlyBits xs) :
    decN n xs = none ↔ cval xs < n := by
  refine ⟨decN_none_val n xs hb, ?_⟩
  induction n generalizing xs with
  | zero => intro hlt; omega
  | succ n ih =>
    intro hlt
    cases hd : decSyms xs with
    | none => simp only [decN, hd]
    | some r =>
      simp only [decN, hd]
      have hb' := onlyBits_of_decSyms xs r hb hd
      have hv := cval_decSyms xs r hd
      exact ih r hb' (by omega)

/-- 趟首格局永不停机（状态是 `go`，既非 `ok` 也非 `under`）。 -/
theorem go_ne_ok : (CState.go : CState) ≠ CState.ok := by decide

theorem go_ne_under : (CState.go : CState) ≠ CState.under := by decide

theorem cfg_not_halted (ys : List CAlpha) : ¬ ctrM.halted (cfg ys) := by
  intro h
  rcases (show (cfg ys).state = ctrM.accept ∨ (cfg ys).state = ctrM.reject from h) with h | h
  · exact go_ne_ok h
  · exact go_ne_under h

/-- **判定等价（整）**：预算 `T` 趟内停机 ⟺ 计数器在 `T` 趟内下溢。 -/
theorem ctr_halted_lap_iff (n : ℕ) (xs : List CAlpha) (hb : OnlyBits xs) :
    ctrM.halted (ctrM.run (n * (2 * xs.length + 3)) (cfg xs)) ↔ decN n xs = none := by
  constructor
  · intro h
    cases hn : decN n xs with
    | none => rfl
    | some ys =>
      rw [ctr_lap_run_some n xs ys hb hn] at h
      exact absurd h (cfg_not_halted ys)
  · intro hn
    exact ctr_lap_run_none n xs hb hn

/-- 停机吸收：预算内停机 ⇒ 更大预算仍停机。 -/
theorem ctr_halted_mono (n k : ℕ) (xs : List CAlpha) (hb : OnlyBits xs)
    (h : ctrM.halted (ctrM.run (n * (2 * xs.length + 3)) (cfg xs))) :
    ctrM.halted (ctrM.run ((n + k) * (2 * xs.length + 3)) (cfg xs)) := by
  have hcost : (n + k) * (2 * xs.length + 3)
      = n * (2 * xs.length + 3) + k * (2 * xs.length + 3) := by ring
  rw [hcost, TM.run_add, TM.run_of_halted ctrM h]
  exact h

/-- `N` 的判定面：`true` ⟺ 计数器在 `T` 趟内下溢（预算内停机）。 -/
def ctrDec (T : ℕ) (xs : List CAlpha) : Bool := (decN T xs).isNone

/-- **(a) 预算内接受 ⇒ 接受**：判定为真 ⟺ 预算内停机。 -/
theorem ctrDec_true_iff_halted (T : ℕ) (xs : List CAlpha) (hb : OnlyBits xs) :
    ctrDec T xs = true ↔ ctrM.halted (ctrM.run (T * (2 * xs.length + 3)) (cfg xs)) := by
  cases hn : decN T xs with
  | none =>
    have hh := (ctr_halted_lap_iff T xs hb).2 hn
    simp [ctrDec, hn, hh]
  | some ys =>
    have hnh : ¬ ctrM.halted (ctrM.run (T * (2 * xs.length + 3)) (cfg xs)) := by
      intro hh
      have hnone := (ctr_halted_lap_iff T xs hb).1 hh
      rw [hn] at hnone
      exact Option.some_ne_none ys hnone
    simp [ctrDec, hn, hnh]

/-- **(b) 预算内不停机或拒绝 ⇒ 拒绝**：判定为假 ⟺ 预算内不停机。 -/
theorem ctrDec_false_iff_no_halt (T : ℕ) (xs : List CAlpha) (hb : OnlyBits xs) :
    ctrDec T xs = false ↔ ¬ ctrM.halted (ctrM.run (T * (2 * xs.length + 3)) (cfg xs)) := by
  constructor
  · intro hf hh
    have ht : ctrDec T xs = true := (ctrDec_true_iff_halted T xs hb).2 hh
    rw [hf] at ht
    exact absurd ht (by decide)
  · intro hh
    cases hv : ctrDec T xs with
    | false => rfl
    | true => exact absurd ((ctrDec_true_iff_halted T xs hb).1 hv) hh

/-- 预算内不停机 ⇒ 该时刻状态不是 `accept`（逐状态版的拒绝面）。 -/
theorem ctr_no_halt_not_accept (T : ℕ) (xs : List CAlpha) (hb : OnlyBits xs)
    (h : ¬ ctrM.halted (ctrM.run (T * (2 * xs.length + 3)) (cfg xs))) :
    (ctrM.run (T * (2 * xs.length + 3)) (cfg xs)).state ≠ ctrM.accept := by
  intro hacc
  exact h (show ctrM.halted (ctrM.run (T * (2 * xs.length + 3)) (cfg xs)) from Or.inl hacc)

/-! ### 数字自检（内核直接跑机器，不是纸面推算）

`[b1,b0]`（最低位在最左，值 = 1），一趟价 `2·2+3 = 7`。跑 `1` 趟（`7` 步）**没停**；
跑 `2` 趟（`14` 步）**停在 `under`**（`cval+1 = 2` 趟下溢）。 -/

example : ctrM.halted (ctrM.run 14 (cfg (bits [true, false]))) := by decide

example : ¬ ctrM.halted (ctrM.run 7 (cfg (bits [true, false]))) := by decide

end Ctr

end




/-! ## §5 判定语义：`acceptsInSpace` 的两支（与 `N` 的接线接口）

这一节只谈被模拟机 `M`：把 `acceptsInSpace` 在预算 `S` 内的判定化成
「第 `configCount` 步的状态是不是 `accept`」，并证两支：

* 预算内到过 `accept` ⇒ 第 `configCount` 步仍是 `accept`（停机是吸收态）；
* 预算内从未停机 ⇒ 第 `configCount` 步不是 `accept`（于是 `acceptsInSpace = false`）。

计数器模拟机 `N` 只需在跑到第 `configCount` 趟时把 `M` 的状态如实搬到自己的状态上；
这两条就是 `stateProj` / `overflowKill` 的语义根据。
-/

namespace CtrSem

variable {k m : ℕ}

/-- 未停机 ⇒ 状态不是 `accept`。 -/
theorem state_ne_accept_of_not_halted {M : TM (Fin k) (Fin m)} {c : Cfg (Fin k) (Fin m)}
    (h : ¬ M.halted c) : c.state ≠ M.accept :=
  fun he => h (Or.inl he)

/-- 预算内 `M` 走到 `accept` ⇒ `acceptsInSpace M x S = true`（在空间不超预算的前提下）。 -/
theorem acceptsInSpace_true_of_state {M : TM (Fin k) (Fin m)} (x : List Bool) (S : ℕ)
    (hsp : ∀ i ≤ configCount k m S, (M.run i (M.init x)).space ≤ S)
    (hst : (M.run (configCount k m S) (M.init x)).state = M.accept) :
    acceptsInSpace M x S = true := by
  rw [acceptsInSpace_eq_state M x S (configCount k m S) le_rfl hsp]
  simp [hst]

/-- 预算内从未停机 ⇒ `acceptsInSpace M x S = false`。这就是「不停机算拒绝」那一支。 -/
theorem acceptsInSpace_false_of_no_halt {M : TM (Fin k) (Fin m)} (x : List Bool) (S : ℕ)
    (hsp : ∀ i ≤ configCount k m S, (M.run i (M.init x)).space ≤ S)
    (hno : ∀ i ≤ configCount k m S, ¬ M.halted (M.run i (M.init x))) :
    acceptsInSpace M x S = false := by
  rw [acceptsInSpace_eq_state M x S (configCount k m S) le_rfl hsp]
  have hne : (M.run (configCount k m S) (M.init x)).state ≠ M.accept :=
    state_ne_accept_of_not_halted (hno (configCount k m S) le_rfl)
  simp [hne]

/-- 更早某步到过 `accept`（且此后不溢出）⇒ 第 `configCount` 步仍是 `accept`。 -/
theorem state_accept_at_configCount {M : TM (Fin k) (Fin m)} (x : List Bool) {t : ℕ}
    (ht : t ≤ configCount k m (0)) (hacc : (M.run t (M.init x)).state = M.accept) :
    (M.run (configCount k m 0) (M.init x)).state = M.accept := by
  rw [TM.run_stable M (Or.inl hacc) ht]
  exact hacc

end CtrSem

end PvsNP

