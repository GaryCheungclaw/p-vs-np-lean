/-
# E51 — 负结果：会写带的机器**没有**共享单带乘积

E40（`PvsNP/PolyNTIMEAndGeneral.lean`）的 `andCombine` 与 E45 的
`andCombineLatch` 都建立在同一条前提上：

> `pairDelta` / `latchDelta` **把写回符号硬编码成读到的符号 `a`**。

也就是说，整个「共享一条带、一个头」的乘积模型**只能表示不写带的机器**。
E48 自己登记了「带写回或左移的机器还没覆盖」。本文件证明：这不是偷懒，
是**这个模型本身做不到**——不是证明没做完，是命题为假。

## 结论的形状

两台具体机器：

* `A`：读首格；读到 `false` 就**写 `true`** 并右移。语言 = 全部输入
  （它总是接受），但它**改了带**。
* `B`：只读首格、不写；首格 `false` → 接受，首格 `true` → 拒绝。
  语言 = 「首格是 false」。

两者在输入 `[false]` 上都接受 ⇒ 合取为**真**。

**核心负结果**（`no_shared_tape_product`，对**任意**状态集 `Σ`、**任意**
`P : NondetTM Σ Bool`）：若 `P` 在联合起始态上同时
（i）忠实于 `A` 的写（写 `true`），（ii）忠实于 `B` 的不写（写回 `a`），
则 `P` 在该格**没有任何转移**：`P.δ s₀ a = ∅`。

证明只有一行：`t.1 = true` 与 `t.1 = a = false` 不能同时成立。

于是（`shared_product_rejects_false`）`P` 在 `[false]` 上一步都走不了，
判定为**拒绝**；而 `A ∧ B` 应为**接受**。判定翻转。**不存在**忠实的共享
单带乘积机——这就是 `no_shared_tape_product` 的内容。

## E45 的锁存为什么绕过了它

E45 的锁存**放在状态里**（`q₁ = accept₁` 就是锁存位），转移表只决定
「谁还在动」；它从头到尾**没有让任何一台机写带**（`latchDelta` 的写回
仍然是 `a`）。所以它绕过的不是「写带」这个问题，而是**回避**了它：
E45 覆盖的机器类仍然只有不写带的机器。锁存放在状态里，正说明共享带上
放不下第二个写者。

## 口径

只新建本文件；零 `sorry` / `admit` / 新增 `axiom`；`#print axioms` 见文末。
-/

import PvsNP.PolyNTIMEAndGeneral
import PvsNP.E45LatchProduct
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP.E51WriteBack

open PvsNP
open PvsNP.PolyNTIMEAndGeneral

/-! ## §1 两台具体机器 -/

/-- `A` 的状态：`0` 起始，`1` 接受。 -/
def a0 : Fin 2 := ⟨0, by omega⟩
def a1 : Fin 2 := ⟨1, by omega⟩

/-- **`A`**：读首格。读到 `false` → 写 `true`、右移、接受；
读到 `true` → 写回 `true`（不改变）、右移、接受。
语言 = 全部输入；但它在 `false` 上**改带**。 -/
def A : NondetTM (Fin 2) Bool where
  start := a0
  accept := a1
  reject := a1
  blank := false
  inp := id
  δ := fun q a =>
    if (q : Nat) = 0 then {(true, Dir.right, a1)}
    else ∅

/-- `B` 的状态：`0` 起始，`1` 接受，`2` 拒绝。 -/
def b0 : Fin 3 := ⟨0, by omega⟩
def b1 : Fin 3 := ⟨1, by omega⟩
def b2 : Fin 3 := ⟨2, by omega⟩

/-- **`B`**：只读首格、原地不动、**不写**（写回读到的符号）。
首格 `false` → 接受；首格 `true` → 拒绝。语言 = 「首格是 false」。 -/
def B : NondetTM (Fin 3) Bool where
  start := b0
  accept := b1
  reject := b2
  blank := false
  inp := id
  δ := fun q a =>
    if (q : Nat) = 0 then
      (if a then {(a, Dir.stay, b2)} else {(a, Dir.stay, b1)})
    else ∅

/-! ## §2 `A` 违反 `HeadSync` 的第一支（不写带），但方向合法

E40 的 `HeadSync` 是三支合取：不写带 ∧ 只 right/stay ∧ 确定。
`A` 满足后两支，**违反第一支**——这正是共享带乘积无法表示它的原因。 -/

/-- `A` 的方向合法：只 right/stay。 -/
theorem dirOK_A :
    ∀ (q : Fin 2) (a : Bool) (t : Bool × Dir × Fin 2), t ∈ A.δ q a →
      t.2.1 = Dir.right ∨ t.2.1 = Dir.stay := by
  intro q a t ht
  fin_cases q <;> cases a <;> simp [A] at ht ⊢ <;> (try subst ht) <;> simp

/-- `A` 是确定的（每个 `(q,a)` 至多一条转移）。 -/
theorem det_A :
    ∀ (q : Fin 2) (a : Bool), (A.δ q a).card ≤ 1 := by
  intro q a
  fin_cases q <;> cases a <;> simp [A]

/-- **`A` 不是 `HeadSync`**：它在 `false` 上写 `true`，改了带。
这是 E40 前提失效的**精确位置**（不是「还没证」，是「不成立」）。 -/
theorem not_headSync_A : ¬ HeadSync A := by
  intro h
  obtain ⟨hnowrite, -, -⟩ := h
  have hmem : (true, Dir.right, a1) ∈ A.δ a0 false := by simp [A, a0, a1]
  have hbad := hnowrite a0 false (true, Dir.right, a1) hmem
  simp at hbad

/-- `B` 满足完整的 `HeadSync`：不写、只 stay、确定。 -/
theorem headSync_B : HeadSync B := by
  refine ⟨?_, ?_, ?_⟩
  · intro q a t ht
    fin_cases q <;> cases a <;> simp [B] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a t ht
    fin_cases q <;> cases a <;> simp [B] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a
    fin_cases q <;> cases a <;> simp [B]

/-- 两台机的空白符与输入嵌入一致（`PairSync`）。 -/
theorem pairSync_A_B : PairSync A B := ⟨rfl, rfl⟩

/-! ## §3 最小反例：`A` 确实改了带 -/

/-- `A` 在 `[false]` 上走一步后，首格被写成 `true`（存进左带 `[true]`），
头右移到第 2 格（空白）。 -/
theorem A_writes_true :
    ∀ c ∈ A.reach 1 (A.init [false]), c.left = [true] := by
  intro c hc
  have h : A.reach 1 (A.init [false]) = {⟨a1, [true], false, []⟩} := by decide
  rw [h] at hc
  simp only [Finset.mem_singleton] at hc
  subst hc
  rfl

/-- 初始格局的磁带（左带为空、头下 `false`、右带为空）。 -/
theorem A_init_tape : A.init [false] = ⟨a0, [], false, []⟩ := rfl

/-- **写带改变磁带**：`A` 跑一步后磁带不再等于初始磁带（左带 `[]` → `[true]`）。 -/
theorem write_changes_tape :
    ∃ c ∈ A.reach 1 (A.init [false]), c.left ≠ (A.init [false]).left := by
  refine ⟨⟨a1, [true], false, []⟩, ?_, ?_⟩
  · decide
  · rw [A_init_tape]
    simp

/-- `A` 接受 `[false]`（1 步）。 -/
theorem A_accepts_false : A.AcceptsWithin [false] 1 :=
  ⟨1, le_rfl, ⟨a1, [true], false, []⟩, by decide, rfl⟩

/-- `B` 接受 `[false]`（1 步）。 -/
theorem B_accepts_false : B.AcceptsWithin [false] 1 :=
  ⟨1, le_rfl, ⟨b1, [], false, []⟩, by decide, rfl⟩

/-- `B` 拒绝 `[true]`（首格是 `true`）。 -/
theorem B_rejects_true : ¬ B.AcceptsWithin [true] 1 := by
  rintro ⟨k, hk, c, hc, hacc⟩
  interval_cases k
  · simp only [NondetTM.reach, Finset.mem_singleton] at hc
    subst hc
    exact absurd hacc (by decide)
  · have h1 : B.reach 1 (B.init [true]) = {⟨b2, [], true, []⟩} := by decide
    rw [h1] at hc
    simp only [Finset.mem_singleton] at hc
    subst hc
    exact absurd hacc (by decide)

/-- 合取目标：`A ∧ B` 在 `[false]` 上应为**接受**。 -/
theorem conj_accepts_false : A.AcceptsWithin [false] 1 ∧ B.AcceptsWithin [false] 1 :=
  ⟨A_accepts_false, B_accepts_false⟩

/-! ## §4 核心负结果：任意共享单带乘积机在 `[false]` 上无路可走

`P` 的状态集 `Σ` **任意**，只要求它在联合起始态 `s₀`、读符号 `a` 上
同时忠实于两台机：

* `hA`：`A` 要求写 `true`；
* `hB`：`B` 要求写回 `a`（不写带）。

两者同时成立 ⇒ 该 `(s₀, a)` 上没有合法转移 ⇒ `P.δ s₀ a = ∅`。
这不是「构造不出来」，是**不存在**。 -/

/-- **不存在忠实的共享单带乘积机**：写 `true` 与写回 `a = false`
在同一步、同一格上不能同时满足，故转移集为空。 -/
theorem no_shared_tape_product
    {S : Type} (P : NondetTM S Bool) (s0 : S) (a : Bool) (ha : a = false)
    (hA : ∀ t ∈ P.δ s0 a, t.1 = true)
    (hB : ∀ t ∈ P.δ s0 a, t.1 = a) :
    P.δ s0 a = ∅ := by
  by_contra hne
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 := hA t ht
  have h2 := hB t ht
  have : true = a := by rw [← h1, h2]
  rw [ha] at this
  exact Bool.noConfusion this

/-- `δ` 为空 ⇒ 之后任何一步都到不了任何格局。 -/
theorem reach_succ_eq_empty_of_delta_empty {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) {c : Cfg Q Γ} (h : M.δ c.state c.head = ∅) (n : ℕ) :
    M.reach (n + 1) c = ∅ := by
  induction n with
  | zero => simp [NondetTM.reach, NondetTM.stepN, h]
  | succ n ih =>
    have hstep : M.reach (n + 2) c =
        (M.reach (n + 1) c).biUnion (fun c' => M.stepN c') := rfl
    rw [hstep, ih]
    simp

/-- 起始格局无出边、且起始态不是接受态 ⇒ 永不接受。 -/
theorem not_accepts_of_delta_empty {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (x : List Bool) (hne : (M.init x).state ≠ M.accept)
    (h : M.δ (M.init x).state (M.init x).head = ∅) (n : ℕ) :
    ¬ M.AcceptsWithin x n := by
  rintro ⟨k, hk, c, hc, hacc⟩
  cases k with
  | zero =>
    simp only [NondetTM.reach, Finset.mem_singleton] at hc
    subst hc
    exact hne hacc
  | succ k =>
    have hempty : M.reach (k + 1) (M.init x) = ∅ :=
      reach_succ_eq_empty_of_delta_empty M h k
    rw [hempty] at hc
    simp at hc

/-- **判定翻转**：任何满足上面两条忠实性的 `P`（起始态非接受、输入嵌入
把 `false` 映成 `false`）在 `[false]` 上**永不接受**，而 `A ∧ B` 接受。 -/
theorem shared_product_rejects_false
    {S : Type} [DecidableEq S] (P : NondetTM S Bool) (s0 : S)
    (hs : P.start = s0) (hne : s0 ≠ P.accept) (hinp : P.inp false = false)
    (hA : ∀ t ∈ P.δ s0 false, t.1 = true)
    (hB : ∀ t ∈ P.δ s0 false, t.1 = false) (n : ℕ) :
    ¬ P.AcceptsWithin [false] n := by
  have hempty : P.δ s0 false = ∅ :=
    no_shared_tape_product P s0 false rfl hA hB
  have hinit : P.init [false] = ⟨s0, [], P.inp false, []⟩ := by
    simp [NondetTM.init, hs]
  have hhead : (P.init [false]).head = false := by
    rw [hinit, hinp]
  have hstate : (P.init [false]).state = s0 := by
    rw [hinit]
  refine not_accepts_of_delta_empty P [false] ?_ ?_ n
  · rw [hstate]; exact hne
  · rw [hstate, hhead]; exact hempty

/-! ## §5 E45 的对照（注释版结论，机检见 E45 自身）

E45 的 `latchDelta` 三个分支里，写回符号**全是 `a`**：

```
if s.1 = M1.accept then
  if s.2 = M2.accept then ∅
  else (M2.δ s.2 a).image (fun t => (a, t.2.1, (s.1, t.2.2)))   -- 写 a
else if s.2 = M2.accept then
  (M1.δ s.1 a).image (fun t => (a, t.2.1, (t.2.2, s.2)))        -- 写 a
else ((M1.δ s.1 a).product (M2.δ s.2 a)).image (fun p => (a, ...)) -- 写 a
```

锁存放在**状态**里（`qᵢ = acceptᵢ`），不在带上；所以 E45 并没有覆盖
「会写带的机器」，它只是把「不同步接受」这件事从带上挪到了状态里。
本文件的定理说明：**只要有一台机写带，共享单带就没有忠实乘积**，
所以 E45 的覆盖边界是模型边界，不是工程边界。 -/

end PvsNP.E51WriteBack

#print axioms PvsNP.E51WriteBack.dirOK_A
#print axioms PvsNP.E51WriteBack.det_A
#print axioms PvsNP.E51WriteBack.not_headSync_A
#print axioms PvsNP.E51WriteBack.headSync_B
#print axioms PvsNP.E51WriteBack.write_changes_tape
#print axioms PvsNP.E51WriteBack.conj_accepts_false
#print axioms PvsNP.E51WriteBack.no_shared_tape_product
#print axioms PvsNP.E51WriteBack.shared_product_rejects_false
