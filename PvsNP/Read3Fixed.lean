import PvsNP.Read3Run

/-!
# L7ak · 修 `read3TM` 的读相位（读相位带位数计数）

交接卡：`CARD_L7ak_修读相位.md`。

## 缺口（`08615a8`，已复核）

`Read3Fields.r3δ` 里 `phMove1/phReadA/phMove2/phReadD/phDone` 只出现在**条件**位置，
没有任何转移写入它们：读相位读到 `sep` 只是左移、状态不变，读完一块会落回上一格的
`sep`（与起始 `sep` 不可区分），于是继续读上一格的位。`read3_qa/full` 无法从 `startQ`
连成一条 run。

## 修法

在**新文件**里重定义 `read3FixedTM`：读相位带位数计数 `cnt`（复用 `c` 槽）。

* 读相位起始 `sep`（`cnt = 0`）→ 左移，状态不变；
* 读一位（`b x`）→ `cnt + 1`，Horner 累积进槽 3，左移；
* 读满 `k` 位后再遇 `sep`（`cnt = k`）→ **写下一相位**：
  `phReadQ → phMove1`、`phReadA → phMove2`、`phReadD → phDone`；
* 右移相位继续按 `cnt` 数 `2k+2` 格换读相位。

相位轮换：三段的累加都进槽 3，换相位时把它搬进对应槽：
`readQ` 后 `(dv,av,0)`、`readA` 后 `(qv,dv,0)`、`readD` 后 `(qv,av,dv)`。

## 主定理

* `read3Fixed_q`  ：段 1，恰 `k+1` 步，槽 3 = `q'`，`cnt = k`；
* `read3Fixed_qa` ：段 1+2，`3k+4` 步，相位 `phReadA`、槽 1 = `q'`，头停 `a'` 格 `sep`；
* `read3Fixed_full`：三段全通，`7k+10` 步，末态 `(q',a',d)`、相位 `phDone`、头停 `a'` 格 `sep`。

判据：零 `sorry` / `admit` / 新 `axiom` / `native_decide`。
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace Read3Fixed

open PvsNP.TapeV3
open PvsNP.HornerLemmas
open PvsNP.ReadBlockTM

abbrev Γ : Type := Option V3Sym

/-- 三元组 + 相位 + 计数器（读段计已读位数；移段计已走格数）。 -/
abbrev QF (k : ℕ) := Fin (2 ^ k) × Fin (2 ^ k) × Fin (2 ^ k) × Fin 7 × Fin (2 * k + 3)

def phReadQ : Fin 7 := ⟨0, by decide⟩
def phMove1 : Fin 7 := ⟨1, by decide⟩
def phReadA : Fin 7 := ⟨2, by decide⟩
def phMove2 : Fin 7 := ⟨3, by decide⟩
def phReadD : Fin 7 := ⟨4, by decide⟩
def phDone : Fin 7 := ⟨5, by decide⟩
def phBad : Fin 7 := ⟨6, by decide⟩

abbrev mkVal (k n : ℕ) : Fin (2 ^ k) := Read3Fields.mkVal k n

/-- 收进计数器 `Fin (2k+3)`。 -/
def mkCnt (k n : ℕ) : Fin (2 * k + 3) := ⟨min n (2 * k + 2), by omega⟩

theorem mkCnt_val {k n : ℕ} (h : n ≤ 2 * k + 2) : (mkCnt k n).val = n := by
  simp [mkCnt, Nat.min_eq_left h]

theorem mkCnt_congr {k n m : ℕ} (h : n = m) : mkCnt k n = mkCnt k m := by rw [h]

theorem mkVal_val {k acc : ℕ} (h : acc < 2 ^ k) : (mkVal k acc).val = acc := by
  simp [mkVal, Read3Fields.mkVal, Nat.mod_eq_of_lt h]

/-- 移相位出口。 -/
def nextPh (ph : Fin 7) : Fin 7 := if ph = phMove1 then phReadA else phReadD

/-- 起点：三槽全 0、读 `q'`、计数 0。 -/
def startQf (k : ℕ) : QF k :=
  (mkVal k 0, mkVal k 0, mkVal k 0, phReadQ, mkCnt k 0)

/-- accept：相位 done。 -/
def accQf (k : ℕ) : QF k := (mkVal k 0, mkVal k 0, mkVal k 0, phDone, mkCnt k 0)

/-- reject：相位 bad。 -/
def rejQf (k : ℕ) : QF k := (mkVal k 0, mkVal k 0, mkVal k 0, phBad, mkCnt k 0)

/-- 位值：只接受 `b 0` / `b 1`。 -/
def bitVal (g : Γ) : Option ℕ :=
  match g with
  | some (V3Sym.b x) => if x ≤ 1 then some x else none
  | _ => none

theorem bitVal_sep : bitVal (some V3Sym.sep) = none := rfl
theorem bitVal_bit (x : ℕ) : bitVal (some (V3Sym.b x)) = (if x ≤ 1 then some x else none) := rfl

/-- 转移：读相位带位数计数；读满 `k` 位再遇 `sep` 写下一相位（真实写入）。 -/
def r3fδ (k : ℕ) (q : QF k) (g : Γ) : QF k × Γ × Dir :=
  let qv := q.1
  let av := q.2.1
  let dv := q.2.2.1
  let ph := q.2.2.2.1
  let c := q.2.2.2.2
  if ph = phDone then (q, g, Dir.stay)
  else if ph = phBad then (q, g, Dir.stay)
  else if ph = phReadQ then
    match bitVal g with
    | some x => (⟨qv, av, mkVal k (dv.val * 2 + x), ph, mkCnt k (c.val + 1)⟩, g, Dir.left)
    | none =>
      if g = some V3Sym.sep then
        if c.val = 0 then (q, g, Dir.left)
        else if c.val = k then
          (⟨dv, av, mkVal k 0, phMove1, mkCnt k 0⟩, g, Dir.stay)
        else (rejQf k, g, Dir.stay)
      else (rejQf k, g, Dir.stay)
  else if ph = phMove1 then
    if c.val + 1 = 2 * k + 2 then
      (⟨qv, av, dv, phReadA, mkCnt k 0⟩, g, Dir.right)
    else (⟨qv, av, dv, ph, mkCnt k (c.val + 1)⟩, g, Dir.right)
  else if ph = phReadA then
    match bitVal g with
    | some x => (⟨qv, av, mkVal k (dv.val * 2 + x), ph, mkCnt k (c.val + 1)⟩, g, Dir.left)
    | none =>
      if g = some V3Sym.sep then
        if c.val = 0 then (q, g, Dir.left)
        else if c.val = k then
          (⟨qv, dv, mkVal k 0, phMove2, mkCnt k 0⟩, g, Dir.stay)
        else (rejQf k, g, Dir.stay)
      else (rejQf k, g, Dir.stay)
  else if ph = phMove2 then
    if c.val + 1 = 2 * k + 2 then
      (⟨qv, av, dv, phReadD, mkCnt k 0⟩, g, Dir.right)
    else (⟨qv, av, dv, ph, mkCnt k (c.val + 1)⟩, g, Dir.right)
  else
    match bitVal g with
    | some x => (⟨qv, av, mkVal k (dv.val * 2 + x), ph, mkCnt k (c.val + 1)⟩, g, Dir.left)
    | none =>
      if g = some V3Sym.sep then
        if c.val = 0 then (q, g, Dir.left)
        else if c.val = k then (⟨qv, av, dv, phDone, mkCnt k 0⟩, g, Dir.stay)
        else (rejQf k, g, Dir.stay)
      else (rejQf k, g, Dir.stay)

/-- **修好的连读三字段机**。 -/
def read3FixedTM (k : ℕ) : TM (QF k) Γ where
  start := startQf k
  accept := accQf k
  reject := rejQf k
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := fun q g => r3fδ k q g

abbrev M (k : ℕ) : TM (QF k) Γ := read3FixedTM k

/-! ## 1. 停机相位 -/

theorem not_halted_read (k : ℕ) (ph : Fin 7) (h1 : ph ≠ phDone) (h2 : ph ≠ phBad)
    (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3)) (l r : List Γ) (g : Γ) :
    ¬ (M k).halted ⟨(qv, av, dv, ph, c), l, g, r⟩ := by
  rintro (h | h)
  · have hp := congrArg (fun q : QF k => q.2.2.2.1) h
    simp [M, read3FixedTM, accQf] at hp
    exact h1 hp
  · have hp := congrArg (fun q : QF k => q.2.2.2.1) h
    simp [M, read3FixedTM, rejQf] at hp
    exact h2 hp

/-- 右移相位也不停机。 -/
theorem not_halted_move (k : ℕ) (ph : Fin 7) (hm : ph = phMove1 ∨ ph = phMove2)
    (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3)) (l r : List Γ) (g : Γ) :
    ¬ (M k).halted ⟨(qv, av, dv, ph, c), l, g, r⟩ := by
  rcases hm with h1 | h1 <;> subst h1
  · exact not_halted_read k phMove1 (by decide) (by decide) qv av dv c l r g
  · exact not_halted_read k phMove2 (by decide) (by decide) qv av dv c l r g

/-! ## 2. 单步引理 -/

/-- 读位：计数 +1、Horner 进槽 3、左移（三个读相位同形）。 -/
theorem step_bit (k : ℕ) (ph : Fin 7) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (x : ℕ) (hx : x ≤ 1)
    (hph : ph = phReadQ ∨ ph = phReadA ∨ ph = phReadD) :
    r3fδ k (qv, av, dv, ph, c) (some (V3Sym.b x))
      = ((qv, av, mkVal k (dv.val * 2 + x), ph, mkCnt k (c.val + 1)),
          some (V3Sym.b x), Dir.left) := by
  rcases hph with rfl | rfl | rfl
  · have h1 : ¬ (phReadQ : Fin 7) = phDone := by decide
    have h2 : ¬ (phReadQ : Fin 7) = phBad := by decide
    simp [r3fδ, bitVal_bit, h1, h2, hx]
  · have h1 : ¬ (phReadA : Fin 7) = phDone := by decide
    have h2 : ¬ (phReadA : Fin 7) = phBad := by decide
    have h3 : ¬ (phReadA : Fin 7) = phReadQ := by decide
    have h4 : ¬ (phReadA : Fin 7) = phMove1 := by decide
    simp [r3fδ, bitVal_bit, h1, h2, h3, h4, hx]
  · have h1 : ¬ (phReadD : Fin 7) = phDone := by decide
    have h2 : ¬ (phReadD : Fin 7) = phBad := by decide
    have h3 : ¬ (phReadD : Fin 7) = phReadQ := by decide
    have h4 : ¬ (phReadD : Fin 7) = phMove1 := by decide
    have h5 : ¬ (phReadD : Fin 7) = phReadA := by decide
    have h6 : ¬ (phReadD : Fin 7) = phMove2 := by decide
    simp [r3fδ, bitVal_bit, h1, h2, h3, h4, h5, h6, hx]

/-- 读相位起点 `sep`（计数 0）：左移、状态不变。 -/
theorem step_sep0 (k : ℕ) (ph : Fin 7) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (hph : ph = phReadQ ∨ ph = phReadA ∨ ph = phReadD)
    (h0 : c.val = 0) (hk : 0 < k) :
    r3fδ k (qv, av, dv, ph, c) (some V3Sym.sep)
      = ((qv, av, dv, ph, c), some V3Sym.sep, Dir.left) := by
  have hk0 : c.val ≠ k := by rw [h0]; omega
  rcases hph with rfl | rfl | rfl
  · have h1 : ¬ (phReadQ : Fin 7) = phDone := by decide
    have h2 : ¬ (phReadQ : Fin 7) = phBad := by decide
    simp [r3fδ, bitVal_sep, h1, h2, h0, hk0]
  · have h1 : ¬ (phReadA : Fin 7) = phDone := by decide
    have h2 : ¬ (phReadA : Fin 7) = phBad := by decide
    have h3 : ¬ (phReadA : Fin 7) = phReadQ := by decide
    have h4 : ¬ (phReadA : Fin 7) = phMove1 := by decide
    simp [r3fδ, bitVal_sep, h1, h2, h3, h4, h0, hk0]
  · have h1 : ¬ (phReadD : Fin 7) = phDone := by decide
    have h2 : ¬ (phReadD : Fin 7) = phBad := by decide
    have h3 : ¬ (phReadD : Fin 7) = phReadQ := by decide
    have h4 : ¬ (phReadD : Fin 7) = phMove1 := by decide
    have h5 : ¬ (phReadD : Fin 7) = phReadA := by decide
    have h6 : ¬ (phReadD : Fin 7) = phMove2 := by decide
    simp [r3fδ, bitVal_sep, h1, h2, h3, h4, h5, h6, h0, hk0]

/-- **相位真被写入**：读 `q'` 满 `k` 位，再遇 `sep` ⇒ 写 `phMove1`，槽 1 = `q'`。 -/
theorem step_sep_doneQ (k : ℕ) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (hk : 0 < k) (hc : c.val = k) :
    r3fδ k (qv, av, dv, phReadQ, c) (some V3Sym.sep)
      = ((dv, av, mkVal k 0, phMove1, mkCnt k 0), some V3Sym.sep, Dir.stay) := by
  have h1 : ¬ (phReadQ : Fin 7) = phDone := by decide
  have h2 : ¬ (phReadQ : Fin 7) = phBad := by decide
  have h0 : c.val ≠ 0 := by rw [hc]; omega
  have hk0 : k ≠ 0 := by omega
  simp [r3fδ, bitVal_sep, h1, h2, h0, hc, hk0]

/-- **相位写入**：读 `a'` 满 `k` 位 ⇒ 写 `phMove2`，槽 2 = `a'`。 -/
theorem step_sep_doneA (k : ℕ) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (hk : 0 < k) (hc : c.val = k) :
    r3fδ k (qv, av, dv, phReadA, c) (some V3Sym.sep)
      = ((qv, dv, mkVal k 0, phMove2, mkCnt k 0), some V3Sym.sep, Dir.stay) := by
  have h1 : ¬ (phReadA : Fin 7) = phDone := by decide
  have h2 : ¬ (phReadA : Fin 7) = phBad := by decide
  have h3 : ¬ (phReadA : Fin 7) = phReadQ := by decide
  have h4 : ¬ (phReadA : Fin 7) = phMove1 := by decide
  have h0 : c.val ≠ 0 := by rw [hc]; omega
  have hk0 : k ≠ 0 := by omega
  simp [r3fδ, bitVal_sep, h1, h2, h3, h4, h0, hc, hk0]

/-- **相位写入**：读 `d` 满 `k` 位 ⇒ 写 `phDone`（accept），头停原地（`a'` 格 `sep`）。 -/
theorem step_sep_doneD (k : ℕ) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (hk : 0 < k) (hc : c.val = k) :
    r3fδ k (qv, av, dv, phReadD, c) (some V3Sym.sep)
      = ((qv, av, dv, phDone, mkCnt k 0), some V3Sym.sep, Dir.stay) := by
  have h1 : ¬ (phReadD : Fin 7) = phDone := by decide
  have h2 : ¬ (phReadD : Fin 7) = phBad := by decide
  have h3 : ¬ (phReadD : Fin 7) = phReadQ := by decide
  have h4 : ¬ (phReadD : Fin 7) = phMove1 := by decide
  have h5 : ¬ (phReadD : Fin 7) = phReadA := by decide
  have h6 : ¬ (phReadD : Fin 7) = phMove2 := by decide
  have h0 : c.val ≠ 0 := by rw [hc]; omega
  have hk0 : k ≠ 0 := by omega
  simp [r3fδ, bitVal_sep, h1, h2, h3, h4, h5, h6, h0, hc, hk0]

/-- 右移相位走满 `2k+2` 格：写下一读相位、计数归零。 -/
theorem step_move_go (k : ℕ) (ph : Fin 7) (qv av dv : Fin (2 ^ k))
    (c : Fin (2 * k + 3)) (g : Γ) (hm : ph = phMove1 ∨ ph = phMove2)
    (hc : c.val + 1 = 2 * k + 2) :
    r3fδ k (qv, av, dv, ph, c) g
      = ((qv, av, dv, nextPh ph, mkCnt k 0), g, Dir.right) := by
  rcases hm with rfl | rfl
  · have h1 : ¬ (phMove1 : Fin 7) = phDone := by decide
    have h2 : ¬ (phMove1 : Fin 7) = phBad := by decide
    have h3 : ¬ (phMove1 : Fin 7) = phReadQ := by decide
    unfold r3fδ
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl, ite_eq_left hc]
    rw [show nextPh phMove1 = phReadA from by rw [nextPh, ite_eq_left rfl]]
  · have h1 : ¬ (phMove2 : Fin 7) = phDone := by decide
    have h2 : ¬ (phMove2 : Fin 7) = phBad := by decide
    have h3 : ¬ (phMove2 : Fin 7) = phReadQ := by decide
    have h4 : ¬ (phMove2 : Fin 7) = phMove1 := by decide
    have h5 : ¬ (phMove2 : Fin 7) = phReadA := by decide
    unfold r3fδ
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
      ite_eq_left rfl, ite_eq_left hc]
    rw [show nextPh phMove2 = phReadD from by rw [nextPh, ite_eq_right h4]]

/-- 右移相位未走满：计数 +1、同相位、右移。 -/
theorem step_move_more (k : ℕ) (ph : Fin 7) (qv av dv : Fin (2 ^ k))
    (c : Fin (2 * k + 3)) (g : Γ) (hm : ph = phMove1 ∨ ph = phMove2)
    (hc : c.val + 1 ≠ 2 * k + 2) :
    r3fδ k (qv, av, dv, ph, c) g
      = ((qv, av, dv, ph, mkCnt k (c.val + 1)), g, Dir.right) := by
  rcases hm with rfl | rfl
  · have h1 : ¬ (phMove1 : Fin 7) = phDone := by decide
    have h2 : ¬ (phMove1 : Fin 7) = phBad := by decide
    have h3 : ¬ (phMove1 : Fin 7) = phReadQ := by decide
    unfold r3fδ
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl, ite_eq_right hc]
  · have h1 : ¬ (phMove2 : Fin 7) = phDone := by decide
    have h2 : ¬ (phMove2 : Fin 7) = phBad := by decide
    have h3 : ¬ (phMove2 : Fin 7) = phReadQ := by decide
    have h4 : ¬ (phMove2 : Fin 7) = phMove1 := by decide
    have h5 : ¬ (phMove2 : Fin 7) = phReadA := by decide
    unfold r3fδ
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left rfl, ite_eq_right hc]

/-! ## 3. 单步提升到配置层 -/

theorem step_bit_cfg (k : ℕ) (ph : Fin 7) (hph : ph = phReadQ ∨ ph = phReadA ∨ ph = phReadD)
    (qv av : Fin (2 ^ k)) (acc x : ℕ) (hacc : acc < 2 ^ k) (hx : x ≤ 1)
    (l r : List Γ) (c : Fin (2 * k + 3)) :
    (M k).step ⟨(qv, av, mkVal k acc, ph, c), l, ReadBlkOut.bsym x, r⟩
      = ⟨(qv, av, mkVal k (acc * 2 + x), ph, mkCnt k (c.val + 1)),
          l.tail, l.headD none, ReadBlkOut.bsym x :: r⟩ := by
  have hnh : ¬ (M k).halted ⟨(qv, av, mkVal k acc, ph, c), l, ReadBlkOut.bsym x, r⟩ := by
    rcases hph with h1 | h1 | h1 <;> subst h1
    · exact not_halted_read k phReadQ (by decide) (by decide) qv av _ c l r _
    · exact not_halted_read k phReadA (by decide) (by decide) qv av _ c l r _
    · exact not_halted_read k phReadD (by decide) (by decide) qv av _ c l r _
  rw [SeqTM.step_def, ite_eq_right hnh]
  show (M k).move (r3fδ k (qv, av, mkVal k acc, ph, c) (ReadBlkOut.bsym x)).1 l
      (r3fδ k (qv, av, mkVal k acc, ph, c) (ReadBlkOut.bsym x)).2.1 r
      (r3fδ k (qv, av, mkVal k acc, ph, c) (ReadBlkOut.bsym x)).2.2 = _
  rw [step_bit k ph qv av (mkVal k acc) c x hx hph, mkVal_val hacc]
  cases l <;> rfl

theorem step_sep0_cfg (k : ℕ) (ph : Fin 7) (hph : ph = phReadQ ∨ ph = phReadA ∨ ph = phReadD)
    (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3)) (h0 : c.val = 0) (hk : 0 < k)
    (l r : List Γ) :
    (M k).step ⟨(qv, av, dv, ph, c), l, some V3Sym.sep, r⟩
      = ⟨(qv, av, dv, ph, c), l.tail, l.headD none, some V3Sym.sep :: r⟩ := by
  have hnh : ¬ (M k).halted ⟨(qv, av, dv, ph, c), l, some V3Sym.sep, r⟩ := by
    rcases hph with h1 | h1 | h1 <;> subst h1
    · exact not_halted_read k phReadQ (by decide) (by decide) qv av dv c l r _
    · exact not_halted_read k phReadA (by decide) (by decide) qv av dv c l r _
    · exact not_halted_read k phReadD (by decide) (by decide) qv av dv c l r _
  rw [SeqTM.step_def, ite_eq_right hnh]
  show (M k).move (r3fδ k (qv, av, dv, ph, c) (some V3Sym.sep)).1 l
      (r3fδ k (qv, av, dv, ph, c) (some V3Sym.sep)).2.1 r
      (r3fδ k (qv, av, dv, ph, c) (some V3Sym.sep)).2.2 = _
  rw [step_sep0 k ph qv av dv c hph h0 hk]
  cases l <;> rfl

/-- 读 `q'` 满位后换相位的配置层单步（`stay`）。 -/
theorem step_sep_doneQ_cfg (k : ℕ) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (hk : 0 < k) (hc : c.val = k) (l r : List Γ) :
    (M k).step ⟨(qv, av, dv, phReadQ, c), l, some V3Sym.sep, r⟩
      = ⟨(dv, av, mkVal k 0, phMove1, mkCnt k 0), l, some V3Sym.sep, r⟩ := by
  have h1 : ¬ (phReadQ : Fin 7) = phDone := by decide
  have h2 : ¬ (phReadQ : Fin 7) = phBad := by decide
  rw [SeqTM.step_def, ite_eq_right (not_halted_read k phReadQ h1 h2 qv av dv c l r _)]
  show (M k).move (r3fδ k (qv, av, dv, phReadQ, c) (some V3Sym.sep)).1 l
      (r3fδ k (qv, av, dv, phReadQ, c) (some V3Sym.sep)).2.1 r
      (r3fδ k (qv, av, dv, phReadQ, c) (some V3Sym.sep)).2.2 = _
  rw [step_sep_doneQ k qv av dv c hk hc]
  rfl

/-- 读 `a'` 满位后换相位的配置层单步（`stay`）。 -/
theorem step_sep_doneA_cfg (k : ℕ) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (hk : 0 < k) (hc : c.val = k) (l r : List Γ) :
    (M k).step ⟨(qv, av, dv, phReadA, c), l, some V3Sym.sep, r⟩
      = ⟨(qv, dv, mkVal k 0, phMove2, mkCnt k 0), l, some V3Sym.sep, r⟩ := by
  have h1 : ¬ (phReadA : Fin 7) = phDone := by decide
  have h2 : ¬ (phReadA : Fin 7) = phBad := by decide
  have h3 : ¬ (phReadA : Fin 7) = phReadQ := by decide
  have h4 : ¬ (phReadA : Fin 7) = phMove1 := by decide
  rw [SeqTM.step_def, ite_eq_right (not_halted_read k phReadA h1 h2 qv av dv c l r _)]
  show (M k).move (r3fδ k (qv, av, dv, phReadA, c) (some V3Sym.sep)).1 l
      (r3fδ k (qv, av, dv, phReadA, c) (some V3Sym.sep)).2.1 r
      (r3fδ k (qv, av, dv, phReadA, c) (some V3Sym.sep)).2.2 = _
  rw [step_sep_doneA k qv av dv c hk hc]
  rfl

/-- 读 `d` 满位后写 `phDone` 的配置层单步（`stay`）。 -/
theorem step_sep_doneD_cfg (k : ℕ) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (hk : 0 < k) (hc : c.val = k) (l r : List Γ) :
    (M k).step ⟨(qv, av, dv, phReadD, c), l, some V3Sym.sep, r⟩
      = ⟨(qv, av, dv, phDone, mkCnt k 0), l, some V3Sym.sep, r⟩ := by
  have h1 : ¬ (phReadD : Fin 7) = phDone := by decide
  have h2 : ¬ (phReadD : Fin 7) = phBad := by decide
  have h3 : ¬ (phReadD : Fin 7) = phReadQ := by decide
  have h4 : ¬ (phReadD : Fin 7) = phMove1 := by decide
  have h5 : ¬ (phReadD : Fin 7) = phReadA := by decide
  have h6 : ¬ (phReadD : Fin 7) = phMove2 := by decide
  rw [SeqTM.step_def, ite_eq_right (not_halted_read k phReadD h1 h2 qv av dv c l r _)]
  show (M k).move (r3fδ k (qv, av, dv, phReadD, c) (some V3Sym.sep)).1 l
      (r3fδ k (qv, av, dv, phReadD, c) (some V3Sym.sep)).2.1 r
      (r3fδ k (qv, av, dv, phReadD, c) (some V3Sym.sep)).2.2 = _
  rw [step_sep_doneD k qv av dv c hk hc]
  rfl

/-! ## 4. 多步：读块（带位数计数） -/

theorem run_zeroF (k : ℕ) (c : Cfg (QF k) Γ) : (M k).run 0 c = c := rfl

theorem run_succF (k t : ℕ) (c : Cfg (QF k) Γ) :
    (M k).run (t + 1) c = (M k).run t ((M k).step c) := rfl

/-- 读 `(x::t)` 这串位：计数从 `j` 起，读进槽 3，左移。 -/
theorem run_bits (k : ℕ) (ph : Fin 7) (hph : ph = phReadQ ∨ ph = phReadA ∨ ph = phReadD) :
    ∀ (j acc x : ℕ) (t : List ℕ) (pre L R : List Γ) (qv av : Fin (2 ^ k)),
      j + (x :: t).length = k → acc < 2 ^ j → x ≤ 1 → (∀ y ∈ t, y ≤ 1) →
      (M k).run (x :: t).length
        ⟨(qv, av, mkVal k acc, ph, mkCnt k j),
          ((x :: t).tail.map ReadBlkOut.bsym) ++ L, ReadBlkOut.bsym x,
          pre ++ (some V3Sym.sep :: R)⟩
      = ⟨(qv, av, mkVal k (walkVal acc (x :: t)), ph, mkCnt k (j + (x :: t).length)),
          L.tail, L.headD none,
          ((x :: t).reverse.map ReadBlkOut.bsym) ++ pre ++ (some V3Sym.sep :: R)⟩ := by
  intro j acc x t
  induction t generalizing j acc x with
  | nil =>
    intro pre L R qv av hjk hacc hx _
    have hcnt : j + 1 = k := by simpa using hjk
    have haccK : acc < 2 ^ k := by
      have hp : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hz' : acc * 2 + x < 2 ^ (j + 1) := by
      have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      rw [hp]; omega
    have hz : acc * 2 + x < 2 ^ k := by rw [hcnt] at hz'; exact hz'
    rw [show (x :: []).length = 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, run_succF, run_zeroF]
    rw [step_bit_cfg k ph hph qv av acc x haccK hx
      (((x :: []).tail.map ReadBlkOut.bsym) ++ L) (pre ++ (some V3Sym.sep :: R)) (mkCnt k j)]
    have hcval : (mkCnt k j).val = j := mkCnt_val (k := k) (by omega)
    rw [hcval]
    simp only [List.tail_cons, List.map_nil, List.nil_append, List.reverse_cons,
      List.singleton_append, walkVal, List.headD_cons]
    rw [show mkCnt k (j + 1) = mkCnt k k from mkCnt_congr hcnt]
    rfl

  | cons y t' ih =>
    intro pre L R qv av hjk hacc hx hgood
    have hy : y ≤ 1 := hgood y (by simp)
    have hgood' : ∀ z ∈ t', z ≤ 1 := fun z hz => hgood z (by simp [hz])
    have hlen : j + 1 + (y :: t').length = k := by
      simp only [List.length_cons] at hjk ⊢; omega
    have haccK : acc < 2 ^ k := by
      have hp : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hacc' : acc * 2 + x < 2 ^ (j + 1) := by
      have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      rw [hp]; omega
    rw [show (x :: y :: t').length = (y :: t').length + 1 from rfl, run_succF,
      step_bit_cfg k ph hph qv av acc x haccK hx
        (((x :: y :: t').tail.map ReadBlkOut.bsym) ++ L) (pre ++ (some V3Sym.sep :: R))
        (mkCnt k j)]
    have hcval : (mkCnt k j).val = j := mkCnt_val (k := k) (by omega)
    rw [hcval]
    have htail : (List.map ReadBlkOut.bsym (x :: y :: t').tail ++ L).tail =
        (t'.map ReadBlkOut.bsym) ++ L := by
      rw [List.tail_append_of_ne_nil (by simp), ← List.map_tail]
      rfl
    have hhead : (List.map ReadBlkOut.bsym (x :: y :: t').tail ++ L).headD none =
        ReadBlkOut.bsym y := by simp
    rw [htail, hhead]
    have hstep := ih (j + 1) (acc * 2 + x) y (ReadBlkOut.bsym x :: pre) L R qv av
      hlen hacc' hy hgood'
    have hcnteq : mkCnt k (j + 1 + (y :: t').length) =
        mkCnt k (j + ((y :: t').length + 1)) :=
      mkCnt_congr (by omega)
    simpa only [List.tail_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.singleton_append, List.cons_append, List.append_assoc, List.nil_append, walkVal,
      hcnteq] using hstep

/-! ## 5. 段内：整块读（起点 `sep` + `k` 位） -/

/-- 从格尾 `sep` 起恰 `k+1` 步：计数到 `k`、槽 3 = `n % 2^k`，头落到左侧一格。 -/
theorem run_read_blk (k : ℕ) (ph : Fin 7) (hph : ph = phReadQ ∨ ph = phReadA ∨ ph = phReadD)
    (n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ) (qv av : Fin (2 ^ k)) :
    (M k).run (k + 1)
        ⟨(qv, av, mkVal k 0, ph, mkCnt k 0),
          (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = ⟨(qv, av, mkVal k (n % 2 ^ k), ph, mkCnt k k), L', l0,
          (blk k n).map some ++ (some V3Sym.sep :: R)⟩ := by
  have hk0 : 0 < k := hk
  have hlen : ((bits k n).reverse).length = k := by simp [bits_length]
  have hne : (bits k n).reverse ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hvs : (blk k n).reverse.map some = (bits k n).reverse.map ReadBlkOut.bsym := by
    simp [blk, List.map_reverse, List.map_map, Function.comp_def]
  have hbits : ∀ b ∈ (bits k n).reverse, b ≤ 1 := by
    intro b hb
    have hb' : b ∈ bits k n := List.mem_reverse.mp hb
    simp only [bits, List.mem_map, List.mem_range] at hb'
    obtain ⟨i, _, rfl⟩ := hb'
    have h2 : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  have hval : walkVal 0 ((bits k n).reverse) = n % 2 ^ k := by
    rw [walkVal_zero, valList_rev_bits]
  have hdecomp : (bits k n).reverse =
      (bits k n).reverse.headD 0 :: (bits k n).reverse.tail :=
    (ReadBlkOut.cons_headD_tail 0 hne).symm
  have hlen' : 0 + ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).length = k := by
    rw [← hdecomp]; simpa using hlen
  rw [show k + 1 = 1 + k from by omega, TM.run_add]
  rw [show (M k).run 1
      ⟨(qv, av, mkVal k 0, ph, mkCnt k 0),
        (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = (M k).step
        ⟨(qv, av, mkVal k 0, ph, mkCnt k 0),
          (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩ from
    (by rw [show (1:ℕ) = 0 + 1 from rfl, run_succF, run_zeroF])]
  have hmain := run_bits k ph hph 0 0 ((bits k n).reverse.headD 0) ((bits k n).reverse.tail)
    [] (l0 :: L') R qv av hlen' (by norm_num : (0:ℕ) < 2 ^ 0)
    (hbits _ (by rw [hdecomp]; exact List.mem_cons_self ..))
    (fun z hz => hbits z (by rw [hdecomp]; exact List.mem_cons_of_mem _ hz))
  rw [show ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).length = k from by omega]
    at hmain
  rw [step_sep0_cfg k ph hph qv av (mkVal k 0) (mkCnt k 0) (mkCnt_val (by omega)) hk0
    ((blk k n).reverse.map some ++ (l0 :: L')) R,
    hvs, hdecomp]
  have hrevX : ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).reverse = bits k n := by
    rw [← hdecomp, List.reverse_reverse]
  rw [hrevX, ← hdecomp, hval] at hmain
  rw [show List.map ReadBlkOut.bsym (bits k n) = List.map some (blk k n) from by
    simp [blk, List.map_map, Function.comp_def]] at hmain
  simp only [List.nil_append, List.append_nil] at hmain
  simpa using hmain

/-! ## 6. 段 1：读 `q'` -/

/-- **段 1**：从 `startQf` 起恰 `k+1` 步，槽 3 = `q'`、计数 = `k`。 -/
theorem read3Fixed_q (k n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ) :
    (M k).run (k + 1)
        ⟨startQf k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = ⟨(mkVal k 0, mkVal k 0, mkVal k (n % 2 ^ k), phReadQ, mkCnt k k), L', l0,
          (blk k n).map some ++ (some V3Sym.sep :: R)⟩ := by
  have h := run_read_blk k phReadQ (Or.inl rfl) n hk l0 L' R (mkVal k 0) (mkVal k 0)
  simpa [startQf] using h

/-! ## 7. 右移段 -/

/-- 走 `W` 后的左带（`[]` 时不动；否则 `dropLast` 反序 + 起点 `g`）。 -/
def leftAfter (g : Γ) (L : List Γ) (W : List Γ) : List Γ :=
  if W = [] then L else W.dropLast.reverse ++ (g :: L)

/-- 走 `W` 后的读头（`[]` 时仍是 `g`）。 -/
def headAfter (g : Γ) (W : List Γ) : Γ := W.reverse.headD g

/-- **右移段**：从计数 `i` 起走 `|W|` 格；恰在 `i+|W| = 2k+2` 时写下一相位、归零。 -/
theorem run_move (k : ℕ) (ph : Fin 7) (hm : ph = phMove1 ∨ ph = phMove2)
    (qv av dv : Fin (2 ^ k)) (R : List Γ) :
    ∀ (W : List Γ) (i : ℕ) (L : List Γ) (g : Γ),
      i + W.length ≤ 2 * k + 2 → 0 < k →
      (M k).run W.length
        ⟨(qv, av, dv, ph, mkCnt k i), L, g, W ++ R⟩
      = ⟨(qv, av, dv,
          (if W = [] then ph
           else if i + W.length = 2 * k + 2 then nextPh ph else ph),
          (if W = [] then mkCnt k i
           else if i + W.length = 2 * k + 2 then mkCnt k 0 else mkCnt k (i + W.length))),
          leftAfter g L W, headAfter g W, R⟩ := by
  intro W
  induction W with
  | nil =>
    intro i L g _ _
    rw [show ([] : List Γ).length = 0 from rfl, run_zeroF]
    simp [leftAfter, headAfter]
  | cons w Wt ih =>
    intro i L g hb hk
    have hival : (mkCnt k i).val = i := mkCnt_val (by omega)
    by_cases hlast : i + 1 = 2 * k + 2
    · have hlen0 : Wt.length = 0 := by
        simp only [List.length_cons] at hb; omega
      have hWt : Wt = [] := List.length_eq_zero_iff.mp hlen0
      subst hWt
      have hstep := step_move_go k ph qv av dv (mkCnt k i) g hm (by rw [hival]; exact hlast)
      rw [show (w :: []).length = 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, run_succF,
        show (M k).step ⟨(qv, av, dv, ph, mkCnt k i), L, g, (w :: []) ++ R⟩
          = ⟨(qv, av, dv, nextPh ph, mkCnt k 0), g :: L, w, R⟩ from by
          rw [SeqTM.step_def,
            ite_eq_right (not_halted_move k ph hm qv av dv (mkCnt k i) L _ g)]
          show (M k).move (r3fδ k (qv, av, dv, ph, mkCnt k i) g).1 L
              (r3fδ k (qv, av, dv, ph, mkCnt k i) g).2.1 ([w] ++ R)
              (r3fδ k (qv, av, dv, ph, mkCnt k i) g).2.2 = _
          rw [hstep]; rfl,
        run_zeroF]
      simp [leftAfter, headAfter, hlast]
    · have hstep := step_move_more k ph qv av dv (mkCnt k i) g hm (by rw [hival]; exact hlast)
      have hb' : (i + 1) + Wt.length ≤ 2 * k + 2 := by
        simp only [List.length_cons] at hb; omega
      have hrec := ih (i + 1) (g :: L) w hb' hk
      rw [show (w :: Wt).length = Wt.length + 1 from rfl, run_succF,
        show (M k).step ⟨(qv, av, dv, ph, mkCnt k i), L, g, (w :: Wt) ++ R⟩
          = ⟨(qv, av, dv, ph, mkCnt k (i + 1)), g :: L, w, Wt ++ R⟩ from by
          rw [SeqTM.step_def,
            ite_eq_right (not_halted_move k ph hm qv av dv (mkCnt k i) L _ g)]
          show (M k).move (r3fδ k (qv, av, dv, ph, mkCnt k i) g).1 L
              (r3fδ k (qv, av, dv, ph, mkCnt k i) g).2.1 ((w :: Wt) ++ R)
              (r3fδ k (qv, av, dv, ph, mkCnt k i) g).2.2 = _
          rw [hstep, hival]; rfl,
        hrec]
      have hadd : (i + 1) + Wt.length = i + (w :: Wt).length := by
        simp only [List.length_cons]; omega
      have hcnt : mkCnt k ((i + 1) + Wt.length) = mkCnt k (i + (w :: Wt).length) :=
        mkCnt_congr hadd
      simp only [hcnt, hadd, List.cons_ne_nil, ite_false]
      by_cases hW : Wt = []
      · subst hW
        have hlen1 : ¬ i = 2 * k + 1 := by omega
        simp [leftAfter, headAfter, hlen1]
      · have hpos : Wt ≠ [] := hW
        have hfin : (i + (w :: Wt).length = 2 * k + 2) ↔
            ((i + 1) + Wt.length = 2 * k + 2) := by
          simp only [List.length_cons]; omega
        simp [leftAfter, headAfter, hpos, hlast, hfin, List.dropLast_cons_of_ne_nil]

/-- **右移段（正好走满）**：无 if 的干净出口。 -/
theorem run_move_exact (k : ℕ) (ph : Fin 7) (hm : ph = phMove1 ∨ ph = phMove2)
    (qv av dv : Fin (2 ^ k)) (R : List Γ) (W : List Γ) (i : ℕ) (L : List Γ) (g : Γ)
    (hb : i + W.length ≤ 2 * k + 2) (hk : 0 < k) (hW : W ≠ [])
    (hlen : i + W.length = 2 * k + 2) :
    (M k).run W.length ⟨(qv, av, dv, ph, mkCnt k i), L, g, W ++ R⟩
      = ⟨(qv, av, dv, nextPh ph, mkCnt k 0), leftAfter g L W, headAfter g W, R⟩ := by
  rw [run_move k ph hm qv av dv R W i L g hb hk]
  repeat rw [ite_eq_right hW]
  rw [hlen]
  repeat rw [ite_eq_left rfl]

/-- **走到下一格尾 `sep`**：`W0 ++ [g']` 正好 `2k+2` 格，出口干净（头 `g'`）。 -/
theorem run_move_to (k : ℕ) (ph : Fin 7) (hm : ph = phMove1 ∨ ph = phMove2)
    (qv av dv : Fin (2 ^ k)) (R : List Γ) (W0 : List Γ) (g g' : Γ) (L : List Γ)
    (hk : 0 < k) (hb : (W0 ++ [g']).length ≤ 2 * k + 2)
    (hlen : (W0 ++ [g']).length = 2 * k + 2) :
    (M k).run (2 * k + 2) ⟨(qv, av, dv, ph, mkCnt k 0), L, g, W0 ++ (g' :: R)⟩
      = ⟨(qv, av, dv, nextPh ph, mkCnt k 0), W0.reverse ++ (g :: L), g', R⟩ := by
  rw [show W0 ++ (g' :: R) = (W0 ++ [g']) ++ R from by simp [List.append_assoc]]
  rw [show 2 * k + 2 = (W0 ++ [g']).length from by omega]
  rw [run_move_exact k ph hm qv av dv R (W0 ++ [g']) 0 L g
    (by simpa using hb) hk (by simp) (by simpa using hlen)]
  simp [leftAfter, headAfter, List.dropLast_append_of_ne_nil, List.dropLast_singleton,
    List.reverse_append, List.singleton_append, List.append_assoc]

/-- 一格（含尾 `sep`）之前的左带：`(blk n).reverse` 后接 `l0` 与更左的 `L'`。 -/
def pref (k n : ℕ) (l0 : Γ) (L' : List Γ) : List Γ :=
  (blk k n).reverse.map some ++ (l0 :: L')

/-- 一格（含尾 `sep`）映射进 `Γ`。 -/
def cellm (k n : ℕ) : List Γ := (cell k n).map some

/-! ## 8. 段 1+2 -/

/-- **段 1+2**：`3k+4` 步后相位 `phReadA`（由读 `q'` 满位写入），槽 1 = `q'`，头停 `a'` 格 `sep`。 -/
theorem read3Fixed_qa (k nq na na' : ℕ) (hk : 1 ≤ k) (L' R : List Γ) :
    (M k).run (3 * k + 4)
        ⟨startQf k,
          pref k nq (some V3Sym.sep) (pref k na (some V3Sym.sep) L'),
          some V3Sym.sep,
          cellm k na' ++ R⟩
      = ⟨(mkVal k (nq % 2 ^ k), mkVal k 0, mkVal k 0, phReadA, mkCnt k 0),
          pref k na' (some V3Sym.sep) (pref k nq (some V3Sym.sep) (pref k na (some V3Sym.sep) L')),
          some V3Sym.sep, R⟩ := by
  have hk0 : 0 < k := hk
  rw [show pref k nq (some V3Sym.sep) (pref k na (some V3Sym.sep) L')
      = (blk k nq).reverse.map some ++ (some V3Sym.sep ::
          ((blk k na).reverse.map some ++ (some V3Sym.sep :: L'))) from rfl]
  rw [show cellm k na' ++ R = ((cell k na').map some ++ R) from rfl]
  rw [show 3 * k + 4 = (k + 1) + (1 + (2 * k + 2)) from by omega, TM.run_add]
  rw [read3Fixed_q k nq hk (some V3Sym.sep)
    ((blk k na).reverse.map some ++ (some V3Sym.sep :: L')) ((cell k na').map some ++ R)]
  rw [TM.run_add]
  rw [show (M k).run 1
      ⟨(mkVal k 0, mkVal k 0, mkVal k (nq % 2 ^ k), phReadQ, mkCnt k k),
        (blk k na).reverse.map some ++ (some V3Sym.sep :: L'), some V3Sym.sep,
        (blk k nq).map some ++ (some V3Sym.sep :: ((cell k na').map some ++ R))⟩
      = (M k).step
        ⟨(mkVal k 0, mkVal k 0, mkVal k (nq % 2 ^ k), phReadQ, mkCnt k k),
          (blk k na).reverse.map some ++ (some V3Sym.sep :: L'), some V3Sym.sep,
          (blk k nq).map some ++ (some V3Sym.sep :: ((cell k na').map some ++ R))⟩ from
    (by rw [show (1 : ℕ) = 0 + 1 from rfl, run_succF, run_zeroF])]
  rw [step_sep_doneQ_cfg k (mkVal k 0) (mkVal k 0) (mkVal k (nq % 2 ^ k)) (mkCnt k k)
    hk0 (mkCnt_val (by omega))]
  rw [show (blk k nq).map some ++ (some V3Sym.sep :: ((cell k na').map some ++ R))
      = ((blk k nq).map some ++ [some V3Sym.sep] ++ (blk k na').map some
          ++ [some V3Sym.sep]) ++ R from by
    simp [cell, List.append_assoc]]
  rw [show (blk k nq).map some ++ [some V3Sym.sep] ++ (blk k na').map some
        ++ [some V3Sym.sep] ++ R
      = ((blk k nq).map some ++ [some V3Sym.sep] ++ (blk k na').map some)
          ++ (some V3Sym.sep :: R) from by simp [List.append_assoc]]
  rw [run_move_to k phMove1 (Or.inl rfl) (mkVal k (nq % 2 ^ k)) (mkVal k 0) (mkVal k 0) R
    ((blk k nq).map some ++ [some V3Sym.sep] ++ (blk k na').map some)
    (some V3Sym.sep) (some V3Sym.sep)
    ((blk k na).reverse.map some ++ (some V3Sym.sep :: L'))
    hk0 (by simp [blk_length]; omega) (by simp [blk_length]; omega)]
  rw [show nextPh phMove1 = phReadA from by rw [nextPh, ite_eq_left rfl]]
  simp [pref, leftAfter, headAfter, List.dropLast_append_of_ne_nil,
    List.dropLast_cons_of_ne_nil, List.dropLast_singleton, List.map_reverse,
    List.append_assoc, List.cons_append]

/-! ## 9. 段 1+2+3 -/

/-- **全流程**：`7k+10` 步，末态 `(q',a',d)`、相位 `phDone`、头停 `a'` 格 `sep`。 -/
theorem read3Fixed_full (k _nq na nq' na' nd : ℕ) (hk : 1 ≤ k) (La R : List Γ) :
    (M k).run (7 * k + 10)
        ⟨startQf k,
          pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La),
          some V3Sym.sep,
          cellm k na' ++ (cellm k nd ++ R)⟩
      = ⟨(mkVal k (nq' % 2 ^ k), mkVal k (na' % 2 ^ k), mkVal k (nd % 2 ^ k),
            phDone, mkCnt k 0),
          pref k na' (some V3Sym.sep) (pref k nq' (some V3Sym.sep)
            (pref k na (some V3Sym.sep) La)),
          some V3Sym.sep,
          cellm k nd ++ R⟩ := by
  have hk0 : 0 < k := hk
  rw [show 7 * k + 10 = (3 * k + 4) + ((k + 1) + (1 + ((2 * k + 2) + ((k + 1) + 1))))
    from by omega, TM.run_add]
  rw [read3Fixed_qa k nq' na na' hk La (cellm k nd ++ R)]
  rw [TM.run_add]
  -- 读 a'
  rw [show pref k na' (some V3Sym.sep) (pref k nq' (some V3Sym.sep)
        (pref k na (some V3Sym.sep) La))
      = (blk k na').reverse.map some ++ (some V3Sym.sep ::
          (pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La))) from rfl]
  rw [run_read_blk k phReadA (Or.inr (Or.inl rfl)) na' hk (some V3Sym.sep)
    (pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La))
    (cellm k nd ++ R) (mkVal k (nq' % 2 ^ k)) (mkVal k 0)]
  -- 换相位 → phMove2
  rw [TM.run_add]
  rw [show (M k).run 1
      ⟨(mkVal k (nq' % 2 ^ k), mkVal k 0, mkVal k (na' % 2 ^ k), phReadA, mkCnt k k),
        pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La),
        some V3Sym.sep,
        (blk k na').map some ++ (some V3Sym.sep :: (cellm k nd ++ R))⟩
      = (M k).step
        ⟨(mkVal k (nq' % 2 ^ k), mkVal k 0, mkVal k (na' % 2 ^ k), phReadA, mkCnt k k),
          pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La),
          some V3Sym.sep,
          (blk k na').map some ++ (some V3Sym.sep :: (cellm k nd ++ R))⟩ from
    (by rw [show (1 : ℕ) = 0 + 1 from rfl, run_succF, run_zeroF])]
  rw [step_sep_doneA_cfg k (mkVal k (nq' % 2 ^ k)) (mkVal k 0) (mkVal k (na' % 2 ^ k))
    (mkCnt k k) hk0 (mkCnt_val (by omega))]
  -- 右移 → 读 d
  rw [show cellm k nd ++ R = ((blk k nd).map some ++ [some V3Sym.sep]) ++ R from by
    simp [cellm, cell, List.map_append]]
  rw [TM.run_add]
  rw [show List.map some (blk k na') ++ (some V3Sym.sep ::
        (List.map some (blk k nd) ++ [some V3Sym.sep] ++ R))
      = ((blk k na').map some ++ [some V3Sym.sep] ++ (blk k nd).map some)
          ++ (some V3Sym.sep :: R) from by simp [List.append_assoc]]
  rw [run_move_to k phMove2 (Or.inr rfl) (mkVal k (nq' % 2 ^ k)) (mkVal k (na' % 2 ^ k))
    (mkVal k 0) R
    ((blk k na').map some ++ [some V3Sym.sep] ++ (blk k nd).map some)
    (some V3Sym.sep) (some V3Sym.sep)
    (pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La))
    hk0 (by simp [blk_length]; omega) (by simp [blk_length]; omega)]
  rw [show nextPh phMove2 = phReadD from by rw [nextPh, ite_eq_right (by decide)]]
  -- 左带化成 pref 形
  rw [show ((blk k na').map some ++ [some V3Sym.sep] ++ (blk k nd).map some).reverse
        ++ (some V3Sym.sep :: pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La))
      = pref k nd (some V3Sym.sep) (pref k na' (some V3Sym.sep)
          (pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La))) from by
    simp [pref, List.reverse_append, List.map_reverse, List.append_assoc]]
  -- 读 d
  rw [TM.run_add]
  rw [show pref k nd (some V3Sym.sep) (pref k na' (some V3Sym.sep)
        (pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La)))
      = (blk k nd).reverse.map some ++ (some V3Sym.sep ::
          (pref k na' (some V3Sym.sep)
            (pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La)))) from rfl]
  rw [run_read_blk k phReadD (Or.inr (Or.inr rfl)) nd hk (some V3Sym.sep)
    (pref k na' (some V3Sym.sep) (pref k nq' (some V3Sym.sep) (pref k na (some V3Sym.sep) La)))
    R (mkVal k (nq' % 2 ^ k)) (mkVal k (na' % 2 ^ k))]
  -- 收尾写 phDone
  rw [show (M k).run 1
      ⟨(mkVal k (nq' % 2 ^ k), mkVal k (na' % 2 ^ k), mkVal k (nd % 2 ^ k), phReadD,
          mkCnt k k),
        pref k na' (some V3Sym.sep) (pref k nq' (some V3Sym.sep)
          (pref k na (some V3Sym.sep) La)),
        some V3Sym.sep,
        (blk k nd).map some ++ (some V3Sym.sep :: R)⟩
      = (M k).step
        ⟨(mkVal k (nq' % 2 ^ k), mkVal k (na' % 2 ^ k), mkVal k (nd % 2 ^ k), phReadD,
          mkCnt k k),
          pref k na' (some V3Sym.sep) (pref k nq' (some V3Sym.sep)
            (pref k na (some V3Sym.sep) La)),
          some V3Sym.sep,
          (blk k nd).map some ++ (some V3Sym.sep :: R)⟩ from
    (by rw [show (1 : ℕ) = 0 + 1 from rfl, run_succF, run_zeroF])]
  rw [step_sep_doneD_cfg k (mkVal k (nq' % 2 ^ k)) (mkVal k (na' % 2 ^ k))
    (mkVal k (nd % 2 ^ k)) (mkCnt k k) hk0 (mkCnt_val (by omega))]
  simp [pref, cellm]

/-! ## 10. 小测：k = 2，q' = 1、a' = 2、d = 1 -/

theorem read3Fixed_decide :
    (M 2).run 24
        ⟨startQf 2,
          pref 2 1 (some V3Sym.sep) (pref 2 0 (some V3Sym.sep) []),
          some V3Sym.sep,
          cellm 2 2 ++ cellm 2 1⟩
      = ⟨(mkVal 2 1, mkVal 2 2, mkVal 2 1, phDone, mkCnt 2 0),
          pref 2 2 (some V3Sym.sep) (pref 2 1 (some V3Sym.sep) (pref 2 0 (some V3Sym.sep) [])),
          some V3Sym.sep,
          cellm 2 1⟩ := by
  have h := read3Fixed_full 2 0 0 1 2 1 (by norm_num) ([] : List Γ) ([] : List Γ)
  rw [show (24 : ℕ) = 7 * 2 + 10 from by norm_num]
  simp only [List.append_nil] at h
  simpa using h

/-! ## 11. 公理检查 -/

#print axioms step_sep_doneQ
#print axioms step_sep_doneA
#print axioms step_sep_doneD
#print axioms run_bits
#print axioms run_read_blk
#print axioms read3Fixed_q
#print axioms run_move_exact
#print axioms run_move_to
#print axioms read3Fixed_qa
#print axioms read3Fixed_full

end Read3Fixed
end PvsNP
