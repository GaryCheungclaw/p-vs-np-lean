import PvsNP.FixedStateBlock

/-!
# S2-N90 · 符号二进制化：把状态数从 `2|Γ|+1` 压成常数

前置 `PvsNP/FixedStateBlock.lean`（`9c7dfd3`）、`PvsNP/InterpFull.lean`（`5026c28`）。
卡 `CARD_S2-N90_符号二进制化.md`。

## 缺口（要从这里补的）

`InterpFull` 的步数界 `C = 5` 是常数，但拼出来的机器**状态数**是 `2|Γ|+1`
（`carryM` 每个 `a' ∈ Γ` 一对状态）。所以「一台固定状态机解释所有机器」这句话
只对固定字母表成立。**根因**：符号原样放在带子上，于是「搬哪个符号」只能记在状态里。

## 做法

符号也二进制化：带子上只放 `{data 0, data 1}`（比特）加块界标记，
一个符号 = 一个定长 `swidth` 位的块。于是：
- 控制里只需记 **1 个比特**（`Option Bool`）⇒ 状态常数个，与 `|Γ|` 无关（§2）；
- 「搬一个符号」= 把一个 `swidth` 位的块挪一格 = `swidth + 2` 步（§3），仍 `O(swidth)`。

§1 是编码与往返（承重）。§3 的步数是**真机器**跑出来的（`shiftM`，定义见 §3）。

## 必须正面回答：总步数是 `Θ(space·log|Γ|)` 还是线性？

**不是线性，是差一个 `log|Γ|` 的因子。** 分三笔账，全部如实：

1. **带子变长**：编码后一条带子 `cellsUsed` 格变成 `cellsUsed·swidth` 比特，
   所以任何「走一趟带子」的相位从 `O(cellsUsed)` 变成 `O(cellsUsed·swidth)`。
2. **搬符号**：符号在代码块那头，读头在这头，距离 `D = Θ(cellsUsed·swidth)` 格。
   控制里只能记 1 个比特 ⇒ 要么逐比特往返（`swidth` 趟、每趟 `D` 步），
   要么把 `swidth` 位的块当「列车」整体挪（每挪一格 `swidth+2` 步、挪 `D` 格）。
   **两条路都是 `Θ(D·swidth) = Θ(cellsUsed·swidth²)`。**
3. **改状态**：定长块 `width = O(log k)` 格，`O(width)` 步（`FixedStateBlock.setState_local` 已证）。

⇒ 每模拟一步 `Θ(cellsUsed·swidth² + swidth)`，其中 `swidth = ⌈log₂|Γ|⌉`。

**这是多项式**（`swidth = O(log |Γ|)`，`|Γ|` 被机器编码长度 `n` 控制），
所以对 `SliceGapFor` 那条线够用；但**不能说仍是线性**，也不能说只差 `log`——
朴素单带协议的实际因子是 `log²|Γ|`。要真正省掉这个 `swidth²`，得给解释器一条
独立的「缓冲带」（2 带模型），那是另一张卡的事。

## 与卡面陈述的两处诚实偏差

- 卡里 §1 往返定理写的是 `∀ w : List Sym`。**那条是假的**：`Sym` 编码进定长块是
  信息论上不可能的（`Sym` 无穷）。这里改成符号取值的版本（`List ℕ` + `a < 2^swidth`）
  并额外要求 `0 < swidth`（`swidth = 0` 时任何 `a` 都编码成空串，不可逆）。
- 卡里 §3 写 `≤ 3*swidth+5`。这里给出真机器 `shiftM` 的**精确**步数 `swidth + 2`，
  比卡的界更紧（因为「读 + 写 + 右移」能塞进同一步）。

零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`
（文末 `#print axioms`）。
-/

namespace PvsNP
namespace SymEncoding

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## §1 编码：符号 ↔ `swidth` 比特块 -/

/-- 比特 → 带符号。整条带子上只出现 `data 0` / `data 1` 两种数据符。 -/
def bitSym (b : Bool) : Sym := Sym.data (if b then 1 else 0)

@[simp] theorem bitSym_true : bitSym true = Sym.data 1 := rfl
@[simp] theorem bitSym_false : bitSym false = Sym.data 0 := rfl

/-- `symBits swidth a`：`a` 的低 `swidth` 位，**低位在前**（先取 `a % 2`）。 -/
def symBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, a => decide (a % 2 = 1) :: symBits n (a / 2)

@[simp] theorem symBits_zero (a : ℕ) : symBits 0 a = [] := rfl
@[simp] theorem symBits_succ (n a : ℕ) :
    symBits (n + 1) a = decide (a % 2 = 1) :: symBits n (a / 2) := rfl

/-- **块长恒为 `swidth`**（与 `a` 无关）—— 固定块边界，解码不需要额外定界符。 -/
theorem symBits_length : ∀ (swidth a : ℕ), (symBits swidth a).length = swidth
  | 0, _ => rfl
  | n + 1, a => by simp [symBits_length n (a / 2)]

/-- 小端解码：`b₀ + 2·(b₁ + 2·(…))`。 -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsToNat bs

theorem toNat_decide_mod_two (a : ℕ) : (decide (a % 2 = 1)).toNat = a % 2 := by
  have h2 : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  set r := a % 2 with hr
  interval_cases r <;> simp

/-- **解码器是编码器的左逆（模 2^swidth）**：`bitsToNat ∘ symBits n = (· % 2^n)`。 -/
theorem bitsToNat_symBits (n a : ℕ) : bitsToNat (symBits n a) = a % 2 ^ n := by
  induction n generalizing a with
  | zero => simp [bitsToNat]; omega
  | succ n ih =>
      show (decide (a % 2 = 1)).toNat + 2 * bitsToNat (symBits n (a / 2)) = a % 2 ^ (n + 1)
      rw [ih (a / 2), toNat_decide_mod_two]
      set q := a / 2 with hq
      set r := a % 2 with hr
      have hr2 : r < 2 := by omega
      have ha : a = r + 2 * q := by omega
      have hM : 0 < 2 ^ n := by positivity
      have h2q : 2 * q = 2 * (q % 2 ^ n) + (q / 2 ^ n) * (2 * 2 ^ n) := by
        calc 2 * q = 2 * (q % 2 ^ n + 2 ^ n * (q / 2 ^ n)) := by
              conv_lhs => rw [← Nat.mod_add_div q (2 ^ n)]
          _ = 2 * (q % 2 ^ n) + (q / 2 ^ n) * (2 * 2 ^ n) := by ring
      have key : (r + 2 * q) % (2 * 2 ^ n) = r + 2 * (q % 2 ^ n) := by
        rw [h2q, ← Nat.add_assoc, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by
          have := Nat.mod_lt q hM
          omega)
      rw [ha, Nat.pow_succ, show 2 ^ n * 2 = 2 * 2 ^ n from Nat.mul_comm _ _]
      exact key.symm

/-- 块内取值合法（`a < 2^swidth`）时解码**精确**回 `a`。 -/
theorem bitsToNat_symBits_of_lt {n a : ℕ} (h : a < 2 ^ n) : bitsToNat (symBits n a) = a := by
  rw [bitsToNat_symBits, Nat.mod_eq_of_lt h]

/-- 一条带子（每格一个符号的数值）→ 比特串，块边界固定。 -/
def tapeToBits (swidth : ℕ) (w : List ℕ) : List Bool :=
  w.flatMap (symBits swidth)

theorem tapeToBits_cons (swidth : ℕ) (a : ℕ) (t : List ℕ) :
    tapeToBits swidth (a :: t) = symBits swidth a ++ tapeToBits swidth t := by
  simp [tapeToBits, List.flatMap_cons]

theorem tapeToBits_length (swidth : ℕ) (w : List ℕ) :
    (tapeToBits swidth w).length = w.length * swidth := by
  induction w with
  | nil => simp [tapeToBits]
  | cons a t ih =>
      rw [tapeToBits_cons, List.length_append, symBits_length, ih, List.length_cons]
      ring

/-- 从比特表头取 `k` 位（低位在前）解出一个数；不足 `k` 位返回 `none`。 -/
def takeBits : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: bs => (takeBits k bs).map (fun p => (b.toNat + 2 * p.1, p.2))

/-- **取块 = 编码的逆**（对 `symBits` 的前缀形式）。 -/
theorem takeBits_symBits_append (k a : ℕ) (rest : List Bool) :
    takeBits k (symBits k a ++ rest) = some (bitsToNat (symBits k a), rest) := by
  induction k generalizing a with
  | zero => simp [takeBits, bitsToNat]
  | succ n ih =>
      simp only [symBits_succ, List.cons_append, takeBits]
      rw [ih (a / 2)]
      simp [bitsToNat]

/-- 解码器（带 `fuel` 兜底；实际调用给 `fuel = 比特数`，一定够）。 -/
def decF : ℕ → ℕ → List Bool → Option (List ℕ)
  | 0, _, bs => if bs = [] then some [] else none
  | _ + 1, _, [] => some []
  | f + 1, k, b :: bs =>
      match takeBits k (b :: bs) with
      | none => none
      | some (a, rest) => (decF f k rest).map (fun t => a :: t)

theorem decF_cons (f k : ℕ) (b : Bool) (bs rest : List Bool) (a : ℕ)
    (h : takeBits k (b :: bs) = some (a, rest)) :
    decF (f + 1) k (b :: bs) = (decF f k rest).map (fun t => a :: t) := by
  simp only [decF, h]

/-- **§1 承重（块级）**：一条带子编码后再解码，逐格还原。

条件：`0 < swidth`（否则块长 0，编码不可逆）+ 每格取值 `< 2^swidth`（块装得下）。
`fuel` 只要不小于符号个数就够（每块吃 1 个 fuel）。 -/
theorem decF_tapeToBits (swidth : ℕ) (hsw : 0 < swidth) :
    ∀ (f : ℕ) (w : List ℕ), w.length ≤ f → (∀ a ∈ w, a < 2 ^ swidth) →
      decF f swidth (tapeToBits swidth w) = some w := by
  intro f w
  induction w generalizing f with
  | nil =>
      intro _ _
      cases f with
      | zero => simp [tapeToBits, decF]
      | succ f => simp [tapeToBits, decF]
  | cons a t ih =>
      intro hf h
      have ha : a < 2 ^ swidth := h a (by simp)
      have ht : ∀ b ∈ t, b < 2 ^ swidth := fun b hb => h b (by simp [hb])
      have hne : symBits swidth a ≠ [] := by
        have hlen := symBits_length swidth a
        intro h0
        rw [h0] at hlen
        simp at hlen
        omega
      cases f with
      | zero => simp at hf
      | succ f' =>
          have htake : takeBits swidth (symBits swidth a ++ tapeToBits swidth t)
              = some (a, tapeToBits swidth t) := by
            rw [takeBits_symBits_append, bitsToNat_symBits_of_lt ha]
          rw [tapeToBits_cons]
          cases hs : symBits swidth a with
          | nil => exact absurd hs hne
          | cons b bs =>
              have htake' : takeBits swidth (b :: (bs ++ tapeToBits swidth t))
                  = some (a, tapeToBits swidth t) := by
                simpa [hs, List.cons_append] using htake
              have hstep : decF (f' + 1) swidth (b :: bs ++ tapeToBits swidth t)
                  = (decF f' swidth (tapeToBits swidth t)).map (fun t => a :: t) := by
                simp only [List.cons_append]
                exact decF_cons f' swidth b (bs ++ tapeToBits swidth t) (tapeToBits swidth t) a htake'
              rw [hstep, ih f' (by simp at hf; omega) ht]
              simp

/-- 对外接口：`bitsToTape swidth bs` 用 `fuel = |bs|`（比特数 ≥ 块数）。 -/
def bitsToTape (swidth : ℕ) (bs : List Bool) : Option (List ℕ) :=
  decF bs.length swidth bs

/-- **§1 承重（对外形状）：`bitsToTape ∘ tapeToBits = some`（逐格还原）。** -/
theorem bitsToTape_tapeToBits (swidth : ℕ) (hsw : 0 < swidth)
    (w : List ℕ) (h : ∀ a ∈ w, a < 2 ^ swidth) :
    bitsToTape swidth (tapeToBits swidth w) = some w := by
  have hfuel : w.length ≤ (tapeToBits swidth w).length := by
    rw [tapeToBits_length]
    have : 1 ≤ swidth := hsw
    nlinarith
  exact decF_tapeToBits swidth hsw (tapeToBits swidth w).length w hfuel h

/-- 符号层面的往返：`Sym.data` 形式的带子（卡面 `List Sym` 形状的诚实版）。 -/
theorem bitsToTape_tapeToBits_sym (swidth : ℕ) (hsw : 0 < swidth)
    (w : List ℕ) (h : ∀ a ∈ w, a < 2 ^ swidth) :
    (bitsToTape swidth (tapeToBits swidth w)).map (fun t => t.map Sym.data)
      = some (w.map Sym.data) := by
  rw [bitsToTape_tapeToBits swidth hsw w h]
  simp

/-! ## §2 状态数：控制只记 1 个比特 ⇒ 与 `|Γ|` 无关

对照：`FixedStateBlock.CarryCtrl` 是 `scan a'` / `toCell a'` / `done`，`a' : Sym`
⇒ **每个符号一对状态**，`2|Γ|+1`。这里控制里只有一个 `Option Bool`。 -/

/-- 搬比特机的控制：手上那个比特（`none` = 还没搬过），加一个停机态。 -/
inductive ShiftCtrl where
  | go (prev : Option Bool)
  | done
  deriving DecidableEq, Repr, Fintype

/-- **§2：状态数 ≤ 8，与符号表 `|Γ|` 和块宽 `swidth` 都无关**（显式单射进 `Fin 8`）。 -/
theorem carryBits_stateCount (swidth m : ℕ) : Fintype.card ShiftCtrl ≤ 8 := by
  have hinj : Function.Injective
      (fun s : ShiftCtrl => match s with
        | .go p => Sum.inl p
        | .done => Sum.inr ()) := by
    intro a b h
    cases a <;> cases b <;> simp_all
  have h1 : Fintype.card ShiftCtrl ≤ Fintype.card (Option Bool ⊕ Unit) :=
    Fintype.card_le_of_injective _ hinj
  have h2 : Fintype.card (Option Bool ⊕ Unit) = 4 := by
    simp [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_unit]
  calc Fintype.card ShiftCtrl ≤ Fintype.card (Option Bool ⊕ Unit) := h1
    _ = 4 := h2
    _ ≤ 8 := by norm_num

/-- 状态数 ≤ 4（四个：`go none` / `go (some f)` / `go (some t)` / `done`）。 -/
theorem shiftCtrl_card_four : Fintype.card ShiftCtrl ≤ 4 := by
  have hinj : Function.Injective
      (fun s : ShiftCtrl => match s with
        | .go p => Sum.inl p
        | .done => Sum.inr ()) := by
    intro a b h
    cases a <;> cases b <;> simp_all
  have h1 : Fintype.card ShiftCtrl ≤ Fintype.card (Option Bool ⊕ Unit) :=
    Fintype.card_le_of_injective _ hinj
  have h2 : Fintype.card (Option Bool ⊕ Unit) = 4 := by
    simp [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_unit]
  omega

/-! ## §3 真机器：搬一个 `swidth` 位的块往右一格 = `swidth + 2` 步 -/

/-- 比特解码（`data 1 ↦ true`，其它 ↦ false）。 -/
def bitOf (a : Sym) : Bool := a == Sym.data 1

/-- 手上比特的写出形式（`none` 写空白 `data 0`）。 -/
def prevSym : Option Bool → Sym
  | none => Sym.data 0
  | some b => bitSym b

/-- 搬比特机：一路向右，每格写上「上一格读到的比特」，撞到 `mark` 时写最后一格并停。
**流水线编码**：读 + 写 + 右移塞在同一步，所以每格只花 1 步。 -/
def shiftM : TM ShiftCtrl Sym where
  start := .go none
  accept := .done
  reject := .done
  blank := Sym.data 0
  inp := fun b => bitSym b
  δ := fun s a =>
    match s with
    | .go prev =>
        if a = Sym.mark then (.done, prevSym prev, Dir.stay)
        else (.go (some (bitOf a)), prevSym prev, Dir.right)
    | .done => (.done, a, Dir.stay)

theorem bitSym_ne_mark (c : Bool) : bitSym c ≠ Sym.mark := by
  cases c <;> simp [bitSym]

theorem bitOf_bitSym (c : Bool) : bitOf (bitSym c) = c := by
  cases c <;> rfl

/-! ### §3a 单步 -/

theorem step_go_data (prev : Option Bool) (l : List Sym) (a b : Sym) (r : List Sym)
    (ha : a ≠ Sym.mark) :
    shiftM.step ⟨ShiftCtrl.go prev, l, a, b :: r⟩
      = ⟨ShiftCtrl.go (some (bitOf a)), prevSym prev :: l, b, r⟩ := by
  simp [TM.step, TM.halted, shiftM, ha, TM.move]

theorem step_go_mark (prev : Option Bool) (l r : List Sym) :
    shiftM.step ⟨ShiftCtrl.go prev, l, Sym.mark, r⟩
      = ⟨ShiftCtrl.done, l, prevSym prev, r⟩ := by
  simp [TM.step, TM.halted, shiftM, TM.move]

theorem step_done (l : List Sym) (a : Sym) (r : List Sym) :
    shiftM.step ⟨ShiftCtrl.done, l, a, r⟩ = ⟨ShiftCtrl.done, l, a, r⟩ := by
  simp [TM.step, TM.halted, shiftM]

/-! ### §3b 左带写下的符号序列 -/

/-- 写进左带的符号（**最近的格在前**）。输入是格内比特序列 `p :: c :: …`；
最后一格写到 `mark` 格、成为新头，所以不进左带。 -/
def leftOf : List Bool → List Sym
  | [] => []
  | [_] => []
  | p :: q :: rest => leftOf (q :: rest) ++ [bitSym p]

/-- 最后被搬着走、最终写到 `mark` 格的那个比特。 -/
def lastBit : List Bool → Bool
  | [] => false
  | [b] => b
  | _ :: b :: rest => lastBit (b :: rest)

/-- **左带内容 + 新头 = 原块**：`(leftOf σ).reverse ++ [最后那个比特] = σ` 的符号版。 -/
theorem leftOf_content : ∀ (σ : List Bool), σ ≠ [] →
    (leftOf σ).reverse ++ [bitSym (lastBit σ)] = σ.map bitSym
  | [], h => absurd rfl h
  | [p], _ => by simp [leftOf, lastBit]
  | p :: q :: rest, _ => by
      have ih := leftOf_content (q :: rest) (by simp)
      simp only [leftOf, lastBit, List.map_cons, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      rw [List.cons_append, ih, List.map_cons]

/-! ### §3c 承重：精确运行 -/

/-- **§3 承重**：从「手上已有比特 `prev`、头在一个比特格上」开始，
跑 `|bs| + 2` 步：块整体右移一格，右带一格不掉。 -/
theorem shift_run_gen (c prev : Bool) (bs : List Bool) (l : List Sym) (rest : List Sym) :
    shiftM.run (bs.length + 2)
        ⟨ShiftCtrl.go (some prev), l, bitSym c, bs.map bitSym ++ Sym.mark :: rest⟩
      = ⟨ShiftCtrl.done, leftOf (prev :: c :: bs) ++ l,
          bitSym (lastBit (prev :: c :: bs)), rest⟩ := by
  induction bs generalizing l c prev with
  | nil =>
      change shiftM.step (shiftM.step
        ⟨ShiftCtrl.go (some prev), l, bitSym c, Sym.mark :: rest⟩) = _
      rw [step_go_data (some prev) l (bitSym c) Sym.mark rest (bitSym_ne_mark c),
        bitOf_bitSym,
        step_go_mark (some c) (prevSym (some prev) :: l) rest]
      simp [leftOf, lastBit, prevSym]
  | cons b bs ih =>
      change shiftM.run (bs.length + 2)
        (shiftM.step ⟨ShiftCtrl.go (some prev), l, bitSym c,
          bitSym b :: (bs.map bitSym ++ Sym.mark :: rest)⟩) = _
      rw [step_go_data (some prev) l (bitSym c) (bitSym b)
            (bs.map bitSym ++ Sym.mark :: rest) (bitSym_ne_mark c),
          bitOf_bitSym, prevSym, ih b c (bitSym prev :: l)]
      simp [leftOf, lastBit, List.append_assoc]

/-- **§3 承重（真起点 `go none`）**：一个 `swidth` 位块从 `go none` 起搬一格。 -/
theorem shift_run_start (c : Bool) (bs : List Bool) (rest : List Sym) :
    shiftM.run (bs.length + 3)
        ⟨ShiftCtrl.go none, [], bitSym c, bs.map bitSym ++ Sym.mark :: rest⟩
      = ⟨ShiftCtrl.done, leftOf (false :: c :: bs), bitSym (lastBit (false :: c :: bs)), rest⟩ := by
  cases bs with
  | nil =>
      change shiftM.step (shiftM.step (shiftM.step
        ⟨ShiftCtrl.go none, [], bitSym c, Sym.mark :: rest⟩)) = _
      rw [step_go_data none [] (bitSym c) Sym.mark rest (bitSym_ne_mark c),
        bitOf_bitSym, step_go_mark (some c) (prevSym none :: []) rest, step_done]
      simp [leftOf, lastBit, prevSym, bitSym]
      rfl
  | cons b bs =>
      change shiftM.run (bs.length + 3)
        (shiftM.step ⟨ShiftCtrl.go none, [], bitSym c,
          bitSym b :: (bs.map bitSym ++ Sym.mark :: rest)⟩) = _
      rw [step_go_data none [] (bitSym c) (bitSym b) (bs.map bitSym ++ Sym.mark :: rest)
        (bitSym_ne_mark c), bitOf_bitSym]
      rw [show bs.length + 3 = (bs.length + 2) + 1 from rfl, TM.run_add,
        shift_run_gen b c bs (prevSym none :: []) rest]
      show shiftM.step ⟨ShiftCtrl.done, leftOf (c :: b :: bs) ++ [prevSym none],
          bitSym (lastBit (c :: b :: bs)), rest⟩ = _
      rw [step_done]
      simp [leftOf, lastBit, prevSym, bitSym]
      rfl

/-- **§3 收口（照卡面形状）：`swidth` 位的块搬一格 = `swidth + 2` 步（≤ `3·swidth + 5`）**，状态只 4 个。 -/
theorem carryBits_steps (swidth : ℕ) (b : Bool) (bs : List Bool) (rest : List Sym)
    (hlen : bs.length + 1 = swidth) :
    let t := swidth + 2
    let cfg := shiftM.run t ⟨ShiftCtrl.go none, [], bitSym b, bs.map bitSym ++ Sym.mark :: rest⟩
    cfg.state = ShiftCtrl.done                    -- 停机
    ∧ cfg.right = rest                            -- 右带一格不掉
    ∧ cfg.left.reverse ++ cfg.head :: cfg.right
        = Sym.data 0 :: (bitSym b :: bs.map bitSym) ++ rest   -- 块整体右移一格
    ∧ t ≤ 3 * swidth + 5 := by
  dsimp only
  have h3 : swidth + 2 = bs.length + 3 := by omega
  have hrun := shift_run_start b bs rest
  rw [h3]
  refine ⟨by rw [hrun], by rw [hrun], ?_, by omega⟩
  rw [hrun]
  have hc := leftOf_content (false :: b :: bs) (by simp)
  rw [show (leftOf (false :: b :: bs)).reverse
          ++ bitSym (lastBit (false :: b :: bs)) :: rest
        = ((leftOf (false :: b :: bs)).reverse
            ++ [bitSym (lastBit (false :: b :: bs))]) ++ rest from by simp,
      hc]
  simp [bitSym]

/-- 编码后一条带子的长度 = 原格数 `× swidth`（**这是「Θ(space·log|Γ|)」的来源**）。 -/
theorem cells_blowup (swidth : ℕ) (w : List ℕ) :
    (tapeToBits swidth w).length = w.length * swidth := tapeToBits_length swidth w

/-! ## 公理自检 -/

#print axioms symBits_length
#print axioms bitsToNat_symBits
#print axioms bitsToNat_symBits_of_lt
#print axioms tapeToBits_length
#print axioms takeBits_symBits_append
#print axioms decF_tapeToBits
#print axioms bitsToTape_tapeToBits
#print axioms bitsToTape_tapeToBits_sym
#print axioms carryBits_stateCount
#print axioms shiftCtrl_card_four
#print axioms step_go_data
#print axioms step_go_mark
#print axioms leftOf_content
#print axioms shift_run_gen
#print axioms shift_run_start
#print axioms carryBits_steps

end SymEncoding
end PvsNP
