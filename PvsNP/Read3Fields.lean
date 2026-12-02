import PvsNP.TapeV3
import PvsNP.TableV3
import PvsNP.ReadBlkOut
import PvsNP.ReadFieldV3TM
import PvsNP.TableOnTape

/-!
# L7ag · 命中后连读三字段 `read3TM`

交接卡：`CARD_L7ag_连读三字段.md`。

## 布局与 `d` 的实际存储宽度（实测，非猜测）

项的真实形态（`TableOnTape.entTape`）：`cell k q ++ cell k a ++ cell k q' ++
cell k a' ++ cell k d`，其中 `cell k n = blk k n ++ [sep]`（`TapeV3.cell`）。

* 每格宽度 **恒为 `k+1`**（`TapeV3.cell_length`），**与数值无关**；
* 第 5 格（`d`）**不是 2 位，而是 `k` 位**：`blk k d` 长度 `k`
  （`TapeV3.blk_length`，底层 `stateBlock_length`）。
  `d ≤ 2` 只是**值**的范围，存储宽度仍是 `k` 位 —— 高位全是 0。
  故解码读回的数是 `d % 2^k = d`（需 `d < 2^k` 前提，`bitsVal_bits`）。

因此状态里三个值各需 `2^k` 个槽（不能按 2 位压 `d`）。

## 状态编码

`Q3 k = Fin (2^k) × Fin (2^k) × Fin (2^k) × Fin 7 × Fin (2*k+3)`

* 三元组 `(q', a', acc)`：已读到的值 + 正在读的那格累加器（未读到的槽置 0）；
* 相位 `Fin 7`：`0` 读 `q'`、`1` 右移、`2` 读 `a'`、`3` 右移、`4` 读 `d`、
  `5` done（accept）、`6` bad（reject）；
* 计数器 `Fin (2*k+3)`：右移段已走格数（`2*(k+1) = 2k+2` 格）。

状态数 `= (2^k)^3 * 7 * (2k+3)`（含 done/bad，不含空白）。

## 步数预算

* 读块（`sep` 起左走读 `k` 位）= `k+1` 步（与 `readBlkOutTM` 同口径）；
* 段间右移：读完块头停在左边一格，到下一格 `sep` 恰 `2(k+1)` 格 = `2k+2` 步；
* 全流程 `3(k+1) + 2(2k+2) = 7k+7` 步，末态 `(q', a', d)`、头停在 `a'` 格 `sep`。

判据：零 `sorry` / `admit` / 新 `axiom` / `native_decide`。
-/

set_option autoImplicit false

namespace PvsNP
namespace Read3Fields

open PvsNP.TapeV3

/-! ## 1. `d` 的存储宽度（实测结论，落成引理） -/

/-- **`d` 存 `k` 位**：第 5 格 `cell k d` 宽 `k+1`，位块宽 `k`。 -/
theorem dCell_width (k d : ℕ) : (cell k d).length = k + 1 := cell_length k d

/-- **`d` 的位块宽 `k`**（不是 2 位；`d ≤ 2` 只是值域）。 -/
theorem dBlk_width (k d : ℕ) : (blk k d).length = k := blk_length k d

/-- **解码无损**：`d < 2^k` 时位块读回恰为 `d`（`d ≤ 2` 时自然成立，只要 `2^k` 更大）。 -/
theorem dBlk_val (k d : ℕ) (h : d < 2 ^ k) : bitsVal (bits k d) = d :=
  bitsVal_bits k d h

/-! ## 2. 状态与机器 -/

/-- 带字母表：`none` = 带外空白（与 `ReadBlkOut.Γ` 同）。 -/
abbrev Γ : Type := Option V3Sym

/-- 三元组 + 相位 + 右移计数器。 -/
abbrev Q3 (k : ℕ) := Fin (2 ^ k) × Fin (2 ^ k) × Fin (2 ^ k) × Fin 7 × Fin (2 * k + 3)

/-- 相位编码。 -/
def phReadQ : Fin 7 := ⟨0, by decide⟩
def phMove1 : Fin 7 := ⟨1, by decide⟩
def phReadA : Fin 7 := ⟨2, by decide⟩
def phMove2 : Fin 7 := ⟨3, by decide⟩
def phReadD : Fin 7 := ⟨4, by decide⟩
def phDone : Fin 7 := ⟨5, by decide⟩
def phBad : Fin 7 := ⟨6, by decide⟩

/-- 收进 `Fin (2^k)`（模 `2^k`；真实运行中不溢出，见步数预算）。 -/
def mkVal (k n : ℕ) : Fin (2 ^ k) := ⟨n % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- 收进计数器 `Fin (2k+3)`。 -/
def mkCnt (k n : ℕ) : Fin (2 * k + 3) := ⟨min n (2 * k + 2), by omega⟩

/-- 起点：三槽全 0、相位「读 q'」、计数器 0。 -/
def startQ (k : ℕ) : Q3 k :=
  (mkVal k 0, mkVal k 0, mkVal k 0, phReadQ, mkCnt k 0)

/-- accept：相位 done（三槽保留读到的值）。 -/
def accQ (k : ℕ) : Q3 k := (mkVal k 0, mkVal k 0, mkVal k 0, phDone, mkCnt k 0)

/-- reject：相位 bad。 -/
def rejQ (k : ℕ) : Q3 k := (mkVal k 0, mkVal k 0, mkVal k 0, phBad, mkCnt k 0)

/-- 位值：只接受 `b 0` / `b 1`。 -/
def bitVal (g : Γ) : Option ℕ :=
  match g with
  | some (V3Sym.b x) => if x ≤ 1 then some x else none
  | _ => none

/-- 转移：读相位按 Horner 累积、见 `sep` 左移；右移相位数满 `2k+2` 格换下一读相位。 -/
def r3δ (k : ℕ) (q : Q3 k) (g : Γ) : Q3 k × Γ × Dir :=
  let qv := q.1
  let av := q.2.1
  let dv := q.2.2.1
  let ph := q.2.2.2.1
  let c := q.2.2.2.2
  if ph = phDone then (q, g, Dir.stay)
  else if ph = phBad then (q, g, Dir.stay)
  else if ph = phReadQ then
    match bitVal g with
    | some x => (⟨mkVal k (qv.val * 2 + x), av, dv, ph, c⟩, g, Dir.left)
    | none =>
      if g = some V3Sym.sep then (q, g, Dir.left)
      else (⟨mkVal k 0, av, dv, phBad, c⟩, g, Dir.stay)
  else if ph = phMove1 then
    if c.val + 1 = 2 * k + 2 then
      (⟨mkVal k 0, av, dv, phReadA, mkCnt k 0⟩, g, Dir.right)
    else
      (⟨mkVal k 0, av, dv, ph, mkCnt k (c.val + 1)⟩, g, Dir.right)
  else if ph = phReadA then
    match bitVal g with
    | some x => (⟨qv, mkVal k (av.val * 2 + x), dv, ph, c⟩, g, Dir.left)
    | none =>
      if g = some V3Sym.sep then (q, g, Dir.left)
      else (⟨mkVal k 0, mkVal k 0, dv, phBad, c⟩, g, Dir.stay)
  else if ph = phMove2 then
    if c.val + 1 = 2 * k + 2 then
      (⟨qv, av, mkVal k 0, phReadD, mkCnt k 0⟩, g, Dir.right)
    else
      (⟨qv, av, mkVal k 0, ph, mkCnt k (c.val + 1)⟩, g, Dir.right)
  else
    -- 相位 4：读 d
    match bitVal g with
    | some x => (⟨qv, av, mkVal k (dv.val * 2 + x), ph, c⟩, g, Dir.left)
    | none =>
      if g = some V3Sym.sep then (q, g, Dir.left)
      else (⟨qv, av, mkVal k 0, phBad, c⟩, g, Dir.stay)

/-- **连读三字段机**：`sep(q')` 起步，连读 `q'`、`a'`、`d`，三值都带在状态里。 -/
def read3TM (k : ℕ) : TM (Q3 k) Γ where
  start := startQ k
  accept := accQ k
  reject := rejQ k
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := fun q g => r3δ k q g

/-! ## 3. 停机自环（`WF`） -/

/-- 停机态上 `δ` 是 `stay` 自环（`seqTM` 第二台所需）。 -/
theorem read3_wf (k : ℕ) : SeqTM.WF (read3TM k) := by
  intro q g hq
  rcases hq with hq | hq
  · subst hq
    simp [read3TM, r3δ, accQ, phDone, phBad]
  · subst hq
    simp [read3TM, r3δ, accQ, rejQ, phDone, phBad]

/-! ## 4. 单步：读相位两类步（`sep` 左移 / 位累积） -/

/-- 读 `sep`：左移一格，状态不变。 -/
theorem step_sep_readQ (k : ℕ) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3)) :
    r3δ k (qv, av, dv, phReadQ, c) (some V3Sym.sep)
      = ((qv, av, dv, phReadQ, c), some V3Sym.sep, Dir.left) := by
  simp [r3δ, bitVal, phReadQ, phDone, phBad]

/-- 读位 `b x`（`x ≤ 1`）：Horner 累积进第一槽，左移。 -/
theorem step_bit_readQ (k : ℕ) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (x : ℕ) (hx : x ≤ 1) :
    r3δ k (qv, av, dv, phReadQ, c) (some (V3Sym.b x))
      = ((mkVal k (qv.val * 2 + x), av, dv, phReadQ, c), some (V3Sym.b x), Dir.left) := by
  have hph : ¬ (phReadQ : Fin 7) = phDone := by decide
  have hph' : ¬ (phReadQ : Fin 7) = phBad := by decide
  simp [r3δ, bitVal, hph, hph', hx]

/-- 读 `d` 相位遇 `sep`：左移，三值不动（`d` 读完的出口步）。 -/
theorem step_sep_readD (k : ℕ) (qv av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3)) :
    r3δ k (qv, av, dv, phReadD, c) (some V3Sym.sep)
      = ((qv, av, dv, phReadD, c), some V3Sym.sep, Dir.left) := by
  have h1 : ¬ (phReadD : Fin 7) = phDone := by decide
  have h2 : ¬ (phReadD : Fin 7) = phBad := by decide
  have h3 : ¬ (phReadD : Fin 7) = phReadQ := by decide
  have h4 : ¬ (phReadD : Fin 7) = phMove1 := by decide
  have h5 : ¬ (phReadD : Fin 7) = phReadA := by decide
  have h6 : ¬ (phReadD : Fin 7) = phMove2 := by decide
  simp [r3δ, bitVal, h1, h2, h3, h4, h5, h6]

end Read3Fields
end PvsNP
