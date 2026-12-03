/-
A45 · 把 Savitch 机器跑一圈变成一张 DAG（路线 B：单圈 + `w` 参数化）

## 本卡做了什么（5 行）
1. **DAG 构造（复用 A40 的 106 门块，不从零搭门表）**：`savitchAsDag w` 有 `w` 层，
   第 `i` 层 = 两个 106 门块（`cellBlockGen`）：一块算进位 `c_{i+1} = c_i ∧ b_i`，
   一块算新位 `b'_i = c_i ⊕ b_i`。所以每层 `212 = 2·106` 门，第 `i` 层占门下标 `212i .. 212i+211`；
   进位读数 = 第 `212i+105` 门，位读数 = 第 `212i+211` 门。
   第 `0` 层的进位来自**输入变量 `w`**（+1 的那个 1，是规格的一部分，不是算出来的答案）。
2. **规模（`savitchAsDag_size`）**：门数 `= 212·w`（逐字公式），故 `≤ 212·w`，常数 `C = 212 = 2·106`。
3. **求值（`dagOut_spec`）**：任意 `w, k`、任意位 `i < w`，整图求值后第 `i` 层的位读数
   `= c_i ⊕ b_i`，其中 `c_0 = true`、`c_{i+1} = c_i ∧ b_i`、`b_i = k` 的第 `i` 位。
   这是逐格（逐门）的求值定理，不是「读一个数」。
4. **等于真跑（`lap_dag_correct`）**：`0 < w`、`k + 1 < 2^w - 1` 时，机器真跑 `lapCostW w k` 步后
   **状态码 `127`**、**块读数 `some (k+1)`**；同一 `k` 上 DAG 求值出的位向量解码恰为 `k+1`。
   ⚠️ 前提 `k + 1 < 2^w - 1` 是机器线 `lap_closed` 的**既有**前提（`w = 4` → `k ≤ 13`，`w = 5` → `k ≤ 29`），
   本卡不偷偷改成 `k < 2^w`。
   ⚠️ 对齐粒度：**位向量（逐位读数）/ 块读数（数值）+ 状态码**，不是机器单步的带面逐格（见文件末「断在哪」）。
5. **数字**：`#eval` 打 `w = 4, 5` 的 DAG 求值 vs 机器真跑读数（全 `true`）；
   `212 ≠ 106`；`(savitchAsDag 4).gates.length = 848 ≠ 424 = 106·4`。

## 断在哪（诚实边界）
逐格对齐（DAG 的每个门 = 机器某一时刻某一格）断在**「机器步语义 → 局部规则」**这一层：
机器线（`SavitchLapClosed` 等）给的是 `run (lapCostW w k)` 的整体闭式（入口/进位/归位/rewind 各段），
没有「单步 tape 局部更新 = 某个 3 输入布尔函数」的引理；`SavitchRealTM` 的 `δ` 是 18 状态表，
每步写什么由状态决定，不是 `cellDag` 那种一个 `f` 扫全带。所以本卡把对齐做在
**同一圈的算术内容**上：这一圈对块的唯一作用就是 `k ↦ k+1`（`scratchW_incr_split` 已证低位 `1` 的进位结构），
DAG 逐位算出 `k+1`，机器真跑后读数也是 `k+1`，两边在同一读数上合流。
（若要升级到逐格：需要的是一条「`realTM18b` 单步 = 某个 3 输入局部布尔函数」的引理；
`δ` 18 状态表里每步的写与移动都依赖状态码，先把这条抽出来才能接 `cellDag` 那套逐格模型。）

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

import PvsNP.SpaceTimeDagGenEval
import PvsNP.SavitchLapClosed
import PvsNP.SavitchParamWidth

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace PvsNP.SavitchDag

open PvsNP.DagModel
open PvsNP.SpaceTimeDagGen (cellBlockGen)
open PvsNP.SpaceTimeDagFull (rewireGate)
open PvsNP.GeneralLocalRule (anyRuleDag)
open PvsNP.SpaceTimeDagGenEval
  (blockOutGen blockOutGen_get105 blockOutGen_length fourBits src4B
   evalList_blockGen evalList_anyRuleDag anyRuleDag_srcB)

/-! ## §1 两条局部布尔规则（Savitch 一圈在块上的算术：进位 + 异或） -/

/-- 进位规则：`c_{i+1} = c_i ∧ b_i`。 -/
def fCarry : Bool → Bool → Bool → Bool → Bool := fun a b _ _ => a && b

/-- 位规则：`b'_i = c_i ⊕ b_i`。 -/
def fXor : Bool → Bool → Bool → Bool → Bool := fun a b _ _ => Bool.xor a b

/-- 第 `i` 层进位的来源：第 `0` 层的进位就是输入变量 `w`（+1 的那个 1），
    其余层是上一层进位块的 105 号门。 -/
def carrySrc (w i : ℕ) : Src :=
  if i = 0 then .var w else .gate (212 * (i - 1) + 105)

/-- 第 `i` 层 = 进位块（偏移 `212i`）+ 位块（偏移 `212i+106`），各 106 门（A40 的通用块）。 -/
def savLayer (w i : ℕ) : List DGate :=
  cellBlockGen fCarry (212 * i) (carrySrc w i) (.var i) (.var i) ++
  cellBlockGen fXor (212 * i + 106) (.var i) (carrySrc w i) (.var i)

/-- **验收 1：一圈的时空图 DAG**（`w` 层 × 2 块 × 106 门；块表全部来自 A40）。 -/
def savitchAsDag (w : ℕ) : Dag := ⟨(List.range w).flatMap (savLayer w)⟩

/-- 第 `i` 层的进位块。 -/
def carryBlock (w i : ℕ) : List DGate :=
  cellBlockGen fCarry (212 * i) (carrySrc w i) (.var i) (.var i)

/-- 第 `i` 层的位块。 -/
def bitBlock (w i : ℕ) : List DGate :=
  cellBlockGen fXor (212 * i + 106) (.var i) (carrySrc w i) (.var i)

theorem savLayer_eq (w i : ℕ) : savLayer w i = carryBlock w i ++ bitBlock w i := rfl

theorem carryBlock_length (w i : ℕ) : (carryBlock w i).length = 106 :=
  PvsNP.SpaceTimeDagGen.cellBlockGen_length fCarry _ _ _ _

theorem bitBlock_length (w i : ℕ) : (bitBlock w i).length = 106 :=
  PvsNP.SpaceTimeDagGen.cellBlockGen_length fXor _ _ _ _

theorem savLayer_length (w i : ℕ) : (savLayer w i).length = 212 := by
  rw [savLayer_eq, List.length_append, carryBlock_length, bitBlock_length]

/-! ## §2 规模：`212·w`（逐字），故 `≤ 212·w`（`C = 2·106`） -/

/-- **验收 2：门数 = `212·w`。** -/
theorem savitchAsDag_size (w : ℕ) : (savitchAsDag w).gates.length = 212 * w := by
  simp [savitchAsDag, List.length_flatMap, savLayer_length, List.sum_replicate,
    Nat.mul_comm]

/-- **验收 2（上界）：`≤ 212·w`**（常数 `C = 212 = 2·106`，每层两块）。 -/
theorem dag_size_bound (w : ℕ) : (savitchAsDag w).gates.length ≤ 212 * w :=
  le_of_eq (savitchAsDag_size w)

/-! ## §3 语义：`k` 的位向量、进位链、DAG 读数 -/

/-- `k` 的第 `i` 位（`0` = 最低位）。 -/
def bitIn (k i : ℕ) : Bool := decide ((k / 2 ^ i) % 2 = 1)

/-- 整图输入：`var i`（`i < w`）= `k` 的第 `i` 位；`var w` = 进位入口 `1`（+1 的那个 1）。 -/
def xOf (w k : ℕ) : ℕ → Bool := fun i => if i = w then true else bitIn k i

/-- 进位链（入口 `c` 为参数）：`c_0 = c`、`c_{i+1} = c_i ∧ b_i`。 -/
def carrySeqC (k : ℕ) (c : Bool) : ℕ → Bool
  | 0 => c
  | n + 1 => carrySeqC k c n && bitIn k n

/-- 第 `i` 位的新值：`c_i ⊕ b_i`。 -/
def outSeqC (k : ℕ) (c : Bool) (i : ℕ) : Bool := Bool.xor (carrySeqC k c i) (bitIn k i)

/-- 整图求值后第 `i` 层的位读数（位块 105 号门 = 下标 `212i+211`）。 -/
def dagOut (w k i : ℕ) : Option Bool :=
  (evalList (xOf w k) [] (savitchAsDag w).gates).bind (fun vs => vs[212 * i + 211]?)

/-! ## §4 单块求值（A40 的 106 门块，任意三个输入源） -/

/-- **单块求值**：任何三个合法输入源下，106 门块的输出 = `acc ++ blockOutGen f c0 c1 c2`。 -/
theorem blockEval (f : Bool → Bool → Bool → Bool → Bool) (x : ℕ → Bool)
    (off : ℕ) (s0 s1 s2 : Src) (c0 c1 c2 : Bool) (acc : List Bool)
    (hacc : acc.length = off)
    (h0 : ∀ mid, srcEval x (acc ++ mid) s0 = some c0)
    (h1 : ∀ mid, srcEval x (acc ++ mid) s1 = some c1)
    (h2 : ∀ mid, srcEval x (acc ++ mid) s2 = some c2) :
    evalList x acc (cellBlockGen f off s0 s1 s2) =
      some (acc ++ blockOutGen f c0 c1 c2) := by
  have h : evalList x acc ((anyRuleDag f).gates.map (rewireGate acc.length s0 s1 s2))
      = some (acc ++ blockOutGen f c0 c1 c2) := by
    simpa only [List.append_nil] using
      evalList_blockGen x s0 s1 s2 c0 c1 c2 (anyRuleDag f).gates (anyRuleDag_srcB f)
        acc ([] : List Bool) (blockOutGen f c0 c1 c2) h0 h1 h2
        (evalList_anyRuleDag f c0 c1 c2)
  cases hacc
  simpa only [cellBlockGen, List.append_nil] using h

/-- 从拼接后的求值结果里读块的第 `105` 号门（末门）= `f c0 c1 c2 c0`。 -/
theorem read_block (f : Bool → Bool → Bool → Bool → Bool) (acc : List Bool)
    (off : ℕ) (hacc : acc.length = off) (c0 c1 c2 : Bool) :
    (acc ++ blockOutGen f c0 c1 c2)[off + 105]? = some (f c0 c1 c2 c0) := by
  rw [List.getElem?_append_right (by omega), hacc, Nat.add_sub_cancel_left,
    blockOutGen_get105]

/-- 从拼接后的求值结果里读块内偏移 `m < 106` 的门。 -/
theorem read_block_at (f : Bool → Bool → Bool → Bool → Bool) (acc : List Bool)
    (off : ℕ) (hacc : acc.length = off) (c0 c1 c2 : Bool) (m : ℕ) (hm : m < 106) :
    (acc ++ blockOutGen f c0 c1 c2)[off + m]? = (blockOutGen f c0 c1 c2)[m]? := by
  rw [List.getElem?_append_right (by omega), hacc, Nat.add_sub_cancel_left]

/-- `acc ++ mid` 下标 `< acc.length` 处的读数只看 `acc`。 -/
theorem srcEval_gate_of_lt (x : ℕ → Bool) (acc mid : List Bool) (j : ℕ)
    (hj : j < acc.length) : srcEval x (acc ++ mid) (.gate j) = acc[j]? := by
  simp only [srcEval]
  rw [List.getElem?_append_left hj]

/-- 输入变量求值 = `x i`。 -/
theorem srcEval_var (x : ℕ → Bool) (acc mid : List Bool) (i : ℕ) :
    srcEval x (acc ++ mid) (.var i) = some (x i) := rfl

/-! ## §5 单层求值 -/

theorem xOf_self (w k : ℕ) : xOf w k w = true := by simp [xOf]

theorem xOf_ne (w k i : ℕ) (hi : i ≠ w) : xOf w k i = bitIn k i := by
  simp [xOf, hi]

/-- **单层求值**：第 `n` 层（进位块 + 位块）跑完，得到两块的输出表。 -/
theorem savLayer_eval (w k n : ℕ) (acc : List Bool) (hacc : acc.length = 212 * n)
    (hcarry : ∀ mid, srcEval (xOf w k) (acc ++ mid) (carrySrc w n)
      = some (carrySeqC k true n))
    (hbit : ∀ mid, srcEval (xOf w k) (acc ++ mid) (.var n) = some (bitIn k n)) :
    evalList (xOf w k) acc (savLayer w n) =
      some (acc ++ blockOutGen fCarry (carrySeqC k true n) (bitIn k n) (bitIn k n)
        ++ blockOutGen fXor (bitIn k n) (carrySeqC k true n) (bitIn k n)) := by
  have h1 := blockEval fCarry (xOf w k) (212 * n) (carrySrc w n) (.var n) (.var n)
    (carrySeqC k true n) (bitIn k n) (bitIn k n) acc hacc hcarry hbit hbit
  set X := blockOutGen fCarry (carrySeqC k true n) (bitIn k n) (bitIn k n) with hX
  have hacc1 : (acc ++ X).length = 212 * n + 106 := by
    rw [List.length_append, hacc, hX, blockOutGen_length]
  have hcarry' : ∀ mid, srcEval (xOf w k) ((acc ++ X) ++ mid) (carrySrc w n)
      = some (carrySeqC k true n) := by
    intro mid; rw [List.append_assoc]; exact hcarry (X ++ mid)
  have hbit' : ∀ mid, srcEval (xOf w k) ((acc ++ X) ++ mid) (.var n) = some (bitIn k n) := by
    intro mid; rw [List.append_assoc]; exact hbit (X ++ mid)
  have h2 := blockEval fXor (xOf w k) (212 * n + 106) (.var n) (carrySrc w n) (.var n)
    (bitIn k n) (carrySeqC k true n) (bitIn k n) (acc ++ X) hacc1 hbit' hcarry' hbit'
  rw [savLayer_eq, carryBlock, bitBlock, evalList_append, h1, opt_some_bind, h2]

/-! ## §6 前缀求值（`n` 层跑完的逐层读数） -/

/-- **前缀求值（核心结构归纳）**：跑完前 `n` 层（`n ≤ w`）后，
    第 `j` 层（`j < n`）的进位读数 = `c_{j+1}`、位读数 = `b'_j`。 -/
theorem layers_eval (w k : ℕ) : ∀ n, n ≤ w →
    ∃ vs : List Bool,
      evalList (xOf w k) [] ((List.range n).flatMap (savLayer w)) = some vs ∧
      vs.length = 212 * n ∧
      (∀ j, j < n → vs[212 * j + 105]? = some (carrySeqC k true (j + 1))) ∧
      (∀ j, j < n → vs[212 * j + 211]? = some (outSeqC k true j)) := by
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨[], by rfl, by simp, ?_, ?_⟩
      · intro j hj; omega
      · intro j hj; omega
  | succ n ih =>
      intro hn
      have hnw : n < w := by omega
      obtain ⟨vs, hvs, hlen, hcarry, hbit⟩ := ih (by omega)
      refine ⟨vs ++ blockOutGen fCarry (carrySeqC k true n) (bitIn k n) (bitIn k n)
                ++ blockOutGen fXor (bitIn k n) (carrySeqC k true n) (bitIn k n), ?_, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, evalList_append, hvs, opt_some_bind]
        exact savLayer_eval w k n vs hlen
          (fun mid => by
            rw [carrySrc]
            by_cases h0 : n = 0
            · simp only [h0, ite_true]
              rw [srcEval_var, xOf_self]
              rfl
            · simp only [h0, ite_false]
              rw [srcEval_gate_of_lt]
              · rw [hcarry (n - 1) (by omega)]
                have : n - 1 + 1 = n := by omega
                rw [this]
              · rw [hlen]; omega)
          (fun mid => by
            rw [srcEval_var, xOf_ne w k n (by omega)])
      · rw [List.length_append, List.length_append, hlen, blockOutGen_length,
          blockOutGen_length]
        omega
      · intro j hj
        by_cases hjn : j < n
        · rw [List.append_assoc, List.getElem?_append_left (by rw [hlen]; omega),
            hcarry j hjn]
        · have hje : j = n := by omega
          subst hje
          rw [List.append_assoc, List.getElem?_append_right (by rw [hlen]; omega), hlen]
          have hsub : 212 * j + 105 - 212 * j = 105 := by omega
          rw [hsub, List.getElem?_append_left (by rw [blockOutGen_length]; omega),
            blockOutGen_get105]
          rfl
      · intro j hj
        by_cases hjn : j < n
        · rw [List.append_assoc, List.getElem?_append_left (by rw [hlen]; omega),
            hbit j hjn]
        · have hje : j = n := by omega
          subst hje
          rw [List.append_assoc, List.getElem?_append_right (by rw [hlen]; omega), hlen]
          have hsub : 212 * j + 211 - 212 * j = 211 := by omega
          rw [hsub, List.getElem?_append_right (by rw [blockOutGen_length]; omega)]
          have hsub2 : 211 - 106 = 105 := by norm_num
          rw [blockOutGen_length, hsub2, blockOutGen_get105]
          simp only [fXor, outSeqC, Bool.xor_comm]

/-! ## §7 位向量的算术：`savBits` 与进位链 -/

/-- `k` 的 `w` 位低位（下标 `0` = 最低位）。 -/
def savBits (w k : ℕ) : List Bool := (List.range w).map (bitIn k)

theorem bitIn_succ (k i : ℕ) : bitIn k (i + 1) = bitIn (k / 2) i := by
  unfold bitIn
  rw [pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem savBits_succ (w k : ℕ) :
    savBits (w + 1) k = bitIn k 0 :: savBits w (k / 2) := by
  unfold savBits
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  rw [show (bitIn k ∘ Nat.succ) = bitIn (k / 2) from
    funext (fun i => bitIn_succ k i)]

theorem carrySeqC_shift (k : ℕ) (c : Bool) (i : ℕ) :
    carrySeqC k c (i + 1) = carrySeqC (k / 2) (c && bitIn k 0) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      conv_lhs => rw [carrySeqC]
      rw [ih, bitIn_succ]
      rfl

theorem outSeqC_succ (k : ℕ) (c : Bool) (i : ℕ) :
    outSeqC k c (i + 1) = outSeqC (k / 2) (c && bitIn k 0) i := by
  unfold outSeqC
  rw [carrySeqC_shift, bitIn_succ]

/-- 「跑一遍进位链」：`goBits c bs` 从低位往高位逐个异或 + 传进位。 -/
def goBits : Bool → List Bool → List Bool
  | _, [] => []
  | c, b :: bs => Bool.xor c b :: goBits (c && b) bs

theorem goBits_false : ∀ bs : List Bool, goBits false bs = bs
  | [] => rfl
  | b :: bs => by simp [goBits, goBits_false bs]

/-- **逐位求值 = `goBits`**：DAG 每一层的位读数拼起来，就是从低到高跑进位链。 -/
theorem map_outSeqC_go (w : ℕ) : ∀ (k : ℕ) (c : Bool),
    (List.range w).map (outSeqC k c) = goBits c (savBits w k) := by
  induction w with
  | zero => intro k c; rfl
  | succ w ih =>
      intro k c
      rw [savBits_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [goBits]
      congr 1
      rw [show (outSeqC k c ∘ Nat.succ) = (outSeqC (k / 2) (c && bitIn k 0)) from
        funext (fun i => outSeqC_succ k c i)]
      rw [ih (k / 2) (c && bitIn k 0)]

/-! ## §8 进位链算得对：`goBits true (bits k) = bits (k+1)` -/

theorem bitIn_zero (k : ℕ) : bitIn k 0 = decide (k % 2 = 1) := by
  unfold bitIn
  norm_num

/-- **核心算术（真归纳，任意 `w`）**：`k+1 < 2^w` 时，从低位跑一遍进位链得到 `k+1` 的位。 -/
theorem goBits_savBits_succ : ∀ (w k : ℕ), k + 1 < 2 ^ w →
    goBits true (savBits w k) = savBits w (k + 1) := by
  intro w
  induction w with
  | zero =>
      intro k hk
      simp at hk
  | succ w ih =>
      intro k hk
      rw [savBits_succ (k := k), savBits_succ (k := k + 1)]
      have hstep : (k + 1) / 2 < 2 ^ w := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : (0 : ℕ) < 2)]
        rw [pow_succ] at hk
        omega
      by_cases hpar : k % 2 = 1
      · have hb : bitIn k 0 = true := by simp [bitIn_zero, hpar]
        have hb' : bitIn (k + 1) 0 = false := by
          simp [bitIn_zero, show (k + 1) % 2 = 0 by omega]
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        rw [hb, hb', hdiv]
        simp only [goBits, Bool.true_and, Bool.xor_true, Bool.not_true]
        rw [ih (k / 2) (by omega)]
      · have hpar0 : k % 2 = 0 := by omega
        have hb : bitIn k 0 = false := by simp [bitIn_zero, hpar0]
        have hb' : bitIn (k + 1) 0 = true := by
          simp [bitIn_zero, show (k + 1) % 2 = 1 by omega]
        have hdiv : (k + 1) / 2 = k / 2 := by omega
        rw [hb, hb', hdiv]
        simp only [goBits, Bool.true_and, Bool.xor_false, goBits_false]

/-! ## §9 读数：位向量 → 数值，与机器读数合流 -/

/-- 位向量（低位在前）解码成自然数。 -/
def valOf : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * valOf bs

theorem valOf_savBits : ∀ (w k : ℕ), k < 2 ^ w → valOf (savBits w k) = k := by
  intro w
  induction w with
  | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
  | succ w ih =>
      intro k hk
      rw [savBits_succ]
      have hlt : k / 2 < 2 ^ w := by
        rw [pow_succ] at hk
        rw [Nat.div_lt_iff_lt_mul (by norm_num : (0 : ℕ) < 2)]
        omega
      show (if bitIn k 0 then 1 else 0) + 2 * valOf (savBits w (k / 2)) = k
      rw [ih (k / 2) hlt]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have hb : bitIn k 0 = false := by simp [bitIn_zero, h]
        rw [hb]
        have hk2 : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
        simp; omega
      · have hb : bitIn k 0 = true := by simp [bitIn_zero, h]
        rw [hb]
        have hk2 : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
        simp; omega

/-! ## §10 收口：DAG 求值 = 机器真跑（读数粒度） -/

/-- DAG 逐层求值 = 进位链的结果。 -/
theorem dagOut_spec (w k i : ℕ) (hi : i < w) : dagOut w k i = some (outSeqC k true i) := by
  obtain ⟨vs, hvs, -, -, hbit⟩ := layers_eval w k w (le_refl w)
  unfold dagOut
  change (evalList (xOf w k) [] ((List.range w).flatMap (savLayer w))).bind
      (fun vs => vs[212 * i + 211]?) = some (outSeqC k true i)
  rw [hvs, opt_some_bind]
  exact hbit i hi

/-- **验收 3：DAG 算出的位向量 = `k+1` 的位向量**（`k+1 < 2^w`）。 -/
theorem dag_bits_eq (w k : ℕ) (hk : k + 1 < 2 ^ w) :
    (List.range w).map (fun i => outSeqC k true i) = savBits w (k + 1) := by
  rw [map_outSeqC_go, goBits_savBits_succ w k hk]

/-- **验收 4：DAG 求值读出的数值 = `k+1`**。 -/
theorem dag_val_eq (w k : ℕ) (hk : k + 1 < 2 ^ w) :
    valOf ((List.range w).map (fun i => outSeqC k true i)) = k + 1 := by
  rw [dag_bits_eq w k hk]
  exact valOf_savBits w (k + 1) hk

/-! ## §11 机器侧：同一圈的块读数（`lap_closed` + `startKw_read`） -/

/-- 圈起点/任意配置的块读数：带面去前导空白、按宽 `w` 解码。 -/
def blkW (w : ℕ) (c : PvsNP.Cfg PvsNP.SavitchCombined.Q18 PvsNP.SavitchRealTM.Alph) : Option ℕ :=
  PvsNP.SavitchScratchW.readScratchW ((PvsNP.SavitchCombined.tapeOf c).drop 1) w

/-- 任意 `w` 的输入位向量（`w` 位）。 -/
def outBits (w k : ℕ) : List (Option Bool) := (List.range w).map (dagOut w k)

/-- **验收 4（核心）：DAG 求值 = 机器真跑（同一圈）**。
    `0 < w`、`k + 1 < 2^w - 1` 时：机器跑 `lapCostW w k` 步回到状态 `127`、块读回 `some (k+1)`；
    同一 `k` 上 DAG 求值出的 `w` 位向量解码也是 `k+1`。 -/
theorem lap_dag_correct (w k : ℕ) (hw : 0 < w) (hk : k + 1 < 2 ^ w - 1) :
    (PvsNP.SavitchRewind.realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW w k)
        (PvsNP.SavitchParamWidth.startKw w k)).state = PvsNP.SavitchCombined.z127
      ∧ blkW w (PvsNP.SavitchRewind.realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW w k)
          (PvsNP.SavitchParamWidth.startKw w k)) = some (k + 1)
      ∧ valOf ((List.range w).map (fun i => outSeqC k true i)) = k + 1 := by
  have hk' : k + 1 < 2 ^ w := by
    have hp : 1 ≤ (2 : ℕ) ^ w := Nat.one_le_two_pow
    omega
  have hrun : PvsNP.SavitchRewind.realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW w k)
      (PvsNP.SavitchParamWidth.startKw w k) = PvsNP.SavitchParamWidth.startKw w (k + 1) :=
    PvsNP.SavitchLapClosed.lap_closed w k hk
  refine ⟨?_, ?_, dag_val_eq w k hk'⟩
  · rw [hrun]; rfl
  · unfold blkW
    rw [hrun]
    exact PvsNP.SavitchParamWidth.startKw_read w (k + 1) hk'

/-- **验收 4（逐位）：DAG 逐位读数 = `k+1` 的位**（`k+1 < 2^w`）。 -/
theorem dag_out_eq_bits (w k : ℕ) (hk : k + 1 < 2 ^ w) :
    outBits w k = (savBits w (k + 1)).map some := by
  unfold outBits
  rw [← dag_bits_eq w k hk, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact dagOut_spec w k i (List.mem_range.mp hi)

/-! ## §12 数字 -/

-- 规模：每层 212 门（= 2 × 106），`w = 4, 5` → 848 / 1060
#eval [(savitchAsDag 4).gates.length, (savitchAsDag 5).gates.length]
#eval [212 * 4, 212 * 5]

-- DAG 求值（真跑 `evalList`，848 门）vs `6` 的位（低位在前）：w = 4, k = 5，全 true
#eval outBits 4 5
#eval (savBits 4 6).map some
#eval decide (outBits 4 5 = (savBits 4 6).map some)

-- w = 5, k = 5
#eval outBits 5 5
#eval (savBits 5 6).map some
#eval decide (outBits 5 5 = (savBits 5 6).map some)

-- 机器真跑：w = 4 / 5、k = 5，一圈后的块读数都是 some 6
#eval blkW 4 (PvsNP.SavitchRewind.realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 4 5)
  (PvsNP.SavitchParamWidth.startKw 4 5))
#eval blkW 5 (PvsNP.SavitchRewind.realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 5 5)
  (PvsNP.SavitchParamWidth.startKw 5 5))

-- 两边数值合流（w = 4, 5）：DAG 解码 = 机器读数 = 6
#eval [decide (valOf ((List.range 4).map (fun i => outSeqC 5 true i)) = 6),
       decide (valOf ((List.range 5).map (fun i => outSeqC 5 true i)) = 6)]

/-- 每层 212 门 ≠ 单块 106 门。 -/
theorem twoOneTwo_ne_oneTwoSix : (212 : ℕ) ≠ 106 := by decide

/-- `w = 4` 的门数 `848 ≠ 424 = 106·4`（不是每层一个块）。 -/
theorem size_four_ne : (848 : ℕ) ≠ 106 * 4 := by norm_num

theorem size_four : (savitchAsDag 4).gates.length = 848 := by
  rw [savitchAsDag_size]

theorem size_five : (savitchAsDag 5).gates.length = 1060 := by
  rw [savitchAsDag_size]

end PvsNP.SavitchDag

#print axioms PvsNP.SavitchDag.savitchAsDag_size
#print axioms PvsNP.SavitchDag.blockEval
#print axioms PvsNP.SavitchDag.layers_eval
#print axioms PvsNP.SavitchDag.dagOut_spec
#print axioms PvsNP.SavitchDag.goBits_savBits_succ
#print axioms PvsNP.SavitchDag.dag_bits_eq
#print axioms PvsNP.SavitchDag.dag_val_eq
#print axioms PvsNP.SavitchDag.lap_dag_correct
