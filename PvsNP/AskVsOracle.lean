import PvsNP.SpaceBound3
import PvsNP.AskLoopNDec
import PvsNP.AskDevice

/-!
# F10 · ask 设备 ↔ 现成 oracle 结构（`boundedOracle D`）的对照

## 0. 现成 oracle 的准确口径（读自 `PvsNP/SpaceBound3.lean`）

`boundedOracle`：

    boundedOracle (D : ℕ) (w : List Bool) : Bool :=
      match tagDecode w with
      | none          => false
      | some (i, x)   => if (spaceDeciderOf i).d ≤ D
                         then acceptsInSpace (spaceDeciderOf i).M x (x.length ^ D + D)
                         else false

它的口径（**接受什么、给出什么**）：

* **接受**：一个 `List Bool`，即一条**查询串** `w`（不是输入、不是机器、不是轮次）。
* **给出**：一个 `Bool`。
* **是函数、不是关系**：答案只由 `w` 决定 —— 同一条查询串在任何时刻、任何场合都得到同一答案，
  **没有历史、没有轮次、没有状态**（`List Bool → Bool` 是无状态的纯函数）。
* **`D` 的位置**：`D` 是**语言/定理里的固定参数**，对语言全称量化在**之前**，不是查询的一部分，
  也不随 `|x|` 变（所以答题空间是**固定次数**的多项式 `|w|^D + D`）。
* **按编号分派**：答案里的机器由 `i`（从查询串里解出来）决定 —— 也就是说
  **答案依赖查询整体**（`i` 和 `x` 都来自 `w`）。
* **定义本身不要求可计算性**：`boundedOracle` 只是 `List Bool → Bool`；它可以（也确实）由
  `spaceDeciderOf` 给出，但 `OracleP` 那一层对 `A : List Bool → Bool` 不设任何可计算性约束。

配套的相对化类（`PvsNP/Relativization.lean`）：

* `OracleP A = {L | ∃ k m (M : OTM (Fin k) (Fin m)) p, ODecidesInTime M A L (fun n => p.eval n)}`
  —— `A` 是**先给**的 oracle，机器 `∃` 在它之后；机器在任意串上问 `A`，拿到的就是 `A z`。
* 所以「一个 `SpaceDecider` 是 `A`-oracle 机」这件事，机器这一侧是 `OTM`（有问口），不是 `TM`。

## 1. 我们 F9 的 ask 设备的口径

`askLoopNDecider N k M ask S ans d : SpaceDecider`（`AskLoopNDec`）是**纯 `TM`**，不是 `OTM`：

* 它没有「问口」。每轮 `M` 跑到 `ask` 状态时，检测子机把左带清空、让子机 `S` 跑一段，
  然后 M 带着**一个固定的字母 `ans : Fin m`**（`h₂` 里 `∀ r', … ans …`）继续跑。
* 所以它诱导的「答案映射」是

      fun _ : List Bool => ans          -- 常数！每圈同一个符号、与查询无关

  而 `boundedOracle` 的答案映射 `fun w => boundedOracle D w` 是**随查询变**的。

设备侧接口规格 `AskDevice.SubAnswerSpec A D`：

    SubAnswerSpec A D  :=  ∃ s : SpaceDecider, ∀ z, acceptsInSpace s.M z (z.length ^ D + D) = A z

注意：这个规格的**形状**和 `boundedOracle` 的答问纪律是**同一个**（单台 decider、同一指数 `D`、
界 `|z|^D + D`）；差的是 `boundedOracle` 还要从查询里解出 `i` 再挑机器（`spaceDeciderOf i`），
这一步等价于「通用解释器」，仓库里**还没有**（`NOTES_COLLAPSE_FINAL.md` §2 Q2 第 3 条、
`notes_option3_boundedD.md` 都点了这条）。

## 2. 本文件证到什么（都不带 sorry / 新 axiom）

* `boundedOracle_not_constant`：`boundedOracle 1` **不是常数函数**
  —— 真证书（`start = accept` 的空转机）与假证书（`d = 2 > 1` 超界编号）各一个。
* `ask_answer_channel_is_const` / `ask_not_boundedOracle`：
  常数答案通道 `fun _ => b` **不等于** `boundedOracle 1`。
  ⇒ **对不上**：F9 设备的答案通道装不出 `boundedOracle D`。
* `subAnswerSpec_iff_shape`：`SubAnswerSpec` 与「单台 decider + 同指数 `D`」逐字同形
  —— 这是**接口**一级对得上的部分（真实内容就是定义本身）。
* `ask_needs_query_dependent`：把缺口写成一句命题：要对上，答案必须依赖查询；
  常数通道永远不行。

## 3. 没证到什么（诚实）

* `¬ SubAnswerSpec (boundedOracle D) D`：没证。要它得先有「解 tag + 挑 `spaceDeciderOf i` + 跑起来」
  的单台 decider（通用解释器）；仓库存量里没有，也**不是**常数通道能补的。
* `ask_is_boundedOracle`：**不存在**（本文件的 `ask_not_boundedOracle` 是它的否定方向）；
  真要做成，需要把「子机 `S` 写回的回答符号」接成 `M` 下一轮的读入 —— 即 F9 之后那一步自指接线。
-/

namespace PvsNP

namespace AskVsOracle

open PvsNP.AskLoopN (askLoopNDecider)

/-! ## 1. 常数答案通道 -/

/-- 常数 oracle：对所有查询答同一个 bit。 -/
def constOracle (b : Bool) : List Bool → Bool := fun _ => b

/-- 「`A` 是常数函数」。 -/
def Constant (A : List Bool → Bool) : Prop := ∃ b, ∀ w, A w = b

theorem constOracle_eq (b : Bool) (w : List Bool) : constOracle b w = b := rfl

/-! ## 2. 答案通道的接口形状与 `SubAnswerSpec` 逐字同形 -/

/-- `SubAnswerSpec` 就是「单台 decider、同指数 `D`、界 `|z|^D + D`」——与 `boundedOracle`
的答问纪律同一个形状。 -/
theorem subAnswerSpec_iff_shape {A : List Bool → Bool} {D : ℕ} :
    PvsNP.AskDevice.SubAnswerSpec A D ↔
      ∃ s : SpaceDecider, ∀ z : List Bool,
        acceptsInSpace s.M z (z.length ^ D + D) = A z :=
  Iff.rfl

/-! ## 3. 空间有界的停机机：界够就判真 -/

/-- 已停机、空间够 ⇒ `runInSpace` 原地不动。 -/
theorem runInSpace_of_halted {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (S t : ℕ) (c : Cfg Q Γ) (hs : c.space ≤ S) (hh : M.halted c) :
    M.runInSpace S t c = some c := by
  induction t with
  | zero => simp [TM.runInSpace, hs]
  | succ t ih => simp [TM.runInSpace, hs, hh]

/-- 起始即接受态、空间够 ⇒ `acceptsInSpace` 判真。 -/
theorem acceptsInSpace_of_start_accept {k m : ℕ} (M : TM (Fin k) (Fin m))
    (hsa : M.start = M.accept) (x : List Bool) (S : ℕ)
    (hs : (M.init x).space ≤ S) : acceptsInSpace M x S = true := by
  have hst : (M.init x).state = M.accept := by
    cases x with
    | nil => exact hsa
    | cons b bs => exact hsa
  have hhalt : M.halted (M.init x) := Or.inl hst
  unfold acceptsInSpace TM.acceptsInSpaceBound
  rw [runInSpace_of_halted M S (configCount k m S) (M.init x) hs hhalt]
  simp [hst]

/-! ## 4. 两个具体见证：`boundedOracle 1` 真、假各一处 -/

/-- `Fin 2` 常数接受机：起始就是接受态，δ 原地不动。 -/
def accIdle : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 0
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (0, a, Dir.stay)

theorem accIdle_init_space : (accIdle.init []).space ≤ 1 := by
  decide

/-- 编号 `spaceDeciderCode ⟨2,2,accIdle,0⟩` 上：`d = 0 ≤ 1`，`x = []`，界 `0^1+1 = 1` ⇒ 答 `true`。 -/
theorem boundedOracle_true_witness :
    boundedOracle 1 (tagEncode (spaceDeciderCode ⟨2, 2, accIdle, 0⟩) []) = true := by
  rw [boundedOracle_tag_iff]
  refine ⟨?_, ?_⟩
  · show (spaceDeciderOf (spaceDeciderCode ⟨2, 2, accIdle, 0⟩)).d ≤ 1
    rw [spaceDeciderOf_code]
    norm_num
  · show acceptsInSpace (spaceDeciderOf (spaceDeciderCode ⟨2, 2, accIdle, 0⟩)).M []
      ([].length ^ 1 + 1) = true
    rw [spaceDeciderOf_code]
    exact acceptsInSpace_of_start_accept accIdle rfl [] 1 accIdle_init_space

/-- 编号 `spaceDeciderCode ⟨2,2,accIdle,2⟩` 上：`d = 2 > 1` 超界 ⇒ 答 `false`。 -/
theorem boundedOracle_false_witness :
    boundedOracle 1 (tagEncode (spaceDeciderCode ⟨2, 2, accIdle, 2⟩) []) = false := by
  apply boundedOracle_high_d
  show 1 < (spaceDeciderOf (spaceDeciderCode ⟨2, 2, accIdle, 2⟩)).d
  rw [spaceDeciderOf_code]
  norm_num

/-! ## 5. 对不上：`boundedOracle 1` 不是常数函数 -/

theorem boundedOracle_not_constant : ¬ Constant (boundedOracle 1) := by
  rintro ⟨b, hb⟩
  have ht := hb (tagEncode (spaceDeciderCode ⟨2, 2, accIdle, 0⟩) [])
  have hf := hb (tagEncode (spaceDeciderCode ⟨2, 2, accIdle, 2⟩) [])
  rw [boundedOracle_true_witness] at ht
  rw [boundedOracle_false_witness] at hf
  exact Bool.false_ne_true (hf.trans ht.symm)

/-- **答案通道是常数**：F9 的 ask 设备每圈注入同一个符号 `ans`，诱导的 oracle 是 `constOracle b`。 -/
theorem ask_answer_channel_is_const (b : Bool) : constOracle b ≠ boundedOracle 1 := by
  intro h
  exact boundedOracle_not_constant ⟨b, fun w => by rw [← h]; exact constOracle_eq b w⟩

/-- **`ask_not_boundedOracle`**：任何常数答案通道都对不上 `boundedOracle 1`。 -/
theorem ask_not_boundedOracle (b : Bool) : constOracle b ≠ boundedOracle 1 :=
  ask_answer_channel_is_const b

/-- 缺口的一句话版本：要对上，答案必须**依赖查询**；常数通道永远不行。 -/
theorem ask_needs_query_dependent (_b : Bool) :
    ¬ ∃ A : List Bool → Bool, Constant A ∧ A = boundedOracle 1 := by
  rintro ⟨A, ⟨c, hc⟩, hA⟩
  have hconst : Constant (boundedOracle 1) := ⟨c, fun w => by rw [← hA]; exact hc w⟩
  exact boundedOracle_not_constant hconst

end AskVsOracle

end PvsNP

#print axioms PvsNP.AskVsOracle.runInSpace_of_halted
#print axioms PvsNP.AskVsOracle.acceptsInSpace_of_start_accept
#print axioms PvsNP.AskVsOracle.boundedOracle_true_witness
#print axioms PvsNP.AskVsOracle.boundedOracle_false_witness
#print axioms PvsNP.AskVsOracle.boundedOracle_not_constant
#print axioms PvsNP.AskVsOracle.ask_not_boundedOracle
#print axioms PvsNP.AskVsOracle.ask_needs_query_dependent
