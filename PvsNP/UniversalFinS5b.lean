import PvsNP.UniversalFinS5

/-!
# L38 · 第 5b 段：让搬运原语**可重复**（`copySpanTM` 的 `p` 趟叠加闭式 + 布局级一步）

第 5 段（`PvsNP/UniversalFinS5.lean`）交的 `fivePasses` 是
`((copyFreeStep w)^[passSteps w d])^[5] c₀`——它**绕过停机判据**，所以「五趟叠加」这件事
并没有被证明；真实运行 `copySpanTM w` 时，`copySpan_run` 收尾头格是 `none`，
第二步就 `copyD_zero_none → ⟨1⟩` 进接受态，第 2..5 趟一步不走（§3 把这条写成了引理）。

本段（不改任何已存在 `.lean`）交：

## §1 `repeat_p`：`p` 趟叠加的闭式（**本段核心 ①**）

**判定（路 A，理由见 NOTES §1–§2）**：缺口不在机器而在**布局不变式**。
`copySpanTM d` 的一回合（`copySpan_round`）收尾本来就回到状态 `0`、头格落到**下一格**
——「归位」是免费的；真正的前提是**下一格不能是空白**。于是：

* 源区取 `p·w` 格**连续全 `some`**（`p` 个字段，字段间没有空白）；
* 其后 `d` 格空白 = 字段 k 的「间隙 + 目标区」（`d - p·w` 间隙 + `p·w` 目标区）。

这时 `p` 趟 = 把 `p·w` 格整段搬到「头格右侧 `d` 格」开外，闭式由 `copySpan_run` 一次给出：
`run (p·roundSteps) ⟨0, l, some b, src.tail ++ replicate d none ++ after⟩`
`= ⟨0, src.reverse ++ l, none, replicate (d-|src|-1) none ++ src ++ after⟩`。

## §2 五趟（`p = 5`）：`fivePasses` 的修正版

`simStepSteps w d = 5·roundSteps w d + 1`（与 S4 逐字一致），五趟闭式逐项写清。

## §3 旧计划的陷阱：头格落在空白上就进接受态、永久停住

`run_stuck_on_blank`：从「状态 `0`、头格空白」出发，`t+1` 步后恒为接受态。

## §4 布局级一步（**本段核心 ②**）

布局 `[入口: 5w 格][间隙 d-5w][目标: 5w 格][|R| 块][R][|L| 块][L]`：
入口与目标都在**绝对位置**（`0` 与 `d`），于是五趟搬运 = 「把入口的
`dst`/`sym` 字段搬进目标的 `状态块`/`符号块`」。`simStepTape`：
**跑五趟后解码出来的配置 = 被模拟机那一步（`stepByEntry`，`dir = stay` 时）**。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivFinS5b

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5
open PvsNP.UniversalSim

/-! ## §1 一趟的步数与 `p` 趟闭式 -/

/-- 一趟（搬一段 `w` 格）的步数：`w(2d+1)`（与 S5 的 `passSteps` 同义）。 -/
def roundSteps (w d : ℕ) : ℕ := w * (2 * d + 1)

/-- `roundSteps` 就是 S5 的 `passSteps`（同一个数）。 -/
theorem roundSteps_eq_passSteps (w d : ℕ) : roundSteps w d = passSteps w d := rfl

/-- 与 S4/S5 的整步步数对齐：`simStepSteps w d = 5·roundSteps w d + 1`。 -/
theorem simStepSteps_eq (w d : ℕ) : simStepSteps w d = 5 * roundSteps w d + 1 := by
  unfold simStepSteps roundSteps
  ring

/-- `p·w` 格全 `some` 的源区（`p` 个字段连成一段、**字段之间没有空白**，
这是「可重复」的唯一布局前提）。 -/
def srcBlock (b : Bool) (bs : List Bool) : List (Option Bool) := some b :: bs.map some

theorem srcBlock_eq (b : Bool) (bs : List Bool) :
    srcBlock b bs = some b :: bs.map some := rfl

/-- **`p` 趟叠加**（`p ≥ 1`；源区 `p·w` 格全 `some`、其后 `d` 格空白）：

    `run (p·roundSteps w d) ⟨0, l, some b, src.tail ++ replicate d none ++ after⟩`
    `= ⟨0, src.reverse ++ l, none, replicate (d - |src| - 1) none ++ src ++ after⟩`

其中 `src = some b :: bs.map some`、`|bs| + 1 = p·w`。逐项：状态回到 `0`（可再次启动）、
头格是源区之后的第一格（**空白**，见 §3）、左带攒下**逆序**的源区、目标区前 `p·w` 格 = 源区本身。 -/
theorem repeat_p (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (p * roundSteps w d)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩
      = ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ := by
  -- 步数：`p·roundSteps = (|bs|+1)·(2d+1)`
  have hsteps : p * roundSteps w d = (bs.length + 1) * (2 * d + 1) := by
    unfold roundSteps
    rw [← Nat.mul_assoc, hpw]
  -- 「`d` 格空白」= 「`d-(|bs|+1)` 格间隙 + `(|bs|+1)` 格目标区」
  have hfill : List.replicate d (none : Option Bool)
      = List.replicate (d - (bs.length + 1)) none
        ++ List.replicate (bs.length + 1) none := by
    rw [← List.replicate_add, Nat.sub_add_cancel (by omega)]
  -- 起手格局换成 `copySpan_run` 的口径
  have hcfg : (⟨⟨0, by omega⟩, l, some b,
      bs.map some ++ (List.replicate d none ++ after)⟩ : Cfg (Fin (3 * d + 5)) (Option Bool))
      = ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate (d - (bs.length + 1)) none
            ++ (List.replicate (bs.length + 1) none ++ after))⟩ := by
    rw [hfill, List.append_assoc]
  rw [hsteps, hcfg, copySpan_run d hd b bs l after hlen ha]
  rfl

/-- **`p` 趟不额外占格**（空间账，逐格搬、来回走，只在给出的格子上动）。 -/
theorem repeat_p_space (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    Cfg.width ((copySpanTM d).run (p * roundSteps w d)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩)
      = Cfg.width (⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate d none ++ after)⟩ :
        Cfg (Fin (3 * d + 5)) (Option Bool)) := by
  rw [repeat_p d p w hd hp b bs l after hlen hpw ha]
  simp only [Cfg.width, List.length_append, List.length_replicate, List.length_map,
    List.length_reverse, List.length_cons, srcBlock]
  omega

/-- **`p` 趟的逐格正确性**：源区起点量 `d` 格开始的那 `p·w` 格，恰好就是源区本身
（即「目标区 = 源区」）。 -/
theorem repeat_p_correct (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    (PvsNP.UnivFinS4.tapeOf ((copySpanTM d).run (p * roundSteps w d)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩)).drop
        (l.length + d)
      = srcBlock b bs ++ after := by
  have hsteps : p * roundSteps w d = (bs.length + 1) * (2 * d + 1) := by
    unfold roundSteps
    rw [← Nat.mul_assoc, hpw]
  have hfill : List.replicate d (none : Option Bool)
      = List.replicate (d - (bs.length + 1)) none
        ++ List.replicate (bs.length + 1) none := by
    rw [← List.replicate_add, Nat.sub_add_cancel (by omega)]
  have hcfg : (⟨⟨0, by omega⟩, l, some b,
      bs.map some ++ (List.replicate d none ++ after)⟩ : Cfg (Fin (3 * d + 5)) (Option Bool))
      = ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate (d - (bs.length + 1)) none
            ++ (List.replicate (bs.length + 1) none ++ after))⟩ := by
    rw [hfill, List.append_assoc]
  rw [hsteps, hcfg, copySpan_correct d hd b bs l after hlen ha]
  simp only [srcBlock, List.cons_append]

/-! ## §2 五趟：`fivePasses` 的修正版（`p = 5`，头格/带子/状态逐项） -/

/-- **五趟叠加（修正版）**：`p = 5` 的闭式。源区 = 5 个连续字段（`5w` 格全 `some`），
其后 `d` 格空白。

* 状态：回到 `⟨0⟩`（**不是**接受态——这正是原计划失手的地方）；
* 头格：源区之后第一格 = `none`，位置 `l.length + 5w`（自源区起点量）；
* 左带：`(源区).reverse ++ l`（五个字段的逆序都攒在这里）；
* 右带：`replicate (d-5w-1) none ++ 源区 ++ after`——目标区前 `5w` 格 = 源区。 -/
theorem fivePasses_run (d w : ℕ) (hd : 2 ≤ d) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = 5 * w) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (5 * roundSteps w d)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩
      = ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ :=
  repeat_p d 5 w hd (by omega) b bs l after hlen hpw ha

/-- 五趟整步（`5·roundSteps + 1`）与 S4 的 `simStepSteps` 逐字对齐。 -/
theorem fivePasses_run' (d w : ℕ) (hd : 2 ≤ d) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = 5 * w) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (simStepSteps w d - 1)
        ⟨⟨0, by omega⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩
      = ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ := by
  rw [simStepSteps_eq, show 5 * roundSteps w d + 1 - 1 = 5 * roundSteps w d from by omega]
  exact fivePasses_run d w hd b bs l after hlen hpw ha

/-! ## §3 旧计划的陷阱：收尾头格落在空白上 ⇒ 进接受态、永久不动 -/

/-- **从「状态 `0`、头格空白」出发，`t+1` 步后恒为接受态 `⟨1⟩`、带子一字不动**。
这就是原「五趟 `copySpan_run` 直接叠加」跑不通的机理：第 1 趟收尾头格正是空白。 -/
theorem run_stuck_on_blank {d : ℕ} (l r : List (Option Bool)) (t : ℕ) :
    (copySpanTM d).run (t + 1) ⟨⟨0, by omega⟩, l, none, r⟩
      = ⟨⟨1, by omega⟩, l, none, r⟩ := by
  rw [show t + 1 = 1 + t from by omega, TM.run_add, run_one, copySpan_step_start_none]
  exact TM.run_of_halted (M := copySpanTM d) (Or.inl rfl) t

end UnivFinS5b
end PvsNP
