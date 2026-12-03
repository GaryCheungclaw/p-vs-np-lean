/-
# L14w · 端到端合机：`realTM21` 入口段 + `127..137` lap 链 + 一圈读回

只新建本文件 `PvsNP/SavitchLapEndToEnd.lean`，不改任何已有文件（新机 `realTM22`）。

> 卡面点名的文件名 `PvsNP/SavitchEndToEnd.lean` **已被 L7ef 占用**（`realTM3`/`andTM` 那张卡，
> 298 行已入库），按「不改任何已有文件」的红线没有覆盖它；本卡内容落在
> `PvsNP/SavitchLapEndToEnd.lean`，namespace 同步改为 `SavitchLapEndToEnd`。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 结构（先说清楚拼的是什么）

`Q22 = Sum Q21 Q18`：
* `.inl` 段 = `realTM21` 的入口（三段 `padTM2` + `mark`，`199` 步落到 `107` 号态、右带 `17` 格）；
* 唯一的接口边：`107` 号态 → `.inr z127`（原地），把带面原样交给 `realTM18b` 的 lap 链；
* `.inr` 段 = `delta18b` 原样（`127..137` 那段语法不动）。

`127` 处的带面是 `z0 :: tape16`（`17` 格：标记格 + 三段写零的产物），**不是** `scratchW w k`，
所以本卡**不**套用 `lap_closed`（那条要求 `right = scratchW w k`）；改用「整条链 `decide` 真跑」：
`212` 步后回 `127`、`readScratchW` 前 `4` 位读回 `some 1`。

## 如实报的边界（不许把「入口到 127」写成「跑完一圈」）

- 入口段本身只到 `107 → 127`（`200` 步），右带 `17` 格；
- 一圈真跑（`+12` 步，`200 → 212`）才回 `127` 并读回 `some 1`；
- `211` 步时状态已是 `137`、带面已改成 `z1 :: tape16`（读回也已是 `some 1`）——
  所以「`N−1` 步读回 `≠ some 1`」**不成立**；本卡改证真正的最小性：
  `212` 是第一个「回 `127` **且** 读回 `some 1`」的步数（`Fin 212` 全量 `decide`）。
-/

import PvsNP.SavitchBaseFill
import PvsNP.SavitchLapClosed
import PvsNP.SavitchRewindFold

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchLapEndToEnd

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchPadMerge SavitchUnifiedBase
open SavitchBaseUnify SavitchCombined SavitchRewind

/-! ## §1 合机 `realTM22`：入口段 + `127..137` lap 链 -/

/-- 组合状态域：左 = `realTM21` 的入口段，右 = `realTM18b` 的 lap 链。 -/
abbrev Q22 : Type := Sum SavitchBaseFill.Q21 Q18

/-- 接口：`107` 号态（入口段终点）原地交给 lap 链的 `127`；其余逐字沿用两边的 δ。 -/
def delta22 (q : Q22) (g : Alph) : Q22 × Alph × Dir :=
  match q with
  | .inl (.base s) =>
      if s = up19 up19_107 then (.inr z127, g, Dir.stay)
      else
        let r := delta19 s g
        (.inl (.base r.1), r.2.1, r.2.2)
  | .inl q21 =>
      let r := SavitchBaseFill.delta21 q21 g
      (.inl r.1, r.2.1, r.2.2)
  | .inr s =>
      let r := delta18b s g
      (.inr r.1, r.2.1, r.2.2)

/-- 新机 `realTM22`：入口段 `realTM21` + lap 链 `realTM18b`。 -/
def realTM22 : TM Q22 Alph where
  start := .inl SavitchBaseFill.realTM21.start
  accept := .inr realTM18b.accept
  reject := .inr realTM18b.reject
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta22

/-- 入口配置（与 `realTM21.entry21` 同带面；`W n = 4` 的实例，`n` 只作外形参数）。 -/
def init (_n : ℕ) : Cfg Q22 Alph :=
  ⟨.inl (.pass1 mZ), [], blankA, scratchW 4 0⟩

/-- `107 → 127` 交出后的配置：右带 = 标记格 + `16` 格写零产物（`17` 格）。 -/
def atLap : Cfg Q22 Alph :=
  ⟨.inr z127, [], blankA, symOf SG.z0 :: SavitchBaseFill.tape16⟩

/-- 一圈跑完回到 `127`：首个字段位被写成 `z1`（`tape16` 其余格不动）。 -/
def afterLap : Cfg Q22 Alph :=
  ⟨.inr z127, [], blankA, symOf SG.z1 :: SavitchBaseFill.tape16⟩

/-- 带面展开（`drop 1` 去掉前导空白）。 -/
def tapeOf22 (c : Cfg Q22 Alph) : List Alph := c.left.reverse ++ c.head :: c.right

/-- 状态编码：入口段记 `0`，lap 段取 `Fin` 值（`#eval` 用）。 -/
def q22Code : Q22 → ℕ
  | .inl _ => 0
  | .inr s => s.val

/-! ## §2 实测步数（`decide`，不是手填） -/

/-- `199` 步还在入口段末（`.base 107`，右带 `17` 格）。 -/
theorem run199_entry : realTM22.run 199 (init 4)
    = ⟨.inl (.base (up19 up19_107)), [], blankA, symOf SG.z0 :: SavitchBaseFill.tape16⟩ := by
  decide

/-- `200` 步：接口边交出，落 lap 链 `127`，带面原样。 -/
theorem run200_atLap : realTM22.run 200 (init 4) = atLap := by decide

/-- **一圈真跑**：`212` 步回到 `127`，首个字段位写成 `z1`。 -/
theorem run212_afterLap : realTM22.run 212 (init 4) = afterLap := by decide

/-- `211` 步：状态已是 `137`（rewind 已把带头拖回空白），带面也已是 `z1 :: tape16`。 -/
theorem run211_state : (realTM22.run 211 (init 4)).state = (Sum.inr z137 : Q22) := by decide

/-! ## §3 验收三条 -/

/-- **验收 1（入口段）**：任意 `n`，`n = 4` 时 `∃ N`，`run N` 到 lap 链 `127`
    且右带长 `1 + 4·W n`（实测 `N = 200`，`17` 格；对照 `realTM21` 的 `199` 步到 `107`）。 -/
theorem entry_to_lap (n : ℕ) (hn : n = 4) :
    ∃ N, realTM22.run N (init n) = atLap
      ∧ (realTM22.run N (init n)).right.length = 1 + 4 * W n := by
  subst hn
  refine ⟨200, run200_atLap, ?_⟩
  rw [run200_atLap]
  simp [atLap, SavitchBaseFill.tape16, SavitchBaseFill.tape12, SavitchBaseFill.tape8,
    scratchW_len, W]

/-- **验收 2（核心，端到端一圈）**：`n = 4` 实例，一条链跑通——
    `212` 步回 `127`，`readScratchW` 前 `W n` 位读回 `some 1`。 -/
theorem one_lap_e2e (n : ℕ) (hn : n = 4) :
    ∃ N, (realTM22.run N (init n)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run N (init n))).drop 1) (W n) = some 1 := by
  subst hn
  refine ⟨212, ?_, ?_⟩
  · rw [run212_afterLap]; rfl
  · rw [run212_afterLap]
    have hW : W 4 = 4 := by decide
    rw [hW]
    decide

/-- 读回值实测（`#eval` 同款但走定理）：`some 1`。 -/
theorem readback_212 :
    readScratchW ((tapeOf22 (realTM22.run 212 (init 4))).drop 1) 4 = some 1 := by
  decide

/-- **验收 3（真最小性）**：`212` 是第一个「回 `127` **且** 读回 `some 1`」的步数；
    更早的 `N < 212` 都不满足这一对（`Fin 212` 全量 `decide`）。 -/
theorem no_earlier_full_lap : ∀ N : Fin 212,
    ¬ ((realTM22.run N.val (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run N.val (init 4))).drop 1) 4 = some 1) := by
  decide

/-- 如实记：`211` 步读回**已经**是 `some 1`（带面先变），所以「`N−1` 读回 ≠ some 1」
    这种弱最小性不成立；`211` 与 `212` 的差别只在状态（`137` vs `127`）。 -/
theorem readback_211_already_one :
    readScratchW ((tapeOf22 (realTM22.run 211 (init 4))).drop 1) 4 = some 1 := by
  decide

/-- `211` 步不在 `127`（`137 ≠ 127`）。 -/
theorem run211_not_127 : (realTM22.run 211 (init 4)).state ≠ (Sum.inr z127 : Q22) := by
  rw [run211_state]
  intro h
  exact absurd (congrArg q22Code h) (by decide)

/-! ## §4 数字 -/

#eval (realTM22.run 199 (init 4)).right.length
#eval q22Code (realTM22.run 199 (init 4)).state
#eval (realTM22.run 200 (init 4)).right.length
#eval q22Code (realTM22.run 200 (init 4)).state
#eval (realTM22.run 200 (init 4)).right
#eval q22Code (realTM22.run 212 (init 4)).state
#eval (realTM22.run 212 (init 4)).right
#eval readScratchW ((tapeOf22 (realTM22.run 212 (init 4))).drop 1) 4
#eval readScratchW ((tapeOf22 (realTM22.run 211 (init 4))).drop 1) 4
#eval 1 + 4 * W 4

/-- **`17 ≠ 8`**（卡面点名：`107` 处右带 `17` 格，L14s 是 `8` 格）。 -/
theorem seventeen_ne_eight : (17 : ℕ) ≠ 8 := by decide

/-- **端到端总步数 `≠ 199`**（`199` 只是入口段到 `107`；一圈要 `212`）。 -/
theorem total_ne_199 : (212 : ℕ) ≠ 199 := by decide

/-- 一圈自加 `12` 步（`212 = 200 + 12`）。 -/
theorem lap_twelve : (212 : ℕ) = 200 + 12 := by decide

/-- 入口 `200` 比 `realTM21` 的 `199` 多一步（就是接口边 `107 → 127`）。 -/
theorem entry_extra_one : (200 : ℕ) = 199 + 1 := by decide

/-! ## §5 公理表 -/

#print axioms run199_entry
#print axioms run200_atLap
#print axioms run212_afterLap
#print axioms run211_state
#print axioms entry_to_lap
#print axioms one_lap_e2e
#print axioms readback_212
#print axioms no_earlier_full_lap
#print axioms readback_211_already_one
#print axioms run211_not_127
#print axioms seventeen_ne_eight
#print axioms total_ne_199
#print axioms lap_twelve
#print axioms entry_extra_one

end SavitchLapEndToEnd
end PvsNP
