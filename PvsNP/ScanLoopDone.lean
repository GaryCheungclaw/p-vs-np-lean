import PvsNP.EatBlank
import PvsNP.ScanLoopFull

/-!
# L7bq · `IsRoundExit` 作轮次接口：`round_step` 闭合 + 表循环 `scanLoopDone`

交接卡：`CARD_L7bq_循环收口.md`。前情：`e77aed9`（`EatBlank.lean`，`IsRoundExit` /
`TapeBlankEq`）、`81f3cfc` + `34c94a7`（两路出口）、`131ef70`（`scanLoop_round`）。

## 先答关键问题：`IsRoundExit` 不含计数

`IsRoundExit c` 只有三条：`c.state = haltS`、`c.head = some sep`、`trimFar c.left = []`。
**没有轮次计数器**。而且它含 `state = haltS`，`haltS` 是 `rewindNormTM.step` 的不动点
（`halt_fixed`），出口本身就是停机构型。

结论（诚实写清）：
* 「`IsRoundExit` 态再跑一轮仍是 `IsRoundExit`」是**真命题但退化**——停机态 `run n`
  恒等（`TM.run_of_halted`）。它闭合的是**出口归一机这一段的接口**，不是整轮组合机。
* 真正的「每轮 +1」计数**必须在外面记**：本文件把计数量显式作为参数留着
  （`round_step n` 的 `n`、`scanLoopDone` 的 `m`），不塞进判据。
  这就是卡上允许的第二条答法：「计数在外面记」。
* 想要判据自带计数，得把计数器并进 `NSt`（`Fin 3` → 带计数寄存器的状态类型）
  并重证 `roundFull_miss_*`——不在本卡范围，不做。

## 交付

1. `round_step` / `round_step_n` / `round_step_one`：出口归一机再跑任意步（外部计 `n`）
   仍是 `IsRoundExit`。
2. `scanLoopDone`：`m` 轮全不符 ⇒ 表机 reject（`Sum.inr 0`），总步数 `m*(N+1)`
   （每轮 `N+1`，按轮数在外部累加，`scanLoopDone_steps` 记账）。

判据：零 `sorry` / `admit` / 新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ScanLoopDone

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.ScanMatchV3 PvsNP.SeqTM
open PvsNP.RewindNormalize PvsNP.RoundFull

/-! ## 1. 轮次接口闭合：`IsRoundExit` 再跑一轮仍 `IsRoundExit` -/

/-- `IsRoundExit` ⇒ 归一机已停机（状态 `haltS`）。 -/
theorem halted_of_isRoundExit {c : Cfg NSt RG} (h : IsRoundExit c) :
    rewindNormTM.halted c := by
  rw [halted_iff]
  exact h.1

/-- **`round_step_n`**：`IsRoundExit` 态再跑 `n` 步仍是 `IsRoundExit`。
`n` 就是**外部记的轮次账**（判据本身不含计数，见文件头）。 -/
theorem round_step_n (c : Cfg NSt RG) (h : IsRoundExit c) (n : ℕ) :
    IsRoundExit (rewindNormTM.run n c) := by
  rw [TM.run_of_halted (M := rewindNormTM) (c := c) (halted_of_isRoundExit h) n]
  exact h

/-- **`round_step`**：跑「一轮」（这里取归一机 `n` 步，`n` 由调用方给）仍 `IsRoundExit`。 -/
theorem round_step (c : Cfg NSt RG) (h : IsRoundExit c) (n : ℕ) :
    IsRoundExit (rewindNormTM.run n c) :=
  round_step_n c h n

/-- 单步版：一轮退化成一步时同样闭合。 -/
theorem round_step_one (c : Cfg NSt RG) (h : IsRoundExit c) :
    IsRoundExit (rewindNormTM.step c) := by
  rw [halt_fixed c h.1]
  exact h

/-- 接口可复合：连着跑两段（各外部计 1）仍闭合。 -/
theorem round_step_twice (c : Cfg NSt RG) (h : IsRoundExit c) :
    IsRoundExit (rewindNormTM.run 1 (rewindNormTM.run 1 c)) :=
  round_step_n _ (round_step_n c h 1) 1

/-! ## 2. 表循环收口：`m` 轮全不符 ⇒ reject（步数外部累加） -/

/-- 表机 reject 谓词：停在 `Sum.inr 0`。 -/
def TableReject (k m : ℕ) (c : Cfg (ScanTableV3.Q k m) Gam) : Prop := c.state = Sum.inr 0

/-- **`scanLoopDone`**：`m` 轮全不符 ⇒ 表机 reject。
总步数 `m*(N+1)`：每轮 `N+1`，轮数 `m` 在**外部**累加（判据不带计数）。 -/
theorem scanLoopDone (k m : ℕ) (hm : 0 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * ScanTableV3.N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    TableReject k m
      ((ScanTableV3.scanTableV3 k m).run (m * (ScanTableV3.N k + 1))
        (⟨ScanTableV3.scanQ k m 0, l, a, r⟩ : Cfg (ScanTableV3.Q k m) Gam)) := by
  unfold TableReject
  exact ScanLoopFull.scanLoop_miss_all_state k m hm l a r hlen hgood

/-- 步数账：每轮 `N+1`，`m` 轮按轮累加 = `m*(N+1)`（外部计数与机器步数对齐）。 -/
theorem scanLoopDone_steps (k m : ℕ) :
    (List.replicate m (ScanTableV3.N k + 1)).sum = m * (ScanTableV3.N k + 1) := by
  simp

end ScanLoopDone
end PvsNP

/-! ## 公理体检 -/

#print axioms PvsNP.ScanLoopDone.round_step
#print axioms PvsNP.ScanLoopDone.round_step_n
#print axioms PvsNP.ScanLoopDone.scanLoopDone
#print axioms PvsNP.ScanLoopDone.scanLoopDone_steps
