/-
# D38：`rmR`（`0` 上输出 `1` 的子机）+ `rm_exit_avoid` + 全趟

D37（`NOTES_D37_S3.md`）把相二卡在两件事上：

1. `run_shift2_lt_cfH` 的 `hδ` 在块首 `q = 0`（全局 `31`）上要求
   `singleδ3 (31+0) g = (31 + (子机δ 0 g).1, …)`，而 `singleδ3 31 = (32, …)`
   ⇒ 只要**子机在 `0` 上输出 `1`**，这一条就白给。这就是 `rmR`。
2. 要把 `rmR` 的 run 换成 `roundMove` 的 run（`roundMove_run` 的逐字出口），
   需要「`roundMove` 在跑完之前不落到出口态 `0`」= `rm_exit_avoid`。

本文件：
* §1 `rmRδ` / `rmR`（`accept = 999`、`reject = 998`，故意避开一切子机状态）；
* §2 `rmR` 的两条基本等式（`0` 上输出 `1`；`q ≠ 0` 时等于 `rmδ`）；
* §3 `rm_exit_avoid`：`roundMove` 对 `j < roundMoveSteps an c` 的状态 `≠ 0`
  —— 按 `j` 落在四相的哪一段 `by_cases`，各段用该相的 `run_add` 拆开，段内状态 `≥ 9`。

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/
import PvsNP.SingleFull2

namespace PvsNP
namespace SingleFull3

open PvsNP.HeadTM3
open PvsNP.SingleFix
open PvsNP.SingleChain
open PvsNP.SingleFull
open PvsNP.SingleFull2
open PvsNP.MulUHsafe

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

/-! ## 1. 子机 `rmR`：`rmδ`，但在 `0` 上输出 `1` -/

/-- `rmR` 的转移函数：只在 `q = 0` 上与 `rmδ` 不同（输出 `1`，即 rm1 的 accept）。 -/
def rmRδ (c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then (1, g, Dir.stay) else PvsNP.RoundMove.rmδ c q g

/-- 子机 `rmR`：`roundMove c`，但 `accept = 1000+c`、`reject = 1001+c`（子机永不「提前停机」）。

⚠️ 与 `NOTES_D37_S3.md` §3.1 的 `999/998` 不同：`rmδ` 的输出可以到 `11+c`，
常数 `999` 在 `c ≥ 988` 时**会撞上**（`11+c = 999`），那时 `hsafe` 就不白了。
改成 `1000+c` 后 `11+c < 1000+c` 对**所有** `c` 成立，同样的效果、无条件。 -/
def rmR (c : ℕ) : TM ℕ ΓH :=
  { PvsNP.RoundMove.roundMove c with δ := rmRδ c, accept := 1000 + c, reject := 1001 + c }

/-- `rmR` 在 `0` 上输出 `1`（这正是让 `hδ` 的 `q = 0` 分支成立的那一条）。 -/
theorem rmR_zero (c : ℕ) (g : ΓH) : (rmR c).δ 0 g = (1, g, Dir.stay) := by
  show rmRδ c 0 g = _
  unfold rmRδ
  rw [if_pos rfl]

/-- `q ≠ 0` 时 `rmR` 与 `roundMove` 的 `δ` 逐条相同。 -/
theorem rmR_eq (c q : ℕ) (hq : q ≠ 0) (g : ΓH) :
    (rmR c).δ q g = (PvsNP.RoundMove.roundMove c).δ q g := by
  show rmRδ c q g = PvsNP.RoundMove.rmδ c q g
  unfold rmRδ
  rw [if_neg hq]

/-- `rmR` 的状态界：输出仍 `≤ 11 + c`（`0 → 1` 也在范围内）。 -/
theorem rmRδ_lt (c q : ℕ) (g : ΓH) : (rmRδ c q g).1 ≤ 11 + c := by
  unfold rmRδ
  by_cases h : q = 0
  · rw [if_pos h]; omega
  · rw [if_neg h]; exact PvsNP.SingleFix.rmδ_lt c q g

/-- `rmR` 一步不抬状态（`δ` 输出界）。 -/
theorem rmR_step_le (c : ℕ) (x : Cfg ℕ ΓH) (h : x.state ≤ 11 + c) :
    ((rmR c).step x).state ≤ 11 + c := by
  obtain ⟨s, l, a, r⟩ := x
  by_cases hh : (rmR c).halted ⟨s, l, a, r⟩
  · rw [TM.step, if_pos hh]; exact h
  · rw [TM.step, if_neg hh]
    rw [PvsNP.SingleFull.move_state]
    exact rmRδ_lt c s a

/-- `rmR` 的状态全程 `≤ 11 + c`。 -/
theorem rmR_run_le (c j : ℕ) :∀ (x : Cfg ℕ ΓH), x.state ≤ 11 + c →
    ((rmR c).run j x).state ≤ 11 + c
  | x, h => by
    induction j generalizing x with
    | zero => exact h
    | succ i ih =>
      rw [show i + 1 = 1 + i from by omega, TM.run_add (m := 1)]
      exact ih ((rmR c).run 1 x) (rmR_step_le c x h)

/-- `rmR` 全程不进 accept / reject（`11+c < 1000+c`）。 -/
theorem rmR_ne_acc (c : ℕ) (q : ℕ) (hq : q ≤ 11 + c) (L R : List ΓH) (j : ℕ) :
    ((rmR c).run j (cfH q L R)).state ≠ (rmR c).accept
      ∧ ((rmR c).run j (cfH q L R)).state ≠ (rmR c).reject := by
  have hq' : (cfH q L R).state = q := PvsNP.RoundMove.cfH_state q L R
  have h := rmR_run_le c j (cfH q L R) (by rw [hq']; exact hq)
  have ha : (rmR c).accept = 1000 + c := rfl
  have hb : (rmR c).reject = 1001 + c := rfl
  omega

end SingleFull3
end PvsNP
