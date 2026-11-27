import PvsNP.Seq
import PvsNP.ArithTM
import PvsNP.SkipDynTM
import PvsNP.Read3TM

/-!
# G5N：取项组装 `fetch3`（arith → skipDyn → read3 串成一条）

设计口径见 `NOTES_STEPMACHINE_DESIGN.md` 第二节第 2 小步。

## 三段各自的现成成品（本文件只做组装，不重证）

| 段 | 机器 | 主规格 | 步数闭式 |
|---|---|---|---|
| arith | `ArithTM.mulTM a` | `mulTM_spec` | `mulSteps a b = a*(b+1)` |
| skipDyn | `PvsNP.SkipDyn.skipDynTM` | `skipDynTM_run` | `2q+1+skipSteps (tbl.take q)` |
| read3 | `Read3TM.read3TM` | `read3TM_spec` | `(a+1)+(b+1)+(c+1)` |

## 组装口径（**重要：这里说清接口对齐的地方**）

* `skipDynTM` 的表项是**单块** `o^v z`（`SkipTM.segs`），而 `read3TM` 要读的项是
  **三块** `hw^a z hw^b z hw^c z`（`Read3TM.hwEntry`）。两种表项格式不同，所以
  「跳完 `q` 项、读头停在第 `q` 项首格」这条链路，只有取 `q = |tbl|`
  （跳完整张表、读头落到表区右邻的那段流）时才与 `read3TM` 的入口形态严格重合：
  那时 `segs (tbl.drop q) = []`，`read3TM` 的 `hwEntry` 就直接接在表区后面。
* 因此组装主定理 `fetch3_run` 的口径是：
  **跳过 `q` 项（`q` 可小于表长）** 的版本是 `fetch3_run_partial`；
  **跳完整表、紧接三块项** 的版本是 `fetch3_run`（主定理）。

## 与任务卡的差异（如实记录）

1. 任务卡写「`arithTM` 算 `idx = q*m+g`」。仓库里**没有** `arithTM`：`ArithTM.lean` 的成品是
   `mulTM a`（`a` 段 `o^b z` → 左带 `a*b` 格计数块，块间带 `hz` 分隔、前端带 `hz`）。
   它的输出左带是 `hz :: hw^b :: hz :: …`，**不是** `skipDynTM` 入口要的
   `hw^(q-1) ++ hctr :: L0`（无 `hctr` 左墙、块间有 `hz`）。所以 arith → skipDyn 这一段
   还缺一台「把乘积块摊平成 `hw^q` + 立 `hctr` 墙」的适配机（属后续 `patch` 前后的活）。
   本文件把 arith 段的成品以 `arith_stage` 原样复述（`mulTM_spec` 的直接特例），并**不假装**它已接上。
2. `skipDynTM` 与 `read3TM` 的状态类型都是 `ℕ`，但接受态不同（`0` vs `3`），
   所以这里用**逐段 `run` 串联**（后一段的输入格局 = 前一段的输出格局，字面同一张带），
   而不是 `TM.seq`：`seq` 会多花 1 步做交带（`seq_step_accept` 的 `Dir.stay`），
   串联口径的步数是**三段步数之和**，正合任务卡要求。为后续真机化，文件末尾仍给出
   `TM.seq` 版的机器定义 `fetch3TM`（含交带那 1 步）。

零 `sorry`、零 `admit`、零 `native_decide`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace Fetch3

open PvsNP.HeadTM3
open PvsNP.SkipDyn (hctr skipDynTM skipDynTM_run skipDynSteps)
open PvsNP.SkipTM (segs skipSteps)
open PvsNP.Read3TM (hwEntry out3)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 三段步数闭式 -/

/-- arith 段步数（现成闭式）。 -/
def arithSteps (a b : ℕ) : ℕ := PvsNP.ArithTM.mulSteps a b

theorem arithSteps_eq (a b : ℕ) : arithSteps a b = a * (b + 1) :=
  PvsNP.ArithTM.mulSteps_eq a b

/-- skipDyn 段步数（现成闭式，见 `PvsNP.SkipDyn.skipDynSteps`）。 -/
def skipDynSteps (q : ℕ) (tbl : List ℕ) : ℕ := 2 * q + 1 + skipSteps (tbl.take q)

theorem skipDynSteps_eq (q : ℕ) (tbl : List ℕ) (hqn : q ≤ tbl.length) :
    skipDynSteps q tbl = 3 * q + 1 + (tbl.take q).sum :=
  PvsNP.SkipDyn.skipDynSteps q tbl hqn

/-- read3 段步数（现成闭式）。 -/
def read3Steps (a b c : ℕ) : ℕ := (a + 1) + (b + 1) + (c + 1)

/-! ## 2. arith 段：成品复述（`mulTM_spec` 的直接特例，接口未对齐，见文件头） -/

/-- **arith 段成品**：`a` 段 `o^b z` → 左带 `a*b` 格计数块（`pile`），读头在 `rest` 首格。 -/
theorem arith_stage (a b : ℕ) (rest : List ΓH) :
    (PvsNP.ArithTM.mulTM a).run (arithSteps a b)
      (cfH (2 * a) [] (List.map inpB (PvsNP.CodeBits.encNats (List.replicate a b)) ++ rest))
      = cfH 0 (PvsNP.TabTM.pile (List.replicate a b) []) rest := by
  simpa [arithSteps] using PvsNP.ArithTM.mulTM_spec a b rest

/-- arith 段算出来的格数就是 `a*b`（`mulCount` 的直接引用）。 -/
theorem arith_stage_count (a b : ℕ) :
    PvsNP.ArithTM.nHw ((PvsNP.TabTM.pile (List.replicate a b) []).reverse) = a * b := by
  simpa [PvsNP.ArithTM.nHw] using PvsNP.ArithTM.mulCount a b

/-! ## 3. 两段串联（skipDyn → read3） -/

/-- **两段串联（跳 `q` 项，`q` 可小于表长）**：跳项后读头停在第 `q` 项首格。
这是 `skipDynTM` 单独的成品形态，作为主定理的前半段导出。 -/
theorem fetch3_run_partial (q : ℕ) (hq : 1 ≤ q) (tbl : List ℕ) (hqn : q ≤ tbl.length)
    (L0 rest : List ΓH) :
    PvsNP.SkipDyn.skipDynTM.run (skipDynSteps q tbl)
      ⟨1, List.replicate (q - 1) hw ++ (hctr :: L0), hw, segs tbl ++ rest⟩
      = cfH 0 ((segs (tbl.take q)).reverse ++ (List.replicate q hx ++ (hctr :: L0)))
          (segs (tbl.drop q) ++ rest) := by
  simpa only [skipDynSteps] using
    PvsNP.SkipDyn.skipDynTM_run q hq tbl hqn L0 rest

/-! ## 4. 组装主定理 -/

/-- **组装主定理 `fetch3_run`**：跳完整张表（`q = |tbl|`，`1 ≤ |tbl|`），读头正好落到
表区右邻的三块项 `hw^a z hw^b z hw^c z`，再由 `read3TM` 把三块 `hw` 逐格改写成 `o`。

* 输入带：`⟨1, hw^(n-1) ++ hctr :: L0, hw, segs tbl ++ hwEntry a b c ++ rest⟩`（`n = |tbl|`）
* 输出带：状态 `3`（`read3TM` 的停机态），左带
  `out3 a b c (segs tbl).reverse ++ hx^n ++ hctr :: L0`（即 `out3` 套在 skip 的停机左带上），
  读头停在 `rest` 首格（`rest = []` 时落在空白格）。
* 步数：`skipDynSteps n tbl + read3Steps a b c`（两段闭式之和）。 -/
theorem fetch3_run (tbl : List ℕ) (hpos : 1 ≤ tbl.length)
    (L0 rest : List ΓH) (a b c : ℕ) :
    Read3TM.read3TM.run (read3Steps a b c)
      (PvsNP.SkipDyn.skipDynTM.run (skipDynSteps tbl.length tbl)
        ⟨1, List.replicate (tbl.length - 1) hw ++ (hctr :: L0), hw,
          segs tbl ++ (hwEntry a b c ++ rest)⟩)
      = cfH 3 (out3 a b c
          ((segs tbl).reverse ++ (List.replicate tbl.length hx ++ (hctr :: L0)))) rest := by
  have hqn : tbl.length ≤ tbl.length := le_refl _
  rw [fetch3_run_partial tbl.length hpos tbl hqn L0 (hwEntry a b c ++ rest)]
  have hsegs : segs [] = ([] : List ΓH) := rfl
  rw [List.drop_length, List.take_length, hsegs, List.nil_append]
  rw [show read3Steps a b c = (a + 1) + (b + 1) + (c + 1) from rfl]
  rw [Read3TM.read3TM_spec]

/-- 主定理的**整条带子**版本（左→右）：`skip` 段一字没动的表项 + 改好的三块 `o` 项。 -/
theorem fetch3_tape (tbl : List ℕ) (hpos : 1 ≤ tbl.length)
    (L0 : List ΓH) (a b c : ℕ) (x : ΓH) (r : List ΓH) :
    tapeBits (Read3TM.read3TM.run (read3Steps a b c)
      (PvsNP.SkipDyn.skipDynTM.run (skipDynSteps tbl.length tbl)
        ⟨1, List.replicate (tbl.length - 1) hw ++ (hctr :: L0), hw,
          segs tbl ++ (hwEntry a b c ++ x :: r)⟩))
      = L0.reverse ++ hctr :: (List.replicate tbl.length hx ++
          (segs tbl ++ (Read3TM.entry a b c ++ x :: r))) := by
  rw [fetch3_run tbl hpos L0 (x :: r) a b c, tapeBits_cons]
  -- 左边 `out3` 拆开，与右边对齐
  simp [out3, Read3TM.entry, List.reverse_append, List.append_assoc]

/-! ## 5. `TM.seq` 版机器（含交带 1 步，供后续真机化） -/

/-- 三段复合机（`TM.seq` 口径）：`skipDyn ▸ read3`。
状态类型 `ℕ ⊕ ℕ`，交带多 1 步（`seq_step_accept`）。 -/
def fetch3TM : TM (ℕ ⊕ ℕ) ΓH := PvsNP.SkipDyn.skipDynTM.seq Read3TM.read3TM

theorem fetch3TM_blank : fetch3TM.blank = hz := rfl

/-- `seq` 版步数：两段之和 + 交带 1 步。 -/
theorem fetch3TM_steps_expr (q : ℕ) (tbl : List ℕ) (a b c : ℕ) :
    skipDynSteps q tbl + 1 + read3Steps a b c
      = (2 * q + 1 + skipSteps (tbl.take q)) + 1 + ((a + 1) + (b + 1) + (c + 1)) := rfl

/-! ## 6. `decide` 小实例 -/

/-- 最小实例：`tbl = [0]`（一项空表项）、`a = b = c = 0`（三块都是空块）。
`4 + 3 = 7` 步：跳项 4 步（`2*1+1+skipSteps [0] = 4`）后读头落 `[hz,hz,hz]`，
`read3` 再 3 步停机（`0` 块无需改写，只走段尾）。 -/
example : Read3TM.read3TM.run 3
    (PvsNP.SkipDyn.skipDynTM.run 4 ⟨1, [hctr], hw, [hz, hz, hz, hz]⟩)
    = cfH 3 [hz, hz, hz, hz, hx, hctr] [] := by
  decide

/-- 非空块实例：`tbl = [0]`、`a = 2, b = 0, c = 1`（第一、三块非空，`hw → o` 真改写）。
`4` 步跳项 + `(2+1)+1+(1+1) = 6` 步读出。 -/
example : Read3TM.read3TM.run 6
    (PvsNP.SkipDyn.skipDynTM.run 4
      ⟨1, [hctr], hw, [hz, hw, hw, hz, hz, hw, hz]⟩)
    = cfH 3 [hz, ho, hz, hz, ho, ho, hz, hx, hctr] [] := by
  decide

end Fetch3
end PvsNP

#print axioms PvsNP.Fetch3.arith_stage
#print axioms PvsNP.Fetch3.arith_stage_count
#print axioms PvsNP.Fetch3.fetch3_run_partial
#print axioms PvsNP.Fetch3.fetch3_run
#print axioms PvsNP.Fetch3.fetch3_tape
