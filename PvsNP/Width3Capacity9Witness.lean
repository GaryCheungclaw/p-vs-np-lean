/-
  PvsNP/Width3Capacity9Witness.lean — §PPPP1 宽 3 容量（n = 9）可达 = 64

  显式见证：12 条宽 3 clause（= 12 个 codim-3 子立方之补），模型恰为 64 个点，
  且全为奇重量；同时 12 个面覆盖全部 256 个偶点（并被 192 个奇点命中）。
  于是 n=9 的宽 3 容量 ≥ 64（鸽笼上界 n=9 ⇒ 96，区间 [64,96] 未闭合）。

  构造来源（诚实记账）：机器搜索 `/tmp/w3search.py 9 200 150`（局部搜索/多次重启）。
  本文件**只证明 ≥ 64**，不声称最优性。

  数据复核（Python，独立于 Lean）：12 面并集 448 = 256 偶 + 192 奇；
  余集 64 点全为奇重量。数据文件 /tmp/pnp3/w9.json。

  编码与 Width3Capacity8Witness 一致：点 = Nat < 512（第 i 位 = 坐标 i）；
  clause = Finset (Nat × Bool)，字面量 (i, b) 为真 ⇔ bit i = (if b then 1 else 0)。
  一般 n 的 `bitN / weightN / OddSetN` 直接用 EvenCovered 里的定义，不另起口径。
-/
import PvsNP.EvenCovered
import Mathlib.Tactic

namespace PvsNP.Width3Capacity9

open PvsNP.EvenCovered

set_option maxRecDepth 10000

/-! ## 1 编码（本地 Sat / models；位与重量用 EvenCovered 的 bitN / weightN） -/

def LitSat (l : Nat × Bool) (x : Nat) : Prop := bitN x l.1 = (if l.2 then 1 else 0)

def SatLit (C : Finset (Nat × Bool)) (x : Nat) : Prop := ∃ l ∈ C, LitSat l x

def Sat (F : Finset (Finset (Nat × Bool))) (x : Nat) : Prop := ∀ C ∈ F, SatLit C x

instance decLitSat (l : Nat × Bool) (x : Nat) : Decidable (LitSat l x) :=
  inferInstanceAs (Decidable (bitN x l.1 = (if l.2 then 1 else 0)))

instance decSatLit (C : Finset (Nat × Bool)) (x : Nat) : Decidable (SatLit C x) :=
  inferInstanceAs (Decidable (∃ l ∈ C, LitSat l x))

instance decSat (F : Finset (Finset (Nat × Bool))) (x : Nat) : Decidable (Sat F x) :=
  inferInstanceAs (Decidable (∀ C ∈ F, SatLit C x))

instance decSatPred (F : Finset (Finset (Nat × Bool))) : DecidablePred (fun x => Sat F x) :=
  fun x => decSat F x

/-- F 的模型集：`[0, 512)` 中满足全部 clause 的点。 -/
def models (F : Finset (Finset (Nat × Bool))) : Finset Nat :=
  (Finset.range 512).filter (fun x => Sat F x)

/-! ## 2 显式 witness：12 条宽 3 clause -/

/-- 12 条宽 3 clause（12 个 codim-3 面的补）；其 64 个模型列在 `A9`。 -/
def witness9 : Finset (Finset (Nat × Bool)) :=
  { {(0, false), (1, true), (6, false)}, {(2, false), (3, true), (8, false)},
    {(2, true), (3, true), (8, true)}, {(4, false), (5, true), (7, false)},
    {(2, false), (3, false), (8, true)}, {(4, true), (5, true), (7, true)},
    {(4, true), (5, false), (7, false)}, {(0, false), (1, false), (6, true)},
    {(4, false), (5, false), (7, true)}, {(0, true), (1, false), (6, false)},
    {(0, true), (1, true), (6, true)}, {(2, true), (3, false), (8, false)} }

/-- 64 个模型点（全为奇重量；与 `/tmp/pnp3/w9.json` 的 `models` 逐字相同）。 -/
def A9 : Finset Nat :=
  {21, 22, 25, 26, 37, 38, 41, 42, 84, 87,
   88, 91, 100, 103, 104, 107, 133, 134, 137, 138,
   181, 182, 185, 186, 196, 199, 200, 203, 244, 247,
   248, 251, 273, 274, 285, 286, 289, 290, 301, 302,
   336, 339, 348, 351, 352, 355, 364, 367, 385, 386,
   397, 398, 433, 434, 445, 446, 448, 451, 460, 463,
   496, 499, 508, 511}

/-! ## 3 模型集 = A9（机检，512 点） -/

set_option maxHeartbeats 8000000 in
theorem witness9_models : models witness9 = A9 := by
  decide

theorem A9_card : A9.card = 64 := by
  decide

set_option maxHeartbeats 8000000 in
theorem A9_odd : ∀ x ∈ A9, weightN 9 x % 2 = 1 := by
  decide

/-- **§PPPP1 卡 = 64**：`witness9` 恰有 64 个模型。 -/
theorem witness9_card : (models witness9).card = 64 := by
  rw [witness9_models, A9_card]

/-- **§PPPP1 全奇**：`witness9` 的每个模型（在 512 点内）都是奇重量。 -/
theorem witness9_odd : ∀ x < 512, Sat witness9 x → weightN 9 x % 2 = 1 := by
  intro x hx hs
  have hm : x ∈ models witness9 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hs⟩
  rw [witness9_models] at hm
  exact A9_odd x hm

/-! ## 4 与一般 n 口径的桥：A9 ⊆ OddSetN 9 -/

set_option maxHeartbeats 8000000 in
theorem A9_subset_OddSetN : A9 ⊆ OddSetN 9 := by
  decide

theorem OddSetN_9_card : (OddSetN 9).card = 256 := by
  decide

/-! ## 5 宽 / 变量界（逐字核验：每个 clause 恰 3 个变量、坐标 < 9） -/

theorem witness9_width : ∀ C ∈ witness9, C.card ≤ 3 := by
  decide

theorem witness9_var : ∀ C ∈ witness9, ∀ l ∈ C, l.1 < 9 := by
  decide

/-! ## 6 打包：n = 9 的宽 3 容量 ≥ 64 -/

/-- **§PPPP1 可达**：存在宽 ≤3 term，恰 64 个模型且全为奇重量。 -/
theorem maxCapacity3_9_ge : ∃ F : Finset (Finset (Nat × Bool)),
    (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 9) ∧
    (models F).card = 64 ∧ (∀ x < 512, Sat F x → weightN 9 x % 2 = 1) :=
  ⟨witness9, witness9_width, witness9_var, witness9_card, witness9_odd⟩

/-! ## 7 数值复核（`#eval`，与定理独立） -/

#eval (models witness9).card
#eval A9.card
#eval ((Finset.range 512).filter (fun x => weightN 9 x % 2 = 1)).card
#eval ((Finset.range 512).filter (fun x => weightN 9 x % 2 = 0)).card
#eval decide (models witness9 = A9)

end PvsNP.Width3Capacity9
