/-
  PvsNP/Width3Capacity10Witness.lean — §RRRR1 宽 3 容量（n = 10）可达 ≥ 96

  显式见证：16 条宽 3 clause（= 16 个 codim-3 子立方之补），模型恰为 96 个点，
  且全为奇重量；16 个被禁子立方覆盖 512 个偶重量点中的 464 个。
  于是 n=10 的宽 3 容量 ≥ 96（对照 Width3Capacity10Face 的上界 152，区间 [96,152] 未闭合）。

  构造来源（诚实记账）：机器搜索+局部搜索，数据文件 /tmp/pnp3/n10_witness_96.json。
  本文件**只证明 ≥ 96**，不声称最优性。

  数据复核（Python，独立于 Lean）：把 `faces` 解读为「被禁子立方」
  （点被禁 ⇔ 三个坐标全取指定值），余集恰为 96 点，全部奇重量，
  与 A10 逐字相同。

  编码与 Width3Capacity9Witness 一致：点 = Nat < 1024（第 i 位 = 坐标 i）；
  clause = Finset (Nat × Bool)，字面量 (i, b) 为真 ⇔ bit i = (if b then 1 else 0)。
  注意：`faces` 里是「被禁的赋值」，故 clause 的字面量取**反值**。
  一般 n 的 `bitN / weightN / OddSetN` 直接用 EvenCovered 里的定义，不另起口径。
-/
import PvsNP.EvenCovered
import Mathlib.Tactic

namespace PvsNP.Width3Capacity10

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

/-- F 的模型集：`[0, 1024)` 中满足全部 clause 的点。 -/
def models (F : Finset (Finset (Nat × Bool))) : Finset Nat :=
  (Finset.range 1024).filter (fun x => Sat F x)

/-! ## 2 显式 witness：16 条宽 3 clause -/

/-- 16 条宽 3 clause（16 个 codim-3 面的补）；其 96 个模型列在 `A10`。 -/
def witness10 : Finset (Finset (Nat × Bool)) :=
  { {(3, false), (4, true), (7, false)}, {(3, false), (4, false), (7, true)},
    {(5, false), (6, true), (9, false)}, {(3, true), (4, true), (7, true)},
    {(0, true), (1, true), (8, true)}, {(1, false), (2, true), (8, false)},
    {(3, true), (4, false), (7, false)}, {(0, true), (2, false), (8, true)},
    {(0, false), (1, false), (2, true)}, {(0, true), (1, true), (2, false)},
    {(0, false), (1, false), (8, false)}, {(1, true), (2, false), (8, true)},
    {(5, true), (6, true), (9, true)}, {(5, true), (6, false), (9, false)},
    {(5, false), (6, false), (9, true)}, {(0, false), (2, true), (8, false)} }

/-- 96 个模型点（全为奇重量；与 `/tmp/pnp3/n10_witness_96.json` 的 `A` 逐字相同）。 -/
def A10 : Finset Nat :=
  {41, 42, 47, 49, 50, 55, 73, 74, 79, 81,
   82, 87, 161, 162, 167, 185, 186, 191, 193, 194,
   199, 217, 218, 223, 296, 301, 302, 304, 309, 310,
   328, 333, 334, 336, 341, 342, 416, 421, 422, 440,
   445, 446, 448, 453, 454, 472, 477, 478, 521, 522,
   527, 529, 530, 535, 617, 618, 623, 625, 626, 631,
   641, 642, 647, 665, 666, 671, 737, 738, 743, 761,
   762, 767, 776, 781, 782, 784, 789, 790, 872, 877,
   878, 880, 885, 886, 896, 901, 902, 920, 925, 926,
   992, 997, 998, 1016, 1021, 1022}

/-! ## 3 模型集 = A10（机检，1024 点） -/

set_option maxHeartbeats 60000000 in
theorem witness10_models : models witness10 = A10 := by
  decide

theorem A10_card : A10.card = 96 := by
  decide

set_option maxHeartbeats 20000000 in
theorem A10_odd : ∀ x ∈ A10, weightN 10 x % 2 = 1 := by
  decide

/-- **§RRRR1 卡 = 96**：`witness10` 恰有 96 个模型。 -/
theorem witness10_card : (models witness10).card = 96 := by
  rw [witness10_models, A10_card]

/-- **§RRRR1 全奇**：`witness10` 的每个模型（在 1024 点内）都是奇重量。 -/
theorem witness10_odd : ∀ x < 1024, Sat witness10 x → weightN 10 x % 2 = 1 := by
  intro x hx hs
  have hm : x ∈ models witness10 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hs⟩
  rw [witness10_models] at hm
  exact A10_odd x hm

/-! ## 4 与一般 n 口径的桥：A10 ⊆ OddSetN 10 -/

theorem A10_subset_OddSetN : A10 ⊆ OddSetN 10 := by
  decide

theorem OddSetN_10_card : (OddSetN 10).card = 512 := by
  decide

/-! ## 5 宽 / 变量界（逐字核验：每个 clause 恰 3 个变量、坐标 < 10） -/

theorem witness10_width : ∀ C ∈ witness10, C.card ≤ 3 := by
  decide

theorem witness10_var : ∀ C ∈ witness10, ∀ l ∈ C, l.1 < 10 := by
  decide

/-! ## 6 打包：n = 10 的宽 3 容量 ≥ 96 -/

/-- **§RRRR1 可达**：存在宽 ≤3 term，恰 96 个模型且全为奇重量。 -/
theorem maxCapacity3_10_ge : ∃ F : Finset (Finset (Nat × Bool)),
    (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 10) ∧
    (models F).card = 96 ∧ (∀ x < 1024, Sat F x → weightN 10 x % 2 = 1) :=
  ⟨witness10, witness10_width, witness10_var, witness10_card, witness10_odd⟩

/-! ## 7 数值复核（`#eval`，与定理独立） -/

#eval (models witness10).card
#eval A10.card
#eval ((Finset.range 1024).filter (fun x => weightN 10 x % 2 = 1)).card
#eval ((Finset.range 1024).filter (fun x => weightN 10 x % 2 = 0)).card
#eval decide (models witness10 = A10)

end PvsNP.Width3Capacity10
