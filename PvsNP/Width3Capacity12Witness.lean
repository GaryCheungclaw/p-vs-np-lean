/-
  PvsNP/Width3Capacity12Witness.lean — §ZZZZ1 宽 3 容量（n = 12）可达 ≥ 198

  显式见证：24 条宽 3 clause（= 24 个 codim-3 子立方之补），模型恰为 198 个点，
  且全为奇重量；24 个被禁子立方覆盖 4096 点中全部 2048 个偶重量点。
  本文件**只证明 >= 198**，不声称最优性。

  构造来源（诚实记账）：机器搜索，数据文件 /tmp/pnp3/n12_witness.json。

  数据复核（Python，独立于 Lean）：把 `faces` 解读为「被禁子立方」
  （点被禁 ⇔ 三个坐标全取指定值），余集（在 [0,4096) 内）恰为 198 点，
  全部奇重量，与 `A12` 逐字相同；2048 个偶点全部被覆盖。

  编码与 Width3Capacity11Witness 一致：点 = Nat < 4096（第 i 位 = 坐标 i）；
  clause = Finset (Nat × Bool)，字面量 (i, b) 为真 ⇔ bit i = (if b then 1 else 0)。
  注意：`faces` 里是「被禁的赋值」，故 clause 的字面量取**反值**。
-/
import PvsNP.EvenCovered
import Mathlib.Tactic

namespace PvsNP.Width3Capacity12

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

/-- F 的模型集：`[0, 4096)` 中满足全部 clause 的点。 -/
def models (F : Finset (Finset (Nat × Bool))) : Finset Nat :=
  (Finset.range 4096).filter (fun x => Sat F x)

/-! ## 2 显式 witness：24 条宽 3 clause -/

/-- 24 条宽 3 clause（24 个 codim-3 面的补）；其 198 个模型列在 `A12`。 -/
def witness12 : Finset (Finset (Nat × Bool)) :=
  { {(2, true), (3, true), (7, true)},
    {(1, false), (4, false), (11, false)},
    {(0, false), (6, false), (11, false)},
    {(2, true), (3, true), (5, true)},
    {(6, false), (9, true), (10, true)},
    {(0, true), (4, true), (11, true)},
    {(1, true), (2, true), (4, true)},
    {(5, false), (8, true), (9, true)},
    {(3, false), (5, false), (7, false)},
    {(2, false), (3, false), (4, false)},
    {(1, true), (3, true), (4, true)},
    {(6, true), (8, false), (9, false)},
    {(0, true), (1, true), (11, true)},
    {(0, false), (1, false), (4, false)},
    {(5, true), (7, true), (8, false)},
    {(0, false), (10, true), (11, false)},
    {(6, false), (8, true), (10, true)},
    {(8, false), (9, false), (10, false)},
    {(5, true), (7, true), (9, false)},
    {(6, true), (10, false), (11, true)},
    {(7, false), (8, true), (9, true)},
    {(2, false), (5, false), (7, false)},
    {(0, true), (6, true), (10, false)},
    {(1, false), (2, false), (3, false)} }

/-- 198 个模型点（全为奇重量；与 /tmp/pnp3/n12_witness.json 的 `A` 逐字相同）。 -/
def A12 : Finset Nat :=
  { 7, 11, 13, 21, 22, 25, 26, 295, 299, 301,
    309, 310, 313, 314, 391, 395, 397, 405, 406, 409,
    410, 419, 433, 434, 551, 555, 557, 565, 566, 569,
    570, 647, 651, 653, 661, 662, 665, 666, 675, 689,
    690, 871, 875, 877, 885, 886, 889, 890, 967, 971,
    973, 981, 982, 985, 986, 995, 1009, 1010, 1095, 1099,
    1101, 1109, 1110, 1113, 1114, 1383, 1387, 1389, 1397, 1398,
    1401, 1402, 1479, 1483, 1485, 1493, 1494, 1497, 1498, 1507,
    1521, 1522, 1639, 1643, 1645, 1653, 1654, 1657, 1658, 1735,
    1739, 1741, 1749, 1750, 1753, 1754, 1763, 1777, 1778, 2054,
    2058, 2060, 2068, 2072, 2342, 2346, 2348, 2356, 2360, 2438,
    2442, 2444, 2452, 2456, 2466, 2480, 2598, 2602, 2604, 2612,
    2616, 2694, 2698, 2700, 2708, 2712, 2722, 2736, 2918, 2922,
    2924, 2932, 2936, 3014, 3018, 3020, 3028, 3032, 3042, 3056,
    3079, 3083, 3085, 3093, 3097, 3142, 3146, 3148, 3156, 3160,
    3367, 3371, 3373, 3381, 3385, 3430, 3434, 3436, 3444, 3448,
    3463, 3467, 3469, 3477, 3481, 3491, 3505, 3526, 3530, 3532,
    3540, 3544, 3554, 3568, 3623, 3627, 3629, 3637, 3641, 3686,
    3690, 3692, 3700, 3704, 3719, 3723, 3725, 3733, 3737, 3747,
    3761, 3782, 3786, 3788, 3796, 3800, 3810, 3824}

/-! ## 3 模型集 = A12（机检，4096 点） -/

set_option maxHeartbeats 4000000000 in
theorem witness12_models : models witness12 = A12 := by
  decide

theorem witness12_card : A12.card = 198 := by
  decide

set_option maxHeartbeats 40000000 in
theorem witness12_odd_aux : ∀ x ∈ A12, weightN 12 x % 2 = 1 := by
  decide

/-- **§ZZZZ1 全奇**：`witness12` 的每个模型（在 4096 点内）都是奇重量。 -/
theorem witness12_odd : ∀ x < 4096, Sat witness12 x → weightN 12 x % 2 = 1 := by
  intro x hx hs
  have hm : x ∈ models witness12 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hs⟩
  rw [witness12_models] at hm
  exact witness12_odd_aux x hm

/-! ## 4 与一般 n 口径的桥：A12 ⊆ OddSetN 12 -/

set_option maxHeartbeats 40000000 in
theorem A12_subset_OddSetN : A12 ⊆ OddSetN 12 := by
  decide

/-! ## 5 宽 / 变量界（逐字核验：每个 clause 恰 3 个变量、坐标 < 12） -/

theorem witness12_width : ∀ C ∈ witness12, C.card ≤ 3 := by
  decide

theorem witness12_var : ∀ C ∈ witness12, ∀ l ∈ C, l.1 < 12 := by
  decide

/-! ## 6 打包：n = 12 的宽 3 容量 >= 198 -/

-- **§ZZZZ1 可达**：存在宽 <=3 term，恰 198 个模型且全为奇重量。
set_option maxHeartbeats 40000000 in
theorem maxCapacity3_12_ge : ∃ F : Finset (Finset (Nat × Bool)),
    (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 12) ∧
    (models F).card = 198 ∧ (∀ x < 4096, Sat F x → weightN 12 x % 2 = 1) :=
  ⟨witness12, witness12_width, witness12_var, witness12_card, witness12_odd⟩

/-! ## 7 数值复核（`#eval`，与定理独立） -/

#eval (models witness12).card
#eval A12.card
#eval ((Finset.range 4096).filter (fun x => weightN 12 x % 2 = 1)).card
#eval ((Finset.range 4096).filter (fun x => weightN 12 x % 2 = 0)).card
#eval decide (models witness12 = A12)

end PvsNP.Width3Capacity12
