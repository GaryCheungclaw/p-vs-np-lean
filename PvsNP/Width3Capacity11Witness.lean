/-
  PvsNP/Width3Capacity11Witness.lean — §TTTT1 宽 3 容量（n = 11）可达 ≥ 136

  显式见证：20 条宽 3 clause（= 20 个 codim-3 子立方之补），模型恰为 136 个点，
  且全为奇重量；20 个被禁子立方覆盖 2048 点中 1024 个偶重量点里的 888 个。

  构造来源（诚实记账）：机器搜索（SAT/局部搜索），数据文件 /tmp/pnp3/n11_witness.json。
  本文件**只证明 >= 136**，不声称最优性。

  数据复核（Python，独立于 Lean）：把 `faces` 解读为「被禁子立方」
  （点被禁 ⇔ 三个坐标全取指定值），余集（在 [0,2048) 内）恰为 136 点，
  全部奇重量，与 `A11` 逐字相同；1024 个偶点中 888 个被覆盖。

  编码与 Width3Capacity10Witness 一致：点 = Nat < 2048（第 i 位 = 坐标 i）；
  clause = Finset (Nat × Bool)，字面量 (i, b) 为真 ⇔ bit i = (if b then 1 else 0)。
  注意：`faces` 里是「被禁的赋值」，故 clause 的字面量取**反值**。
-/
import PvsNP.EvenCovered
import Mathlib.Tactic

namespace PvsNP.Width3Capacity11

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

/-- F 的模型集：`[0, 2048)` 中满足全部 clause 的点。 -/
def models (F : Finset (Finset (Nat × Bool))) : Finset Nat :=
  (Finset.range 2048).filter (fun x => Sat F x)

/-! ## 2 显式 witness：20 条宽 3 clause -/

/-- 20 条宽 3 clause（20 个 codim-3 面的补）；其 136 个模型列在 `A11`。 -/
def witness11 : Finset (Finset (Nat × Bool)) :=
  {     {(1, false), (3, false), (6, false)},
    {(2, false), (3, false), (10, true)},
    {(5, true), (9, true), (10, true)},
    {(3, false), (6, false), (7, false)},
    {(0, false), (4, false), (8, false)},
    {(1, true), (6, true), (7, true)},
    {(1, true), (5, false), (9, false)},
    {(1, true), (3, true), (7, true)},
    {(2, true), (5, false), (10, false)},
    {(2, false), (6, false), (10, true)},
    {(2, false), (5, true), (9, true)},
    {(5, false), (7, true), (9, false)},
    {(2, true), (3, true), (6, true)},
    {(0, true), (4, false), (8, true)},
    {(0, true), (4, true), (8, false)},
    {(3, true), (6, true), (10, false)},
    {(0, false), (4, true), (8, true)},
    {(1, false), (7, false), (9, true)},
    {(1, false), (5, true), (7, false)},
    {(2, true), (9, false), (10, false)} }

/-- 136 个模型点（全为奇重量；与 /tmp/pnp3/n11_witness.json 的 `A` 逐字相同）。 -/
def A11 : Finset Nat :=
  {   38, 42, 55, 59, 98, 104, 115, 121, 164, 168,
  181, 185, 224, 241, 295, 299, 310, 314, 355, 361,
  370, 376, 421, 425, 436, 440, 481, 496, 518, 522,
  535, 539, 578, 584, 595, 601, 644, 648, 661, 665,
  678, 682, 695, 699, 704, 721, 738, 755, 775, 779,
  790, 794, 835, 841, 850, 856, 901, 905, 916, 920,
  935, 939, 950, 954, 961, 976, 995, 1010, 1034, 1051,
  1070, 1087, 1090, 1096, 1107, 1113, 1126, 1132, 1143, 1149,
  1160, 1177, 1196, 1213, 1216, 1233, 1252, 1269, 1291, 1306,
  1327, 1342, 1347, 1353, 1362, 1368, 1383, 1389, 1398, 1404,
  1417, 1432, 1453, 1468, 1473, 1488, 1509, 1524, 1550, 1567,
  1606, 1612, 1623, 1629, 1676, 1693, 1710, 1727, 1732, 1749,
  1766, 1783, 1807, 1822, 1863, 1869, 1878, 1884, 1933, 1948,
  1967, 1982, 1989, 2004, 2023, 2038 }

/-! ## 3 模型集 = A11（机检，2048 点） -/

set_option maxHeartbeats 400000000 in
theorem witness11_models : models witness11 = A11 := by
  decide

theorem witness11_card : A11.card = 136 := by
  decide

set_option maxHeartbeats 20000000 in
theorem witness11_odd_aux : ∀ x ∈ A11, weightN 11 x % 2 = 1 := by
  decide

/-- **§TTTT1 全奇**：`witness11` 的每个模型（在 2048 点内）都是奇重量。 -/
theorem witness11_odd : ∀ x < 2048, Sat witness11 x → weightN 11 x % 2 = 1 := by
  intro x hx hs
  have hm : x ∈ models witness11 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hs⟩
  rw [witness11_models] at hm
  exact witness11_odd_aux x hm

/-! ## 4 与一般 n 口径的桥：A11 ⊆ OddSetN 11 -/

theorem A11_subset_OddSetN : A11 ⊆ OddSetN 11 := by
  decide

/-! ## 5 宽 / 变量界（逐字核验：每个 clause 恰 3 个变量、坐标 < 11） -/

theorem witness11_width : ∀ C ∈ witness11, C.card ≤ 3 := by
  decide

theorem witness11_var : ∀ C ∈ witness11, ∀ l ∈ C, l.1 < 11 := by
  decide

/-! ## 6 打包：n = 11 的宽 3 容量 >= 136 -/

/-- **§TTTT1 可达**：存在宽 <=3 term，恰 136 个模型且全为奇重量。 -/
theorem maxCapacity3_11_ge : ∃ F : Finset (Finset (Nat × Bool)),
    (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 11) ∧
    (models F).card = 136 ∧ (∀ x < 2048, Sat F x → weightN 11 x % 2 = 1) :=
  ⟨witness11, witness11_width, witness11_var, witness11_card, witness11_odd⟩

/-! ## 7 数值复核（`#eval`，与定理独立） -/

#eval (models witness11).card
#eval A11.card
#eval ((Finset.range 2048).filter (fun x => weightN 11 x % 2 = 1)).card
#eval ((Finset.range 2048).filter (fun x => weightN 11 x % 2 = 0)).card
#eval decide (models witness11 = A11)

end PvsNP.Width3Capacity11
