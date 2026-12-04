/-
  PvsNP/Width3Capacity8Witness.lean — §GGGG1 宽 3 容量（n = 8）可达 = 36

  显式见证：16 条宽 3 clause（= 16 个 codim-3 子立方之补），模型恰为 36 个点，
  且全为奇重量；同时 16 个面覆盖全部 220 个非模型点（128 个偶点全被覆盖）。
  于是 n=8 的宽 3 容量 ≥ 36（鸽笼上界 48，见 Width3Capacity8Face；区间 [36,48] 未闭合）。

  构造来源（诚实记账）：机器搜索。把「每个偶点被某个 A-free 的 codim ≤3 子立方覆盖」
  改写为「覆盖全部 128 个偶点的 codim-3 块族，最小化其奇数点并集」，目标上做
  局部搜索/模拟退火，最好值 36；本文件**只证明 ≥ 36**，不声称最优性。

  数据文件 /tmp/pnp3/vvv1_sat_36.json（已独立复核：16 面全 cover 全部偶点、
  与 A 不相交、并集 220 = 256 − 36）。面 [坐标, 取值] 取反后即为 CNF clause。

  编码与 Width3Capacity7 一致：点 = Nat < 256（第 i 位 = 坐标 i）；
  clause = Finset (Nat × Bool)，字面量 (i, b) 为真 ⇔ bit i = (if b then 1 else 0)。
-/
import Mathlib.Tactic

namespace PvsNP.Width3Capacity8

set_option maxRecDepth 10000

/-! ## 1 编码（本地版本；8 版旧文件中不存在同名定义） -/

def bit (k i : Nat) : Nat := (k / 2 ^ i) % 2

def w8 (k : Nat) : Nat :=
  bit k 0 + bit k 1 + bit k 2 + bit k 3 + bit k 4 + bit k 5 + bit k 6 + bit k 7

/-- 点 k（< 256）为奇重量。 -/
def Odd8 (k : Nat) : Prop := w8 k % 2 = 1
instance decOdd8 (k : Nat) : Decidable (Odd8 k) := inferInstanceAs (Decidable (w8 k % 2 = 1))

def LitSat (l : Nat × Bool) (x : Nat) : Prop := bit x l.1 = (if l.2 then 1 else 0)
def SatLit (C : Finset (Nat × Bool)) (x : Nat) : Prop := ∃ l ∈ C, LitSat l x
def Sat (F : Finset (Finset (Nat × Bool))) (x : Nat) : Prop := ∀ C ∈ F, SatLit C x
instance decLitSat (l : Nat × Bool) (x : Nat) : Decidable (LitSat l x) :=
  inferInstanceAs (Decidable (bit x l.1 = (if l.2 then 1 else 0)))
instance decSatLit (C : Finset (Nat × Bool)) (x : Nat) : Decidable (SatLit C x) :=
  inferInstanceAs (Decidable (∃ l ∈ C, LitSat l x))
instance decSat (F : Finset (Finset (Nat × Bool))) (x : Nat) : Decidable (Sat F x) :=
  inferInstanceAs (Decidable (∀ C ∈ F, SatLit C x))
instance decSatPred (F : Finset (Finset (Nat × Bool))) : DecidablePred (fun x => Sat F x) :=
  fun x => decSat F x

/-- F 的模型集：`[0, 256)` 中满足全部 clause 的点。 -/
def models (F : Finset (Finset (Nat × Bool))) : Finset Nat :=
  (Finset.range 256).filter (fun x => Sat F x)

/-! ## 2 显式 witness：16 条宽 3 clause -/

/-- 16 条宽 3 clause（16 个 codim-3 面的补）；其 36 个模型列在 `A8`。 -/
def witness8 : Finset (Finset (Nat × Bool)) :=
  { {(0, true), (1, true), (3, false)}, {(0, false), (1, false), (3, true)},
    {(0, true), (1, true), (7, true)}, {(0, false), (1, false), (7, false)},
    {(0, true), (3, false), (7, true)}, {(0, false), (3, true), (7, false)},
    {(1, true), (3, false), (7, true)}, {(1, false), (3, true), (7, false)},
    {(2, true), (4, true), (5, true)}, {(2, false), (4, false), (5, false)},
    {(2, true), (4, true), (6, true)}, {(2, false), (4, false), (6, false)},
    {(2, true), (5, true), (6, true)}, {(2, false), (5, false), (6, false)},
    {(4, true), (5, true), (6, true)}, {(4, false), (5, false), (6, false)} }

/-- 36 个模型点（全为奇重量；与 `/tmp/pnp3/vvv1_sat_36.json` 的 `A` 逐字相同）。 -/
def A8 : Finset Nat :=
  {21, 22, 31, 37, 38, 47, 49, 50, 59, 69, 70, 79, 81, 82, 91, 97, 98, 107,
   148, 157, 158, 164, 173, 174, 176, 185, 186, 196, 205, 206, 208, 217, 218,
   224, 233, 234}

/-! ## 3 模型集 = A8（机检，256 点） -/

set_option maxHeartbeats 4000000 in
theorem witness8_models : models witness8 = A8 := by
  decide

set_option maxHeartbeats 4000000 in
theorem A8_odd : ∀ x ∈ A8, Odd8 x := by
  decide

theorem A8_card : A8.card = 36 := by
  decide

/-- **§GGGG1 卡 = 36**：`witness8` 恰有 36 个模型。 -/
theorem witness8_card : (models witness8).card = 36 := by
  rw [witness8_models, A8_card]

/-- **§GGGG1 全奇**：`witness8` 的每个模型（在 256 点内）都是奇重量。 -/
theorem witness8_odd : ∀ x < 256, Sat witness8 x → Odd8 x := by
  intro x hx hs
  have hm : x ∈ models witness8 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hs⟩
  rw [witness8_models] at hm
  exact A8_odd x hm

/-! ## 4 宽 / 变量界（逐字核验：每个 clause 恰 3 个变量、坐标 < 8） -/

theorem witness8_width : ∀ C ∈ witness8, C.card ≤ 3 := by
  decide

theorem witness8_var : ∀ C ∈ witness8, ∀ l ∈ C, l.1 < 8 := by
  decide

/-! ## 5 打包：n = 8 的宽 3 容量 ≥ 36 -/

/-- **§GGGG1 可达**：存在宽 ≤3 term，恰 36 个模型且全为奇重量。 -/
theorem maxCapacity3_8_ge : ∃ F : Finset (Finset (Nat × Bool)),
    (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 8) ∧
    (models F).card = 36 ∧ (∀ x < 256, Sat F x → Odd8 x) :=
  ⟨witness8, witness8_width, witness8_var, witness8_card, witness8_odd⟩

/-! ## 6 数值复核（`#eval`，与定理独立） -/

#eval (models witness8).card
#eval A8.card
#eval ((Finset.range 256).filter (fun x => w8 x % 2 = 1)).card
#eval ((Finset.range 256).filter (fun x => w8 x % 2 = 0)).card
#eval decide (models witness8 = A8)

end PvsNP.Width3Capacity8
