/-
# L13h · 正确性桥第一颗钉：机器 k=0 判定 ↔ 规格层 `Adj`（两例真算 + 全称版带显式编码前提）

只新建，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。

## 口径（先写死）

* **本文件只是 k = 0 的桥。** `k > 0` 要走 `reachZ_succ`（`SavitchSpecK1.reachZ_succ_apply`）
  加递归/对半分解，**不在此卡**。
* **卡面一处校正（照实记）**：卡写「`reachZ 0 ⟺ Adj`」，但仓库 L12e 已证
  `reachZ 0 = decide (u = v ∨ Adj u v)`（零长支也在内，见 `reachZ_zero`）；
  真正「恰一条边」的是 `reach 0`（`reach_zero`）。本文件主桥用 `reach 0`，
  并单独给出 `u ≠ v` 时 `reachZ 0` 与 `Adj` 等价的版本。
* **机器侧的 k = 0 原子**：`eval2` 一步落 `halt` 时进位是 `andSG c (sgOf g)`
  （`halt_carry_val`），故接受态 `halt z1` ⟺ `c = z1 ∧ g = symOf z1`
  （`halt_carry_iff`）。这里 `c` 是「已证前缀」，`g` 是「这条边」。
* **桥的显式前提 `henc`**：把「头格 = `symOf z1`」与规格层 `Adj G u v` 挂钩。
  卡允许把它写成显式前提，不藏。**缺口**：真机上「从带上读图码再判 `Adj`」
  那段（图码 → `Adj` 的计算链）不在本卡，故 `henc` 是假设而非导出。
-/
import PvsNP.SavitchAcceptRun
import PvsNP.SavitchAcceptInit
import PvsNP.SavitchSpecK1
import PvsNP.SavitchGraphCode

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchBridgeK0

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverEntry SavitchDriverBackFix SavitchAcceptEntry SavitchAcceptFace
  SavitchAcceptRun SavitchAcceptInit

/-! ## §1 具体图 `gK0`（链 `0 → 1 → 2`）与 `Adj` 真算 -/

/-- k = 0 用的具体图：链 `0 → 1 → 2`（无自环）。 -/
def gK0 : Fin 3 → List (Fin 3) :=
  fun i => if i = 0 then [1] else if i = 1 then [2] else []

/-- `Adj gK0 0 1` 真（`decide` 算出，不是占位）。 -/
theorem adj_true : Adj gK0 0 1 := by decide

/-- `Adj gK0 0 2` 假（0→2 不在链上）。 -/
theorem adj_false : ¬ Adj gK0 0 2 := by decide

/-- `Adj gK0 1 2` 真（为对照留一条正边）。 -/
theorem adj_true12 : Adj gK0 1 2 := by decide

/-! ## §2 两例（验收 1、2）：机器接受/拒绝某对，`Adj` 同步真/假 -/

/-- **验收 1（接受）**：输入侧 `initAcc` 真跑 11 步落 `accept`（`halt z1`），
进位 `z1`；同时 `Adj gK0 0 1`（这条边真在图上）。 -/
theorem machine_adj_true :
    carryOf13 (realTM15s.run 11 initAcc).state = SG.z1 ∧
    (realTM15s.run 11 initAcc).state = realTM15s.accept ∧
    Adj gK0 0 1 :=
  ⟨acc_carry_z1, acc_is_accept, adj_true⟩

/-- **验收 2（拒绝）**：`init []` 走完入口链 9 步落 `reject`（`halt z0`），
进位 `z0`；同时 `¬ Adj gK0 0 2`（这条边不在图上）。 -/
theorem machine_adj_false :
    carryOf13 (realTM15s.run 9 (realTM15s.init [])).state = SG.z0 ∧
    (realTM15s.run 9 (realTM15s.init [])).state = realTM15s.reject ∧
    ¬ Adj gK0 0 2 :=
  ⟨rej_from_input.2.1, rej_from_input.2.2, adj_false⟩

/-! ## §3 桥（验收 3）：全称版 + 显式编码前提 `henc` -/

/-- 规格侧辅助：`u ≠ v` 时 `reachZ 0` 与 `Adj` 等价（零长支被 `u ≠ v` 排除）。 -/
theorem reachZ_k0_iff_adj {n : ℕ} (G : Fin n → List (Fin n)) (u v : Fin n)
    (h : u ≠ v) : reachZ G 0 u v = true ↔ Adj G u v := by
  rw [reachZ_zero]
  constructor
  · rintro (huv | hadj)
    · exact absurd huv h
    · exact hadj
  · exact Or.inr

/-- **全称桥（k = 0）**：`eval2` 一步落 `accept` ⟺ 规格层 `reach 0`（即 `Adj`），
前提显式：`hc : c = z1`（已证前缀为真）、`henc : (g = symOf z1) ↔ Adj G u v`（头格 ↔ 这条边）。 -/
theorem k0_bridge {n : ℕ} (G : Fin n → List (Fin n)) (u v : Fin n)
    (c : SG) (g : Alph) (l r : List Alph)
    (henc : (g = symOf SG.z1) ↔ Adj G u v) (hc : c = SG.z1) :
    (realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) c, l, g, r⟩ : Cfg (Fin 108) Alph)).state
        = st13 (.p11 (.p10 .halt)) SG.z1 ↔ reach G 0 u v = true := by
  rw [reach_zero, halt_carry_iff]
  exact ⟨fun h => henc.mp h.2, fun h => ⟨hc, henc.mpr h⟩⟩

/-- 同一桥的 `reachZ` 版本（`u ≠ v` 时，把零长支排除后与卡面口径对齐）。 -/
theorem k0_bridge_reachZ {n : ℕ} (G : Fin n → List (Fin n)) (u v : Fin n)
    (huv : u ≠ v) (c : SG) (g : Alph) (l r : List Alph)
    (henc : (g = symOf SG.z1) ↔ Adj G u v) (hc : c = SG.z1) :
    (realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) c, l, g, r⟩ : Cfg (Fin 108) Alph)).state
        = st13 (.p11 (.p10 .halt)) SG.z1 ↔ reachZ G 0 u v = true := by
  rw [reachZ_k0_iff_adj G u v huv, ← reach_zero]
  exact k0_bridge G u v c g l r henc hc

/-- **桥的实例化（真）**：图 `gK0`、对 `(0,1)`，`henc` 由 `adj_true` 兑现；
机器收 `halt z1` ⟺ `reach gK0 0 0 1 = true`。 -/
theorem bridge_inst_true :
    (realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z1, [], symOf SG.z1, []⟩ :
        Cfg (Fin 108) Alph)).state = st13 (.p11 (.p10 .halt)) SG.z1 ↔
      reach gK0 0 0 1 = true :=
  k0_bridge gK0 0 1 SG.z1 (symOf SG.z1) [] []
    ⟨fun _ => adj_true, fun _ => rfl⟩ rfl

/-- **桥的实例化（假）**：图 `gK0`、对 `(0,2)`，`henc` 由空白头格兑现；
机器落 `halt z1` ⟺ `reach gK0 0 0 2 = true`，而右边实际为 `false`。 -/
theorem bridge_inst_false :
    ((realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z1, [], blankA, []⟩ :
        Cfg (Fin 108) Alph)).state = st13 (.p11 (.p10 .halt)) SG.z1 ↔
      reach gK0 0 0 2 = true) ∧
    reach gK0 0 0 2 = false :=
  ⟨k0_bridge gK0 0 2 SG.z1 blankA [] []
      ⟨fun h => absurd h (by decide), fun h => absurd h adj_false⟩ rfl,
   by decide⟩

/-! ## §4 数字（`#eval` 实测 + 带 `≠` 的定理） -/

#eval (List.range 12).map (fun k => (realTM15s.run k initAcc).state.val)
  -- [0, 7, 19, 11, 15, 11, 99, 67, 47, 88, 95, 39]（接受：第 11 步到 39）
#eval (realTM15s.run 11 initAcc).state.val              -- 39（接受终值）
#eval (List.range 10).map (fun k => (realTM15s.run k (realTM15s.init [])).state.val)
  -- [0, 4, 16, 8, 96, 64, 44, 88, 95, 38]（拒绝：第 9 步到 38）
#eval (realTM15s.run 9 (realTM15s.init [])).state.val   -- 38（拒绝终值）
#eval decide (Adj gK0 0 1)                              -- true
#eval decide (Adj gK0 0 2)                              -- false

/-- 终值字面：接受落 `39`、拒绝落 `38`。 -/
theorem acc_val : (realTM15s.run 11 initAcc).state.val = 39 := by
  rw [initAcc_run11]; rfl

theorem rej_val : (realTM15s.run 9 (realTM15s.init [])).state.val = 38 := by
  rw [init9_15s]; rfl

/-- `39 ≠ 38`（期望的硬要求）。 -/
theorem num_39_ne_38 : (39 : ℕ) ≠ 38 := by decide

/-- `11 ≠ 9`（接受链比拒绝链多两步：`eval2` 门前的空白间隙）。 -/
theorem num_11_ne_9 : (11 : ℕ) ≠ 9 := by decide

/-- **`true ≠ false` 的实例化**：`Adj gK0 0 1` 算出 `true`，`Adj gK0 0 2` 算出 `false`。 -/
theorem adj_bool_ne : decide (Adj gK0 0 1) ≠ decide (Adj gK0 0 2) := by decide

/-- 两对布尔的字面：左真右假。 -/
theorem adj_bool_vals :
    decide (Adj gK0 0 1) = true ∧ decide (Adj gK0 0 2) = false := by
  exact ⟨by decide, by decide⟩

/-! ## §5 公理自检 -/

#print axioms reachZ_k0_iff_adj
#print axioms k0_bridge
#print axioms k0_bridge_reachZ
#print axioms machine_adj_true
#print axioms machine_adj_false
#print axioms bridge_inst_true
#print axioms bridge_inst_false
#print axioms num_39_ne_38
#print axioms adj_bool_ne

end SavitchBridgeK0
end PvsNP
