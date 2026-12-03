/-
# L13k · 无条件 k = 0 桥：把 `henc` 换成真定理后组装

只新建，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
只 import `PvsNP.SavitchBridgeK0` 与 `PvsNP.SavitchTapeRead`。

## 组装口径

* L13h 的 `k0_bridge` 带显式前提 `henc : (g = symOf z1) ↔ Adj G u v`，
  说的是「头格 ↔ 这条边」；L13j 的 `henc_instance` 已在 `adjTape` 生成的
  带面上把它证成**真定理**（限 `Fin 3` 图）。
* 本文件把两者接起来：桥的配置直接由 `adjTape G u v` 取头格，
  `henc` 由 `henc_via_instance`（读带往返 + `henc_instance`）兑现。
* 进位 `c` 在主桥里写死为 `SG.z1`（机器侧「已证前缀为真」那一格），
  于是 `hc` 也一并消掉；一般进位 `c` 的版本必须留 `hc`（§4 反例）。
-/
import PvsNP.SavitchBridgeK0
import PvsNP.SavitchTapeRead

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchBridgeK0Uncond

open SavitchStackTM SavitchRealTM
open SavitchAcceptRun SavitchAcceptInit SavitchAcceptEntry SavitchBackMerge
open SavitchBridgeK0
open SavitchTapeRead

/-! ## §1 把 `henc` 从真定理里取出来 -/

/-- 三格带面上：第 2 格是 `symOf z1` ⟺ 读出的邻接判定为 `true`。 -/
theorem getD_two_iff_tapeAdj (u v : Fin 3) (b : Bool) :
    (tripleTape u v b).getD 2 blankA = symOf SG.z1 ↔
      tapeAdj (tripleTape u v b) = true := by
  rw [tapeAdj_spec]
  cases b
  · simp [tripleTape, bitSym, symOf_z0_ne_z1]
  · simp [tripleTape, bitSym]

/-- **`henc` 的无条件版**：头格由 `adjTape G u v` 生成时，
「头格 = `symOf z1`」⟺ `Adj G u v`。真证链：读带往返 → `henc_instance`。 -/
theorem henc_via_instance (G : Fin 3 → List (Fin 3)) (u v : Fin 3) :
    (adjTape G u v).getD 2 blankA = symOf SG.z1 ↔ Adj G u v := by
  have h := (getD_two_iff_tapeAdj u v (decide (Adj G u v))).trans
    (henc_instance G u v)
  simpa only [adjTape] using h

/-! ## §2 组装（验收 1）：不再假设 `henc` 的 k = 0 桥 -/

/-- **无条件 k = 0 桥**：`henc` 不再出现在前提里；头格由 `adjTape G u v` 给出，
进位取 `SG.z1`。机器落 `halt z1` ⟺ 规格层 `reach G 0 u v`。 -/
theorem k0_bridge_uncond (G : Fin 3 → List (Fin 3)) (u v : Fin 3)
    (l r : List Alph) :
    (realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z1, l,
        (adjTape G u v).getD 2 blankA, r⟩ : Cfg (Fin 108) Alph)).state
        = st13 (.p11 (.p10 .halt)) SG.z1 ↔ reach G 0 u v = true :=
  k0_bridge G u v SG.z1 ((adjTape G u v).getD 2 blankA) l r
    (henc_via_instance G u v) rfl

/-! ## §3 两例回归（验收 2）：组装后真/假两例仍对 -/

/-- 真例：`gK0` 上 `(0,1)`，无条件桥判「收 `halt z1`」。 -/
theorem uncond_true :
    (realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z1, [],
        (adjTape gK0 0 1).getD 2 blankA, []⟩ : Cfg (Fin 108) Alph)).state
        = st13 (.p11 (.p10 .halt)) SG.z1 :=
  (k0_bridge_uncond gK0 0 1 [] []).mpr (by decide)

/-- 假例：`gK0` 上 `(0,2)`，无条件桥判「不受」。 -/
theorem uncond_false :
    ¬ ((realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z1, [],
        (adjTape gK0 0 2).getD 2 blankA, []⟩ : Cfg (Fin 108) Alph)).state
        = st13 (.p11 (.p10 .halt)) SG.z1) := by
  intro h
  have h2 := (k0_bridge_uncond gK0 0 2 [] []).mp h
  exact absurd h2 (by decide)

/-- 两例的原始数据没被组装弄坏：`Adj` 真/假 + 11/9 步终值 39/38。 -/
theorem two_examples_intact :
    Adj gK0 0 1 ∧ ¬ Adj gK0 0 2 ∧
      (realTM15s.run 11 initAcc).state.val = 39 ∧
      (realTM15s.run 9 (realTM15s.init [])).state.val = 38 :=
  ⟨adj_true, adj_false, acc_val, rej_val⟩

/-! ## §4 为什么一般版还必须留 `hc`（如实说明，不是缺口） -/

/-- 反例：进位 `c = SG.z0` 时机器落不到 `halt z1`（`halt_carry_iff` 要求
`c = z1`），而同一对 `(0,1)` 的 `reach` 仍为真。故任意进位下 `hc` 去不掉。 -/
theorem hc_necessary :
    ¬ ((realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z0, [],
        (adjTape gK0 0 1).getD 2 blankA, []⟩ : Cfg (Fin 108) Alph)).state
        = st13 (.p11 (.p10 .halt)) SG.z1) := by
  intro h
  have hz : SG.z0 = SG.z1 :=
    ((halt_carry_iff SG.z0 ((adjTape gK0 0 1).getD 2 blankA) [] []).mp h).1
  nomatch hz

/-! ## §5 数字（`#eval` 实测 + 带 `≠` 的定理） -/

#eval decide (Adj gK0 0 1)                  -- true
#eval decide (Adj gK0 0 2)                  -- false
#eval (adjTape gK0 0 1).getD 2 blankA       -- 3（symOf z1）
#eval (adjTape gK0 0 2).getD 2 blankA       -- 2（symOf z0）
#eval (List.range 12).map (fun k => (realTM15s.run k initAcc).state.val)
  -- 第 11 步落 39
#eval (List.range 10).map (fun k => (realTM15s.run k (realTM15s.init [])).state.val)
  -- 第 9 步落 38

/-- `39 ≠ 38`。 -/
theorem num_39_ne_38 : (39 : ℕ) ≠ 38 := by decide

/-- `3 ≠ 2`（`symOf z1` 与 `symOf z0` 的字面）。 -/
theorem num_3_ne_2 : (3 : ℕ) ≠ 2 := by decide

/-- `11 ≠ 9`（接受链与拒绝链的停止步数）。 -/
theorem num_11_ne_9 : (11 : ℕ) ≠ 9 := by decide

/-! ## §6 公理自检 -/

#print axioms getD_two_iff_tapeAdj
#print axioms henc_via_instance
#print axioms k0_bridge_uncond
#print axioms uncond_true
#print axioms uncond_false
#print axioms two_examples_intact
#print axioms hc_necessary
#print axioms num_39_ne_38

end SavitchBridgeK0Uncond
end PvsNP

/-
## 前提清单（验收 3）

`k0_bridge_uncond` 的额外前提数 = **0**：

| 前提 | 状态 | 说明 |
|---|---|---|
| `henc`（头格 ↔ `Adj`） | **已消除** | `henc_via_instance`：读带往返 `getD_two_iff_tapeAdj` + `henc_instance`（真定理，非假设）。 |
| `hc`（进位 = `z1`） | **已消除** | 主桥配置的进位写死为 `SG.z1`。 |

对照：`k0_bridge` 的一般版（进位 `c` 任意）仍必须留 `hc`——
`halt_carry_iff` 说落 `halt z1` 需要 `c = z1`；反例 `hc_necessary`：
`c = SG.z0` 时机器落不到 `halt z1`，而 `reach gK0 0 0 1 = true` 照样成立。
故「任意进位」口径下前提数 = 1（`hc`），这是机器语义决定的，不是缺口。
-/
