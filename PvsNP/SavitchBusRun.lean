/-
# L12y · 整机总线：`entry → 圈体 → 上升` 串成一条定理（到断点为止）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 串到哪（首句结论）

- **入口 → 圈体：断点就在这一格。** 入口出口（`realTM15p`，`x = [false]`，8 步）落
  `popRd z0`，其**状态 / 左带 / 头格**与圈体入口（`enc13 … popRd`）逐字相同，
  **只差右带第一格**：入口是空白 `blankA = 4`，圈体要草稿首符 `symOf z0 = 2`。
  这是 `popTst → popRd` 那一跳把空白写进右带的几何后果（`4 ∉ range symOf`），
  不是步数账的问题。`entry_ne_lap_entry` 把断点钉死。
- **圈体 → 上升：接得上（配置层，`k + 14` 步）。** 圈体出口 `bkJoin z1`（头 `blankA`、
  右带空，取 `rest = []`）在 `realTM15q` 上 3 步到 `peekGo bl`。
  上升段的落点右带仍为空（`md` 缺口），按 L12t §6 如实登记，不假称补上。

## 分机口径（写明，不混）

| 段 | 机器 | 依据 |
|---|---|---|
| 入口 `2|x|+6` | `realTM15p` | `entry_popRd`（`realTM15` 在 `2|x|+5` 就分叉，见 `SavitchRegression`） |
| 圈体 `k+11` | `realTM15` | `lap_run`（`bkJoin` 出口是 `mergeSel`） |
| 上升 `3` | `realTM15q` | `ascend_chain3`（`bkJoin → base` 这条边只有 `15q` 有） |

因此 `bus_run` 钉在**圈体入口 → `peekGo`** 这一截；入口段止于 `entry_popRd`。

## 数字（`#eval` 实测；`n=4, k=2, stk=[]`）

`N = 16`、落点状态字 `84`、左带长 `6`；`16 ≠ 13`（≠ 单圈步数）。
-/

import PvsNP.SavitchEntryAligned
import PvsNP.SavitchLapRun
import PvsNP.SavitchAscendEntry
import PvsNP.SavitchRegression

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchBusRun

open SavitchStackTM SavitchRealTM SavitchRealTQBF2 SavitchBackMerge SavitchEnc13Shapes
  SavitchDriverBackFix SavitchPopAlignFix
  SavitchLapRun SavitchAscendEntry SavitchAscendAlign SavitchEntryAligned

/-! ## §1 入口出口（`realTM15p`）：`x = [false]` 8 步落 `popRd z0`，右带首格是空白 -/

/-- **入口出口逐字形**：`x = [false]`，`2·1+6 = 8` 步落 `popRd z0`（进位恰 `z0`），
左带空、头 `symOf z0`、右带 `[blankA]`。 -/
theorem entry_false_8 :
    realTM15p.run 8 (realTM15p.init [false])
      = (⟨st13 (.p11 (.p10 .popRd)) SG.z0, [], symOf SG.z0, [blankA]⟩
          : Cfg (Fin 108) Alph) := by
  rw [show 8 = 2 * ([false] : List Bool).length + 6 from rfl, entry_popRd false []]
  rfl

/-- **圈体入口逐字形**（`k = 0`，栈 `[z0]`，草稿 `[z0, z1]`）。 -/
theorem lap_entry_4_0 :
    (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .popRd)) SG.z0, [], symOf SG.z0,
          [symOf SG.z0, symOf SG.z1]⟩ := by
  rw [enc13_popRd]
  rfl

/-- **断点（验收 3 的口径事实）**：入口出口与圈体入口状态 / 左带 / 头格全同，
只差右带（`[blankA]` vs `[symOf z0, …]`），且 `blankA ≠ symOf z0`（`4 ≠ 2`）。 -/
theorem entry_eq_lap_except_right :
    (realTM15p.run 8 (realTM15p.init [false])).state
        = (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩
            : Cfg (Fin 108) Alph).state ∧
    (realTM15p.run 8 (realTM15p.init [false])).left =
        (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩
            : Cfg (Fin 108) Alph).left ∧
    (realTM15p.run 8 (realTM15p.init [false])).head =
        (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩
            : Cfg (Fin 108) Alph).head ∧
    (realTM15p.run 8 (realTM15p.init [false])).right = [blankA] ∧
    (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩
        : Cfg (Fin 108) Alph).right = [symOf SG.z0, symOf SG.z1] ∧
    (blankA : Alph) ≠ symOf SG.z0 := by
  rw [entry_false_8, lap_entry_4_0]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide

/-- **入口出口 ≠ 圈体入口**（右带第一格 `4 ≠ 2`，不是步数问题）。 -/
theorem entry_ne_lap_entry :
    realTM15p.run 8 (realTM15p.init [false]) ≠
      (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩
        : Cfg (Fin 108) Alph) := by
  rw [entry_false_8, lap_entry_4_0]
  intro h
  have hright : ([blankA] : List Alph) = [symOf SG.z0, symOf SG.z1] :=
    congrArg Cfg.right h
  exact absurd hright (by decide)

/-! ## §2 圈体出口形状（`rest = []`）：头 `blankA`、右带空，正好喂上升 -/

theorem lap_run_nil (n k : ℕ) (stk : List SG) :
    realTM15.run (k + 11)
      (enc13 n ⟨SG.z0, .p11 (.p10 .popRd), SG.z0 :: stk,
        SG.z0 :: (List.replicate k SG.z0 ++ [SG.z1])⟩)
      = ⟨st13 .bkJoin SG.z1,
          List.replicate (k + 2) (symOf SG.z1) ++ (SG.z0 :: stk).map symOf,
          blankA, []⟩ := by
  simpa using lap_run n k stk []

/-! ## §3 主定理（验收 1）：圈体 `k+11` + 上升 `3` = `k+14` 步到 `peekGo` -/

/-- 总线步数闭式（圈体入口起算）。 -/
def busSteps (k : ℕ) : ℕ := k + 14

/-- **`bus_run`**：圈体入口（`popRd`，栈 `z0 :: stk`，草稿 `z0^k z0 z1`）
→ 圈体（`realTM15`，`k+11`）→ 出口 `bkJoin z1` → 上升（`realTM15q`，`3`）
→ `peekGo bl`。总步数闭式 `k + 14`；落点右带为空（`md` 缺口见 L12t §6）。 -/
theorem bus_run (n k : ℕ) (stk : List SG) :
    realTM15q.run 3
      (realTM15.run (k + 11)
        (enc13 n ⟨SG.z0, .p11 (.p10 .popRd), SG.z0 :: stk,
          SG.z0 :: (List.replicate k SG.z0 ++ [SG.z1])⟩))
      = ⟨sPeek SG.bl,
          symOf SG.bl :: (List.replicate (k + 2) (symOf SG.z1)
            ++ (SG.z0 :: stk).map symOf),
          blankA, []⟩ := by
  rw [lap_run_nil, ascend_chain3]
  rfl

/-- 总线闭式在 `k = 2` 时 = **16**。 -/
theorem busSteps_two : busSteps 2 = 16 := rfl

/-! ## §4 步数账（验收 2）：`#eval` 实测 + `≠` -/

/-- 实例构型（`n=4, k=2, stk=[]`）：总线落点。 -/
def busInst : Cfg (Fin 108) Alph :=
  realTM15q.run 3
    (realTM15.run (2 + 11)
      (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0],
        SG.z0 :: (List.replicate 2 SG.z0 ++ [SG.z1])⟩))

#eval busSteps 2                   -- 16（总线步数）
#eval busInst.state.val            -- 84（落点状态字 = peekGo bl）
#eval busInst.left                 -- [0, 3, 3, 3, 3, 2]
#eval busInst.left.length          -- 6（左带长）

/-- 落点状态字 `84`（`peekGo bl`）。 -/
theorem bus_instance_state : busInst.state.val = 84 := by
  unfold busInst
  rw [bus_run]
  rfl

/-- 落点左带 `[0, 3, 3, 3, 3, 2]`（`base` 写回 `bl` + `k+2` 个 `z1` + 栈尾 `z0`）。 -/
theorem bus_instance_left : busInst.left = [0, 3, 3, 3, 3, 2] := by
  unfold busInst
  rw [bus_run]
  rfl

/-- 左带长 `6 = k + 4`（`k = 2`）。 -/
theorem bus_instance_left_len : busInst.left.length = 6 := by
  rw [bus_instance_left]
  rfl

/-- **验收 2 的 `≠`：总线 `16` ≠ 单圈 `13`**（确实多走了上升 3 步）。 -/
theorem bus_ne_lap : busSteps 2 ≠ lapSteps 2 := by
  unfold busSteps lapSteps
  decide

/-! ## §5 公理表 -/

#print axioms entry_false_8
#print axioms lap_entry_4_0
#print axioms entry_eq_lap_except_right
#print axioms entry_ne_lap_entry
#print axioms lap_run_nil
#print axioms bus_run
#print axioms busSteps_two
#print axioms bus_instance_state
#print axioms bus_instance_left
#print axioms bus_instance_left_len
#print axioms bus_ne_lap

end SavitchBusRun
end PvsNP
