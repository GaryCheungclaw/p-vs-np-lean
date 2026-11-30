# L222 · `blockSim` 格类型泛化到 `G := Fin 4`（方案①第一片）

新文件：`PvsNP/MulVarBlockSim4.lean`（570 行，namespace `PvsNP.BlockSim4`）。
**未改任何已存在 `.lean`。**

## 做了什么

1. **逐字转写 L134 的 11 步机制**，格类型 `Option Bool`（3 值）→ `Fin 4`（4 值）：
   - `Blk4f`（4 格块，每格 `Fin 4`）、`encList4` / `encLeft4`（一块 = 4 格）
   - `Ph`（相位 r0..m3 + halt 壳，**原样未动**）、`BState Q Γ`（内层字母表 Γ 仍是自由参数）
   - `blockSim4 : TM (BState Q Γ) (Fin 4)`，`δ` 骨架与 L134 逐字一致
   - 三条单步原型 `bsStepR/L/S`（只把 `Option Bool` 换成 `Fin 4`）
   - `bz` / `st0` / `Safe` 原样
   - `bz_run_7`（读块 4 + 写块 3）、`bz_moveL/R/S`（跨块 4 步）、`bz_step`（7+4 = 11）、
     `blockSim4_run`（`n` 个 M 步 = `11*n` 步，内部安全前提下）
2. **11 步结构不失效（本卡核心）**：
   - `bs4_steps_const : (11:ℕ) = 7 + 4`（`rfl`）
   - `bs4_step_run`：一个 `M` 步 = 恰好 11 个 `blockSim4` 步，复原到 `bz`
     （= `bz_step` 的对外名；公理 `[propext]`）
   - `blockSim4_run`：`n` 步归纳闭合（公理 `[propext]`）
3. **`padCfgLR` 的格数账**（整块 pad，不破 11 步对齐）：
   - `cells c = |left| + 1 + |right|`
   - `padCfgLR c = ⟨state, left ++ LLLL, head, right ++ RRRR⟩`（`sL⁴` / `sR⁴`）
   - `padCfgLR_cells : cells (padCfgLR c) = cells c + 8`
   - `padCfgLR_cells_mod4 : % 4` 不变（对齐不破）
   - `padCfgLR_aligned : 4k+1 → 4(k+2)+1`
   - `encList4_length` / `encLeft4_length`：一块 = 4 格
   - `cells_bz : cells (bz …) = 4 * (块数)`（head 在块首 ⇒ 4 的倍数）
   - `cells_bz_pad_mod4 : cells (padCfgLR (bz …)) % 4 = 0`

## 四符号命名（`ι := id`）

`sL = 0`（左标记）、`sR = 1`（右标记）、`sZ = 2`（bit 0）、`sO = 3`（bit 1）；
`inp := fun b => if b then sO else sZ`。状态暂存 `c0 c1 c2` 默认值 `none` → `0`（`sL`，
读块 4 步内必被覆盖，不影响语义）。

## 判据

- 零 `sorry` / 零 `admit`
- `#print axioms`：`bs4_step_run [propext]`、`bs4_steps_const []`、`blockSim4_run [propext]`、
  `cells_bz_pad_mod4 [propext, Quot.sound]`、`padCfgLR_cells_mod4 [propext, Quot.sound]`
  —— 均在允许集 `{propext, Classical.choice, Quot.sound}` 内
- gate：`lake env lean PvsNP/MulVarBlockSim4.lean` → EXIT=0（仅 `if_neg` 弃用告警等）

## 剩下什么（本卡边界之外）

1. **走出已写区的边界情形**：右端补空白块需要 `e M.blank = ⟨0,0,0,0⟩` + 右端空白规范化；
   这正是 `padCfgLR`（`LLLL`/`RRRR` 整块）要接的口——本卡只给了格数账，**还没证
   `blockSim4.step` 在 pad 块上的行为**（即「模拟器撞到 pad 块时按约定停机/转头」）。
2. **源→目标字母表映射**：`TranscribeSpec` 里 4 符号→块编码的逐字转写（~40 条）本卡只做了
   机制层，未接 L218 的 `ιlive`/`pack` 具体编码。
3. `SpaceDecider.m` 接口对接（L220 已判「不破」，但要在代码里实例化才见真章）。
