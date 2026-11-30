# L196 · δ 整机 5′ 单步相（第一块）：跑完「被模拟机一步」回到单步相入口

> 新文件 `PvsNP/InterpBMachineStep.lean`；**未改任何已存在 `.lean`**。
> gate：`lake env lean PvsNP/InterpBMachineStep.lean` → **EXIT=0**，零 error。
> 公理 ⊆ `[propext, Quot.sound]`（`#print axioms` 输出见文件尾，10 条全部只依赖这两条）。
> 零 `sorry` / 零 `admit`。

## 0. 一句话

5′ 单步相是 **「块机跑 11 步 = 被模拟机一步」的循环**：入口与出口是**同一形状**
（块编码带 + 两侧空白补白、读头在块首、相位 `r0`），所以「出口即入口」；
且这一层**恒真**（任意可解码编码），因此它是 `Residual` 里**已经被划掉**的那一块。

## 1. 入口/出口形状

```lean
stepPhaseIn  M e c i j  := bz M e (padCfg M c i j)   -- 形状 + 状态
stepPhaseOut M e c' i' j' := bz M e (padCfg M c' i' j')  -- 同一函数（出口=入口）
```

* 形状：`left = encLeft4 e (c.left ++ blank^i)`，`head = (e c.head).c0`，
  `right = (e c.head).c1 :: c2 :: c3 :: encList4 e (c.right ++ blank^j)`；
* 状态：`ph = Ph.r0`（入口相位）、`q = c.state`（被模拟机状态）、暂存清空、`dir = stay`。

逐字段展开的 `@[simp]` 引理全部 `rfl` 级：`stepPhaseIn_state/_ph/_q/_left/_head/_right`、
`stepPhaseOut_ph/_q`、`stepPhaseOut_eq_in`（出口 = 入口，`rfl`）。

## 2. 主定理

| 定理 | 内容 |
|---|---|
| `stepPhase_run` | **恰好 11 步**：`stepPhaseIn M e c i j → stepPhaseOut M e (M.step c) i' j'`；补白 `i' ≤ i`、`j' ≤ j`、`i ≤ i'+1`、`j ≤ j'+1`（只减不增、每步最多吃一格）。底层 = `BlankNorm.bz_step_pad` |
| `stepPhase_run_ph` | 相位循环：任意 `ph = r0` 的格局跑 11 步后仍 `r0`（`phStep_mul11`） |
| `stepPhase_run_many` | `11 * n` 步：`stepPhaseIn M e c n n → stepPhaseOut M e (M.run n c) i' j'`（`i',j' ≤ n`），底层 = `blockSim_run_full` |
| `stepPhase_loop_inv` | 循环不变量全包：形状复原 ∧ `i,j ≤ n ∧ i+k ≥ n ∧ j+k ≥ n`（补白永不耗光）∧ `ph = r0` ∧ `q = (M.run k c).state` |
| `stepPhase_steps_const` | `∃ κ = 11`，每被模拟一步恰好 κ 个块机步 |
| `stepPhase_total_steps_shape` | `11 * k = κ * k`，`κ = 11` |

### 步数口径（按 L190 的「不许写线性」）

* **每被模拟步 = 常数 11**（4 读 + 3 写 + 4 跨块），**与带上编码块数无关**；
* 编码块数 `= 4 * w.length`（`MulVarBits.encList_length`），只决定**带长/空间**，
  不决定步数——单步相没有「按块数线性」的成本，也没有「线性总账」的说法；
* 循环 `k` 次总步数 `= 11 * k`（对 `k` 线性，常数 11）。**未**声称任何关于带长/块数的线性或
  多项式总账（那是 §6 之外的事，且 5′ 本来就不需要）。

## 3. `Residual` 的 5′ 部分：收窄成 `def … : Prop` 并真证

```lean
def StepPhaseObligation     M e dec : Prop  -- 单步：11 步回同形状、推进 M.step、补白减 ≤1
def StepPhaseLoopObligation M e dec : Prop  -- k 步：11k 步回入口、形状复原、相位 r0
def StepPhasePart : Prop                    -- 全称版：∀ M, ∀ 可解码编码，上面两条都成立
```

* `stepPhaseObligation_holds` / `stepPhaseLoopObligation_holds`：对**任意** `M : TM Q Γ`、
  任意 `e : Γ → Blk4`、`dec`（只要 `dec ∘ e = id`）**真证**；
* `stepPhasePart_holds : StepPhasePart`：真命题；
* `residual_iff_residual_and_stepPhase`：`Residual → Residual ∧ StepPhasePart`
  ⇒ 5′ 在 `Residual` 里不贡献任何剩余义务（已证为真，可从缺口里划掉）；
* `mulU_stepPhase_holds`：具体到 `MulU.mulU` + `enc10/encBlk/decBlk`（L141 `decBlk_encBlk`）。

## 4. 这卡**没做**什么（诚实边界）

1. **没碰 4′ 初始化（L192 在做）与 6′ 写回的内容层**（后者 L187 只闭了状态层）。
2. **没有**把 `StepPhasePart` 直接接进 `Seg2Machine`：`Seg2Machine` 是 **OTM 级**
   （`encCfg`/oracle 当场跑/声明空间恰 `E`），其「一步」的机器与这里的 `blockSim` 不是同一台；
   本卡只证明「块模拟机层面的单步相」已闭，OTM 接线（相位记账、`q`↔`encCfg` 对应、
   空间恰 `E`）仍是 `Seg2MachinePending` 的实质内容。**不声称**整机已闭。
3. 补白 `1 ≤ i, j` 是单步的前提（`stepPhaseIn` 两侧留空），循环版用 `n` 格补白且
   `i + k ≥ n` 保证 `k ≤ n` 步内不会耗尽——这是 `blockSim_run_aux` 的既有不变量，未新增假设。
4. 没有写「步数线性」类命题；步数只有 `11 * k` 这一条常数倍口径。

## 5. 下一步（建议）

* 把 4′ 的产物（`Seg1` 计数器落带 + 初始化）与本卡的入口形状对齐：`init x ⟶ stepPhaseIn`；
* 6′ 写回的**内容层**若要接，需要一条「区域内保内容」的带能力命题（L194 §2.1 已指出
  `Seg3ContentRelocateSpec` 空洞的成因）；
* 整机剩下的实质仍是 `Seg2MachinePending` 的 OTM 接线与空间恰 `E`——5′ 已不再是它的一部分。
