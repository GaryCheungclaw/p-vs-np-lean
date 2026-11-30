# L197 · OTM 层接线：块级单步相 → `encCfg` / oracle / 空间恰 `E`

> 新文件 `PvsNP/InterpBMachineOTM.lean`；**未改任何已存在 `.lean`**。
> gate：`lake env lean PvsNP/InterpBMachineOTM.lean` → **EXIT=0**，零 error。
> 公理 ⊆ `[propext, Quot.sound]`（`#print axioms` 19 条全部只依赖这两条；未用 `Classical.choice`）。
> 零 `sorry` / 零 `admit`。

## 0. 一句话

L196 在**块机层面**证死了 5′（`11` 步 = 被模拟一步，形状复原）。但那层只有
`Cfg (BState Q Γ) (Option Bool)`，没接到段 2 真正吃的三样：**编码层 `encCfg`**、
**oracle 接口（`OCfg`）**、**空间精确 `= E`**（`acceptsInSpace` 非单调，`≤` 不行）。
本文件只做**接线**：把 4 段搬运上去，一条 `def … : Prop` 收口并真证；
整机构造**一字未动**（明确记成仍缺的 `OTMStepCore`）。

## 1. 空间：**精确等式**（不是 `≤`）

`Cfg.space c = c.left.length + 1 + c.right.length`（`SpaceSim` 的定义）。

| 定理 | 等式 | 凭据 |
|---|---|---|
| `stepPhaseIn_space` | `(stepPhaseIn M e c i j).space = 4 * c.space + 4 * (i + j)` | 每格换 4 格：`4(|l|+i)+1+(3+4(|r|+j))`，`+4` 与 `4·c.space` 对齐 |
| `otmStep_space_encode` | `(encCfg p c).space = c.space` | `space_encCfg`（外层编码零开销） |
| `otmGlue_space` | `(otmGlue p c inner sep).space = c.space + inner.length + 1` | `glueCfg_space`（三区 = 三段长 + 2）+ `space_encCfg` |
| `otmStep_space_budget` | `∃ inner, inner.length = \|x\|^E + E ∧ space = c.space + (\|x\|^E+E) + 1` | 取 `inner = replicate (|x|^E+E) sep` |

关键点：三区（外层编码 ‖ 分隔 ‖ 内层区）并排单带放，**只多分隔那 1 格**——
`glueCfg_space` 给的是 `a.len + b.len + c.len + 2`，配合 `encCfg` 的 `left.len+1+right.len = c.space`
消去后正好 `c.space + inner.len + 1`。这就是段 2「声明空间恰为预算 `n^E+E`」那一格的可证形状
（`otmStep_space_budget`）。

## 2. 步数：`11 * k` + 常数开销（开销为 0 归别的相）

| 定理 | 内容 |
|---|---|
| `stepPhase_run_otm` | 块级 `stepPhase_run` 搬到 OTM（`M.toTM`）：`11` 步 = OTM 一步，补白每侧减 ≤1 |
| `otmStep_run` | **主交付**：`11 * n` 步从 `stepPhaseIn … n n` → `stepPhaseOut … (M.toTM.run n c) i j`，且 `ph = r0`、`q = (M.toTM.run n c).state`（`i,j ≤ n`） |
| `otmStep_run_encState` | **配置级**：`stateDecode (encCfg p (M.toTM.run n c)).state = Sum.inl (p, 块机 q)` —— 块级 `q` 在编码层状态桥上读出就是 `(p, M.run n 的状态)` |
| `otmStep_loop` | `k ≤ n` 循环版（形状复原 ∧ `i,j ≤ n ∧ i+k ≥ n ∧ j+k ≥ n` ∧ `ph=r0` ∧ `q`） |
| `otmStep_steps_const` | `∃ κ = 11`，`11 * n = κ * n`，与带长/块数无关 |

即任务 1 的字面形状 `encCfg p c → encCfg p (M.run k c)`：由 `otmStep_run_encState` 兑现
（状态分量逐字对上；带分量由 `otmStep_run` 的 `stepPhaseOut = bz (padCfg (M.run n c) i j)` 给出）。
步数常数开销为 0（初始化 `|x|+1+N` 归 4′、写回 ≤8 归 6′，不在本相）。

## 3. oracle 调用点对齐

`OTM.ostep`（`Relativization`）三分支：停机 → 原样；`ask` → `answer c (O c.buf)`；其余 → `plain`。

| 定理 | 内容 |
|---|---|
| `ostep_decomp` | 三分支分解（`rfl`） |
| `ostep_cfg_notask` | 不停机且 `state ≠ ask`：`(M.ostep O c).cfg = M.toTM.step c.cfg`（纸带步） |
| `ostep_cfg_ask` | `ask` 处：`cfg = {c.cfg with state := if O c.buf then yes else no}` ∧ `buf = []`（**不动纸带**） |
| `answer_tape` | `answer` 只改状态：`left/head/right` 逐字不动、`buf = []` |
| `answer_encCfg_tape` | **编码层**：`encCfg p (answer …).cfg` 的三区 `left/head/right` 不变，状态解码 = `Sum.inl (p, yes/no)`（经 `stateDecode_outerState`，即 `bridge_bundle` 的状态桥） |
| `otmStep_nonask` | **一次真正的 OTM 步**：非 `ask` 点，`11` 步块机 = `M.ostep` 的纸带步且形状复原 |

所以接线是：**普通态走块机（11 步）**，**`ask` 处岔到 oracle 应答（0 块机步，只改状态/缓冲）**。
本卡给出两条调用点引理 + 编码层的纸带不变性；机器里怎么记账（相位/缓冲落带）归 `OTMStepCore`。

## 4. 义务收窄（`def … : Prop`，已真证）

```lean
def OTMStepWiring : Prop :=
   (∀ k m M e dec, (∀ g, dec (e g) = g) → StepPhaseObligation M.toTM e dec)          -- ① 块机模拟
 ∧ (∀ k m M O c, ¬halted → state ≠ ask → (M.ostep O c).cfg = M.toTM.step c.cfg)       -- ② oracle 对齐
 ∧ (∀ k m P ki ctrl B p c inner sep, (otmGlue …).space = c.space + inner.length + 1)  -- ③ 空间精确

theorem otmStepWiring_holds : OTMStepWiring   -- 真证（三件分别 stepPhaseObligation_holds / ostep_cfg_notask / otmGlue_space）

def OTMStepCore : Prop := Seg2MachinePending                                          -- 仍缺：整机构造

theorem seg2MachinePending_split :
  Seg2MachinePending ↔ OTMStepWiring ∧ OTMStepCore
```

**诚实边界**：`seg2MachinePending_split` 是**记账分解**，不是进展——右边第一件（接线）已证，
第二件 `OTMStepCore` 与 `Seg2MachinePending` 逐字相同（整机 `s.M`：逐位模拟 + 相位记账 +
`ask` 分支 + 接受判据 + 声明空间恰取 `E`）。本卡**没有**、也不能声称动了整机构造。

## 5. 判据

* 零 `sorry` / 零 `admit`；
* `#print axioms`：19 条全部 ⊆ `[propext, Quot.sound]`（`otmStep_steps_const` / `ostep_decomp` /
  `ostep_cfg_notask` / `ostep_cfg_ask` 无公理；其余只 `propext`，部分加 `Quot.sound`）；
* 未改任何已存在 `.lean`；未 `lake build`，只 `lake env lean` 本文件。
