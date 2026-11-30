# L151 · `addU` 抬到块编码带上（`mulRound` 的另一半零件）

**结论**：`addU` 已抬上块编码带，**`hhalt` 零前提消掉**（终点法，未做相位封闭）。
`PvsNP/MulVarAddEnc.lean`（235 行）`lake env lean` **EXIT=0**，
公理 ⊆ `{propext, Quot.sound}`（`#print axioms` 逐条核过），零 sorry / 零 admit。

## 1. 交付

| 定理 | 内容 | 状态 |
|---|---|---|
| `startCfg` / `endCfg` | 入口 / 出口配置（逐字对 `AddU.addU_run`） | ✅ |
| `addU_blockSim_full` | `blockSim_run_full` 实例化到 `addU`（`n` 步，`11n` 块步） | ✅ |
| `addU_onBlocks_run` | `11 * addSteps p q` 块步 = `bz` 编码后的 `endCfg`（显式 `hhalt`） | ✅ |
| `phaseB_pred` | 纯状态：相 B 走 `s+1` 步（差最后一步）状态仍 `2` | ✅ |
| `addSteps_pred` | `(addU.run (addSteps p q - 1) (startCfg p q L)).state = 2` | ✅ |
| `addU_hhalt` | **零前提** `hhalt`（终点法：`2 ≠ 9, 99`） | ✅ |
| `addU_onBlocks_run'` | **无条件**块带模拟 | ✅ |
| `addU_onBlocks_run_dec` / `_dec'` | 解码回 `ΓH`：左带 `hz::L ++ hz^{i'}`、右带 `hw^{p+q} ++ hz^{j'+1}` | ✅ |
| `addSteps_{0_0,1_1,2_2}` + `addU_onBlocks_run_{1_1,2_2}` | 具体实例（直接吃无条件版） | ✅ |

## 2. 步数与出口带形（给 `mulRound` 的接口）

* `addSteps p q = 2*(p+q) + 3`（线性，来自 `AddU.addSteps`）。
* 入口：`cfH 0 L (hw^p ++ hx :: hw^q ++ [hz])`
* 出口：`cfH 9 (hz :: L) (hw^{p+q} ++ [hz])`
  —— 输出块是**一整段连续 `hw`**，读头停块首，左带只比入口多 **1 格空白**
  （被吃掉的块首格 / `hx`）。这是 `mulRound` 要接的落点形状。
* 块带：`(blockSim addU encBlk decBlk).run (11 * addSteps p q)` 从
  `bz addU encBlk (padCfg addU (startCfg p q L) N N)`（`N = addSteps p q`）
  到 `bz addU encBlk (padCfg addU (endCfg p q L) i' j')`，`i' j' ≤ N`；
  解码后补白全是 `hz`（`addU.blank = hz`，与 `mulU` 同款约定）。

## 3. `hhalt` 怎么消的（关键：不加相位账）

按 L149 的教训：`addU` **会停机**（末步必进 `9`），严格封闭集不存在 ⇒ 走框架 B
`MulVarHalt.no_halt_of_endpoint`。只需一条纯状态引理：

```
addSteps_pred : (addU.run (addSteps p q - 1) (startCfg p q L)).state = 2
```

证明 = `addU_run` 自己的分相拆法，但只跑 `-1` 步：
`phaseA_p0/p1` 跑完进 `cfH 1 ...`，再接 `phaseB_pred`（相 B 去掉最后一步）。

`phaseB_pred` 两种情形：
* `s = 0`：只有转身 1 步（`d1_hz`）→ 状态 `2`；
* `s = s'+1`：转身 1 步 + `walkL_hz s'`（`s'+1` 步）→ 状态 `2`。

然后 `2 ≠ addU.accept (9)`、`2 ≠ addU.reject (99)`（`decide`）⇒ `no_halt_of_endpoint`
给 `∀ j < addSteps p q, ¬ halted`。**没有一行带子形状归纳**（除了 `phaseB_pred` 里的
`walkL_hz` 复用，这已是现成引理）。

## 4. 与 `mulU` 侧的对称性

| | `mulU`（L145/L149） | `addU`（L151） |
|---|---|---|
| 步数 | `mulSteps a b`（`MulU.mulSteps`） | `addSteps p q = 2(p+q)+3` |
| 出口 | `cfH 9 (hz^{a+b+1} ++ L) (hw^{ab} ++ [hz])` | `cfH 9 (hz :: L) (hw^{p+q} ++ [hz])` |
| `hhalt` 来源 | `MulUHsafe.mulU_hsafe`（264 行现成） | 本文件 `addU_hhalt`（30 行，终点法现搭） |
| 块步 | `11 * mulSteps` | `11 * addSteps` |

两条都是 `11n` 块步、`bz`/`padCfg`/`encBlk`/`decBlk`（`BlankNorm.Enc10`）同一套编码，
`mulRound` 可以按同一模式把两者串起来（乘法段 → 归一 → 加法段）。

## 5. 未做 / 遗留

* 未碰 `MulVarRound.lean`、`UniversalEngineGuards.lean`、`UniversalStep6Halt.lean`。
* `addU_onBlocks_run_dec` 的 `decTape/decTapeL` 直接复用 `MulUEnc` 的同名定义（选择性 `open`），
  未重复定义。
* `MulVarAddEnc.olean` 已用 `lake env lean -o` 落盘（供下游 `import`）。
