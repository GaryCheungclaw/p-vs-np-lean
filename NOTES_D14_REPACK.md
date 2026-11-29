# D14：出口再转码机 `repackTM`（`PvsNP/IterRepack.lean`）

D13 的 `initTM` 把**入口形** `roundIn a n L` 转成取数流形；`iterStep`（D10）的**出口**
也是 `roundIn` 形——右带被整块重建、上一拍的流被覆盖，所以「k 拍取数」和 `iterStep`
此前各走各的。本文件把同一台改写机用到 `iterStep` 的出口上，第一次把「一拍 + 取数」
串在一条等式里。

## 1. 一句话

```
iterStep 出口： roundIn a' n L' = cfH 0 L' (hw^a' ++ hx :: hw^n ++ [hz])     ← 流是 hw/hx 字母
再转码（initTM 本体）： 2*(a'+n)+3 步
→ cfH 0 L' (blocks [a', n] ++ [])                                            ← 下一拍取数入口
   （工作区 L' + 未读流 blocks [a',n]：a' 与 n 两块系数，正好是 coeffTM 的 o/z 字母）
```

**为什么不是新机器**：出口形与入口形是同一个 `roundIn`，所以再转码就是 `initTM` 本身
（`repackTM := InitBridge.initTM`）。本文件**不新增任何符号用途**，`hy/hj/hm` 一律不碰。

## 2. 交付（全部绿，`lake env lean PvsNP/IterRepack.lean` 独立通过）

| 定理 | 内容 | 公理 |
|---|---|---|
| `repack_run` | `run (2*(a+n)+3) (roundIn a n L) = cfH 0 L (blocks [a,n] ++ [])` | propext, Quot.sound |
| `repack_steps` | 同上，步数写开 `2*(a+n)+3` | propext, Quot.sound |
| `repack_noHalt` | 从 `roundIn` 形出发任意步都 `¬ halted`（状态恒 ∈ {0,1,2}） | propext, Quot.sound |
| `repack_run_state` | 任意步后状态 ∈ {0,1,2}（`4` 不可达） | propext |
| `repack_stay` | 出口形（`ho`/`hz` 打头）是**不动点**：多跑 `k` 步不变 | propext |
| `fullStep_run` | **`iterStep` ▸ 再转码** = 下一拍入口：`fullStep a n c (roundIn a n L) = cfH 0 (hz :: hz^{a+n+1} ++ L) (blocks [a*n+c, n] ++ [])` | propext, Classical.choice, Quot.sound |
| `fullStep_take_run` | 再接一拍取数：`readAllTM [a*n+c, n] (fullStep …) = cfH 0 (wsOf [a*n+c, n] (hz :: hz^{a+n+1} ++ L)) []` | 同上 |
| `fullStepsK_run` | **`K` 拍**：`repack (runK n c K a (roundIn a n L)) = cfH 0 (hzPrefixK n c K a ++ L) (blocks [accK n c K a, n] ++ [])` | 同上 |

**步数**（全是闭式、线性或沿用 `iterStep` 的四段）：
- `repackSteps a n = 2*(a+n)+3`（线性于 `a+n`，与左带 `L` 无关，D13 已证）；
- `fullStepSteps a n c = iterStepSteps a n c + repackSteps (a*n+c) n`；
- `fullTakeSteps a n c = fullStepSteps a n c + (a*n+c+2) + (n+2)`（两拍 coeffTM + 两次 rearm）；
- `fullStepsKSteps n c K a = iterStepsK n c K a + repackSteps (accK n c K a) n`。

## 3. `noHalt` 的构造

`repackTM` 的 accept = reject = 4，且 `initδ` 的输出状态只可能 0/1/2（`repack_δ_state`，
对 `initδ` 逐分支 `split`）。于是 `repack_run_state` 从状态 0 出发归纳：状态恒 ∈ {0,1,2}，
`4 ∉ {0,1,2}`（`omega`）→ `¬ halted`。这是「再转码不会被误判停机」的机器级保证。

## 4. 与 D13 的接口关系

```
D13:  roundIn ──initTM──► 流形 ──readAll──► 工作区          （入口 → 取数）
D14:  roundIn ──iterStep──► roundIn ──repack(=initTM)──► 流形 ──readAll──► 工作区
                                                              └─ 下一拍入口（工作区 + 未读流）
```

`fullStep_run` 的前提**只有**入口形 `roundIn a n L`：`c` 是外给的系数（外部流逐拍提供），
`a`、`n` 是入口形自带的两个计数块。出口左带 `hz :: hz^{a+n+1} ++ L` 是 `iterStep` 自己
累出来的公共草稿区（D10 的 `hornerIterStep_run` 口径），本文件原样带出、不改。

## 5. 边界（留给后续）

- **取数 → 再转码的反向**：`cfH 0 W []`（取数后的平铺工作区）→ `roundIn a' n L'` 需要
  「一元块合成单块」的**逆转码**（把 `hread::hw^a` 等块压成一个 `hw^a'`），本文件没做；
  所以 D14 的循环是「`iterStep` 每拍 + 再转码 + 取数」，而不是「取数 → 写回入口形」的闭环。
- **整条流水线步数闭式**（含取数与逆转码）——未做。
- **终点 accept**（流读空后判停）——未做（沿 D13）。

零 sorry、零 admit；公理 ⊆ {propext, Quot.sound, Classical.choice}；已存在 `.lean` 一个字未改。
