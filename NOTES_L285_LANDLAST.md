# L285B · `land_round_last`（任务 B）：`ws = [s]` 退化尾

**状态：`lake env lean` EXIT=0，零 sorry，公理 ⊆ {propext, Classical.choice, Quot.sound}。**
文件：`PvsNP/InterpBTranscribeFin4Last.lean`（100 行，新建；未改任何已有 `.lean`）。

## 结论

`land_round_last` 的**可证形态**是：`ws = [s]` 这一档**只有在尾巴 `T` 形如
`g :: sep :: sep :: sep :: T''` 时**才落进轮机制 —— 因为 `regSeq` 给每个符号强制 3 个 `sep`，
而 `land_step_run` 展开完 `s` 后必须读到「下一符号 `g` + 它的 3 个 `sep`」。

核心是一条**纸带身份**：

```
seedCfg sep mark pad [s] (g :: sep :: sep :: sep :: T'') B
  = seedCfg sep mark pad (s :: g :: []) T'' B            （seedCfg_phantom_last）
```

两条左带都是 `T''.rev ++ [sep,sep,sep,g,sep,sep,sep,s,mark] ++ B`，逐格相同。
于是 `ws=[s]` 的单符号尾轮 = `land_round_run` 在 `rest := []` 上的实例，由 `land_round_step` 直出。

## 定理清单

| 定理 | 内容 |
|---|---|
| `seedCfg_phantom_last` | `seedCfg … [s] (g sep³ T'') B = seedCfg … (s::g::[]) T'' B`（纸带身份） |
| **`land_round_last`** | 入口 `seedCfg … [s] (g sep³ T'') B` 走一轮 ⇒ `seedCfg … [g] (T''++[sep,sep]) (Bstep … s B)` |
| `land_round_last_first` | 上条 `B = []` 的实例 |

## 未覆盖（诚实口径）

1. **`T = []` 或 `T` 不以 `g :: sep :: sep :: sep` 开头**：`seedCfg … [s] T B` 与任何
   `seedCfg … (s::g::rest) T' B` 左带形状/长度都对不上（差 3 个 `sep`），
   故 `land_round_last` 的 `hdecomp` 前提不成立 —— **这一档不给结论**。
   机器实际会把 `T` 头当 `g`、把后面 3 格当 `g` 的 `sep`，纸带错位，不是合法轮。
2. **真正的「最后一轮后 `ws = []`」**：需要与 `compact8TM` 的收尾相衔接（另一条链），
   本文件不声称。`ws=[]` 时轮机制无「下一符号」，属另一类退化，未处理。
3. 成本/步数：本轮步数口径仍是 L263 的「每轮 `16|ws|+4|T|+17`」（`|ws|=1` 时 `33`），
   `land_one_steps` 已有；本文件只做 `run` 等式（`roundStep` 是纯 def 组合，步数在 L263 记账层）。

## 手法说明

任务提示「可用 `compact8TM` 收尾」：`compact8TM` 的 `final_run`（末轮数据恰 4 格）是
「显式末轮闭式」的样板；本文件的对应物是 `seedCfg_phantom_last`（把退化入口**显式**对到
合法入口上），比硬搬 `compact8TM` 更贴当前 `seedCfg` 抽象层。
