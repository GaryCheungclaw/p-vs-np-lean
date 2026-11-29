# D12：系数流地址机 `coeffTM`（`PvsNP/CoeffStream.lean`）

接 D11 的 `runKs`（要一串系数 `cs`）与 `polyEval_run`。D11 的缺口：**系数在带上，得先读出来**。
本文件造这台取数机，并把它的出口形接到 `iterStep` 上。

## 1. 带子分带（本文件的「流形」定义）

```
[   工作区   ]                 [       系数流       ]
 hw^c₀ hm hw^c₁ hm …  |cursor|  o^c z o^c' z o^c'' z …
```

- 一格系数 = 一个一元块 `o^c`，块后跟分隔符 `z`。空系数（`c = 0`）就是相邻两个 `z`，
  自然表示，不需要特判。
- 游标 = 工作区与流的分界 = 下一个未读块的首格。
- 读一格：块内 `c` 个 `o` 改写成 `hw`（往左推入工作区），块后那个 `z` 改写成 `hm`（已读标记）。
  于是「工作区」= 已读块拼成的 `hw^…`（夹 `hm`），「打过标记的流」= 剩下的 `o^…z…`。

⚠️ `ΓH = Fin 10` 的十个符号在 `HeadTM3` 里已经用完，本文件复用 `hm`（7）当已读标记；
语义与旧文件不同，只在 `CoeffStream` 命名空间内使用。

## 2. 机器

状态 `0`：跳过工作区（`hw`、`hm` 各右移）；撞 `o` → 状态 `1` 并把该格打 `hw`；
撞 `z`（空块）→ 状态 `2` 并打 `hm`。状态 `1`：`o → hw` 继续；其它（即 `z`）→ 状态 `2` 打 `hm`。
状态 `2` = accept = reject（停机，`TM.step` 冻结）。

## 3. 交付

| 定理 | 内容 | 公理 |
|---|---|---|
| `coeffTM_run` | `run (c+1) (cfH 0 W (o^c ++ z :: rest)) = cfH 2 (hm :: hw^c ++ W) rest` | propext |
| `coeffTM_run_steps` | 同上，步数展开成 `c+1` | propext |
| `coeffTM_run_slack` | 多跑几步结果不变（`c+1` 是恰好够用） | propext |
| `countHw_run` | 工作区数 `hw` = `c + 旧值` | propext, Quot.sound |
| `countHw_run_pure` | 干净工作区上读回来正是 `c` | propext, Quot.sound |
| `iterStepWithStream_run` | 取数出口形直接喂 `iterStep a n c`，前提只有流形 | propext |
| `iterStepWithStream_next` | 第 2 拍的入口形由第 1 拍产出（`W' = hm :: hw^c ++ W`） | propext |
| `iterStepWithStream_two` | 两拍复合（只依赖 `W`、`S`） | propext |

**步数**：`coeffTMSteps c = c + 1`，即「走到游标 + 扫过当前块」，线性于当前位置，
与工作区长度、流剩余长度都无关（`coeffTM_run` 对 `W`、`rest` 全参数化即为证）。

`decide` 小例（`§7`，5 条）：流长 1（`c=2`）、流长 2 读第 0/1 块、流长 3 读第 2 块、空块 `c=0`。

## 4. 接续（逐拍喂）

```lean
def iterStepWithStream (a n c : ℕ) (X) := iterStep a n c (coeffTM.run (c+1) X)
iterStepWithStream_run :  iterStepWithStream a n c (cfH 0 W (o^c ++ z :: rest))
                        = iterStep a n c (cfH 2 (hm :: hw^c ++ W) rest)
```

要点：**前提只有流形**（`W` 任意已读区、`rest` 流剩余部分，零额外假设）。
两拍能串，是因为第 1 拍的工作区形状 `hm :: hw^c ++ W` 正好是第 2 拍的 `W`（`iterStepWithStream_next`）。

## 5. 边界（本线不做）

- **入口初始化**：`roundIn a n L` 形 → `cfH 0 W (o^c z …)` 形的桥（D13）。
  因此 `iterStep` 的出口（`roundIn (a*n+c) n …`）**还不能**直接当作下一拍的入口；
  `iterStepWithStream_two` 串的是「取数侧」两拍，不含中间 iterStep 的出口复位。
- **步数闭式**：整条流水线（取数 + iterStep 四段）的总步数闭式未做。
- **终点 accept**：`hw^… ` 全部读完后怎么判 accept 未做（本机停机状态 `2` 只是「这一格读完了」）。

零 sorry、零 admit；未改任何已存在的 `.lean`。
