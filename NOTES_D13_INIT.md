# D13：入口初始化桥 `initTM`（`PvsNP/InitBridge.lean`）

D12 的取数机 `coeffTM` 入口是**流形** `cfH 0 W (o^c ++ z :: rest)`；而流水线真实入口是
D8/D10 的**寄存器形** `roundIn a n L = cfH 0 L (hw^a ++ hx :: hw^n ++ [hz])`。
两者字母表不同（`hw`/`hx` vs `o`/`z`）、读头要求相同（都在右带首格、状态 0）。
本文件造一台**转码机**把前者变成后者，并把「桥 + 取数」串成一条流水线。

## 1. 两遍扫描

```
roundIn a n L = cfH 0 L [ hw^a  hx  hw^n  hz ]
   ↓ 第一遍（右行改写，状态 1）：hw ↦ o，hx ↦ z（=hz），终点 hz 掉头
   ↓   首格先被打成 MARK：原先是 hw → markO=hy；原先是 hx → markZ=hj
   ↓ 第二遍（左行归位，状态 2）：跳过 o/z，撞 MARK 复原成 o/z 并回到状态 0
cfH 0 L (o^a ++ z :: (o^n ++ [hz]))     ← 正是 coeffTM 的入口流形
```

**为什么需要 MARK**：流分隔符 `z` 就是空白 `hz`。左行归位时「空白」与「分隔符」不可分，
扫不到流左端。所以第一遍把**流首格**临时写成 `hy`/`hj`（记住首格原本是 `hw` 还是 `hx`），
归位撞上它就停在流的左端；这也是本文件唯一新增的符号用法（见 §4）。

机器状态：`0` 打标记并起读、`1` 右行改写、`2` 左行归位、`4` 是 accept=reject 哨（永远不进，
因为 `2` 在复原后直接回 `0`）。**状态 0 的兜底分支是 `(0,g,stay)`**：出口形是状态 0 的
不动点，所以多跑几步也不会变（步数恰好性因此可以写成单一闭式，见 §3 注）。

## 2. 交付（全部绿，`lake env lean` 独立编译通过）

| 定理 | 内容 | 公理 |
|---|---|---|
| `initBridge_run` | `run (2*(a+n)+3) (roundIn a n L) = cfH 0 L (o^a ++ z :: (o^n ++ [hz]))` | propext, Quot.sound |
| `initBridge_steps` | 同上，步数 `2*(a+n)+3` | propext, Quot.sound |
| `s1_run` | 状态 1 连扫 `j` 个 `hw` ↦ `ho`，左带累加 | propext |
| `s2_walk` | 状态 2 从左往右扫回：`|ws|+2` 步扫过 `ws`、复原 MARK、回状态 0 | propext |
| `s1_terminal` | 状态 1 撞终点 `hz`：掉头 + 归位 + 复原，`|ws|+2` 步 | propext |
| `readAll_run` | `readAllTM cs (cfH 0 W (blocks cs ++ rest)) = cfH 0 (wsOf cs W) rest` | propext |
| `pipeline_run_one` | 桥 + 单拍取数（只吃第一块 `a`） | propext, Quot.sound |
| `pipeline_run` | 桥 + `k=2` 拍（系数 `a`、`n`），出口显式 | propext, Quot.sound |

**步数**：`initBridge` 是 `2*(a+n)+3`——**线性于 `a+n`，与左带 `L` 长度无关**
（两条通用件对 `L`、`rest` 全参数化即为证）。整条流水线的多项式闭式不在本棒范围。

**`readAll_run` 的 k 拍**：`blocks cs = ⧺ c∈cs (o^c ++ [z])`；`k = cs.length`；
出口工作区 `wsOf cs W`（后读的在**外层**，即 `wsOf (c::cs) W = wsOf cs (hread :: hw^c ++ W)`），
流剩 `rest` 一格未动、状态 `0`（可继续下一段）。每拍 = `c+1` 步取块 + 1 步归位
（归位机 `rearmTM`：`δ _ g = (0,g,stay)`，`rearmTM_run_one` 已证）。

## 3. 与 D12 的接续

```lean
theorem pipeline_run_one :
  coeffTM.run (a+1) (initTM.run (2*(a+n)+3) (roundIn a n L))
    = cfH 2 (hread :: (hw^a ++ L)) (o^n ++ [hz])
```
即「寄存器形 → 流形 → 取数」三段串成一个等式，前提只有入口形本身。
`pipeline_run` 再叠 `k=2`（把 `a`、`n` 两个系数都读进工作区）。

## 4. 符号用途表（`ΓH = Fin 10`，10 个已全部被占，本文件只**复用**不新增）

`HeadTM3` 的十个格子：`hz=0 ho=1 hk1=2 hx=3 hk2=4 hy=5 hj=6 hm=7 hw=8 hs=9`。

| 符号 | 值 | `InitBridge` 里的用途 | 与谁冲突？ |
|---|---|---|---|
| `hz` | 0 | 空白 / 流分隔符 `z` / 终点格 | 无（本文件里 `z` 就是 `hz`） |
| `ho` | 1 | 系数格 `o`（改写目标） | 无 |
| `hw` | 8 | 输入侧计数格（`roundIn` 的 acc/模板块） | 无 |
| `hx` | 3 | 输入侧 acc 与模板之间的分隔符 | 无 |
| `markO` = `hy` | 5 | **流首格**临时标记：原先 `hw` | 仅 `HeadTM3` 内部另用，`CoeffStream` 未用 |
| `markZ` = `hj` | 6 | **流首格**临时标记：原先 `hx` | 同上 |
| `hm` | 7 | `CoeffStream.hread` 已占（取数机的「已读」标记）——**本文件不用它当别的** | 不碰 |
| `hk1`/`hk2`/`hs` | 2/4/9 | 本文件不用 | 不碰 |

> D12 报的坑：`hm` 已被 `hread`（已读标记）占用，本文件**没有**再拿 `hm` 当别的用途；
> 新增标记全部落在 `hy`、`hj` 两个（在两个命名空间里都没有被占的）格子上。
> 两者互不相等、也都 ≠ `ho/hz/hw/hx/hm`（`markZ_ne_markO` 等已用 `decide` 落实，
> 部分不等式直接用 `decide` 在证明里就地解开）。

## 5. 边界（本棒不做，留给后续）

- **整条流水线步数闭式**（桥 `2(a+n)+3` + k 拍 `Σ(cᵢ+1)+k` + `iterStep` 四段的总多项式）——没做。
- **终点 accept**：`hw^…` 全部读完后怎么判 accept——没做（取数机停机态 `2` 只是「这一格读完」）。
- **`iterStep` 出口复位**：`iterStep` 的出口是 `roundIn` 形（右带被重建、流被覆盖），
  所以「k 拍取数」在本文件里是**独立于 iterStep** 的（流是外部给的 `blocks cs`）；
  真正把 `iterStep` 每拍串上需要「出口再转码」的机，属于后续棒。
- `a=0` 时 `2*(a+n)+3` 比严格够用多 1 步（首格 `hx` 在状态 0 就打标记、少一次 `hx` 步），
  但因状态 0 是出口不动点，多出的 1 步是免费的，闭式仍统一。

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`；**未改任何已存在的 `.lean`**。
