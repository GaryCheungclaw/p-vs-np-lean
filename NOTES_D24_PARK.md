# NOTES D24：流的停放 / 换道机（`parkTM` / `unparkTM`）

新文件 `PvsNP/StreamPark.lean`（只新增，未改任何已有 `.lean`）。

## 1. 问题（D23 留下的唯一硬件缺口）

`coeffTM` 读完一块的出口：

```
cfH 2 (hread :: hw^c ++ W) rest            -- 左带 = hread 紧贴读头，工作块在其内侧
```

`rest`（未读流）在**右带**读头处。而 `reencodeTM` / `mulU` / `roundMove` / `addU`
的入口都要求右带恰为 `hw^m ++ [hz]`（块后全空）。单带机**不能删格**，所以要么把流挪走，
要么把工作块搬到流的另一侧（要复制）。

## 2. 语义要点（上一棒踩过的坑，已按此设计）

`cfH q L (a :: R)` 里 `L` 是**读头相邻格在前**（stack 顶 = 紧贴读头那格）。
所以「读头右移一格」= 把原读头格**推到左带最前**。这就是 `parkTM` 的全部动作。

## 3. 两台机

| 项 | 内容 |
|---|---|
| `parkTM` | `δ q g = (q, g, right)`：只位移、不回写值、**状态不变**；`accept = reject = 1` |
| **`parkTM_run`** ✅ | `run |rest| (cfH q L rest) = cfH q (rest.reverse ++ L) []`，前提仅 `q ≠ 1` |
| `parkTM_run_state` / **`parkTM_noHalt`** ✅ | 状态永不变 ⇒ 状态 `≠ 1` 时**永不 halted**，跑满步数即止 |
| `unparkTM` | `δ q g = (q, g, left)`：镜像 |
| **`unparkTM_run`** ✅ | `run |rest| (cfH q (rest.reverse ++ L) []) = cfH q L (rest ++ [hz])` |
| `unparkTM_noHalt` ✅ | 同上 |
| **`park_unpark_roundtrip`** ✅ | `unpark ∘ park = id`（只多一格尾空白 `hz`），代价 `2|rest|` |
| **`parkTM_tapeBits` / `unparkTM_tapeBits` / `park_unpark_tapeBits`** ✅ | `tapeBits` 逐字相等（`L.reverse ++ rest ++ [hz]`）——**带面一格不少、次序不变** |

步数：`|rest|`（线性，显式写死在定理里，不是存在量词）。

## 4. 「搬回」为什么在单带上不可能（`格数守恒`）

`tapeBits c = c.left.reverse ++ c.head :: c.right`。把 `TM.move` 四个分支展开可验：

* `.stay`：`tapeBits` 全等；
* `.right` 且右带有货：`tapeBits` 全等（读头格只是换位到「已读侧」，内容不动）；
* `.right` 且右带空：右端**多添**一格 `M.blank`；
* `.left` 且左带有货：全等（同理）；`.left` 且左带空：左端**多添**一格 `M.blank`。

即：**一步只在读头那格改写，外端最多添一格空白；既有格子之间的相对次序一格不动。**
`tapeBits` 的三条定理就是这条不变量在 `park`/`unpark` 上的实例（逐字相等）。
推论：任何 `run` 都不能把 `hw^c` 挪到 `rest` **前面**——只能放在它后面（左带里侧）。
所以 `park` 的出口 `cfH 2 (rest.reverse ++ hread :: hw^c ++ W) []` **不可能**是
`reencode` 的入口 `cfH 2 (hread :: P') (hw^c ++ [hz])`（`park_then_shuttle_back` 显示
要取出工作块就得左行穿过整条流，于是流又回到右带，绕回原点）。

两条正解（代价对照）：

| 路线 | 代价 | 状态 |
|---|---|---|
| (a) 每轮把工作块整体右移/复制（`TranscodeU.trTM` 那套） | `O(K·|rest|·c)` | 复制机未做（D25） |
| (b) **整条流一次性停到左带**，下游改成读左带流 | `O(|stream|)` 一次 | 本文件 `parkTM` 即这一步 |

## 5. 交给下游的接口口径（路线 b）

```lean
theorem park_after_coeff (W) (c) (rest) :
  parkTM.run rest.length (coeffTM.run (coeffTMSteps c) (cfH 0 W (o^c ++ hz :: rest)))
    = cfH 2 (rest.reverse ++ hread :: (hw^c ++ W)) []
```

`coeffTM` 出口状态是 `2`，`parkTM` 不改状态 ⇒ **状态号天然对齐**（`2 ∉ {1}`，全程不停机）。
下游若以「左行 `|rest|` 步」开场（与 `unparkTM` 同形），入口就是上面这个形状：
流在左带**近端**（倒序），工作块在其任意内侧。要恢复原状或继续读流，跑
`unparkTM_run` 即得 `cfH 2 (hread :: hw^c ++ W) (rest ++ [hz])`。

**剩下什么（精确）**：
1. 复制机（把 `hw^c` 搬到 `rest` 的另一侧，或把 `rest` 搬到 `hw^c` 前面），若走路线 (a)；
2. 若走路线 (b)：`mulU`/`roundMove` 的「左带流版」入口（读 `cfH q (S ++ L) (...)`，
   每拍从 `S` 取一格——`unparkTM_run` 已经是「取整条」的版本，取一格版只差一层归纳）；
3. `iterStep`/`runFK` 的物理版仍未接（D23 §2 同）。

## 6. 判据

零 sorry、零 admit。公理报告（`#print axioms`）：

* `parkTM_run` / `parkTM_noHalt` / `park_after_coeff` / `decide_*` ⊆ `{propext}`
* `unparkTM_run` / `park_unpark_roundtrip` / `park_then_shuttle_*` ⊆ `{propext, Quot.sound}`

验证：`lake env lean PvsNP/StreamPark.lean` 绿（0 error / 0 warning，除 `if_neg` 弃用提示）。
`decide` 小例：`rest` 长 0/1/2 三档，停放 + 交还 + 往返各一条。
