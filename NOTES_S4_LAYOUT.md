# S4 布局定稿（`applyTM` 前的三件事）

> 2026-11-28，S4 线。HEAD = `3afd420`。本文只定口径，不含 `.lean` 改动；
> 代码按本文写（`PvsNP/ApplyTMWalk.lean` / `PvsNP/ApplyTM.lean` / `PvsNP/ApplyCompose.lean`）。

## 0. 一句话

三项定稿：**(1) 表项按「块」记账**（一项 = 3 块，索引计数器存 `3q`）——
`skipDynTM` / `read3TM` **一个 δ 都不动**；**(2) 配置段 = 定宽格数组**，
`hz/ho` 为格子字母表，头标 `hhd = 6`（全带唯一），状态段放在左墙 `hs` 外侧；
**(3) 扫描 = 从 `hs` 右行撞 `hhd` 停**，O(S) 步、不越界到表段。

---

## 1. 表项编码统一：选「块口径」

### 现状（缺口在 `NOTES_S3_CARRYBACK.md` §4）

| 件 | 存储形态 | 跳项计数 |
|---|---|---|
| `SkipDynTM.skipDynTM`（S2） | 每项一块 `o^v z`（`SkipTM.segs`） | 每个 `z` 减一 ⇒ 一个 `hw^a z hw^b z hw^c z` 会被数成 **3 项** |
| `Read3TM.read3TM`（S2） | 每项三块 `hw^a z hw^b z hw^c z` | 走满 3 个 `z` 即停机（`d1_stop`） |

两条口径互相打架。三条候选：

* **A 改读取侧**：新造 `skipDynSepTM`，只认「项尾」字形（新增 `hsep`）减计数，`hz` 放行。
  代价：整份 `SkipDynTM`（361 行）抄一遍 + 新字形，且 `scanGenAll` 的实例要重做。
* **B 改存储侧**：每项仍存一块 `o^v z`，把三元组塞进一个数（`v = a·m² + b·m + c`）。
  代价：读侧要做除法，`Read3TM` 全废。
* **C 块口径（选这条）**：存储就是三块 `hw^a z hw^b z hw^c z`（= `Read3TM.hwEntry`），
  跳项机照旧**按块**减计数，**索引计数器按块存 `3q`** 而不是 `q`。

### 为什么 C 最省

「跳过第 `q` 项」= 「跳过前 `3q` 块」。`segs` 作用在**块长列表**上，所以只要把
被仿真机的软表 `tbl : List (ℕ×ℕ×ℕ)` 先**扁平化**成块长列表

```
blk3 : List (ℕ × ℕ × ℕ) → List ℕ
blk3 []            = []
blk3 ((a,b,c)::ts) = a :: b :: c :: blk3 ts
```

则 `segs (blk3 tbl)` 正好是带上的项流，而

```
skipDynTM_run (3q) h (blk3 tbl) hqn L0 rest
```

直接就是「跳过前 `q` 项」——`skipDynTM`、`read3TM`、`skipSteps`、`segs` **全部原样复用**，
**零改动已有绿件**。代价只有：

1. 计数器块长度从 `Q` 变 `3Q`（S1b/阶段的 `n`/`Q` 参数语义变成「块数」，
   `rearmCost = 2Q+2n+3` 里的 `Q` 换成 `3Q`，仍是常数——**账不变**）；
2. 需要三条**桥接引理**（新文件，不动老件）：
   * `blk3_length : (blk3 tbl).length = 3 * tbl.length`；
   * `segs_blk3 : segs (blk3 tbl) = (tbl.flatMap hwEntry 三块只有 z 的形态)` —— 逐项拼接；
   * `skipDynTM_run3 : q ≤ tbl.length → skipDynTM.run (2*(3q)+1+skipSteps ((blk3 tbl).take (3q))) …`
     （由 `skipDynTM_run` 直接代入 `blk3 tbl`、`3q` 得到，只做 `take`/`drop` 的换算式）。
3. `read3TM` 的口径天然对齐：它吃 `hwEntry a b c`，跑完停在第 3 个 `z` 之后 = 下一项首格。
   与 `skipDynTM_run` 的出口（`segs (tbl.drop q)` 的首格）**同一个位置**。

### 受影响的件

| 件 | 影响 |
|---|---|
| `SkipDynTM.lean` / `Read3TM.lean` / `SkipTM.lean` | **不动**（δ、陈述、公理全不变） |
| S6 建计数器（`rearmTM` / `PhaseCycle`） | 参数 `Q ↦ 3Q`（常数倍，`cycle_bound` 形状不变） |
| 新增 | `blk3` + 上面三条桥（下一轮小件，约 80 行），本件不写 |

> 一句话：**存储侧不动，读取侧不动，只把「计数器单位」从项改成块。**
> 这不是「改陈述」，是给已有机器换一个更细的计数单位，原来那批定理一字不改。

---

## 2. 配置段布局

### 分区（物理左→右）

```
…  状态段  |  hs  |  格₀  格₁  …  格ₙ  |  hm  |  表项区（3 块/项）+ 擦痕 hx^q  |  …
   一元 |q|   左墙    定宽 W 的格数组     计数器墙        回程机 A 段
```

* **状态段**：一元 `ho^|q|`，放在配置段**左墙 `hs` 外侧**（紧邻左边），**不占格**。
  本件 `applyTM` 完全不碰它；S5 的 `setStateTM` 从 `hs` 往左改它。
  这样「头标永不出配置段」这条不变式只由 `hs` 一道墙保证，不需要额外论证。
* **格数组**：每格**定宽 `W`**（`W` 是布局常数，`Layout.W` 口径，`W ≥ |Γ|+3`）：

  ```
  cbody W v = ho :: (ho^v ++ hz^(W−v−2))        -- 占 v+2 ≤ W 个格位
  格  (cell W v)     = hz  :: cbody W v          -- 普通格（占位 hz）
  头格 (headcell W v) = hhd :: cbody W v          -- 头格（占位换成 hhd）
  ```

  **定宽是关键**：写一个值 = 原地覆写 `W` 个符号，不搬动右侧，步数 O(W) = 常数
  （若用变长 `ho^(v+1) z`，写一个值就要把整段右移，单带头下是 O(S²)，账会爆）。
* **头标 `hhd`**：`hhd := 6`（`ΓH = Fin 10` 的 `6`）。**全带唯一**：
  * 不在格子字母表 `{hz=0, ho=1}`（头标只在格的**占位**位上，占位位本来是 `hz`）；
  * 不在表项区 `{ho, hz, hx=3（擦痕）, hm=7（计数器墙）, hw=8（计数器）}`；
  * 不在副本区（`hw, ctxA=2, ctxB=4, hs=9`）；
  * 不在 `HeadTM3` 的头部（那用 `hy=5`，`hk1=2`, `hk2=4`）——即便将来头部上带，
    `6` 仍然空闲（`6` 在 ΓH 里只被 `CfgH.embSH` 的 `t ↦ 6` 占着，那条线不在本流水线上）。
* **两道墙**：`hs`（配置段左界，也是 `carryToCfg` 的停机点）、`hm`（配置段右界 / 计数器墙）。
  `hs`、`hm` 都不出现在格里（`hs_notMem_cell` / `hm_notMem_cell`）。

### 为什么占位在格首而不是格尾

占位放**格首**，则「挪头标」= 覆写邻格的**首符号**（本来是 `hz`，无信息），
而且写完当前格时读头恰好停在**下一格首符号**上（`W` 步刚好走完一格），
`Dir.right` 情形**连寻位都不用**（省掉一整个相位）；`Dir.left` 才需要走 `2W` 步。

### 前提（都写进主定理）

* `v + 2 ≤ W`（旧头格放得下）、`g' + 3 ≤ W`（新值至少留一格填充，`W ≥ |Γ|+3` 自动）；
* `Dir.left` 额外要求头格左边**至少两格**（`1 ≤ cellsL'.length`）：
  否则「上一格」就是最左格，头标会走到 `hs` 上——那是墙。实际 S6 的带子两端
  留了空白格（模拟机带子两端本来就是空白），这条自动成立；
* `Dir.right` 要求右边至少还有一格（`cellsR = cell W u :: cellsR'` 这个形态本身即前提）。

---

## 3. 扫描定位（O(S) 找唯一 `hhd`）

`applyTM` 从 `hs` 出发：

1. **右行、原样写回**（`δ .scan g = (.scan, g, right)`，`g ≠ hhd`），
   撞到 `hhd` 即**写占位并右移**（`(.wrHo (g'+1), if d = .stay then hhd else hz, right)`）。
   步数 = `|cellsL| + 2`（`cellsL` = 头格左边的格数组，`|cellsL|` 是**符号数**）。
2. 因为 `cellsL` 全是 `cell`（只含 `hz/ho`），撞到的第一个 `hhd` 就是头格占位，
   **不会把表段/副本区的同形符号当头部**：表段在 `hm` 右边，扫描在 `hm` 左边停；
   副本区只有 `hw/2/4/hs`，且 `hhd = 6` 与它们不交（`hhd_notMem_cellsOf` 等引理）。
3. 停下后读头在**格首**，不需要回退寻位（占位在格首的直接好处）。

写格三步（都是「常量符号右行覆写」，`writeR` 一条引理通吃）：

```
占位（1 步）→ ho^(g'+1)（g'+2 步）→ hz^(W−g'−3)（W−g'−3 步）→ 相位收尾（1 步）
```

挪头标：

| `dir` | 动作 | 额外步数 | 终态读头 |
|---|---|---|---|
| `stay` | 占位已是 `hhd`，什么都不做 | 0 | 格尾 |
| `right` | 在下一格首符号写 `hhd`（1 步） | 1 | 下一格第 2 符号 |
| `left` | 左行 `2W−1`（覆写回原符号）+ 在上一格首写 `hhd` | `2W` | 上一格前一位 |

回程：`.home` 左行撞 `hs` 停（`walkHomeL`，写回原符号）——`hs ∉ cell`，
所以撞到的第一个 `hs` 就是左墙。

**总步数（闭式，`S := |cellsL|`）**：

```
stay  : 2·S + 2W + 4
right : 2·S + 2W + 6
left  : 2·S + 2W + 4
```

即任务要求的 `C + 系数·S` 形状（`C = 2W + {4,6}`，系数 2）。
`S` = 头格之前的配置符号数 ≤ `|配置段| ≤ S_空间`，整趟仍是 `T·O(S)`。

---

## 4. 回程机口径桥（写进复合引理的前提）

`carryToCfg` 的几何是左带 `A ++ hm :: c0 :: (C ++ hs :: L1)`，物理上是
`L1^rev hs C^rev c0 hm A^rev`。所以配置段的物理串（从 `hs` 往右）是 `C^rev ++ [c0]`。
复合引理把它作为**一条列表等式前提**：

```
hP : C.reverse ++ [c0] = cellsOf W vsL ++ headcell W v :: cell W u :: cellsOf W vsR
```

理由：`c0` 是配置段最后一个符号（贴着 `hm`），按本布局它是某格的填充 `hz`；
把它留成前提而不是硬算，是因为「最后一格是普通格且填充非空」是 S6 摆带子时的
布局义务，不该由 `applyTM` 的正确性来承担。S6 按 `hP` 摆带即可。

---

## 5. 本件交付 / 不做

**做**：`ApplyTMWalk.lean`（通用行走引理：`stepOf` / `walkHit` / `writeR` / `writeL` /
`walkHomeL`）、`ApplyTM.lean`（格子 + 机器 + 三个方向的主规格）、
`ApplyCompose.lean`（读表 → 回程 → 应用 的复合 + 步数闭式）。

**不做**（留给下一轮）：`blk3` 三条桥（§1.2）；`setStateTM`（S5）；
「`left` 走到最左格」的边界版（需要 `hs` 落点的特例式）；把 `hP` 在规范布局上消掉。
