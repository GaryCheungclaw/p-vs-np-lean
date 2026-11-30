# L253 · `compactDriver`：跨轮的外层驱动机

**交付 commit**：见 `feat(L253)`。
**新文件**：`PvsNP/MvFrontCompactDriver.lean`（不改任何已存在 `.lean`）。
**gate**：`lake env lean PvsNP/MvFrontCompactDriver.lean` → `EXIT=0`，零 sorry。
公理账（`#print axioms`）：
- `drv_not_halted`：无
- `drv_up` / `drv_scan`：`[propext]`
- `drv_round` / `drv_round_full`：`[propext, Quot.sound]`
- `drv_round_cost`：`[propext, Classical.choice, Quot.sound]`

> 编 olean 的前置：`MvFrontCompactRun.olean` 缺，已先
> `lake env lean -o .lake/build/lib/lean/PvsNP/MvFrontCompactRun.olean -i ...ilean PvsNP/MvFrontCompactRun.lean`。

## 1. 交付（全部机检）

| 名字 | 内容 |
|---|---|
| `sentinel` | 不可达哨兵态 `⟨done,none,none,some true⟩` |
| **`compactDriver`** | 外层机：状态类型**仍是 `CSt`**，`done` 相位**不是终态** |
| `drv_not_halted` | 非哨兵 ⇒ 不停机 |
| `drv_pre` / `drv_up0` / `drv_up_right` / `drv_up_stop` / `drv_back` / `drv_scan_right` / `drv_scan_stop` | 五相单步语义（与 L241 同名引理同形；停机判据变了，故必须重证） |
| **`drv_next_go`** | `done` 且读头格非空 ⇒ 回 `pre`（**不写带、不动头**） |
| **`drv_next_halt`** | `done` 且读头格空 ⇒ 进 `sentinel`（真停机） |
| `drv_up` | `up` 相**带尾随空白**（`R ++ none :: P`）的 `run` 闭式：`|R|+1` 步 |
| `drv_scan` | `scan` 相 `run` 闭式（`r` 任意，含空白） |
| `drv_pre_up0` | `pre+up0` 两步 |
| **`drv_round`** | **单轮**：`2|T|+11` 步 → `done`，出口 `d :: T.reverse ++ none⁴ ++ P` |
| **`drv_round_full`** | **一轮闭合**：`2|T|+12` 步 → 回 `pre`（可迭代） |
| `drv_round_cost` | `2n+12 ≤ 2(n+6)²` |

## 2. 设计选择：为什么用「统一状态类型 + `done` 非终态」

任务给了两条路。选的是**统一状态类型**这条，而且进一步取了它的「同类型变体」：

- **不用 `seq` 串**：`seq` 遇 halt 就停，而 `compactTM` 的 `done` 就是 `accept`，
  所以 `seq` 在**第一轮末尾**必然停 —— 这正是缺口 2 的形态。
- **不用 `Halted` 感知包装**：包装层要引一条「停机后还能继续」的外部命令表，
  等于绕开 `TM.run` 的定义（`run` 是 `step` 的迭代，`step` 遇 halt 恒等），
  数学上没省事，反而多一层不必要的不变量。
- **取「统一状态类型」的 reason（关键）**：`compactDriver` 的 `Q` **仍是 `CSt`**。
  - `Cfg CSt Γ` 的相等性因此**全部良类型**：`drv_round` 的出口是
    `⟨done, [], d, T.reverse ++ none⁴ ++ P⟩`，与下一轮入口
    `⟨pre, [], a', b'::c'::d'::(T'.reverse ++ none :: P')⟩` 是**同一个类型**，
    可以直接 `rw`（不需要 `Cfg.castState` 跨状态类型拼接）。
  - 代价：停机判据变了（`done` 不再是终态），L241 的 7 条单步引理必须**重证**
    （本文件已重证；证明脚本同形，只是 `simp [compactDriver]` 替代 `simp [compactTM]`）。
  - 额外好处：`done` 相位的两步（`drv_next_go` / `drv_next_halt`）就是 task 要的
    「判剩余行空否」，而且**不写带、不动读头** —— 因为一轮已经把读头留在**新行首**
    （见下），所以 task 里说的「读头右移一格」在几何上**已经被一轮完成了**（行首从
    原 `j` 变成原 `j+3`）。这是本卡对 task 描述的一处诚实修正。

## 3. 🔴 诚实口径：仍然缺的

1. **`m` 轮归纳 `driver_run` 未写（时间到，这是本卡唯一的硬缺口）**。
   一轮闭合（`drv_round_full`）已机检，归纳所需的**全部出口形状**已钉死：
   ```
   第 k 轮入口：⟨pre, [], r[3k], r[3k+1..] ++ none^(4k+1) ++ P⟩
   第 k 轮出口：⟨pre, [], r[3k+3], r[3k+3+1..] ++ none^(4k+5) ++ P⟩
   ```
   即 `r` 每轮 `drop 3`、空白段每轮 `+4`。**归纳形状是右侧剥离**（`drv_round` 的
   `T.reverse` 参数化让 `T = T₂ ++ [d',c',b']` 时自动对位），不是左侧 ——
   写成 `driver_run (m) : ∀ T P, run (Σ …) ⟨pre,[], r0, …⟩ = ⟨…⟩` 时 `m` 增一
   对应 `T` 少三个尾格。**这条能写，只是本卡 50 min 用完了。**
2. **收尾（endgame）未处理**：`drv_next_halt` 停在「读头格空白」。但一轮出口的读头格
   必非空白（= 代表格），所以**剩余行 < 4 格时本机不会自己停**，它会再开一轮
   （语义上是「对短行做一轮」，定义良好但不是想要的压缩语义）。
   正确做法是 `next` 相改成**右看 3 格再判**（`chk` → `chkdec` → `back3` 三相，
   每轮 +7 步）；本卡没做，NOTES 明记。
3. **`Station.safe`**（前 `j` 步不停机）：`drv_not_halted` 给了「非哨兵不停机」，
   余下的相位归纳随 `driver_run` 一起做才有意义（同上，未做）。
4. **接 `decIn`**：`encBlk` 4 格布局仍未读（L247 §3 缺口 3）。

## 4. 下一步（给 L25x 的明确任务）

1. **`driver_run`（m 轮归纳）**：对 `m` 归纳，用 `drv_round_full` + `TM.run_add`；
   归纳变量取「`T` 的尾三格」（`T = T₂ ++ [d',c',b']` 的解构，配合
   `List.reverse_append` 把 `T.reverse = [b',c',d'] ++ T₂.reverse` 摆正）。
   出口闭式：`⟨pre, [], r.drop (3m) 的头, r.drop (3m) 的尾 ++ none^(4m+1) ++ P⟩`。
2. **`chk` 三相（右看 3 格）**：`next`: `g=blank → halt`；否则 → `chk` 右移 3（3 步固定，
   无需归纳）→ `chkdec`: `g=blank → halt`（剩余 ≤3 格，收工）否则 → `back3` 左移 3（3 步）
   → `pre`。**收尾语义**：最后剩 ≤3 格时停机，此时带 = 已压实的行 + 空白。
   成本：每轮 +7，总账仍 `O(L²)`（`(L+3)·(2L+19) ≤ 13(L+1)²`）。
3. **接 `decIn`**：读 `MulVarBlankNorm.encBlk : ΓH → Blk4` 的 4 格布局（纯 `decide`），
   确认代表符号在**第 4 格**（`drv_round` 已经把「留第 4 格」钉死），
   然后 `blkCell (encBlk hw) = some true` ⇒ 行首格 = 「有该变量」的 1。
4. **`Station.safe`**：`drv_not_halted` + 相位归纳（`j ≤ 2n+11` 内相位 ≠ done/哨兵）。

## 5. 一条给后面的人的话

`drv_round` 与 L247 `round_row_run` 的**唯一差别**是 `P`（尾随空白）：
L247 版靠 `up_run` 走**出界**产生空白（`cmp_up_nil`），本卡版靠 `drv_up` 走**进已有空白**
（`R ++ none :: P`）。**跨轮必须用后者**，因为一轮出口**一定**带 4 个尾随空白，
`∀ x ∈ R, x ≠ none` 在第二轮必假。这是 L247 交接里没点明、写 `driver_run` 时最容易
踩的一个坑。
