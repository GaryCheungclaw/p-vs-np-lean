# NOTES · 缺口 #1 交付：外层枚举整链 + 终点空间账（`enum_261126`）

> 交付物：`PvsNP/EnumChainTM.lean`（新建，未改任何已有模块；`PvsNP.lean` 只加了一行 import）。
> 判据：`lake build` 全绿、`bash tools/gate.sh --fast` 全绿、零 sorry / 零 admit、
> 公理只有 `propext / Classical.choice / Quot.sound`（文件末尾 `#print axioms` 自证）。

## 0. 开工前的事实（先说清楚，省得重复劳动）

`EnumStrip` §9 已经把**一台机**串好了：`stripCloseTM B T = (stripTM T).seq (closeTM B)`，
`closeTM B = padBlankTM ▸ loopTM B`，而且 `stripClose_run` 那条**逐字格局 + 步数**的
定理是全条件的（不需要「之前不停机」）。所以「串成一台」不是本批的工作量。
本批真做的是：**入口（从 `TM.init` 算）** + **终点空间账**。

## 1. 交付清单（按定理名）

| 名字 | 内容 |
|---|---|
| `chainTM` | 整链短名（= `stripCloseTM`），两个停机态写成可直接认的形状 |
| `chainTM_init_eq` | **输入解析**：`(chainTM B T).init (encInput …)` = 剥段入口的逐字形状（`TM.seq_init` + `strip_init_eq` 拼出来，**不假设入口形状**） |
| `move_space_le` | `move` 在「远端各多 `p`、`q` 格空白」下走一步的格数差 ≤ `p + q`（六种方向/边界情形） |
| `padded_step_space` | 单步：`Padded` 两块带子的格数差不超过起步差 |
| `padded_space_run` | 跑 `k` 步：同上（归纳，用上一条） |
| `homeBlanks_space_cons` | 「在家 + `k` 格尾随空白」的格数 = `|候选| + k + 1` |
| `strip_exit_space` | 剥段出口那条带子的格数 = `|x|` |
| `close_init_space` | `closeTM` 理想入口的格数 = `|候选|` |
| `seqWrap_space` | 抬进右半边不改格数 |
| **`chainTM_space_le`** | **验收标准**：整链全程 `≤ 2·(|x|+1)^1`（`x = encInput …`），吃枚举段自己的终点账 `≤ m + 3` |
| `closeTM_reject_space_le` | 拒绝侧终点账：`closeTM Bacc` 全程 `≤ m + 2`（终点形状 `loopRejectCfg_space` 钉死） |
| **`chainTM_space_le_Bacc`** | **零空间假设**的整链界（「试完 ⇒ 拒绝」侧，真机 `Bacc`） |
| `homeAt_padded_homeBlanks` / `homeBlanks_rep_slack` | `homeAt` ↔ `homeBlanks … 1` 只差一格远端空白（松弛 = 1） |
| `loop_homeBlanks_found_space` | 把 `SpaceBoundTM.loopTM_found_halt_space`（`homeAt` 入口）搬到 `homeBlanks` 入口：`≤ m + 3` |
| `closeTM_loop_phase_space_le` | `closeTM` 接受侧：补空白段 `≤ m+2` + 交接 + 枚举段 `≤ m+3` |
| **`chainTM_space_le_accept`** | 接受侧整链界（吃 `hloop` / `hnoHalt` 两条枚举段汇合前提） |

## 2. 空间账怎么加的（形状，不写数字）

```
终点空间 = space(剥段出口那格带子) + 接头(不动) + 枚举段的终点账
        ≤ |x|                          + 0     + (候选长 + 3)
        ≤ 2·(|x|+1)^1                  -- 只用到 |x| ≥ 候选长，因为候选区在输入里
```

* 「候选长 ≤ `|x|`」来自 `encInput` 的形状本身（`encInput_length` + `encNats_length`），
  不是新假设；
* 第三段那半格（`homeBlanks` 比 `homeAt` 多的那格空白）由 §2 的松弛引理给出，
  不需要重证枚举循环的空间界。

## 3. 接缝：几个是真证出来的

**真证出来的（7 条）**：
1. `TM.init` → 剥段入口（`chainTM_init_eq`，两侧都是算出来的形状）；
2. 剥段 → `TM.seq` 交接（`stripClose_run` 的逐字格局，本文件直接引用）；
3. 剥段出口带子 → `closeTM` 理想入口（`Padded`，`strip_handoff_padded`）；
4. `Padded` 松弛（`padded_space_run`，六种步情形全证）；
5. `homeAt` → `homeBlanks … 1`（`homeAt_padded_homeBlanks`，松弛 = 1）；
6. 补空白段 / 枚举段 → `closeTM`（`closeTM_step_handoff` + `seq_space_run_inl/inr`）；
7. 拒绝侧终点账 → 整链（`chainTM_space_le_Bacc`，无空间假设）。

**还是假设的两条（都在接受侧，都是「枚举段自己的 run 级前提」，不是入口形状）**：
1. `hloop`：`loopTM` 从 `homeBlanks` 入口跑时全程 `≤ m + 3`。
   ⚠️ 这条**已有现成证明**（`loop_homeBlanks_found_space`，本文件），
   只差把它跟 `EnumLoopBlanks` 的「找得到 ⇒ 接受」落地定理（输出候选是 **存在**量化的
   `s'`，没带 `|s'| = 长` 这条长度账）接起来 —— 接不上的是「接受终点的候选长」，
   不是空间。
2. `hnoHalt`：枚举段在接受之前不停机。`EnumLoop` 层的 `loop_found` 带这条，
   `EnumLoopBlanks` 那版没带出来，所以本文件把它写成一条明前提。

**没有「物理上接不上」的段**。唯一没打通的是一条例行长（`|s'| = m`），
它挡的是「`hloop` 自动从 `loop_accepts_of_Bpar_reject` 推出来」，不挡空间账本身。

## 4. 步数账

* 剥段：`K₁ = (候选长 + 1) + (表段一元值之和 + 段数)` 步 —— 同时就是 `|x|`
  （`encInput_length` + `encNatsLength`）；
* 交接：`TM.seq` 常数步；
* 补空白：`2m + 2` 步（`pad_run_rep`），交接 1 步；
* 枚举：`≤ 2^m · (C·m^D)`（`loopTM_*_halt_space` 一族）。
  整条链的**逐字格局**由 `stripClose_run` 一次给全（本文件 `hT0` 用它把「终点空间」
  归结成「枚举段那趟的空间」）。

## 5. 还没做（明确留白，别说成做完）

1. 接受侧那两条前提的自动推导（见 §3 的 1、2；本质是 `|s'| = m` 这条长度账）；
2. `spaceDecider_d_of_*` 那一步的对接（那是缺口 #2/#4 的地盘：整机还没到 `Fin k / Fin 3`）；
3. 「输入是实例 `x` 而不是 `encInput m tab (0^m)`」那一层 —— 需要一个**铺带机**
   （把 `m = q.eval |x|` 算出来并铺 `1^m ++ 表 ++ 0^m`）。本文件的空间账对这个
   铺带机是**形状无关**的：只要铺带段自己的格数 ≤ `|x| + 多项式`，`padded`-松弛那套
   一字不改就能接上（`chainTM_space_le` 的 `hspace` 就是那个接口）。
