# P33 · B 线交接卡：`ReemitSwapH` + `ReemitPermH`

> 基线 commit `acc47a7`（上一棒只写到 335 行不编译的草稿，本轮重做到底）。
> 两个文件都 `lake env lean` 验过：**零 error / 零 sorry / 零 admit**。
> 仓库路径：`~/projects/frontier/p-vs-np-lean`（下略）。

## 1. 交付物

| 文件 | 行数 | 内容 |
|---|---|---|
| `PvsNP/ReemitSwapH.lean` | 729 | 段表带形 `dsegs` + 左侧上下文泛化 `swapGen_le/ge` + 标定机 `markTM`/`mark_run` + 还原机 `unmarkTM`/`unmarkCore` + **三机接力 `relay_le/ge`、`relay_tape_le/ge`** + 整段 `stage_tape_le/ge` |
| `PvsNP/ReemitPermH.lean` | 331 | 段表换位 `swapAt`、入口谓词 `AtEntry`、**一步整段 `stageCfg`/`stageCfg_eq`**、脚本 `runScript`/`ValidScript`/`applyScript`、**主定理 `reemitPerm_run`**、代价闭式、k=2 / k=3 的 `decide` 实例 |

主定理：

* `PvsNP.ReemitSwapH.relay_le / relay_ge`
  —— 交换阶段出口 → 还原机跑 `b + |markLeft L| + 3` 步 → 出口带子逐字 = `hx :: permTape (L ++ [b,a] ++ M) D`
* `PvsNP.ReemitPermH.stageCfg_eq`
  —— 一步（标定+交换+还原）从源区入口 ⇒ 仍是源区入口形，段表换成 `swapAt i ns`
* `PvsNP.ReemitPermH.reemitPerm_run`
  —— **任意合法脚本**：`tapeStr (runScript σ ns D (permEntry ns 0 D)) = hx :: permTape (applyScript σ ns) D`

## 2. 复用清单（都在 `PvsNP/LayoutSegH.lean`，一行没改）

* `LayoutSegH.swapSegTM` —— 段交换最小机（一格缓冲，相 0/1/2 右向、3/4/5 左向）
* `LayoutSegH.bubbleR_run` / `bubbleL_run` —— 横扫 `hz` 跨 `k` 个 `ho`（`3k` 步）
* `LayoutSegH.swapSeg_run_le` / `swapSeg_run_ge` —— 两段互换（`3·|a−b|` 步），**入口要求紧贴左墙**，所以本文件加了两件**外围**工作：
  1. `swapGen_le/ge`：把 `ho^a ++ [hx]` 松成 `ho^a ++ hx :: U`（`bubbleR_run` 的 `L` 本来就任意，只是把形状对齐）；
  2. `markTM`：源区任意位置的那对段前面没有 `hx`，于是先**把这格定界临时改写成 `hx`**（几何不变），交换完再由 `unmarkTM` 改回 `hz`。
* `LayoutSegH.ls_rep_cons` —— `replicate k μ ++ μ :: L = replicate (k+1) μ ++ L`（走路引理收尾用）
* `ReemitSegsH.segsTape` —— 只用来交代带形差异（见 §3），**没有**直接复用 `segsTape_append_single`（本文件用的是 `dsegs` 上的 `dsegs_append`，等价但更顺手）。

## 3. 带形差异（据实记）

`ReemitSegsH.segsTape` 的段表**首尾都没定界**：`segsTape [n] = ho^n`。
而 `swapSegTM` 要求换位对**后有一个 `hz`**、**前有一个 `hx`**。最小补齐是「带前后定界的段表」

    dsegs [] = [hz]            dsegs (n :: rest) = hz :: (ho^n ++ dsegs rest)

并证明 `dsegs_shift : dsegs ns = hz :: (segsTape ns ++ [hz])`（`ns ≠ []`），
即接到 `reemitSegs` 的源区只差**首尾各一个 `hz`**。

## 4. 步数闭式

一台机、三段相加（三段状态类型不同：`ℕ×ℕ` → `ℕ×ΓH` → `ℕ×ℕ`，所以不存在单一 `run T` 口径）：

| 段 | 机 | 步数 | 备注 |
|---|---|---|---|
| 标定 | `markTMj L.length` | `L.sum + L.length + a + 3` | 左侧 `|L|` 个定界各 1 步、`L` 的段长照走，+ 标定 1、+ `a` 个 `ho`、+ 收尾 1 |
| 交换 | `LayoutSegH.swapSegTM` | `3 · |a − b|` | 复用 `bubbleR_run`/`bubbleL_run` |
| 还原 | `unmarkTM` | `b + |markLeft L| + 3` | `|markLeft L| = L.sum + L.length`（`markLeft_length`） |

所以**一步总代价**（`stageCost_closed`，`L = ns.take i`，`a,b` = 第 `i`、`i+1` 段长）：

    stageCost i ns = 2·(L.sum + |L|) + a + b + 3·|a − b| + 6

脚本总代价 = 逐步相加，段表随步更新（`scriptCost`，`scriptCost_cons` 给展开）。

## 5. 索引 / 脚本编码：为什么用一元位置表

* 脚本 `σ : List ℕ`，每个元素 = 这一步交换的位置 `i`（= 前缀长度 `|L|`）。
* 理由：`markTM` 的走路方式是**数定界**（计数器 = 还要跳过几个 `hz`），所以「位置」在机器里天然就是
  「前缀有几个段」这个自然数；把位置写成 `List ℕ` 后，`applyScript` / `ValidScript` / `scriptCost`
  三件事都能直接结构递归，`decide` 也能直接跑小实例。
* `ValidScript σ ns`：逐步校验 `i + 1 < |ns_t|`；`swapAt_length` 保证段数在换位下不变（框架 `hz^N` 不变，
  `dsegs_length_swap`）。
* 段长本身**不进状态**：机器只按「跳几个定界」和「走几个 `ho`」数格，状态里只有相位 + 计数器。

## 6. 没做的部分（如实）

1. **不是一台机**：`reemitPerm_run` 是**带串口径**的组合（每一步的出口带 = 下一步的入口带，
   状态重置后重新起机）。原因：三台机的状态类型交替（`ℕ×ℕ` / `ℕ×ΓH`），不存在单一 `run T` 的表达。
2. **没有「任意 π ⇒ 脚本」的生成器**：只证了「**任意给定合法脚本**都成立」。要覆盖
   「任意排列 π 都能排出来」，还差一层冒泡排序的正确性（给定 π，构造 `σ` 并证 `applyScript σ ns = π ns`）。
   这是本轮的诚实边界。
3. **`decide` 实例只做了两个**：k=2（`[0] : [a,b] ↦ [b,a]`，带任意 `a,b`，走 `rfl`/`simp`）与
   k=3（`[1,0] : [1,2,3] ↦ [3,1,2]`，走 `decide`）；没有 k≥4。
4. **没跑全量 gate**：按铁律只 `lake env lean` 这两个文件（其余线并行）。全量 `lake build` 留给主会话。
5. **`unmarkTM` 的 δ 里 `(0,_)` 相位不看计数器**（只看第一格是 `hx` 还是 `ho`），这是刻意的：
   还原只需要「一路左行、遇到 `ho` 直走、遇到假墙 `hx` 改写 `hz` 再左行回墙」。

## 7. 操作备注（给主会话）

* `import PvsNP.ReemitSwapH` 需要它的 `.olean` 是新的。本轮用
  `lake env lean -o .lake/build/lib/lean/PvsNP/ReemitSwapH.olean PvsNP/ReemitSwapH.lean`
  手动刷过一次（没跑 `lake build`）。全量 build 会自己重建，无需关心。
* 顺手记：`⇑` 本仓 `++` 与 `::` 的优先级很坑（`a :: b ++ c` 会按 `(a::b) ++ c` 解析），
  凡是要「cons 后再 append」的地方一律显式加括号，或 `simp [List.cons_append, List.append_assoc]`。
