# NOTES_LAYOUTSEG_PLAN —— 段序重排：目标布局、交换机、剩余工作量

**起点** `572add2`；本轮新文件 `PvsNP/LayoutSegH.lean`（`sealTM` + `swapSegTM`）。
侦察 + 实现限时，只读代码（`grep` 定位，单次 ≤250 行），不改任何已绿件。

---

## 0 本轮交付

### ① 封边机 `sealTM`：`hk2 ↦ hx`（1 步）

上一棒 `tuTM` 出口 `hx ho^n hk2 hx T`，下游要的是两侧同墙的标准块 `hx ho^n hx`。
`sealTM`（3 状态，`1` 待封 / `2` accept / `3` reject）读头压在 `hk2` 就把该格写 `hx`。

交付：`sealTM` / `sealδ` / `seal_run` / `seal_reject` / `seal_space`（`cellCount` 不变）/
`sealedBlock` / `sealOut` / `handoffIn` / `handoff_tape`（交接带子 = `tuOut` 的带子）/
`seal_takeUnary`（交接入口一步封边）/ `seal_tape_out` / `seal_regions` + 2 个 `decide`。

一个接口细节，下一棒别踩：`tuTM` 的 accept 是 `3`，`sealTM` 的 start 是 `1`，
**两机状态集不同 ⇒ 交接要把状态重贴标签**（`handoffIn` 干的就是这件事，带子一格不动）；
直接拿 `tuOut` 喂 `sealTM.run` 类型上对不上（`Cfg` 的状态字段不同），
所以「串起来」在定理层要写 `M1.accept → M2.start` 的重贴，`handoff_tape` 已经把带子那半焊死。

### ② 段交换最小机 `swapSegTM`：相邻两段 `ho^a`、`ho^b` 原地互换

**侦察结论（先答"有没有现成件"）**：

| 现有件 | 在哪 | 能干什么 | 对"段交换"够不够 |
|---|---|---|---|
| `RevCellsH.swap4` | `RevCellsH.lean:129` | `ΓH` 上**一格缓冲**的相邻换位（4 步），枢符号固定 `hs` | 手法一样，但枢是写死的 `hs`、状态空间是 `Option (ℕ × ΓH)` |
| `RevCellsH.walk_swap` | `RevCellsH.lean:157` | 把整段 `S` 跨过枢、`4·|S|` 步**倒序**搬进左带 | 只给倒序 ⇒ 单趟交换会让段反身 |
| `T9Loop8.segSwap` | `T9Loop8.lean:614` | 旧 T9 循环里的"段交换" | 字母表是 `ΓL`、状态是 `QSW` 组合，绑死在旧循环上，不能直接搬 |

⇒ **没有一个能直接吃 ΓH + 任意两段**。我自己造了一台，但换了个更省的思路（下条）。

**关键观察（本轮的省钱点）**：段在带上就是 `ho^v hz`（`v` 个 `ho` + 一个定界 `hz`），
两段都是**同符号** `ho`。所以

```
ho^a hz ho^b hz  互换  ⟺  中间那个 hz 挪过 |a-b| 个 ho
```

（第二个 `hz` 的**绝对位置** `a+b+1` 不变，两端的隔墙/后续全不动。）
挪一格只要**一个符号缓冲**（缓冲放状态里）：

```
右移一格： L | hz | ho | R  →  L | ho | hz | R     3 步（相位 0→1→2）
左移一格： L | ho | hz | R  →  L | hz | ho | R     3 步（相位 3→4→5）
```

⇒ **交换代价 `3·|a-b|` 步**，比"整段搬运倒序"的 `O(a·b)` 便宜一个量级；
`a = b` 时 `0` 步（带子逐字相同，互换本就是恒等 —— 有 `decide` 实例）。

交付：`swapSegTM`（单机、两方向、相位在状态里、一格缓冲 `Q = ℕ × ΓH`）/
`ss_step1R…ss_step3L`（6 条单步）/ `swapSeg_right` / `swapSeg_left`（各 3 步）/
`bubbleR_run` / `bubbleL_run`（横扫 `3k` 步）/ `swapSeg_le_run`（`a ≤ b`）/ `swapSeg_ge_run`（`b ≤ a`）/
`swapIn` / `swapInL` / `swapOut` / `swapOutL` / `swapIn_tape` / `swapOut_tape`（带串级）/
**`swapSeg_run_le` / `swapSeg_run_ge`（相邻两段互换主定理）** / `swapSeg_tape_le` / `swapSeg_tape_ge` /
`swapSeg_space` + 2 个 `decide`。

接口细节：`b ≤ a` 那支从相位 `3` 起（左向变体的入口是 `swapInL`，带子与 `swapIn` 相同，
`swapInL_tape` 已证）；出口状态 `(3, hz)`（`swapOutL`），带子与 `swapOut` 相同（`swapOutL_tape`）
—— 组合时按带子接，不按状态接。

---

## 1 目标布局：`EnumLoop.encInput` 到底长什么样

```
EnumLoop.encInput m tab y = encM m ++ tab ++ y        (EnumLoop.lean:1194)
EnumLoop.encM    m        = List.replicate m true ++ [false]   (EnumLoop.lean:1191)
```

⇒ 解出来的带子（`Bool` 层）必须是 **`1^m 0` 打头**，然后是 `tab`，然后是 `y`；
带上（`inpB true = ho`、`inpB false = hz`）就是

```
hx  ho^m  hz  |  tab  |  y  |  hx        （m 段在最左，`hz` 是它的终止/定界）
```

对照 `NOTES_DECODEQ_PLAN.md` §2 的物理四段（`|z|` / `z` / `S` / 9 标量 / 表），
`codeQuery` 的次序是 `|z| , z , S , k,m,d,start,accept,reject,blank,inp0,inp1 , 表`，
而 `encInput` 要 `m` 打头 —— **这就是"9 个标量段次序要重排"的全部内容**：
`m` 段（原序第 4 位）要挪到最前，其余段按 `encInput` 的读者（`decInput`）口味就位。
（`decInput_encInput` / `encInput_inj`，`EnumLoop.lean:1226/1243` 已是绿件，可当规格。）

---

## 2 重排的两种做法 + 本轮的取舍

* **(A) 原地交换机**：`swapSegTM` 一台，相邻段两两换（气泡排序，最坏 `O(段数²)` 次交换，
  每次 `3·|Δ值|` 步）。**优点**：不动已解好的段区，不需要新区域。**缺点**：要串很多次交换，
  组合（`TM.seq` 状态重贴）的工作量大；且值差可能大 ⇒ 步数 `O(9²·值)`。
* **(B) 重发机（本仓既有配方）**：按目标序**读一段、写一段**到新区域（`EnumStrip` / `PhaseRearm`
  那一路的思路），最后丢弃旧区。**优点**：一台机一趟扫完，次序由"写到哪"决定，天然支持任意置换；
  **缺点**：要一块新区域 + 收尾（对齐/搬回）。

**取舍**：只解决"相邻两段交换"这一格时，(A) 的 `swapSegTM` 已经够用、也够省（本轮交付）；
但**整段 9 段重排若真按 (A) 串**，组合成本高、步数也不好看 ⇒ 下一棒优先按 (B) 重发机做
（已有 `HeadTM3.scanGen` 读段、`TabTM` 写段的模板），`swapSegTM` 留作"只差一两格"时的补丁。

---

## 3 剩余工作量（按阻塞序，仍是"只 add 自己的文件"）

1. **9 标量段的重发机（~250–350 行）**：读 9 段、按 `encInput` 序写到新区域；
   段数固定 9 ⇒ 可硬编码相位（不必"段数在带上"，那是表段的问题）。
   模板：`HeadTM3.scanGen`（读+涂标记）+ 写段（`ho^v hz` 逐符号写，值在计数块里）。
2. **表段 `3km`（缺口 ①，~300 行）**：`mulTM` 算 `3km` → 带上段数驱动的段循环
   （`UniformCell` 骨架 + `TabTM.run_gen`）——待办，与本文件无关。
3. **`z` 的定长复制或"原地当格体"（缺口 ②）**：先验 `ApplyTM.cbody` 的字母，可能省掉整台机。
4. **装配 `LayoutInputTM`**：`ComputesBoolInSpace` 组合引理已在 GAP_AUDIT_2 排 2；
   `sealTM` → 重发机 → 表段机 三段的接续（每次接续都要写状态重贴 + 带子对齐的引理，
   本轮的 `handoff_tape` / `swapInL_tape` 就是这种引理的样板）。

**本轮之后的风险变化**：段交换从"不知道有没有现成件"降到"有现成手法（`RevCellsH.swap4`）
但枢/字母表不对，自己造了 ΓH 版、且证明同符号段只需要 `3|Δ|` 步"；
封边这一格彻底焊死。剩下的真缺口还是 ①②（表段段数、`z` 的复制），与段序无关。

---

**验证**：`lake env lean PvsNP/LayoutSegH.lean` 零 error / 零 warning；
公理 `[propext, Quot.sound]`（`swapSeg_space` 用了 `omega`，Quot.sound 来自它）；
375 行、零 sorry / 零 admit；已 import 进 `PvsNP.lean`，`bash tools/gate.sh` 三项待跑。
