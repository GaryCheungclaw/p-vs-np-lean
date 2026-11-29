# NOTES_P31_REGIONRESET —— A4 线交付（P33）：区域复位机 `rstTM` + `loop2TM` + `k` 圈族

日期：2026-11-29 · 文件：`PvsNP/RoundRegionReset.lean` · 提交前缀 `feat(P33):`
验证：只跑 `lake env lean PvsNP/RoundRegionReset.lean`（EXIT=0，零 error / 零 sorry / 零 admit）

---

## 0. 一句话

A 线（`RoundLoopFull`）留下的**唯一**几何缺口 —— 「把一回合的出口区搬回下一圈的入口区」——
已经造成一台真机器 `rstTM`；再把它与整圈机接成**单台可自己连跑的接缝机 `loop2TM`**，
于是「k 圈连跑」变成一条普通定理：`loop2TM.run (K · trip2Steps) c₀ = c₀`（带子逐字不动）。

## 1. 缺口是什么（A3 原话，硬事实）

- 真回合必改右带：入口首符号 `hz`（`cell a` 的首格）、出口首符号 `hhd`（`headcell a` 的首格）。
  所以 `RoundIterate.roundIterate_run` 里那个 **固定右带** `reg` 槽位对真回合不可满足；
  真机满足的是「右带逐圈给」的族 `reg : ℕ → List ΓH`。
- 连跑第二圈还缺一台机器，把

  ```
  headcell W a ++ cell W b   ↦   cell W a ++ headcell W b
  ```

  即把标记 `hhd` 从第二块搬回第一块（与 `mswapTM` 反向）。**本文件就是这台机器。**

## 2. 为什么反向比正向难（一句硬话）

正向（`mswapTM`）的目标位（第二块块首）**本来就是 `hhd`**，符号可寻。
反向的目标位现在是 `hz`，与第一块块体尾部的 `hz` 填充**同符号**，按符号扫分不开。

出路：用格体规范形当路标。

```
cbody W v = ho^(v+1) ++ hz^(W-v-2)
块首 hhd │ ho^(a+1) │ hz^(W-a-2) │ hz（第二块块首）│ ho^(b+1) │ …
                                   ↑ 这里 hz 串直接接上 ho
```

跨过 `ho` 串、再跨过 `hz` 串，**撞到的第一个 `ho` 就是第二块块体首格**，它左一格正是第二块块首。
全程只认「`ho` 串 / `hz` 串」，`W` / `a` / `b` / `nL` 一个都不进状态（`W`、`a`、`b` 只在**前提**里）。

## 3. 机器（9 态，一个 `δ`，`start = scan`，`accept = fin`，`reject = bad`，`blank = hz`）

```
scan: hhd → h1 右   │ 其他 → 右（走到第一块块首）
h1  : ho → 右       │ hz → h2 原地（跨 ho 串后换相，不移动，省掉「换相后头已在 ho」的分裂记账）
h2  : hz → 右       │ ho → h3 左（跨 hz 串，撞第二块块体的首个 ho，退一格到块首）
h3  : hz → 写 hhd、原地 → h4（第二块块首打标记）
h4  : hhd → 左 → h5 （离开新标记）
h5  : ho/hz → 左    │ hhd → 写 hz、原地 → bk（跨第一块块体，撞旧标记，抹掉）
bk  : 左行 ─→ 撞 hs → fin（回墙）
```

出口：头回墙 `hs`、左带逐字 `L`、模拟区 `headcell a ++ cell b ↦ cell a ++ headcell b`。
**空间中性**（一个字不多不少）。

## 4. 交付清单（全部无条件，前提只有几何 `a + 2 ≤ W`、`b + 2 ≤ W`）

| 内容 | 定理 |
|---|---|
| 机器 / δ 查表 / 单步形态 | `rstTM`、`rstδ_*`、`step_S`/`step_R`/`step_L`、`rst_run_one` |
| 走段工具 | `rst_h1_ho`、`rst_h2_phase`、`rst_h4_h5`、`rst_bk_left`、`rst_bk_state` |
| ① 主定理（逐字搬区） | `reset_run`（`headcell a ++ cell b ↦ cell a ++ headcell b`） |
| ①′ 出口带形 / 不带写 | `reset_out_shape`、`reset_tapeStr`、`reset_noWrite` |
| ② 全程不停机 | `rst_noHalt`、对外名 `reset_noHalt` |
| ③ 空间界 | `reset_space`（空间中性） |
| ④ `decide` 小实例 `W = 2` | `reset_demo`（12 步真跑）、`reset_demo_raw` |
| ⑤ `TM.seq` 直连 | `seqTripTM = swapRigTM.seq rstTM`、`seqTripSteps`、`seqTrip_run` |
| ⑥ 单台接缝机 | `l2δ`、`loop2TM`、`trip2Steps`（+`trip2Steps_eq`）、`l2δ_inl/inr`、`l2_inl_step`/`l2_inr_step`、`l2_seam_accept`/`l2_seam_fin`、`l2_transport_inl`/`l2_transport_inr`、`trip2_run` |
| ⑦ `k` 圈 | `loopK_family_run`（族版，`reg : ℕ → List ΓH` 逐圈给）、`loopK_trip2_run`（`K · trip2Steps` 带子逐字不动）、`loopK_trip2_family` |
| ⑧ 自带副本（见 §6） | `seq_noHalt_gen`、`msRet_nh`、`swapRig_nh`、`move_congr_blank` |

## 5. 步数闭式

| 量 | 闭式 |
|---|---|
| 复位机 | `rstSteps W nL = 2·nL + 2·W + 8` |
| 整圈（A 线） | `rigSteps W nL = 2·nL + 4·W + 9` |
| 一圈（回合 + 接缝 + 复位 + 接缝） | `trip2Steps W nL = rigSteps + 1 + rstSteps + 1 = 4·nL + 6·W + 19` |
| `K` 圈 | `K · trip2Steps W nL` |

相位账（复位机）：`p1 = A+2`、`p2 = B+1`、`p3 = 1`、`p4 = F1+2`、`p5 = 1`、`p6 = V+2`、`p7 = A+2`，
其中 `A = |cellsOf W vsL|`、`B = a`、`F1 = W-(a+2)`、`V = b + (W-(b+2))`；
到 `bk` 累计 `A + 2B + 2F1 + 10`，再 `A+2` 步回墙 ⇒ 总步数 `2A + 2B + 2F1 + 12 = 2nL + 2W + 8`。

## 6. ⚠️ 本 checkout 的一条环境事实（写给后面的线）

`PvsNP/RoundLoopFull.lean` 的源码（11:18）**比它的 `.olean`（10:52）新**，所以源码里的

- `RoundLoopFull.swapRig_noHalt`、`swapRig_run_cell`、`mswapRet_noHalt`、`loop_not_halted`、
  `loopRound_swap`、`seq_noHalt_from`、`TM.seq_noHalt`

在 `.olean` 里**都不存在**（编译报 `Unknown identifier`），而 `swapRig_run` 是**旧版（带三个前提）**。

我这边**没有**去重建 olean（规则：只 `lake env lean` 自己的文件，不 `lake build`），
而是在本文件里**自带了那两段不停机证明**（`seq_noHalt_gen` = `seq_noHalt_from` 的副本，
`msRet_nh` = `mswapRet_noHalt` 的副本，`swapRig_nh` = `swapRig_noHalt` 的副本），
表一字不改、结论一字不差。**等 `lake build` 重建过 olean 之后，这三条可以直接换成库里的名字。**

## 7. 公理核对（`#print axioms`，文件末尾）

```
reset_run            → [propext, Quot.sound]
reset_noHalt         → [propext, Quot.sound]
trip2_run            → [propext, Classical.choice, Quot.sound]
loopK_family_run     → [propext, Quot.sound]
loopK_trip2_run      → [propext, Classical.choice, Quot.sound]
seqTrip_run          → [propext, Classical.choice, Quot.sound]
reset_demo           → [propext]
```

（`Classical.choice` 来自 `decide` / 库引理，仓库允许；**没有** `sorryAx`。）

## 8. 还剩什么（给 A 线 / 下一圈）

1. **`RoundLoopFull` 重建 olean**（`lake build`），之后把 §6 的三条自带副本换成库名即可（可选，纯整理）。
2. 「`k` 圈」现在是**一台真机 + 一条定理**（`loopK_trip2_run`），但它是**同参数**连跑
   （每圈 `a`、`b`、`vsL` 相同、右带相同）。真语义是每圈 `a` 变 `hd`（新标记位）、`b` 保持。
   要「`a` 逐圈给」的版本，只需把 `loopK_family_run` 的 `hstep` 用**逐圈参数**的 `trip2_run` 喂进去
   ——族版已经写成任意 `R`、`st`、`L`、`reg`、`cost` 的形式，**结构上已经支持**，
   差的只是「把 `trip2_run` 的 `a` 参数也做成 `ℕ → ℕ`」的一层包装（机械活，无新几何）。
3. `RoundIterate.roundIterate_run` 那个**固定右带**槽位没有被改（不属本线），
   但本文件的 `loopK_family_run` 就是它的「逐圈给」替代品，可直接替换调用点。
