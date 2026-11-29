# NOTES_P31_HEADFULL —— 走头腿（墙 ⇄ 模拟区首格）+ 一回合整机

2026-11-29 · P33 A2 线 · 仓库 `projects/frontier/p-vs-np-lean` · 起点 `acc47a7`
交付物：`PvsNP/WallHeadH.lean`（绿）+ `PvsNP/RoundLoopFull.lean`（绿）
验证：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/<file>.lean` → 零 error、零 sorry、零 admit；
公理只剩 `propext` / `Classical.choice` / `Quot.sound`。

---

## 1. 两条腿的带形

记 `nL = |cellsOf W vsL|`、`k = W - (a+2)`。

| 腿 | 入口 | 出口 | 步数 |
|---|---|---|---|
| ① 墙 → 模拟区首格 | `⟨scan, L, hs, cellsOf ++ cell a ++ headcell b ++ rest⟩` | `⟨done, (cellsOf)^rev ++ hs :: L, hz, cbody a ++ hhd :: (cbody b ++ rest)⟩` | `wh1Steps W nL = nL + 2W + 2` |
| ② 模拟区首格 → 墙 | `⟨walk, (cellsOf)^rev ++ hs :: L, x, T⟩`（`x ≠ hs`） | `⟨done, L, hs, cellsOf ++ x :: T⟩` | `wallSteps nL = nL + 2` |
| ③ 回墙（`turn` 起步） | `⟨turn, (cellsOf)^rev ++ hs :: L, x, T⟩` | 同 ② | `retLeg = nL + 3`（`s_turn` 1 步 + ②） |

① 的出口**正好是 `MarkerSwapH.mswapIn` 的入口带形**（head 在 `hz`、右带 `cbody a ++ hhd :: …`），这就是「腿 → 搬标记」能直接对接的原因。

## 2. 一回合整机的带形与步数闭式

`swapRigTM := wh1TM.seq (mswapTM.seq retTM)`（`RoundLoopFull.lean` §1）

* 入口：`⟨inl scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩`
* 出口：`⟨inr (inr done), L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩`
* 带子层面：**`cell a ++ headcell b ↦ headcell a ++ cell b`**（`MarkerSwapH.cell_headcell_shape`）

步数闭式（`rigSteps_eq`）：

```
rigSteps W nL = wh1Steps + 1(交棒) + mswapSteps + 1(交棒) + retLeg
             = (nL+2W+2) + 1 + (2W+2) + 1 + (nL+3)
             = 2·nL + 4W + 9
```

⚠️ 与 `scratch/diff_A.md` §3 的 `2|vsL| + 4W + 8` **差 1 步**：diff 按 `retTM` 从 `RT.walk` 起步算，
`TM.seq` 交接总落在 `N.start = RT.turn`，`turn → walk` 是额外 1 步。要么接受 `+9`，
要么改 `retTM.start`（要动已绿的 `WallRoundH`，本轮不动）。

## 3. 复用了哪些已有定理（零重造）

| 已有件 | 谁在用 | 怎么用 |
|---|---|---|
| `ApplyTMWalk.walkHit` | `WallHeadH.wh1_scan` | ① 的右扫 = 它的实例（`μ := hhd`，收步 `(dec1,hhd,left)`），零新归纳 |
| `WallRoundH.retWalk` | `WallHeadH.simRegion_to_wall` | ② 逐字引用（`A := (cellsOf vsL)^rev`），只补 `reverse_reverse` |
| `WallRoundH.s_turn` | `RoundLoopFull.retLeg` | `turn → walk` 那一步 |
| `MarkerSwapH.mswap_run`（`mswapIn`/`mswapOut`） | `RoundLoopFull.swapRig_run` | ② 段整段引用，不重证 |
| `TM.seq_run_inl_from` / `seq_step_accept` / `seq_run_inr` | `swapRig_run` | `seq` 三件套（`seq_run_accept_from'` 的等价拆解；拆开写是为了不被投影形卡住带形） |
| `RoundIterate.roundIterate_run` / `roundIterate_run_closed` / `rounds_full_shape` | `RoundLoopFull.roundLoop_run` | k 圈迭代的 `hR` 槽位 |
| `MarkerSwapH.cell_headcell_shape` | 文档层 | 说明「换标记」在带子层面就是 `cell a ++ headcell b ↦ headcell a ++ cell b` |

新增的**真内容**只有一块：`WallHeadH.wh1TM` 的「解块体」相位
（站在 `hhd` 上左行解 `cbody a = ho^(a+1) ++ hz^k`，退回 `cell a` 首格，步数 `W+1`，`W`/`a` 都不进状态），
`wh1_dec_hz_aux` / `wh1_dec_ho_aux` 两条归纳把它证完，且带「沿途不停机」合取项。

## 4. 还差什么（如实，两处）

### 4.1 三台子机的「逐相位不停机」（唯一阻塞 `swapRig_run` 变无条件）

`TM.seq` 的拼装要求前段沿途不提前停机（`CntRefill3H` 头注同一堵墙）。现在
`RoundLoopFull.swapRig_run` 收 `h1nh` / `hleg` / `hNnh`，加固版 `swapRig_run_hnh` 已把后两条
收敛掉（`hleg := mswapRet_run`、`hNnh := seq_noHalt_from`），**真正只缺三条**：

* `h1nh`（`wh1TM`）：`wh1_dec_hz_aux` / `wh1_dec_ho_aux` 的第一合取项已经把 hz/ho 两相位的不停机
  证好了（状态 ∈ {`scan`,`dec1`} / {`dec1`,`dec2`}）；只差**右扫相位**一条「状态恒 `scan`」的
  不变式——照 `ApplyTMWalk.walkHit` 的归纳骨架抄 ~15 行。
* `h2nh`（`mswapTM`）：差 `ms_scan_right_aux`（状态恒 `2`）与 `ms_scan_left_aux`（状态恒 `3`）两条
  状态不变式，各 ~18 行列表归纳。
* `h3nh`（`retTM`）：差 `RT.walk` 相位「状态恒 `walk`」~15 行 + `s_turn` 那一步（现成）。

三条补完即可删掉假设、`swapRig_run` 变无条件（其余一字不改）。

### 4.2 「标签回入口族」还差一段

`swapRigTM` 的 `accept = inr (inr done)`，而入口标签是 `inl scan`——**labels 不同**，
所以不能直接把 `swapRigTM` 喂给 `roundLoop_run` 的 `hR`（它要求每圈入口标签 `s` 不变）。
要做真 k 圈，还缺一截「回台账」：把标签搬回入口族、顺手把 `stateOut` 三元组写回参数区
（或者按 `WallRoundH.wallToWall_run` 的 `TapeEq` 级对账去接）。
`roundLoop_run` 本身已经把这事的形状写清：吃 `hR : ∀ r, R.run (cost r) (wallEntry r) = wallEntry (r+1)`，
给 `K` 圈 + 闭式总步数 `K · cost`。

## 5. 两版 `RoundLoopFull` 对照（同一条 A2 线撞车，如实记）

| | 仓库里的 `PvsNP/RoundLoopFull.lean` | `scratch/A2_RoundLoopFull.lean`（独立第二版，已绿） |
|---|---|---|
| 主定理名 | `retLeg` / `mswapRet_run` / `swapRig_run` / `roundLoop_run` | `ret_from_turn_run` / `swapRig_run` / `roundLoop_run` / `roundLoop_swapRig` |
| `swapRig_run` 义务 | `h1nh` + `hleg` + `hNnh` | `h1nh` + `h2nh` + `h3nh`（最省） |
| 出口带形 | `hhd :: (cbody a ++ hz :: cbody b)` 形 | 格语言 `headcell a ++ cell b` |
| k 圈闭式 | 未给（只转 `costSum`） | `roundLoop_run` 给 `K * c`，`roundLoop_swapRig` 给 `K·(2nL+4W+9)` |
| 真机复验 | 无 | `swapRig_demo` / `swapRig_demo_cell`：`W=2, a=b=0` 真跑 17 步，`decide` 过关 |

加固节已把第二版最要紧的两点（`seq_noHalt_from` 推出的 `hNnh`、`decide` 真机复验）并进仓库版，
所以两版现在都绿、结论互相对得上。
