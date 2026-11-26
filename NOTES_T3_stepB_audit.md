# T3 · stepB（阶段 7→11）装配审计（2026-11-26 08:5x，子代理 `pvnp-stepB2`）

> 结论先说：**阶段 7→11 现在串不成一台机，缺的不是接线手艺，而是 4 个不存在的前置件**
> （下面 §3 逐条给证据）。本轮把「接线前必须先有的 side condition」和「唯一一对真能接的相邻段」
> 补上了（§4），`stepB` 本身**没做**，原因不是时间不够，是缺件。

---

## 1. `stepA` 出口的真实形状（机器算出来的，不是读代码推的）

`#eval` 跑 `stepAIn / stepAOut`（`W=4, q=1, k=1, a=2, v=1, A=[(1,false)]`，`81` 步），
`o=1 z=0 s=2 x=3 w=4 y=5 t=6`，`⟨…⟩` 是读写头位置：

```
入口： ⟨o⟩ ozWSoozWoooXoozWSooz
出口： XXzWSoozWooozooXWSoo ⟨z⟩
```

把出口摊成带序（左→右），记 `Y = (encCellsW W A ++ o^(a+1)).reverse`：

```
L  x^(q+1) z w^(W-q-2)  s  encCellsW W A  o^(a+1)  z  o^(k+1) x w^(W-k-2)  s  o^(k+1)  ⟨z⟩  R6
   └── 状态格（readState 涂成 x）──┘   └──── 格区（A 的格子 + 旧头格降级）────┘ └ 新头格 ┘
```

也就是：

* 状态格被 `readState` 涂成 `x^(q+1) z w^(W-q-2)`（**状态号仍在带子上，但是 `x` 不是 `o`**）；
* 新头格（第 `a+1` 格）已经写成 `o^(k+1) x w^(W-k-2)`（宽度 `W`，标记 `x`）；
* 头最后停在**格区右边第二个 `s` 之后的 `o^(k+1)` 段尾的 `z`** 上，
  右边是 `R6`（原本接在源段后面的东西）——**不是**格区内的任何格子。

## 2. 各段入口形状（逐字引自代码）与比对

| 阶段 | 定理 | 入口（逐字） | 与 §1 的出口 |
|---|---|---|---|
| 7 还源 | `StepWrite.restore_run k L R` | `⟨0, L, y, y^k z :: R⟩` | ❌ 出口整条带**没有 `y`**，头在 `z` 上 |
| 8c 查表 | `RoundOne.roundOne_run_hit` | `⟨inl 0, L, o, o^γ z :: o :: (o^γ z :: o^(q1+1) z :: o :: Rest)⟩` | ❌ 头不在 `o` 上，左边不是 `L`，右边不是五项表 |
| 8c 不等 | `roundOne_run_miss` | `⟨inl 0, w :: L0, o, o^γ z :: o :: (o^b0 z :: (groups t ++ w :: w^G o :: R))⟩` | ❌ 需要 `w^G ++ seg0 …` 的带缝表（`Lookup5.tabGap`） |
| 9 移头（右） | `StepMove.moveRight_run npad u L R` | `⟨0, L, x, w^npad ++ o^(u+1) ++ z :: R⟩` | ❌ 头在 `z`，标记 `x` 在很左边那一格里 |
| 9 移头（左） | `StepMove.moveLeft_run npad u pre R` | `⟨0, o^(u+1) ++ (w^npad ++ z :: pre), x, R⟩` | ❌ 同上 |
| 10 写状态 | `StepWrite.copyRun_run k pad L R` | `⟨0, L, x, w^pad ++ s :: (o^(k+1) ++ z :: R)⟩` | ❌ 需要「目标格标记 `x` + 紧邻一个 `s` + 源段」的形状 |
| 11 回锚点 | `StepBack.backToSep_run A'' b L R g` | `⟨0, A'' ++ b :: s :: L, g, R⟩`（`A''`、`b`、`g` 都不含 `s`） | ✅ **唯一**能直接接的（见 §4.2） |

## 3. 缺件（4 个，按阻塞顺序）

### 3.1 缺件 A：`dir`（表第 5 段）没有任何消费者

`Lookup5.tabGap` 每项是五段 `q | g | q' | g' | dir`，但查表命中后
`RoundBranch.hitPath = stepRight ▸ skipZ 1` 只走到 **`seg3 = g'`**（第 4 段）就结束，
`seg4 = dir` 从来没人读（`grep seg4` 在 `Lookup5 / RoundBranch / SkipK` 里只剩注释）。
而阶段 9 要按 `dir` 选 `moveRight` 还是 `moveLeft`——这两台机器状态类型不同（都是 `Fin 4`，
但转移表不同），必须有一台「读一元段 → 分支」的解码机（比如 `dir=1` 段长 2 走右、段长 3 走左，
或者段长奇偶）。**这台机器现在不存在**，阶段 9 无从按 `dir` 接线。

### 3.2 缺件 B：`fillQ` / `fillG` 的入口布局（把查询抄进缝）没做

`GapFill.fillGap := StepWrite.copyRun`，入口硬要求 `x | w^pad | s | 源段`。
而表布局是 `… QHOME s GHOME s [w^G seg0 …]`（家都在 `s` 左边）。两者差一个镜像适配器，
`NOTES_T3_8c_design.md §7` 已写明「**还没做**」。没有它，8c 的入口（§2 第三行）根本造不出来，
也就谈不上「表里查到就拿到 `(q',g',dir)`」。

### 3.3 缺件 C：整表循环的单机（design §5 的 `step1`）不存在

`Search5.search5_loop` / `Lookup5.advance_loop` 都是**条件式**（要求 `hstep : M` 每跑 `P` 步回到
起始态）。要满足 `hstep`，必须把 `cmpU / clearGap / toGap / skipZ / 落点` 全部重编号进**一台**
`Fin K` 机器（design §7 明写「还没做」）。`RoundOne.roundOneLt/Gt` 只跑**一项**（一个回合），
不是「扫完整张表」。

### 3.4 缺件 D：表区 → 格区的导航段（带 `q'` / `g'` / `dir` 过去）

阶段 7/8 在表区，阶段 9/10 在格区，中间隔着整个格区 + `s`。机器模型里没有「寄存器」，
要带三样东西过带子，只有两条路：写进专用段（比如把 `g'` 抄进工作区某格，再让 9/10 去读），
或者用「段长 = 值」的约定沿途保留。**这两条路都没有任何已证的机器或布局定义。**

### 3.5 于是 §2 的表只有一个 ✅

`stepA` 的出口恰好和阶段 11（`backToSep`）能接：从出口那个 `z` 往左，
最近的 `s` 就在 `o^(k+1)` 前面（`o` 不含 `s`，`A'' = o^k`、`b = o`、`g = z`），
位置合法。这一条已证（`StepAJoin.stepAback_run`）。但阶段 11 是**最后**一段，接它没有推进。

## 4. 本轮补上的（可直接复用，全部零 sorry / 公理只 propext + Quot.sound）

### 4.1 `PvsNP/StepA.lean`（改 1 处，陈述不变）

* `stepA_run` 拆成 `stepA_run_aux`（返回 `run` 等式 **∧** 全程不停机），
  `stepA_run` 与新增 **`stepA_run_state`** 各取一分量。理由：任何 `seq` / `branch` 都要
  「到接受态之前不停机」这条 side condition，原来 `obtain ⟨rAll, _⟩` 把它丢了。
  `stepA_run` 的陈述**逐字未变**（`decide` 实例仍过）。

### 4.2 `PvsNP/StepAJoin.lean`（新，~150 行）

* `stepAback := stepA ▸ backToSep`，**`stepAback_run`**：
  入口 `stepAbackIn`（`stepAIn` 抬 `Sum.inl`）→ 出口 `stepAbackOut`（锚点 `s` 右边一格 `o`），
  步数 **`stepAsteps + 1 + (k+3)`**（例：`81 + 1 + 4 = 86`，`decide` 真跑）。
* 三条**机器验过的否定事实**（钉住「出口不能直喂 7/8c」）：
  `stepAOut` 的整条左边没有 `y`；头的符号是 `z`；左边长度 20。

### 4.3 `PvsNP/StepBSafety.lean`（新，~150 行）

阶段表里缺的两条 side condition：

* **`restore_run_state`**（阶段 7）：`k+2` 步之内（`i ≤ k+1`）状态恒为 `0`（≠ 接受 1 / 拒绝 2）；
* **`moveLeft_run_state`**（阶段 9 左分支，`moveRight` 的镜像，原来完全没有）：
  `u + npad + 3` 步之内（`i ≤ u + npad + 2`）状态 ≠ `2`（接受）/ `3`（拒绝）；
  中间还给了 `ml_skip_state`（状态 `1` 往左走的不变式）。

### 4.4 `PvsNP/RestoreBack.lean`（新，~130 行）

阶段 **7 ▸ 11** 的最小串联（§2 里唯一一对形状真能接的）：

* `restoreBack := restore ▸ backToSep`，**`restoreBack_run`**：
  入口 `⟨0, s :: L, y, y^k z R⟩` → 出口 `⟨1, s :: L, o, o^k z R⟩`，
  步数 **`(k+2) + 1 + (k+3)`**（`k=2` 时 10 步，`k=0` 时 7 步，两个 `decide` 实例）。
  这条正好把 `restore_run_state` / `backToSep_run_state` 都用上，是 `stepB` 里「还源后回锚点」
  那一小截的可用骨架。

## 5. 下一步的建议顺序（每步都可独立证、都可单机 `decide`）

1. **解码 `dir`**：读 `seg4` 的一元段（或段长）决定方向，产出一台 `readDir`（`Fin 4` 左右），
   先证「读 `o^(e+1) z` → 分支」的 run 引理；缺件 A。
2. **`q'` / `g'` 的搬运**（缺件 D 的落地）：设计一个「工作区格」，把 `seg3/seg4` 抄进去，
   让阶段 9/10 能按「格内 `x` + 紧邻 `s`」的形状直接吃（`copyRun` 的入口形状就是现成的）。
3. **`step1` 总机**（缺件 C）：按 design §5 手编 `Fin K`，用本轮补的 `moveLeft_run_state`
   这类 side condition 拼 `branch`。
4. **`fillQ`/`fillG` 的镜像适配器**（缺件 B）：`fillGap` 的入口是 `x | w^pad | s | 源`，
   表布局是 `QHOME s GHOME s …`，写一台反向机（或先把家抄到符合入口的位置）。
5. 再谈 `stepB`：`7 ▸ (表区四件事) ▸ 导航 ▸ 9 ▸ 10 ▸ 11`。

> 提醒：阶段 9/10 之后的「回锚点」不是 `stepA` 出口那种情形，而是「格区内某格 → 格区开头」
> （`StepCellStart.backToCellStart_run`，`|A|+3` 步），`stepAback` 那条只是给「出口处」用的样板。
