# T3 规格：在编码上跑一步（2026-11-25 19:5x 起草，20:0x 更新）

## ✅ 现在有什么（2026-11-25 20:0x 实测）

| 阶段 | 文件 | 定理 | 步数 |
|---|---|---|---|
| 0 配置编码 | `CfgCodec.lean` | `encCfgW` / `decCfgW` / `decCfgW_encCfgW` + 长度、无 `x` 引理 | — |
| 1 找头格 | `StepPhase.lean` | `phaseFindHead_run_cfg` | `j*W + W + v + 3` |
| 2 读状态 | `StepPhase.lean` | `readState_run_cfg` | `W + 1` |
| 3 搬头（右） | `StepMove.lean` | `moveRight_encCellsW` / `'` | `W-(v+2) + v' + 3` |
| 3 搬头（左） | `StepMove.lean` | `moveLeft_run` | `v + npad + 3` |
| 查表 | `LookupTM.lean` | `lookup_scan`（T2 子代理） | 线性 |
| 3.5 不停机 | `PhaseSafe.lean` | `phaseFindHead_run_state{,_cfg}` / `readState_run_state{,_cfg}` / `moveRight_run_state` | — |
| 4a 擦格 | `StepErase.lean` | `eraseCell_run` | `2v+5` |
| 4b 回本格左端 | `StepCellStart.lean` | `backToCellStart_run` | `|A|+3` |
| 4c 回格子区锚点 | `StepBack.lean` | `backToSep_run` | `|A|+3` |
| 4d 回锚点不停机 | `BackSafe.lean` | `backToSep_run_state` | — |
| **串机示例 1** | `StepMoveTwice.lean` | `moveRight_twice`（头连挪两格） | `t+1+s` |
| **串机示例 2** | `FindAndBack.lean` | `findAndBack_run`（找头 + 回锚点） | `(A*W+W+v+3) + 1 + (v+A*W+3)` |

> 🔴 **20:1x 设计更正：不要算下标，改成线性搜索。**
> 原计划是「把 `(q, g)` 编成下标 `i = 3(q*m + g)`，再用 `lookup_scan i` 直接跳到第 `i` 项」。
> 在一元编码上算这个下标需要**一元乘法**（`q*m`），代价二次，而我们后面要在 `2^m` 轮里反复调用。
> 正确做法：**顺着表一项一项比**。表里每项本来就是 `(q, g, q', g', dir)` 的一元串，
> 机器只要「读当前项的第一个一元段，和我带上的状态号同步走一遍，看是不是同时用完」，
> 相同就取这一项，不同就跳到下一项（每项长度已知，跳过是线性的）。
> 于是单步模拟代价 `O(表长 * W) = O(km * W)`，全循环 `2^m` 轮仍在空间 `poly` 内。
> ⚠️ 注意：T2 的 `lookupTM`（`lookup_scan`）走的是**按下标定位**那条路（`initCfg i` 要求带上已经有
> `i` 个 `x` 标记），所以它不能直接拿来当线性搜索用。两者都要：`lookupTM` 留着（它已经证完，
> 是「第 i 项怎么取」的机器），T3 主路径另写一台「比一项、跳一项」的搜索微码。
> 如果最后决定还是用下标路线，那就要先在一元上算 `3*(q*m+g)`，这一段的代价必须在笔记里写清楚。

**还差**：`phaseLookup` 的接驳（把状态号+格值递到表段、取回三元组）、
`phaseWrite`（改头格的一元段 = 抹 + 写）、以及把所有阶段用 `TM.seq` 串成一台机器
（`Seq.seq_run_accept` 需要每个阶段「中途不停」的 side condition，得单独证）。


## 目标

一台**固定**机器 `stepTM`（类型 `TM (Fin K) (Fin M)`，不依赖输入），输入是
`CfgCodec.encCfgOf c` 的那段编码 + 表段 + 工作区，跑完之后解码出来是 `stepData d c`
对应的下一台配置。

形式化目标（一句话）：

```
decCfgOf (run_step) (run stepTM t (initTape c)) = some (下一台配置的值表示)
```

只要这条成立，T7 的循环和 T9 的装配就都只是「接起来」。

## ⚠️ 边界约定（20:2x 补）

* **左右各多留一格空白格**：`moveRight` / `moveLeft` 要求邻格存在；`moveLeft` 若撞到
  状态段后面的 `s` 会进拒绝态（这是有意的错误信号）。所以模拟窗口两端必须各留一格
  （值 0 的普通格 `o z w^…`），这样「移到窗口外」变成「移到空格」而不是越界。
* **旧标记位置会留一个 `z`**：搬完之后原位置变成普通终止符 `z`，这是对的
  （`StepMoveCheck.lean` 用 `decide` 验过）。所以搬头不改格子数、不改总长度。
* **`w` 和 `o` 都不是终止符**，这是「跳过」只需要一个状态的原因；一旦有人在编码里
  用 `w`/`o` 表示终止符，这两台机器立刻失效。

## 带子布局（沿用 T1 的 A 段 + B 段 + 工作区）

```
[0] A 段(机器元数据 k,m,d,start,accept,reject,blank,inp)  [0]
[0] B 段(表：3km 个一元段)                                 [0]
[0] 配置段: <状态段 encU q> s <格子...>                     [0]
[0] 工作区(计数器就是候选 y / 临时格)
```

配置文件由 `CfgCodec` 给出：

* `encCfgOf c`：状态段 + `s` + 格子串（头格用 `x` 收尾）
* `decCfgOf n`：读回 `(状态, 左格, 头格, 右格)` 的**值**表示（`Fin` 的界由调用方保证）

## 五段式（每段单独可证）

1. **`phaseFind`：定位头格**
   从配置段开头右扫，数格子（每格只有两种收尾：`z` 普通、`x` 头部）。见到 `x` 就停。
   交：`(左格数, 头格值)`；不变式：表段与状态段没被动过。
2. **`phaseLookup`：查表**
   把 `(状态号, 头格值)` 编成 `encU q` / `encU g`，用 T2 的 `lookupTM` 在表段上线性扫，
   取回三元组 `(q', g', dir)`。**这是唯一需要 T2 主定理 `lookup_scan` 的地方。**
3. **`phaseWrite`：写格**
   回到头格，把 `o^(g+1)` 的计数改成 `g'` 的计数（先抹成 `z` 再写新串；抹和写都是「标记 + 走」）。
4. **`phaseMove`：挪头标**
   按 `dir` 把 `x` 往左/右挪一格（`stay` 不动）。边界情况：挪出配置段就用 `z` 补一格新空白。
5. **`phaseState`：写新状态段**
   回到最左，把状态段的计数改成 `q'`。

最后回到「配置段开头」，即编码形状复原——这样 T7 可以重复调用，不用清场。

## 步数预算

每段都是 `O(配置长度 + 表长)` 线性；一步的总代价 `O(n)`，
`configCount k m S` 步的乘积仍在 `SpaceAccount` 的多项式账里（用 `space_account_pspace`）。

## 交给谁做

这一段工作量最大（5 个 phase × 每个 3-6 条 `run` 引理）。建议开**独立会话**做，
不要和 T7 混在一起；每完成一个 phase 就 commit 一次。

## 现成可用的东西（别重写）

| 需要 | 现成 |
|---|---|
| 读状态段 | `CfgCodec.decState` / `decU_encU`（`LookupTM`） |
| 读格子 | `CfgCodec.decCell` / `decCell_encCell` / `decCell_encHead` |
| 拆 left/head/right | `CfgCodec.findHead` / `findHead_mkCells` |
| 整配置往返 | `CfgCodec.decCfgOf_encCfgOf` |
| 查表 | `LookupTM` 的 `lookupTM` + 21 条单步引理（主定理待修完） |
| 计数器 | `CountFix.countTM` / `CountRun.run_inc` |
| 顺序复合 | `Seq.TM.seq` / `seq_run_accept` |
| 空间账 | `SpaceAccount.space_account_pspace` |
| 搬字母表 | `Interp.mapTM` / `padTM` / `Retract` |

## ✅ 已实现：定宽格子（19:5x）

`CfgCodec` 里已经加好定宽版本，**直接用这个，不要用变长版**：

| 东西 | 说明 |
|---|---|
| `encCellW W v` | `o^(v+1) z w^(W-(v+2))`，长度恒为 `W` |
| `encHeadW W v` | 同上，收尾换成 `x` |
| `encCellsW W vs` | 一串定宽格子 |
| `encCfgW W q vs` | `<状态格> s <格子串>` |
| `decCfgW W n l` | 读回来（燃料 = 格子数） |
| `decCfgW_encCfgW` | **往返定理，已证**（前提：状态号与每个格子值 +2 ≤ W） |
| `skipW` / `skipW_replicate` / `skipW_skipW` | 吃掉填充符号 `w` |

于是「改写一格」= 原地写 `W` 个符号，**长度不变、不用移位机**。`W` 取机器符号数即可。

## 下面这段是当时的设计推理，留着当背景

`CfgCodec` 现在用的是**一元变长**格子（`o^(v+1) z`）。好处是和 T2 的 `encU` 一致、读着简单；
坏处是**改一个格子的值会改变长度**，后面的内容全都要挪 —— 那就得再写一台「移位机」，
而且每挪一格都是 `O(n)`，一步的代价变成 `O(n^2)`，循环 `2^m` 轮直接爆掉。

**建议的替代：定宽格子**。每格固定 `W` 个符号（`W = ⌈log2 m⌉ + 1`，或者直接取机器符号数的二进制位宽），
写成 `b_1 b_2 … b_W`（二进制，高位在前或后都行）。这样：

- 改写一格 = 原地写 `W` 个符号，**长度不变，永不挪动**；
- 头标记 `x` 单独占一格（或者用「第 0 位是否置位」当标记），挪头 = 挪一个定宽格子 = `W` 步；
- 读回整张配置的引理和现在 `CfgCodec` 的结构一样，只是 `decCell` 换成「读 `W` 个符号按位拼」。

代价：`CfgCodec` 要改一版（`encCell`/`decCell` 换实现，`encCfg`/`decCfg` 的骨架不动，
往返定理照样成立）。**这一步值得先做**，否则后面会卡在移位机上。

T2 的表段（一元变长）不用改：表是只读的，不会被改写。

## phaseWrite 的具体设计（20:3x 想清楚的）

要写的是头格的一元段：`o^(v+1) x w^(W-(v+2))` → `o^(v'+1) x w^(W-(v'+2))`，
其中 `v'` 是刚查表拿到的、**躺在表项里的一段一元**（源在这台的左边若干格）。

三步，都是原地做，长度不变（所以不用挪后面的格子）：

1. **抹**：从头格的 `x` 往左走 `v+1` 个 `o`，把它们逐个改成 `z`（或直接改成填充 `w`），
   直到撞到上一格的终止符 `z` 为止。抹完头格只剩 `x` + 填充。
   —— 这台的 `ml_skip` / `mr_skip` 已经能「跳过一段 `w`/`o`」，稍微改一个 `δ`
   就能变成「边跳边改写」，证明结构完全一样。
2. **写**：把源一元段（长度 `v'+1`）逐个 `o` 复到头上：每个 `o` 往左走一步。
   因为源和目的在同一带上，得用一个「标记 + 同步走」的双指针写法（源侧与目的侧各留
   一个 `x`），两个指针相向移动，最后一起停。**这是唯一需要真设计的一段。**
3. **补**：把 `x` 右边补齐 `W-(v'+2)` 个 `w`（从 `x` 右边原有填充里数），
   收尾停在新位置的 `x` 上。

代价：`O(W + v')` 一步；空间不变。写完之后带上形状正好是
`encCellsW` 的头格形式，可以直接接 `moveRight` / `moveLeft`。

**没开工的原因**：第 2 步的双指针写法需要先在纸上把状态表排清楚（大概 8-10 个状态），
而且要保证两个指针不会互相撞上。今天就到「阶段 3 + 边界约定」，第 2 步留给下一轮。

## 阶段衔接：锚定在配置段开头（20:0x 想清楚的）

现在三台机器**都是「头停在配置段开头的 `o` 上」出发**的：

| 机器 | 出发 | 收工 |
|---|---|---|
| `readState` | 配置段开头的 `o` | 停在 `s` 上，状态格的一元段被改成 `x`（当记忆用） |
| `phaseFindHead` | 配置段开头的 `o` | 停在头格的 `x` 上 |
| `moveRight` / `moveLeft` | 停在某个 `x` 上 | 停在邻格的 `x` 上 |
| `eraseCell` | 停在某个 `x` 上 | 还停在同一个 `x` 上 |

所以串机的规矩定成：**除 `moveRight`/`moveLeft`/`eraseCell` 这三台「就地改」的以外，
每台机器都要「回去」——收工时把头挪回配置段开头那个 `o`**。
阶段之间靠**格子里的 `x` 标记**传信息（谁被标记就代表什么），不靠带外的状态。

这样 `seq` 起来就简单：所有阶段同进同出同一个锚点，`seq_run_accept` 的带子形状直接接上。

> ⚠️ 还没做：`readState` / `phaseFindHead` 目前**没有**「回去」那一段（它们停在 `x` 或 `s` 上）。
> 补「回去」= 往左走到「第一个不是 `w` 也不是 `o` 的符号」（那就是配置段开头的 `o` 左边，
> 也就是 `encCellW q` 的 `z`），再右移一格。这台机器比 `moveLeft` 还简单（只找、不改）。

## 组件清单（20:1x）

* `PhaseSafe.lean`（子代理交）：`phaseFindHead_run_state{,_cfg}`、`readState_run_state{,_cfg}`、
  `moveRight_run_state`——每台在「到达接受态之前」都没停，正是 `Seq.seq_run_accept` 要的 side condition。
* `StepErase.lean`：`eraseCell` + `eraseCell_run`（`2v+5` 步）+ 两条 `decide` 验算。

## 串机的第一个具体例子（20:1x 卡住的地方，写清楚免得重踩）

`PvsNP/Seq.lean` 新增了 `TM.seq_run_inl_from` / `TM.seq_run_accept_from`（**任意起始格局**的版本，
已证，零 sorry）——这是串 T3 各阶段的钥匙（原来的 `seq_run_*` 只支持「从输入串起步」）。

想把 `moveRight` 和它自己串起来（连挪两格）当第一次实测，卡在**纯形式问题**上：
`seq_run_accept_from` 的副条件里，第二台机器的起始格局写的是
`(M.run t c).left` / `.head` / `.right` 这些**投影项**，而 `PhaseSafe.moveRight_run_state`
要的是展开后的具体列表；在 `hN` 里 `rw [moveRight_run]` 换不掉这些投影（rw 命中的是
`{ structure := ... }` 里的子项，但投影还没归约）。草稿在 `/tmp/StepMoveTwice_wip.lean`。

下次的解法（任选）：① 先 `have hmid := moveRight_run …`，再在 `hN` 里
`rw [hmid]` 之后 `simp only []`/`dsimp only` 把投影归约掉；② 或者别用 `seq_run_accept_from`，
直接用 `seq_run_inl_from` + `seq_step_accept` + `seq_run_inr` 手工 `calc`。

## ✅ 串机已经跑通了一个真实例子（20:1x）

`PvsNP/StepMoveTwice.lean`：`moveRight.seq moveRight` 把头连挪两格，零 sorry，
axioms 只有 propext/Quot.sound。三个关键点（下次直接抄）：

1. 用 `Seq.seq_run_accept_from'`（**终点格局直接给**，不用写 `(M.run t c).left` 那种投影项）。
   `Seq.lean` 里现在有两个版本：`seq_run_accept_from`（投影式）和 `'`（给 `c'` + `M.run t c = c'`）。
2. 副条件里的状态项要跟 `PhaseSafe` 的 `≠ 2 / ≠ 3` 对上；直接 `exact moveRight_run_state …` 即可
   （`accept`/`reject` 是定义，展开后就是 2/3）。
3. 最后一步 `rw` 之前必须 `dsimp only` 把 `{ … }.left` 这类投影归约掉，再
   `rw [show (StepMove.moveRight).start = (0 : Fin 4) from rfl]` 把 `start` 也换成字面量，
   否则 `moveRight_run` 的模式匹配不上。

`PvsNP/StepBackLemmas.lean`：`s_not_mem_encCellW` / `s_not_mem_encHeadW` / `s_not_mem_encCellsW`
（格子区里没有分隔符 `s`），这是「找完头再回锚点」那一步的前置条件。

下一步：给 `backToSep` 补「中途不停机」不变式（状态一路是 0），然后把
`phaseFindHead.seq backToSep` 串起来——那就是「找头 + 回锚点」一整段。

## 双指针一元复制的状态表（20:2x 排的，还没实现）

目的：把源一元段（长度 `k = v'+1`，紧跟在表项里）复制到头格（已擦成 `w`，从左端开始写）。

带子上同时要有两个标记：`x` 记「源读到哪」，`y` 记「目的写到哪」——
但当前字母表 `ΓL = Fin 5` 只有 `z,o,s,x,w`，**一个标记符号不够**，所以：
**要么把字母表扩到 `Fin 6`（加 `y`），要么用「`x` + 它左边紧邻的符号」编码第二个指针**。
建议扩字母表（`Fin 6`）——`CfgCodec` 里所有引理都不用改，只是 `w` 之后再加一个符号。

状态表（8 个，`Fin 9`：`0` 起点、`7` 接受、`8` 拒绝）：

| 状态 | 作用 | 读到什么 → 做什么 |
|---|---|---|
| 0 | 起手：在目的格左端 | 往右走到旧标记 `x`（那就是原来的 `v+1` 位置），把它改成 `w`，进 1 |
| 1 | 去源：往右跑 | 撞到 `s`（表尾）→ 进 2；否则一直往右 |
| 2 | 到源：往左退到源一元段的**末尾** `o` | `o` → 改成 `y`（标记「已读到这里」），进 3；`z` → 跳过继续左退 |
| 3 | 回目的：往左跑 | 撞到 `s`（配置段前的分隔符）→ 进 4 |
| 4 | 写一个 `o`：从格左端往右找第一个 `w` | `w` → 改成 `o`，进 5；`x`/`y` 不该出现 → 拒绝 |
| 5 | 回源：往右跑 | 撞到 `s` → 进 6 |
| 6 | 退一格源、判断还有没有 | `y` 左边是 `o` → 把它改成 `y`、把旧 `y` 改回 `o`，进 3；否则（源读完）→ 收尾 |
| 7 | 收尾：在目的格里把标记摆正 | 走到目的格第 `k` 个位置写 `x`，进接受 |

代价：每一轮都要跨一趟带子（`O(带长)`），共 `k` 轮 → `O(k · 带长)`。
空间不变（只在原地改符号），符合 PSPACE 要求。

**为什么先不动手**：这一步要动字母表（`Fin 5 → Fin 6`），会把 `CfgCodec` /
`StepPhase` / `StepMove` / `StepErase` 里所有跟 `ΓL` 有关的引理都拉进来回归测试一遍。
建议单独开一轮做，别和别的改动混在一起。

## ✅ 串机第二个例子（20:2x，子代理交）

`PvsNP/FindAndBack.lean`：`phaseFindHead.seq backToSep` —— 从配置段开头出发，找到头格，
再往左走回 `s`。这条把「找 + 回」做成了一整段，正好是 T3 每个阶段的收尾动作。
配套 `PvsNP/BackSafe.lean`：`backToSep_run_state`（走的过程中状态一路是 0，不停机）。

于是 T3 的阶段模板完整了：**进入时头在锚点 → 干活 → 回锚点**，
每段都有「走多少步 + 走到哪儿 + 中途不停机」三件套，可以直接用 `seq_run_accept_from'` 往下一段接。

## 三个踩过的坑（20:2x 记录，写代码前先看）

1. **`rw [show (2 : ℕ) = 1 + 1 from rfl]` 会编译失败**：配置里的 `0 : Fin 3` 字面量，其
   实例证明项里含数字 `2`（`Fin.instOfNat` 的 `NeZero 3` 走 `Nat.instNeZeroSucc`），
   把 `2` 抽象掉会破坏动机。绕法：`show` 直接把目标改写成 `run (1+1) …`，再 `rw [TM.run_add]`。
   以后写「恰好 2 步」的收尾都会撞上。
2. **`open PvsNP` 不够**：`o/z/x/w/s` 都在 `PvsNP.Lookup` 里，要
   `open PvsNP Lookup Lookup.CfgCodec`；并在文件头加 `set_option autoImplicit false`
   （不加的话漏写的符号会静默变成隐式变量，第一版因此出现 `sorryAx`）。
3. **`backToSep` 的接受格局是「站在 `s` 右边一格」**（格子区第一个符号），**不是**配置段最左端
   那个 `o`。下游若要「配置段最左端」当锚点，还得加一段「往左走到第一个非 `w`/`o` 的符号再右移一格」。

## 查表接驳的一个硬约束（20:3x 发现，动手前必须解决）

`Lookup.entU p = encU p.1 ++ encU p.2.1 ++ encU p.2.2`，而 `Ent := ℕ × ℕ × ℕ`，
第三段是**把 `(q', g', dir)` 打包成一个数**再用一元写出来的。

后果：写格阶段要的是「`g'` 的那一段一元」，可它在带上**不是一个独立段**——
要拆包就得做一元除法/取模，那正是我们一直躲的 `O(n²)` 路线。

两条出路（选一条，别混）：

1. **换表格式**：给内层验证器单独编一张「拆开写」的表——每项 5 段一元
   `q | g | q' | g' | dir`。`Lookup` 那套（`entU`/`decEnt`/`lookup_scan`）保持原样不动，
   新表用新的编码函数 + 新的检索微码（线性搜索，逐段比较）。代价：多一套编码/反解引理。
2. **打包但可拆**：让 `dir` 用「段长奇偶」编码、`q'`/`g'` 用固定位宽二进制而不是一元。
   这会把 `encU` 那套全换掉，回归面太大，不建议。

**建议走 1**。而且走 1 之后，「递送」这件事也省了：检索时头就停在匹配项的第一段上，
后面四段（`g | q' | g' | dir`）按固定次序跟着，写格可以直接从第 4 段（`g'`）消费。

## 查表微码的两条路线（21:0x 定，选一条再动手）

现状：写格已通（`StepWrite` + `StepCopy2.copyRun_run`），五段表编码已通（`SplitTable`）。
剩下「按 `(q, g)` 找到对应表项」这一环。两条路，**别混着做**：

**路线 A（比较式线性搜索）**：表项五段 `q|g|q'|g'|dir`，逐项把「查询的 q」和「表项第一段」
比对。难点：单带机上一个读写头，比较两段一元要来回跑，而且表项不能改动（要复原），
比较代价 `O(段长 × 距离)`。能证，但代码量大、步数难看。

**路线 B（下标式，用「数」代替比较）**：把状态**不用一元数据表示，而用「标记在状态表里的位置」**
表示。于是：
* 读状态 = 看标记停在第几个状态块（不用算术）；
* 查表 = 标记在 q 块里 → 在块内按 `g` 逐项数下去（消费 `g` 的一元，走一项数一个），
  数到 `z` 就是匹配项 ✓ **比较退化成「同步走路」，不需要回读**；
* 写新状态 = 把标记搬到 `q'` 块（同样是一边消费 `q'` 的一元一边走块）；
* 写新符号 + 移头 = 已完成的 `copyRun` + `moveRight`/`moveLeft`。

路线 B 的代价：状态格的编码要改（现在是 `o^(q+1) z` 的一元段），`readState`/`stepTriple`
那一层要跟着调整；好处是整台机器里**没有一次「比较两段一元」**，步数从 `O(m²)` 降到 `O(m)`。

**建议走 B**，理由是写的代码少一半、步数上界干净。若坚持 A，先把「比较微码」单独做出来。
