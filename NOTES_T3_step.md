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
