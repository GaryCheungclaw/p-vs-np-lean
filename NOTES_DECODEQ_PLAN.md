# NOTES_DECODEQ_PLAN —— 侦察：`LayoutInputTM` 到底要解几段、每段用什么机

**起点** `ded4a7f`；本轮已落 `0737ab7`（`PvsNP/DecodeQH.lean`，`takeUnaryTM`）。
侦察时间盒 10 分钟，只读代码（`grep` 定位，单次 ≤250 行），不改任何已绿件。

---

## 0 本轮已交付的砖：`takeUnaryTM`（`PvsNP/DecodeQH.lean`）

**一句话**：从带上**切下第一段一元块**，块体 `ho^n` 逐字不动、变成独立可读区域，
剩余串一格不动 ── 这就是任何「解查询串」流程的第一步。

```
入口  hx  ho^n  hz  hx  T        （读头压左隔墙 hx；hz 是一元终止符，既是 0 位又是空白）
出口  hx  ho^n  hk2 hx  T        （终止符格子改写成块尾标 hk2 ⇒ 块区 hx·ho^n·hk2 自带两端标记）
```

* **改写的只有一个格子**：那个**不承载值的终止符**（`hz ↦ hk2`）。所以「切」既不需要插入、
  也不需要挪动右侧任意一格 ⇒ `n + 2` 步、`cellCount` 不变。这是本砖的关键点：
  它不是「复制一份再搬」，而是「把边界从 `hz` 挪到 `hk2`」，代价 O(n) 而不是 O(n·|T|)。
* 交付：`tuTM` / `tuIn` / `tuOut` / `tuBlock` / `tuRest` / `countHo`；单步 `tu_step_wall`(`_bad`)
  / `_body`(`_bad`) / `_end`；走段 `tu_walk`（`UniformCell.cs_walk_right` 同骨架）；
  主定理 `takeUnary_run (n+2 步)`；`takeUnary_space`；`tu_tape_in` / `tu_tape_out` /
  **`takeUnary_regions`（块区 ⧺ 剩余区）**；`tu_body_verbatim`
  （`map inpB (CodeBits.unary n) = ho^n ++ [hz]` —— 块体就是 `CodeBits.unary` 的像）；
  **`takeUnary_value`（块区读回 `n`）**；2 个 `decide` 实例 + 1 个拒收实例。
* 公理：`propext` / `Quot.sound`；零 sorry / 零 admit。

**规格边界（下一轮别踩）**：`|z| = 0` 时 `unary 0 = [hz]`，入口是 `hx hz hz ...`，
机器在**第一个** `hz` 上落 `hk2`，块区 `hx hk2`（空块），剩余从第二个 `hz` 开始 —— 正确，
因为被吃掉的恰好是**终止符**（终止符本来就只标记边界，不承载值）。
下游若要「块区右墙是 `hx`」而不是 `hk2`，只需再加一台 3 状态的 `hk2 ↦ hx` 封边机（未写，1 屏）。

---

## 1 查询串到底是什么形状（`CodeOracleRoute` §1）

```
codeQuery s z S = unary |z| ++ z ++ unary S ++ codeTail s        (CodeOracleRoute.lean:63)
codeTail  s     = unary k ++ unary m ++ unary d ++ unary start ++ unary accept ++ unary reject
                  ++ unary blank ++ unary (inp false) ++ unary (inp true)
                  ++ encNats (tableFlat s)                        (CodeOracleRoute.lean:48)
unary n  = 1^n 0                                                 (CodeOracle.lean:50)
encNats  = 一串「各自定界的一元」的扁平拼接（无外层长度）          (CodeOracle.lean:79)
tableFlat s = 行主序 k·m 个三元组摊平 ⇒ 3·k·m 个自然数            (CodeCodec.lean:52)
```

在 ΓH 带上（`inpB true = ho`、`inpB false = hz`，`HeadTM3.lean:79`）：

* 每一段一元 = `ho^v hz`，**自定界**；
* `z` 是**裸位串**，长度只有靠 `|z|` 才知道 ⇒ 必须在 `|z|` 段之后**定长**地吞；
* 整串在带上两端有 `hx` 隔墙（本仓惯例，`UniformCell` 的 cbody 就是这样包的）。

## 2 要解几段、每段用什么机

| # | 段 | 段数 | 得什么 | 机器 | 现状 |
|---|---|---|---|---|---|
| 1 | `unary |z|` | 1 | 计数块 `|z|` | **`DecodeQH.takeUnaryTM`（本轮）** 或 `HeadTM3.scanGen`（涂 `hw`） | ✅ |
| 2 | `z` | 1 | 定长位串必须**逐位复制**到工作区 | 定长复制机（见 §4 缺口 ②） | ❌ 缺 ΓH 版 |
| 3 | `unary S` | 1 | 计数块 `S`（空间预算） | `takeUnaryTM` / `scanGen` | ✅ |
| 4 | 9 个标量（`k m d start accept reject blank inpØ inp1`） | **9** | 9 个计数块，**每段一个不同标记**（`headTM3` 的配方） | `HeadTM3.scanGen`（`HeadTM3.lean:995`，任意 `TM ℕ ΓH` 通用） | ✅ 工具在，段序要重接 |
| 5 | 表 `encNats (tableFlat s)` | **3·k·m** | 3km 个计数块 | `TabTM.tabTM` 族 + `run_gen`（`TabTM.lean:68/91`） | ⚠️ 段数在**状态里**（见缺口 ①） |

**结论（回答「解几段」）**：物理上 4 段；展开成 **11 个一元标量段 + 3·k·m 个表段**。
其中「段数固定」的只有 11 段（9+2），表段的段数 `3km` 是**运行时值**。

## 3 `TagDecode` 能不能直接用？

**不能 —— 纯函数层，零机器层，而且格式就不一样。**

* `TagDecode.lean` 只有 `tagDecodeAux`（`:21`）/ `tagDecode`（`:29`，`Option (ℕ × List Bool)`）、
  `tagDecode_length`（`:80`）、`tagDecode_inner_le`、`tagDecode_sound`、`tagDecode_tagEncode`。
  **一行 `TM` 都没有**（`grep -c "TM" TagDecode.lean` = 0）：它只证「纯函数解出来 ⇒ 原串 = tagEncode i x」。
* 格式不同：`tagEncode i x = 1^i 01 x`（`true^i false true x`，**双位分隔**），
  而 `CodeBits.unary n = 1^n 0`（**单位分隔**）。`codeQuery` 走后者 ⇒ 语义不兼容。
* 机器层的近亲也不能用：`OracleAsk.tagScanTM`（`OracleAsk.lean:375`）是 `Fin 3` 字母表上的
  tag 格式扫描机；`ParseSeg.segTM`（`ParseSeg.lean:43`）是 `ΓL`（`Fin 7`）上的 `o ↦ x` 段读机。
  **两者都不在 ΓH 上**，也不能直接搬（字母表/输出形态不同）。
* 唯一可**直接**复用的是纯函数读回层（`CodeBits.parseUnary`（`CodeOracle.lean:56`）、
  `parseNs`、`CodeBits.encNats` 的往返引理）—— 它们只用于「验算」，不能当机器用。

## 4 现有机器清点（能不能复用）

| 机器 | 在哪 | 干什么 | 对 `LayoutInputTM` | 判 |
|---|---|---|---|---|
| `HeadTM3.scanGen` | `HeadTM3.lean:995` | 任意 `TM ℕ ΓH`：扫一段一元涂成 `μ`、撞 `hz` 写哨兵转 `q'`，`j+2` 步 | 9 个标量段的**模板**（`headTM3` 就是 5 段拼出来的：`headTM3_read5 :1079`） | ✅ 直接用 |
| `TabTM.tabTM` / `run_gen` | `TabTM.lean:68/188` | 连读 **N** 段 `encNats`，段内 `o↦hw`，段尾原样 | 表段（3km 段）的模板 | ⚠️ 见缺口 ① |
| `ArithTM.mulTM` | `ArithTM.lean:92` | `a` 段 `b` ⇒ 计数块 `a*b`（`mulTM_spec:109`） | 若要「在带上算 3km」就用它 | ✅ 备用 |
| `ParseSeg.segTM` | `ParseSeg.lean:43` | `ΓL` 上读一段一元 `o↦x` | 字母表 `ΓL≠ΓH` | ❌ |
| `OracleAsk.tagScanTM` | `OracleAsk.lean:375` | `Fin 3` tag 格式判定 | 格式 + 字母表都不同 | ❌ |
| `CodeCopyTM.copyTM` | `CodeCopyTM.lean:118` | `CA = Fin 4` 上**稀疏布局**（`pad bs`）线性复制 | `z` 的复制**思想**可借，但要移植 | ⚠️ |

## 5 三个真缺口（这才是 600–900 行的来源）

**① 段数在状态里 ⇒ 必须改成「段数在带上」。**
`tabTM N` / `mulTM a` 把段数编进 `start = 2*N`（`TabTM.lean:68`，`mulTM` 同理）。
而表段数 `3·k·m` 是**查询串算出来的**，编译期没有 ⇒ 要么
(a) 在带上先算出 `3km` 的计数块（`mulTM` 两次），再写一台「段数从带上读」的 `tabTM` 变体
（← 与 `UniformCell` 的 `W`/`v` 从带上读**同一个套路**，骨架可直接抄 `UniformCell`）；
要么 (b) 「读到隔墙为止」的循环。**注意 (b) 单独不够**：`unary 0 = [hz]` 让
「0 值段」与「没有段」在带上不可区分（`TabTM.lean` 开头专门论证过这件事），
而 9 个标量里 `d`/`blank`/`inp false` **真的可能是 0**（`hz = 0`）⇒ 至少标量段必须**数着读**。
**推荐**：(a) —— 计数块已经在带上（`k`、`m` 段），`mulTM` 现成，路线最稳。

**② `z` 的定长复制（ΓH 版）缺。**
位串 `z` 要进工作区，且**不能被 `o↦hw` 破坏**（那是 `tabTM` 的改写语义）。
现有选择都不合适：`CodeCopyTM.copyTM` 是 `Fin 4` + 稀疏 `pad` 布局；
`TabTM.copyTM`（`ArithTM.lean:66`）也是 `o↦hw`。
⇒ 要么写一台 `ΓH` 的「定长、原地、保内容」复制机（借 `CodeCopyTM` 的 `pad/dense` 双份思想，
偶数格原件、奇数格副本，读头由计数块驱动），要么干脆**不复制**：把 `z` 原地当工作区用
（若下游 `ApplyTM` 的格布局可以吃 `ho/hz`，那 `z` 直接就是格体 —— 这条要先验 `ApplyTM.cbody` 的字母）。

**③ 输出布局没接上 `encInput`。**
G3 的目标形态是 `encInput m tab y = encM m ++ tab ++ y`（`EnumLoop.lean:1194`），
而解码出来的东西现在只是「一堆计数块」。`headTM3` 的停机布局是
`y^(S+1) hs hw^(n+1) z hm^(n+1) hk1^(k+1) z hk2^(m+1) z | R`（`HeadTM3.lean:22`），
**按旧字段序（预算在前）**；`codeQuery` 是 v2 序（`|z|` 在前）⇒ 标量段的**次序与标记分配**
要重排，不能直接 `headTM3_read5`（它读 `o^(S+1) z o^(n+1) z Z`，S 打头）。

## 6 下一轮建议（按阻塞序，仍是「只 add 自己的文件」）

1. **`takeUnaryScan` 家族（~150 行）**：把本轮 `takeUnaryTM` 与 `scanGen` 的关系写死 ——
   「切」与「涂标记保留段」两版的互推，供下游两种口味都可用。（低成本，先把接口焊死。）
2. **`SegsH`：段数从带上读的 `tabTM` 变体（~300 行）**：`mulTM` 算 `3km` →
   带上段数驱动的段循环（`UniformCell` 骨架 + `TabTM.run_gen`）。这是表段的正解。
3. **`z` 的定长复制或「原地当格体」（~200–350 行）**：先验 `ApplyTM.cbody` 的字母（可能省掉整台机）。
4. **9 标量段的次序重排 + `hk2 ↦ hx` 封边（~200 行）**：在 `headTM3` 的配方上改。
5. 最后才是 `LayoutInputTM` 装配（`ComputesBoolInSpace` 组合引理已在 GAP_AUDIT_2 排 2，
   从裸串起跑 ⇒ 布局机是**同一台的前缀**，装配时不能当独立前导）。

合计仍估 **600–900 行**（与 `GAP_AUDIT_2` §3 一致）；但 ①②③ 一拆，风险从
「不知道」降到「模板齐、只差字母表/段数驱动」，这是本轮侦察最值的结论。

---

**验证**：`lake env lean PvsNP/DecodeQH.lean` 零 warning（除 mathlib 本地改动提示）；
`lake build PvsNP.DecodeQH` ✅ 3326 jobs；公理 `[propext, Quot.sound]`。
