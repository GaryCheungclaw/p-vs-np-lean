# CARD P2 — 把 21 张新卡追进论文骨架

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
产出：`PAPER_OUTLINE.md`（**只许改这一个 md 文件**）

## 背景
`PAPER_OUTLINE.md` 是 commit `4445a80` 写的（8 章 / 53 条定理 / 14 条带前提）。之后又交了 21 张卡，论文骨架里的数已经过期。

## 新增要追进去的（逐条核过再写）
| 卡 | commit | 文件 | 关键结论 |
|---|---|---|---|
| L15r | `e7c2063` | SavitchK14 | k=14 圈闭合，capstone 上界推到 14 |
| L15s | `32bea3f` | BlockWrap | `wrap` 周期 = 2^w，顶到满值下一步归零（非饱和） |
| L15t | `4b70bf8` | BandAnyC | `R24b` 二元化 + 与 `R24p` 等价；带面相同但相位可不同（`127 vs 2003`） |
| L15u | `c1cb1aa` | ReadSetBound | `ReadsWithin`（读偏移≤10）⇒ `BandOK`；`ReadsWithin` 是假设不是定理 |
| L15v | `ec6edfc` | BlockWrapMachine | 块读数 = `wrap w k`，接上真机 |
| L15w | `341f0c2` | BandAnyWidth | 任意带长 `11 ≤ w` 整圈 + 任意 k 圈 |
| L15x | `144c0eb` | HeadStayBound | run/加长交换引理；`R24b` 对任意 `w ≥ 18` |
| L15y | `3a0dcb9` | Round15Stuck | 断点不在 17，在 k=15 写回丢位；w=5 跑到 31 圈 |
| L15z | `a455e98` | RewindInductive | 回扫 11 步从 decide 变成结构归纳 |
| L15aa | `f5fbf56` | BlockCeiling | 任意 w：`¬ LapCloseable w (2^w−1)`，进位溢出真证 |
| L15ab | `2a2a0b3` | CapstoneW5 | 5 位块收口 k≤30，`totalW5 k ≤ 12k²`（C=12 实测） |
| L15ad | `ecf5876` | MainTableTrace | 端点圈一般版 `¬ LapCloseable w (2^w−2)`，真证 |
| L15ae | `fe8dd9c` | StepLedgerGap | 424−417=7 拆解；424 是严格上界；修正公式 |
| L15ag | `56df772` | MainTableW5 | 4 位与 5 位同串 `116→…→84`，复用同一台机器 |
| A43 | 见卡片 | DagEndToEnd | DAG 端到端一句（若已交卷） |

（L15ac / L15af 若已入库也一并追；没入库的不许写进去）

## 要做
1. 更新章节表：把上表定理按主题归进各章，**行号用 `grep -n` 现查**，不许照抄卡片里的说法
2. 更新「已证 / 带前提」统计：现在多少条已证、多少条带前提（给出新数字）
3. 缺口清单重写：原来三条（任意 c、任意带长、溢出归零）现在都已闭合，要改写成**当前真实缺口**——至少包含：
   - `ReadsWithin` 仍是假设（不是定理）
   - 端点圈那 7 步里回卷段没有公式可依（L15ae 的 `endpoint_rewind_premise_fails`）
   - 4 位线收口只到 k=14，5 位线到 30（两条线未统一成一台参数化机器）
4. 新增一节「数字总表」：把散落的数集中——`305`、`12`、`106`、`318`、`15`、`31`、`11`、`34`、`424`、`417`、`7`、`14`、`30`，每个数标明出处定理
5. 对外口径不变：只能说「BGS 方向塌缩（一端无条件）+ 相对化屏障已形式化」，**全文不许出现「证明了 P≠NP」**

## 硬规矩
- 🔴 一个 `.lean` 都不许改；只写 `PAPER_OUTLINE.md`
- 只 `git add PAPER_OUTLINE.md`
- 不要 `ls` 仓库顶层；定理名一律 `grep -n` 现查（`grep -n "theorem 名字" PvsNP/文件.lean`）
- 若上表某张卡的 commit 在 `git log` 里查不到，**必须报出来**，不许当它存在
- commit message：`P2 论文骨架更新: 追21张新卡+缺口重写+数字总表; 数字<已证条数>≠<旧53>; 未改任何lean`

## 报告（≤9 行）
现在多少条已证/带前提（旧 53/14）｜补进多少张卡｜有哪张卡 commit 查不到｜新缺口几条｜commit｜行数｜有没有编造｜对外口径守住没有
