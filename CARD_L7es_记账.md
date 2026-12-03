# CARD L7es · 记账：修 `OPEN_GAPS.md` 过期条目 + 写今日 `STATUS`

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 **只改文档，不碰任何 `.lean`**｜写文件前先 `ls`
- 🔴 只 `git add` 自己改的文件（**严禁 `git add -A`**；仓库里有 260+ 未跟踪文件，别扫）
- 🔴 20 分钟额度｜产出 `STATUS_20261202_eve.md`
- 🔴 **中文，不写破折号**

## 要修的东西
1. 🔴 **`OPEN_GAPS.md:40` 写着「全库无 NTM」，与 `NondetTM.lean:64` 矛盾**。改成正确表述（给文件名 + 行号）
2. 🔴 **`GAP_SURVEY_20261202.md` 的四项结论已过期两项**：
   - Savitch 机器版：原文说「缺调用栈/空间账/计数器」，今天三件全做了（`24cfdea` 计数器、`24cfdbd` 栈、`ebea94b` 空间桥、`c62c77e` 真控制边）
   - 自然证明 λ：已确认为负结果，不是待补引理（`0b3cc11`、`c51c658`）
3. **`STATUS_20261202_eve.md` 新写**，内容：
   - 今天 commit 数与三条主线（通用 k 收口、发带机、Savitch）
   - **五次数值/口径被推翻的清单**（手算 5k+8 实为 5k+7、总账 17k+26 实为 18k+26、`exitTape 0=2`、`realTM3_always_accepts`、`[F,T]` 误判为接受）
   - **三个结构性病灶**（`pend` 进不了有限状态、`queueMove` 按参数重写是假机器、`init` 是死点）
   - Savitch 现状：64 态、16 相位全真 δ、控制图无死点、`start_moves` 成立；**剩 5 条边单带一步做不到**（列代价）
   - 明天开工建议：先做「差 1 相」那三条（`popRd→base`、`depthInc→pushRd`、`merge*→depthDec`）

## 硬要求
- 每条断言必须带**文件名 + commit 或行号**，不许「今天做了很多」
- 不许写「圆满」「全部完成」这类词，**没做的一律列为未做**
- 不写破折号

## 报告（≤ 10 行）
改了几处过期条目、`STATUS_20261202_eve.md` 多少行、commit、还有哪些文档过期没修。
