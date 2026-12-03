# CARD L15x — 34 步内头不出前 18 格（run 与加长交换引理）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/HeadStayBound.lean`（唯一可写文件）

## 背景
L15t（`PvsNP/BandAnyC.lean`，commit `4b70bf8`）走的是路线 A（把 `R24p` 二元化成 `R24b`），但明确留了一条没证：

> `R24b (run 34 (cfW w)) 1` 对所有 `w ≥ 18`——需要「34 步内头不出前 18 格」的 **run / 加长交换引理**，本卡只实测到 `w = 18..40`。

这张卡就补那条交换引理。

## 要做
1. `run_append_far`（交换律）：若跑 `n` 步期间读头位置 `h` 一直满足 `h < len`，则「在尾部追加任意格 `xs`」不改变这 `n` 步的运行结果（状态、块、头位置都一样）
   - 建议形式：`run n (append c xs) = mapCfg (·)（run n c)` 之类的等价表述，或你自选但必须写清只动「尾部」
2. `head_bound_34`：前 34 步里读头位置的最大值 ≤ 17（用已有的 `#eval`/`decide` 实测 + 一般化的「回扫只走 11、起步只到 17」两条引理拼）
3. `cfW_stable`：`18 ≤ w → run 34 (cfW w)` 与 `run 34 (cfW 18)` 在**前 18 格上一致**（引用 1、2）
4. `R24b_any_width`：`18 ≤ w → R24b (run 34 (cfW w)) 1`（**对任意 w**，不再只 18..40）
5. `#eval` 对照：`w = 18, 19, 30, 50, 100` 各跑 34 步，打印状态/块/头，要求与 `w=18` 逐项一致（全 `true`），并证一个具体不等（如 `18 ≠ 19`）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/HeadStayBound.lean`；不改 `BandAnyC.lean` / `BandSuffices.lean` / `BlockWrap*.lean`
- 只 `git add PvsNP/HeadStayBound.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.HeadStayBound`
- 零 sorry / admit / 新 axiom
- 若交换引理只能对「纯尾部追加」成立、而 `cfW` 是整体换配置，**必须明说差别**并改用可用的等价形式（如对同一 `run` 函数做长度无关性），不许硬套
- 编译过立刻 commit，message：`L15x 头不出前18格: run加长交换+任意w的R24b; 数字17≠18; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..5 各成了没有｜交换引理的真实形式｜实测 w=18/19/30/50/100 结果（带 ≠）｜commit｜行数｜EXIT｜公理表
