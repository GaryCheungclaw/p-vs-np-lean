# CARD L15ae — 424 与 417 差 7：把步数账目对齐

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/StepLedgerGap.lean`（唯一可写文件）

## 背景
L15ab（`PvsNP/CapstoneW5.lean`，commit `2a2a0b3`）自己报了一处**没对齐**的账：

> `417 = 404 + 13`（前 30 圈常圈账 404 + 第 31 圈判满出口 13，非常圈 20）。
> **`prefixCost 5 31 = 424 ≠ 417`，差 7**（如实报，不拿 424 冒充）。

也就是说：公式给的 424 和实测跑的 417 差 **7 步**，现在没人知道这 7 步去哪了。这张卡就查这 7 步。

## 要做
1. `trace_31`：`#eval` 打印第 31 圈**逐步**状态码（每步一行或每 5 步一行），定位实测在第几步提前离开、公式在哪里多算了
2. `gap_decompose`：把 7 步拆开，给出具体归属（例如「判满出口少走 4 步 + 交账口少走 3 步」），必须写成可检验的等式，例如 `424 = 417 + 4 + 3` 且每个加数有来源引理
3. `prefix_cost_corrected`：给出**修正后的** `prefixCostW5` 公式（要么把 424 改成 417 并证，要么证 424 是上界而非等号），写清与原定理的关系
4. `two_ledgers_agree`：并列定理，一边 417（实测/目标），一边修正后的公式，两边逐字相等
5. 若拆不出来（7 步归属不清），**必须报出哪一段的步数没有公式可依**，不许硬凑一个等式
6. 数字红线：必须出现至少一个 `≠`（如 `424 ≠ 417`）与一个具体差值（`7`）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/StepLedgerGap.lean`；不改 `CapstoneW5.lean` / `SavitchK14.lean`
- 不要 `ls` 仓库，只读卡片 + `CapstoneW5.lean` 的定理签名
- 只 `git add PvsNP/StepLedgerGap.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.StepLedgerGap`
- 零 sorry / admit / 新 axiom
- 编译过立刻 commit，message：`L15ae 步数账对齐: 424-417=7拆解+修正公式; 数字424≠417; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
7 步拆成什么｜修正后公式｜原 424 是等号还是上界｜数字（带 ≠ 和差值）｜commit｜行数｜EXIT｜公理表
