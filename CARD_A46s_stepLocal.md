# CARD A46s — 单步局部更新（小步版，20 分钟硬时限）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/StepLocal.lean`（唯一可写文件）

## 背景
上一轮 A46 跑了 1 小时 55 分没成，留下一个 28 条错误的 `SavitchCellStep.lean`，已移出仓库（`quarantine/20261203_2327/`）。这轮**只做最小的一条**，20 分钟内必须出结果。

## 只做三件事（不许扩张）
1. `step_length`：`(step c).tape.length = c.tape.length`（步不改带长）
   - 若带是 `List` 且越界才追加，则本条可能为假 → 那就**改成**「只在越界时长度 +1」，并写出越界条件
2. `step_local`：`∀ i, i ≠ c.head → (step c).tape.get? i = c.tape.get? i`
   - 必须靠 `step` 的定义展开 + `simp`/`split` 完成，不许引入新假设
3. `#eval`：`w = 4`、`k = 5`，机器跑 1 步，打印「改动格数」与「头位置」，两者各是多少

## 明确不要做
- 不要碰 `cellDag`、不要碰 `step_decompose`、不要碰 `SavitchDag.lean`
- 不要试图证「完全由三元组决定」（那是下一张卡）
- 不要引入 axiom、不要 sorry

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/StepLocal.lean`；不改任何已入库文件
- 不要 `ls` 仓库；只读卡片 + 机器 `step` 的定义（用 `grep -n "def step" PvsNP/*.lean` 定位）
- 只 `git add PvsNP/StepLocal.lean`
- 只跑 `lake env lean PvsNP/StepLocal.lean`（**不要跑全库 build**，太慢）
- **时限 20 分钟**：到点没绿就把文件移回 `quarantine/`，commit 什么都不做，报告「卡在哪一条」
- 编译过立刻 commit，message：`A46s 单步局部: step_length+step_local; 实测改<数字>格; 零sorry零axiom lean EXIT=0`

## 报告（≤6 行）
1、2 各成了没有｜实测改动几格、头在哪｜没成就一句话说卡在哪｜commit｜EXIT
