# CARD L11t · merge 段审计：`mergeAll / mergeAny` 的推进与终止

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchMergeAudit.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchMergeAudit.lean`｜**25 分钟**
- 背景：`bkJoin` 分 τ 走 `mergeAll`（τ=z1）或 `mergeAny`（τ=z0），两相都是**循环**。
  循环必须证终止，否则「整圈闭环」不成立。本卡只审机器行为，**不碰带语义之争**（L11s 在裁定）。

## 只读这几个
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `.mergeAll` / `.mergeAny` / `.postMerge` / `.depthDec` 四支，
  `grep -n "mergeAll\|mergeAny\|postMerge"`）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15`）
- `PvsNP/SavitchTestDepthAudit.lean`（写法模板）

## 任务（120–180 行）

1. **两支的 δ 形式**（照源码，不猜）：`mergeAll` 在 τ=z1/z0/bl 各走哪、方向、写什么；`mergeAny` 同理。
2. **推进度量（验收 1）**：找一个正整数度量（如 `stack.length + scratch.length`，或某一带的长度），
   证：只要还在 mergeAll/mergeAny 圈里，每步该度量**严格下降**；
   ```lean
   theorem mergeAll_measure_dec (…) : measure (step c) < measure c
   ```
   若度量取法行不通（例如只是左右移动不改变长度），改成「位置前进」度量（如 `right.length` 或头的偏移），
   并在报告里说明换了什么度量、为什么。
3. **出圈步数（验收 2）**：给定初态，给 `run k` 落 `postMerge`（或 `depthDec`）的**闭式步数**：
   ```lean
   theorem merge_all_run (n : ℕ) (…) : realTM15.run (…) c = ⟨postMerge 相, …⟩
   ```
   证不动就降级为具体实例（长度 0/1/2 三案）+ 诚实标注。
4. **数字（必须有 `≠`）**：`mergeAll=48 / mergeAny=52 / postMerge=72 / depthDec=60`；
   `#eval` 打；证 `48 ≠ 52`、`72 ≠ 60`；另给实例的步数与终态状态字。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDriverBackFix` + `PvsNP.SavitchTestDepthAudit`
- 不改任何已有文件；**本卡不做带语义结论**（那是 L11s 的事）

## 判据
两条命令 EXIT=0；推进度量真证严格下降；出圈步数（闭式或三案）；`48 ≠ 52`

## 报告（≤ 9 行）
终止性成没成（首句）｜用的什么度量｜出圈步数闭式还是降级｜数字｜
commit｜行数｜EXIT｜公理表｜发现
