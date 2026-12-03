# CARD L7da · 全库收口 + 今日 STATUS

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -8`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库（除了第 1 条要的那一次）｜不通读仓库｜不改已有 `.lean`｜只 `git add` 自己的文件（**严禁 `git add -A`**）

## 任务
1. **跑一次全库**：`lake build 2>&1 | tail -5`，记 jobs 数 + EXIT
2. **查 sorry/admit/新公理**：`grep -rn "sorry\|admit" PvsNP/ | head -20`；抽样 `#print axioms` 今日新增的五个文件
3. **写 `STATUS_20261202.md`**（中文，≤ 80 行）：
   - 今天新绿的 12 个文件各一行：名字 / 行数 / 核心定理 / commit
   - 三条线现状：通用 k / 发带机 / T 步
   - 今天的 4 个「假进度」教训（各一行，这是给明天的我看的）
   - 未闭合缺口清单（带卡号）
4. 顺手核一件事：`git log --oneline` 里今天有没有**空 commit 或重复改同一处**的痕迹

### 硬要求
- 数字必须实测，不许抄报告
- 文件里**不写破折号**（Gary 的规矩）
- 结论段落 ≤ 10 行

## 报告（≤ 10 行）
全库 jobs/EXIT、sorry 数、STATUS 写了多少行、发现的问题（若有）、文件名。
