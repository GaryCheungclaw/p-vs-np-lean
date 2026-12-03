# CARD L7dz · 适配机返工：内容无关的真旋转（不许「按参数重写」）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `0c0eeb3`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/EmitRotate.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 病根（`0c0eeb3` 自己写的）
> 「本机是按参数重写块内容，带面上与逐格搬运不可区分；真正的 O(n²) 旋转段未形式化」

**这句话说明它作弊了。** 「按参数重写」= 机器实例依赖带子内容，**这台机器就不再是固定有限状态机**，跟 `pend` 是同一类病（`cefd8e2` 已经钉死过）。

**同一天出现两次同一个病，必须修。**

## 任务（200–300 行）
1. **内容无关的旋转机**：一台固定 δ 表，把 `start` 头后 3 块搬到 `endSt` 之后。它**只能逐格读、逐格写、左右移动**，不许任何转移依赖「块里是什么」
2. **`rotate_run`**：步数闭式（旋转 3 块应为 `O((3(k+1))²)` 量级，自己算准），出口带面**逐字** = `start·hd·nd·endCfg·s·endSt·na·nq'·na'`
3. **`rotate_state_indep`**：证明转移表的每个入口**只依赖当前符号种类与相位**，不依赖块的数值（这是防作弊的硬护栏，形式化它）
4. 尾部清空若额度不够，做完 1–3 就交

### 硬要求
- **第 3 条是本卡验收**：形式化「状态与转移不含内容参数」，光嘴上说不行。做法建议：把 δ 定义成 `sym → phase → (write, dir, phase')`，证明它**没有** `na/nq'/na'` 这类参数入口
- 第 2 条步数必须闭式
- 若真旋转做不完，**宁可交一台只搬 1 块的**，也不要交参数化机器

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitRotate` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
内容无关成了没（首句）、步数闭式、`rotate_state_indep` 怎么形式化的、commit、行数、EXIT、公理表。
