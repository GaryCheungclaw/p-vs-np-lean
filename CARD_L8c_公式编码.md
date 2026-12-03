# CARD L8c · 公式编码：把 ∀∃ 前缀的公式写成带面

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchFormulaEnc.lean`｜30 分钟｜**10 分钟没进展先提交能编译的部分**

## 背景
现在机器能读「三个符号的赋值带面」，但**没有「公式」这个概念**。TQBF 要判的是带量词前缀的结构，不是一串布尔值。

## 任务（200–300 行）
1. **公式类型** `QF`：`∀` / `∃` / 原子（一个布尔函数）
2. **`encodeQF`**：把 `QF` 写成带面（量词标记 + 区间 + 原子位置），给出编码长度闭式
3. **`decodeQF`**：编码的唯一性（`decode_encode`，往返）
4. **`qf_size`**：编码长度与公式规模的关系（给公式）
5. 给一个具体例子：`∀x∃y (x∧y)` 的完整编码，`#eval` 打印

## 硬要求
- **第 3 条是唯一验收**：往返恒等，不许「大致能解回来」
- 编码必须**只依赖公式结构**，不依赖求值结果
- 长度闭式

## 判据
`lake env lean` + `lake build PvsNP.SavitchFormulaEnc` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
往返成了没（首句）、编码长度闭式、`∀x∃y` 例子编码、commit、行数、EXIT、公理表。
