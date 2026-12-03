# CARD L7ds · Savitch 机器版第一刀：计数器替代 `List.range` + 显式调用栈

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 20 分钟额度，分段提交｜新文件 `PvsNP/SavitchStack.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 普查结论（`GAP_SURVEY_20261202.md`，59 行）
- ✅ 图论核心 + `guessTM` 已机检
- 🔴 **缺的三件**（不是猜中点、不是停机判据）：
  1. **单带解释器的调用栈与写相位**
  2. **`Cfg.space` → `doublingSpace` 的空间账**
  3. **隐式图计数器**（现在用 `List.range`，不是机器可算的东西）
- 参考点：`SavitchLift.lean:267`、`OpenGaps.lean:69`、`CertSearchAssemble.lean:221`
- 价值：**只有它通向新的无条件 `∃A, P^A = NP^A`**

## 任务（250–350 行，本卡只做第 3 件 + 骨架）
1. **`Counter`**：机器可算的计数器（一元/二进制都行，但要能 inc/dec/compare/zero 判定，且全用 `TM` 或 `Cfg` 级操作，不用 `List.range`）
2. **`Counter_run`**：`n` 次 inc 恰好多少步、落在什么构型
3. **替换骨架**：把图论二分里「对 `List.range (log₂ n)` 遍历」换成「计数器从 `log₂ n` 减到 0」，证**逐点一致**
4. 第 1、2 件（调用栈、空间账）**本卡不做**，只在报告里写「下一步要什么」

### 硬要求
- **第 3 条是本卡验收**：二分遍历用计数器重写，且与原版**逐点一致**
- 计数器必须真的能被一台机器跑，不许又退回 `List.range`
- 空间账做不了就明说，别假装

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchStack` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
计数器成了没（首句）、二分逐点一致成没成、下一步要哪两件、commit、行数、EXIT、公理表。
