# CARD L7df · 自然证明的真缺口：PRF 定义 + 最小「自然性质 ⇒ 无 PRF」链

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 **先读这三份再动手**：`SECOND_STEP_STATUS.md` 附录 B / B.5 / B.6、`NATURAL.md`、`PvsNP/NaturalRepair.lean`（380 行）
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/PRFLayer.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 已定的账（不许推翻，只能往前推）
- 🔴 旧的 26 条「屏障头条」**前提不可满足**（单点测试恒 1/2 优势），已降级，**不能称作屏障**
- ✅ 换口径 (S) 分布化后有模型（`repair_satisfiable`），但 `no_carryover` 证明**旧头条搬不过去**
- 🔴 **RR 完整屏障（自然性质 ⇒ 无 PRF）从未形式化，因为库里没有 PRF**

## 任务（200–300 行）
1. **`PRF` 定义**：函数族 `F : {0,1}^n × {0,1}^n → {0,1}^m`，加「ε 不可区分」的**可机检**版本
   - 建议先做**有限、无概率论重量级**的版本：用「所有多项式时间区分器都优势 ≤ ε」的全称式
   - 若概率层太重，就做**确定性对手版**（对手是 DAG/电路），并明说这是弱化
2. **`natural_implies_no_prf`** 的最小版本：给定自然性质 + RR 的两步（大小 + 构造性），推出「该族的区分器存在」
3. **诚实边界**：写清这一步**只是把『自然性质 ⇒ 有区分器』做出来**，不等于完成了 RR 屏障（因为 PRF ⇔ 无区分器 那半边未必成立）

### 硬要求
- **第 1 条先成**，定义写不出就别写第 2 条
- **不许为了让定理好看而把 ε 设成 1**（那是恒真）
- 若发现「无 PRF」与「有区分器」不等价，**这是重要结论，照实写**

## 判据
单文件 `lake env lean` + `lake build PvsNP.PRFLayer` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
PRF 定义成了没（首句）、区分器那条成没成、等价性有没有断、commit、行数、EXIT、公理表。
