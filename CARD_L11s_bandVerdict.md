# CARD L11s · 裁定「计数器在哪一带」：stack 还是 scratch（band 约定对账）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBandVerdict.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBandVerdict.lean`｜**25 分钟**
- 背景：L11p 发现三步（`depthInc→postInc`、`depthDec→back`、`postMerge→depthDec`）里
  设计步与真机对 stack/scratch 的使用**相反**（`band_gap_witness`：左带长 1 vs 0）。
  这是两份约定的冲突，不裁定就没法接桥。

## 只读这几个
- `PvsNP/SavitchDepthAlign.lean`（L11p 的 `band_gap_witness` 与三条冲突步）
- `PvsNP/SavitchEnc13Shapes.lean`（`enc13` 的两带定义）
- `PvsNP/SavitchRealTQBF*.lean`（设计 `K` 的字段序 `stack / scratch`、`stepK` 里谁用谁）
- `PvsNP/SavitchEdgePlan.lean`（`enc8` 的带布局与 `frameWidth`，判「哪一带是帧数据」）
- `PvsNP/SavitchRunActions.lean`（`Cfg.space`：`left + 1 + right` —— 空间账只看总量，不看带的语义，可作为中立裁判依据）

## 任务（120–180 行）

1. **事实清单（每条带 `#check` 或 `#eval`）**：
   - 设计侧：`K` 的字段（`stack` 在左、`scratch` 在右？），`stepK` 里 depth 四相各读写哪一带
   - 机器侧：`enc13` 把 `stack` 映射到左带、`scratch` 映射到右带；四相实际读写哪一带
   - 三条冲突步各给具体实例（含左带/右带长度或头符数值）
2. **裁定（验收 1）**：给出「计数器应放哪一带」的结论，**依据**必须是能机检/可引用的：
   - 若设计侧自洽（例如 `frameWidth` 只给帧、scratch 被规范定义成深度桶）→ 结论：机器侧两带语义要换
   - 若机器侧自洽（`readParent` 的偏移 `parentAccOffset` 只在左带上算得通）→ 结论：设计侧要换
   - 都给最小改动的**条数**（改几条 δ 支 / 几条设计步 / 是否动 `enc13`）
3. **代价表**：
   - 方案 A（改设计侧）：需改哪些定义、会影响多少个已绿文件里的定理（列出文件名 + 定理数，用 `grep -c` 数）
   - 方案 B（改机器侧）：同上
   - 推荐哪个，一句话理由（要跟「已证 14 条线不返工」对齐）
4. **数字（必须有 `≠`）**：L11p 的左带长 1 vs 0；`frameWidth` 具体值（`#eval frameWidth 4`）；
   再给一条 `st13 .depthInc c ≠ st13 .postInc c`（状态字 56 vs 68）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面列的模块（任选需要的子集）
- 不改任何已有文件；裁定若证据不足，就写「证据不足，需 L11t 补」，不许拍脑袋

## 判据
两条命令 EXIT=0；裁定有依据（不是口头）；代价表数字（改几条、影响几个定理）；`56 ≠ 68`

## 报告（≤ 10 行）
裁定结果（首句）｜依据｜方案 A/B 代价数字｜推荐｜
commit｜行数｜EXIT｜公理表｜证据不足处
