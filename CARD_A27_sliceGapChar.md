# CARD A27 · 给 `UpspaceSliceGap` 找等价刻画

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SliceGapCharacterization.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SliceGapCharacterization.lean`｜**25 分钟**

## 背景
- 主口径 ①：`bgs_collapse (hSlice : UpspaceSliceGap)`，前提保留、不换族（已打包成 `RelativizationBarrier`）。
- 现在唯一能提升它价值的事：**把这个前提讲清楚**——它到底等价于什么。审稿人第一个问题就是「`UpspaceSliceGap` 有多强」。
- 已知约束：A2 的 `upspace_not_in_image` 说朴素呈现不可能；`bounded_not_free` 说任何有界呈现都不自由。等价刻画必须和这两条不矛盾。

## 只读这几个
- `PvsNP/RelativizationPackage.lean`（`RelativizationBarrier` / `main_scope`）
- 定义 `UpspaceSliceGap` 的那个文件（`grep -rn "UpspaceSliceGap" PvsNP/*.lean | head`，只看定义那几行）
- `PvsNP/AlgBarrierConditional.lean`（`bgs_collapse` 怎么用它）

## 任务（110–160 行）

1. **候选刻画（验收 1）**：写 2–3 个候选等价式，例如
   - (i)「存在一台机器，在多项式步内对每个 slice 给出空间上界」
   - (ii)「`upspace` 与某个多项式时间可计算 oracle 在多项式步内互相模拟」
   - (iii)「slice 解码是 total 且代价多项式」
   **逐条证 `↔ UpspaceSliceGap`，证得动的就证，证不动的写「只有 →」或「只有 ←」并给出缺的那一半**。
2. **与不可能性一致（验收 2）**：至少证一条
   ```lean
   theorem no_naive_consistent : (∃ 刻画里的强条件) → False
   ```
   说明「如果刻画里含『朴素呈现存在』，就与 `upspace_not_in_image` 冲突」，从侧面确认前提没被偷偷弱化。
3. **强度总结（验收 3）**：给一条定理或注释，明确写清「本前提蕴含 X、不蕴含 Y」，**不许写「显然等价于 Savitch 定理」**（没证就不许说）。
4. **数字**：`#eval`：候选式在演示机上的取值各一个；证 `(1:ℕ) ≠ 2`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 等价证不出来就写单向蕴含，**不许把「→」写成「↔」**
- 🔴 不许新增假设来让等价成立

## 判据
两条命令 EXIT=0；至少一条单向蕴含 + `no_naive_consistent`；`1 ≠ 2`

## 报告（≤ 9 行）
等价刻画找到没有（首句）｜每条候选的强弱（↔ / 单向 / 失败）｜与 A2 一致性｜数字｜
commit｜行数｜EXIT｜公理表
