# CARD A13 · 窗口化引理：从无界带 `TM.step` 落到 3 格窗口 `wstep`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchWindowLemma.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchWindowLemma.lean`｜**25 分钟**
- 背景：A12 把「δ 规则 → 3 格窗口语义」这一步证了（一般配置、非有限族），
  **但 `wstep` 是从 δ 规则自己落成的，不是从 `PvsNP.TM.step` 的无界带配置导出的**。
  缺的那一步：`TM.step` 的一步，只看头左右各一格，所以窗口化不丢信息。本卡证它。

## 只读这几个
- `PvsNP/DagSemantics.lean`（`WCfg` / `enc` / `wstep` / `evalDag stepDag` / 文件头写的缺口）
- `TM.step` 与 `Cfg` 定义所在文件（`grep -rn "def step\|structure Cfg" PvsNP/*.lean | head`）
- `PvsNP/NaturalProofsBridge.lean`（`stepBlock`，看窗口宽度 3 怎么来的）

## 任务（110–160 行）

1. **投影定义（验收 1）**：`proj : Cfg → WCfg`，取（状态、头格、左一、右一）。
   证 `proj` 的窗口一致性：两条 `Cfg` 若投影相同，则 `step` 后投影仍相同。
   ```lean
   theorem proj_step_determines (c₁ c₂ : Cfg) (h : proj c₁ = proj c₂) :
       proj (step c₁) = proj (step c₂)
   ```
   这条就是「窗口化不丢信息」的准确形式。
2. **与 `wstep` 对齐（验收 2）**：
   ```lean
   theorem proj_step_eq_wstep (c : Cfg) : proj (step c) = wstep (proj c)
   ```
   能证就证；若 `wstep` 的边界行为（带头在最左/最右）与 `step` 不一致，**如实报那一处**。
3. **接回桥（验收 3）**：把 A12 的 `evalDag stepDag (encFun c) = some (enc (wstep c))` 与 1、2 串起来，
   给出「`t` 步 `TM` 的投影 = `t` 层 DAG 求值」的定理（或精确差项）。
4. **数字**：`#eval`：某个 `c` 的投影、`wstep` 结果、DAG 门数 19；证 `(19:ℕ) ≠ 5`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面模块；不改任何已有文件
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 边界不一致必须点名（带头在最左/最右时行为差异），不许含糊

## 判据
两条命令 EXIT=0；`proj_step_determines` 真证；`19 ≠ 5`

## 报告（≤ 9 行）
窗口化证了没（首句）｜`proj_step_eq_wstep` 成没｜边界差异｜数字｜
commit｜行数｜EXIT｜公理表
