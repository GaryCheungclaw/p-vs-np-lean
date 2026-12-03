# CARD A14 · 5 格窗口：左右各留两格，把 A13 的反例修掉

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchWindow5.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchWindow5.lean`｜**25 分钟**
- 背景：A13 **证否**了 3 格窗口 —— `proj_step_determines_false`：右移后右侧新格取旧右带的**第二格**，
  3 格窗口看不见。`proj_step_determines_safe` 只是加了「两侧第二格一致」的假设。
  本卡改成 **5 格窗口**（左二、头、右二），看反例是否消失。

## 只读这几个
- `PvsNP/SavitchWindowLemma.lean`（`proj` / `proj_step_determines_false` / `proj_step_eq_wstep` / 三处边界差异）
- `PvsNP/DagSemantics.lean`（`WCfg` / `wstep` / `stepDag` 的 3 格形状，**要改形状就新建不要改**）
- `TM.step` 定义所在文件（确认一步最多动几格）

## 任务（110–160 行）

1. **5 格定义（验收 1）**：`proj5 : Cfg → W5Cfg`（左二、头、右二），
   证 `proj5` 的「一步不丢信息」：
   ```lean
   theorem proj5_step_determines (c₁ c₂ : Cfg) (h : proj5 c₁ = proj5 c₂) :
       proj5 (step c₁) = proj5 (step c₂)
   ```
   若还有反例（比如连续两步会看到第三格），**给出来并说明要几格才够**。
2. **对齐（验收 2）**：`proj5 (step c) = wstep5 (proj5 c)`，边界写清。
3. **DAG 规模（验收 3）**：5 格窗口的 DAG 每步多少门？给出精确数字，
   并对照 A11/A12 的 19 门（3 格）。
4. **数字**：`#eval`：`proj5` 某个配置、5 格门数；证 `(N:ℕ) ≠ 19`（N 为实测门数，若相等就写相等并说明）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面模块；不改任何已有文件
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 若 5 格也挡不住，就给出「需要 `k` 格」的一般结论 + 反例，**别硬说修好了**

## 判据
两条命令 EXIT=0；`proj5_step_determines` 真证 或 明确反例；门数对照数字

## 报告（≤ 9 行）
5 格够不够（首句）｜门数对照 19｜边界｜数字｜
commit｜行数｜EXIT｜公理表
