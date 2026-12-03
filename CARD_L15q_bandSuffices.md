# CARD L15q · 把「前提充分」补完（`BandOK` → 整圈保持）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/BandSuffices.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/BandSuffices.lean`｜**22 分钟**

## 背景（L15o 退了一步的地方）
- L15o 证明了 `BandOK`（带面偏移 1..10 共 10 格非空白）、5 格玩具不满足、最小带长 11。
- 但充分性只证到 **`BandOK c → 回扫步数 = 11`**，没证「满足前提就整圈保持」。
- 现在把这步补上，否则读者会问：**前提满足了又怎样？**

## 只读这几个
- `PvsNP/BandPrecondition.lean`（`BandOK` / `rwCount` / `min_band_width`）
- `PvsNP/SavitchSimR24Phase.lean`（`R24p` / 前缀模型 `sPad` 35 点全过）
- `PvsNP/SavitchSimR24.lean`（`R24`）

## 任务（100–140 行）

1. **单圈落地（验收 1，核心）**：
   ```lean
   theorem band_ok_lap_holds (c) (h : BandOK c) : R24p 各相位保持到整圈结束
   ```
   若「任意 `c`」证不动，就退到**带长 ≥ 11 的任意配置**（参数化带长），并报清楚退了哪一维。
2. **因果链（验收 2）**：把「前提 → 回扫 11 步 → 相位推进 → 整圈」写成一条链，每段引用已有定理。
3. **反面对照（验收 3）**：
   ```lean
   theorem band_not_ok_breaks (c) (h : ¬ BandOK c) : ∃ 某一步 R24p 失败
   ```
   用 5 格玩具作实例。
4. **数字**：`#eval`：满足前提的配置保持点数、不满足的保持点数（应 ≥35 与 ≤12）；证 `(11:ℕ) ≠ 1`、`(35:ℕ) ≠ 12`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 不许把 `BandOK` 定义改弱来让充分性成立（比如改成「≥ 5 格」）
- 🔴 证不动就报「任意带长卡在哪、参数化带长卡在哪」，**不许只留 `sPad` 一个点**

## 判据
两条命令 EXIT=0；`band_ok_lap_holds`（任意或参数化带长）+ 反面对照

## 报告（≤ 9 行）
充分性补成没有（首句）｜退到哪一维（若有）｜因果链怎么接｜数字｜
commit｜行数｜EXIT｜公理表
