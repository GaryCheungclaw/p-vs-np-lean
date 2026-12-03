# CARD L13f · 让「接受」从**输入**出发：`initAcc` 的构造与验证

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAcceptInit.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAcceptInit.lean`｜**20 分钟**
- 背景：L13c 的接受例是**手工格局**（88 → 95 → 39）。但 `init` 喂出来的链尾总读空白 → 只能拒绝。
  本卡造一个输入侧初态 `initAcc`，让「接受」能从输入一路跑到 halt，而不靠手摆格局。

## 只读这几个
- `PvsNP/SavitchAcceptRun.lean`（`halt_carry_iff` / 接受链 88→95→39 / `init` 喂不出接受的登记）
- `PvsNP/SavitchAcceptEntry.lean`（`realTM15s` 与停机链 0→4→16→8→96→64→44→88→95→38）
- `PvsNP/SavitchSpaceEntry15.lean`（`init15` 的带面布局，照它改造）

## 任务（100–150 行）

1. **构造 `initAcc`**：在 `init15` 的基础上，让带面在合适的格上带 `symOf z1`（模拟「比较成功」的输入），
   注释写清「这是**输入侧**构造，不是手摆停机前格局」。
2. **端到端（验收 1、2）**：
   ```lean
   theorem acc_from_input (…) : ∃ n, (run delta15s n (initAcc …)).state.val = 39   -- 数值按实测
   theorem acc_carry_z1 (…) : 落 halt 时进位 = z1
   ```
   同时保留拒绝侧对照：`rej_from_input`（`init15` 那条，落 38）。
3. **两条链不同（验收 3）**：`acc_rej_differ`：两个初态第一步就差，或最终状态字不同（按实测）。
4. **数字**：`#eval`：接受链步数与终值（如 4 步 39）、拒绝链 9 步 38；证 `(39:ℕ) ≠ 38`、步数 `≠`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 若 `initAcc` 无论怎么造都跑不出 z1 头（结构上不可能），**如实报为什么**，不要硬凑

## 判据
两条命令 EXIT=0；`acc_from_input`（或如实说明不可能）；`39 ≠ 38`

## 报告（≤ 9 行）
输入侧接受成没成（首句）｜`initAcc` 形状｜两条链实测｜数字｜
commit｜行数｜EXIT｜公理表
