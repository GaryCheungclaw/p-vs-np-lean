# CARD L13w · 避开 `18`：扩到 120 状态，重排段落到新相再进 `108`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchScanEntrySeam.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchScanEntrySeam.lean`｜**25 分钟**
- 背景：L13u 的 8 步重排段已经能把 `107` 变成 `18` 的形状（头 `z0`、右带 `cField`），
  但 `18` 正是**入口也要用的态**（`descend` 的 z0 臂），它的出口是 `pushRd z0`(10)，
  入口第 3 步就靠它 —— **不能改 18 的出口**（L13s 已经证明改了会断入口）。
  解法：**扩状态空间**，给重排段一个专属新相，从新相出到 `108`。

## 只读这几个
- `PvsNP/SavitchRewriteSeg.lean`（`delta16y` / 重排 8 步 / 落点 18 / 整机 31 步）
- `PvsNP/SavitchDepthScan.lean`（`depthTst` 108..111 / `scan_run_carry`）
- `PvsNP/SavitchDepthEntrySeam.lean`（L13s 的冲突陈述）

## 任务（110–160 行）

1. **扩状态**：新机 `realTM17`（`Fin 120`），在 `delta16y` 基础上新增 4 个相（120..123 的 `Fin` 写法按源码定），
   旧 0..115 逐字保留；重排段尾从落 `18` 改为落**新相** `116`（举例，按实际占号）。
2. **旧边不变（验收 1）**：`delta17_elsewhere`（旧 116 状态逐字 = 旧表）+ 差异格数（实测）。
3. **接上扫描（验收 2、3）**：
   ```lean
   theorem scan_entry_from_lap (…) : (delta17 ⟨116,…⟩ g).1.val ∈ {108, 110}  -- 按 carry 实测
   theorem lap_to_scan (…) : ∃ n, (run delta17 n ⟨107,[3,3,2],blankA,[]⟩).state.val ∈ {108,110}
   ```
4. **入口不受影响（验收 4）**：证一条「入口第 3 步仍落 10」（例如 `run … (init15 [false])` 前几步状态值不变），
   **明确证明这次扩展没动入口**。
5. **数字**：`#eval`：107 / 116 / 108 / 入口前 3 步状态值；证 `(116:ℕ) ≠ 108`、`(10:ℕ) ≠ 110`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`delta16y` 原封不动
- 编译一过立刻 commit
- 🔴 不许改 `18` 的出口；发现必须改就停下如实报

## 判据
两条命令 EXIT=0；`scan_entry_from_lap` 真证；入口回归（验收 4）成立；`116 ≠ 108`

## 报告（≤ 9 行）
新相接上没成（首句）｜差异格数｜入口有没有被动到｜数字｜
commit｜行数｜EXIT｜公理表
