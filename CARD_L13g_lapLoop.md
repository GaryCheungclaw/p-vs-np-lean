# CARD L13g · 多圈：`bkJoin` 之后的「还有下一个中点吗」分支

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapLoop.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapLoop.lean`｜**25 分钟**
- 背景：L13b 已把入口接缝接上（`realTM15t`，k=0 全链 26 步到 `peekGo`）。
  但它如实报了一条硬限制：**`bkJoin z1→base` 出边使本机只能跑一圈**。
  Savitch 要的是一圈一圈枚举中点，本卡补「回流」分支：`bkJoin` 之后判断还有没有下一个 w，
  有 → 回圈体入口；没有 → 走 `base`（出口）。

## 只读这几个
- `PvsNP/SavitchEntrySeam.lean`（`realTM15t` / 全链 26 步 / `bkJoin z1→base` 的限制）
- `PvsNP/SavitchLapRun.lean`（`lap_run`，`run (k+11)`）
- `PvsNP/SavitchAscendEntry.lean`（`bkJoin` 相与状态字 107）

## 任务（110–170 行）

1. **回流分支**：新机 `realTM15u` = `realTM15t` 上把 `bkJoin` 出口改成二选一：
   - 条件（还有什么可判）→ 回圈体入口（`mergeAll`/`loop` 入口号按源码）
   - 否则 → `base`（沿用 L13b 的出口）
   条件用什么量（例如帧里的 w 计数器 / 左带里未处理段长度）**自己选并写清理由**；
   若找不到可靠条件，**如实报「缺一个枚举计数器」并只做「无条件回圈」的版本**（并说明会死循环）。
2. **旧边不变（验收 1）**：`delta15u_elsewhere` + 差异格数（按实测）。
3. **多圈（验收 2、3）**：
   ```lean
   theorem two_laps (…) : ∃ n, (run delta15u n 起点).state.val = <第二圈某相位>
   theorem lap_loop_run (…) : -- 走 m 圈的闭式（或只给 2 圈的实例）
   ```
4. **数字**：`#eval`：圈体步数（k+11）、两圈实测步数、`bkJoin=107`；证 `(107:ℕ) ≠ 44`、两圈步数 `≠` 单圈步数。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`realTM15t` 原封不动
- 编译一过立刻 commit
- 假定理禁止：找不到条件就写「无条件回圈 + 可能死循环」，不许假装会终止

## 判据
两条命令 EXIT=0；`two_laps`（或如实报缺计数器）；`107 ≠ 44`

## 报告（≤ 9 行）
多圈成没成（首句）｜回流条件用了什么/缺什么｜两圈实测｜数字｜
commit｜行数｜EXIT｜公理表
