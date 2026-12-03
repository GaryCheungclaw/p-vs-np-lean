# CARD L14y · 端到端第二圈：能不能循环

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapEndLoop.lean`，**严禁 git add -A**（`SavitchEndToEnd.lean` 已被占用，别再碰那个名字）
- 🔴 新文件 `PvsNP/SavitchLapEndLoop.lean`｜**25 分钟**

## 背景（L14w 的成果与遗留）
- `realTM22`（commit `db70319`）：入口 200 步 + 12 步一圈 = **212 步**回 `127`，读回 `some 1`，整链 `decide` 真跑。
- 遗留：只跑了**一圈**。历史教训（L14c）第二圈死过一次（`132 = qRej`，头停 `z0`）；L14e 修过 rewind，但**在新 17 格带面上从没验过第二圈**。

## 只读这几个
- `PvsNP/SavitchLapEndToEnd.lean`（`realTM22` / 212 步 / `127` 处带面 `z0 :: tape16`）
- `PvsNP/SavitchLapClosed.lean`（`lap_closed` / `startKw`）
- `PvsNP/SavitchRewindFold.lean`（`rewind_fold`）

## 任务（110–160 行）

1. **第二圈（验收 1，核心）**：
   ```lean
   theorem two_laps_e2e (n) : ∃ N, run N (init n) = (回 127 的配置) ∧ readScratchW ... = some 2
   ```
   `n = 4` 实例子，整链 `decide` 真跑（不是拿 `lap_closed` 拼）。实测 `N`，与第一圈 212 对照：
   第二圈应当更短或相等（入口那 200 步只走一次），**给准确数字**。
2. **第二圈死没死（验收 2）**：如果死，报「第几步停、停在哪态、头在哪、带面长多少」；
   没死就给 `N_2 : Nat` 并证 `two_laps` 的最小性（第一个读回 `some 2` 的步数）。
3. **多圈趋势（验收 3）**：跑 3 圈，给 `N_3`，并给出 `N_k` 的递推或闭式（真推不动就写「只有实测点」+ 三个数）。
4. **数字**：`#eval`：`N_1`、`N_2`、`N_3`、三次读回；证 `(212:ℕ) ≠ 0`、`(1:ℕ) ≠ 2`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 第二圈死就如实报，不许用「第一圈成功了」顶过去

## 判据
两条命令 EXIT=0；`two_laps_e2e`（读回 `some 2`）或精确断点；`1 ≠ 2`

## 报告（≤ 9 行）
第二圈成没成（首句）｜N_1 / N_2 / N_3｜读回值｜断在哪（若死）｜数字｜
commit｜行数｜EXIT｜公理表
