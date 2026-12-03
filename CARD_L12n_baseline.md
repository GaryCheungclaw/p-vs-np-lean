# CARD L12n · 基线机器定稿：`realTM15p` 的「已证/未证」一页纸

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBaseline.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBaseline.lean`｜**15 分钟**
- 背景：今天把机器修到 `realTM15p`（+ 拉链编码 `Zip`）。东西现在散在 20 个文件里，
  需要一页纸把「基线是哪台、证了什么、还差什么」钉住，供明天/别人接手。

## 只读这几个（只 `#check`）
- `PvsNP/SavitchPopAlignFix.lean`（`realTM15p`）
- `PvsNP/SavitchEntryAligned.lean`（入口）
- `PvsNP/SavitchClearStackRun.lean` / `SavitchLoopBodyRun.lean` / `SavitchAscendRun.lean`（段 run）
- `PvsNP/SavitchZipper.lean`（`Zip` / `pushWr_zip`）
- `PvsNP/SavitchSpecGeneral.lean`（规格层总定理）
- `PvsNP/SavitchSpecBridge.lean`（`evalDbl` 桥）
- `PvsNP/SavitchHaltReach.lean`（halt 面）

## 任务（100–140 行）

1. **基线定义**：`def baseline := realTM15p`（一行别名）；`#check` 它的类型。
2. **已证清单（验收 1）**：按五块各 `#check` 3–6 条主定理：
   - 入口：`entry_popRd` / `entry_empty_base` / `space_entry15_exact`
   - 段 run：`clear_stack_run` / `loop_body_run` / `ascend_run`
   - 编码：`pushWr_zip` / `ofCfg_toCfg` / `enc13b_eq_enc13_elsewhere`
   - 规格层：`reachZ_iff_path` / `evalDbl_iff_reachZ0` / `calls_le_pow`
   - 停机：`run15_never_halt` / `halt_has_entry`
3. **未证清单（验收 2）**：文末注释，逐条「缺口 → 现状 → 下一步」，至少 4 条：
   - 深度语义（test/descend 无 k 判据；`decFixed` 已有但未接 δ）
   - 接受面（halt 只从 eval2 进，eval1 无入边）
   - 编码对齐（`Zip` 严格版只验了 pushWr；其余边未在 Zip 下重跑）
   - 整机 run 级闭环（单圈拼起来了，但「整机 = 规格判定器」没证）
4. **数字（必须有 `≠`）**：`#eval`：`108`（状态数）、`27`（相位数）、`(2*1+6)=8`；
   证 `(108:ℕ) ≠ 27`、`(8:ℕ) ≠ 7`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面列的模块（哪个没交就跳过并注明）
- 不改任何已有文件；**不许把未证写成已证**

## 判据
两条命令 EXIT=0；五块 `#check` 全过；未证清单 ≥4 条；`108 ≠ 27`

## 报告（≤ 9 行）
基线定稿成没成（首句）｜五块各几条｜未证几条｜数字｜
commit｜行数｜EXIT｜公理表
