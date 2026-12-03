# CARD L12b · 接受判据的机器面：`eval2` 读什么决定 halt（z1 才进）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAcceptFace.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAcceptFace.lean`｜**15 分钟**
- 背景：L11y 证了 halt 的唯一真入口是 `eval2`，且是 `eval2 z1 → halt`。
  本卡把这层「接受判据」钉成完整规格：z1 接受、z0 拒绝（还是别的？以源码为准）。

## 只读这几个
- `PvsNP/SavitchHaltReach.lean`（L11y 的 `halt_has_entry` / `halt_entry_sources`）
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `.eval2` 支）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15`）

## 任务（80–120 行）

1. **四格表（验收 1）**：`eval2` × 头符 ∈ {z0, z1, bl, md} →
   ```lean
   theorem eval2_table :
       phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) .z1) .z1).1 = .p10 .halt ∧
       phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) .z0) .z0).1 = .p10 .halt ∧ … := by decide
   ```
   （实际以源码为准：哪些进 halt、哪些自环/转别处；四格全给。）
2. **接受判据（验收 2）**：
   ```lean
   theorem accept_iff_z1 : ∀ (c : SG) (g : Alph),
       phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) c) g).1 = .p10 .halt ↔ g = .z1
   ```
   （若源码不是这个条件，按源码写并报告。）
3. **短输入还是拒绝**：引用 L11g 的结论写一句注释：旧 init 对 ≤2 符号一律算 z0 → 走 eval2 拒绝。
   给 `#eval` 一条：`init [true]` 3 步后的状态值（应为 38 系）。
4. **数字**：halt=36 / eval2=92；`#eval`；证 `36 ≠ 92`、`(4:ℕ) ≠ 3`（空白 vs z1 头符）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchHaltReach`
- 不改任何已有文件；与源码不符以源码为准

## 判据
两条命令 EXIT=0；四格表 + `accept_iff_z1`（或其真形态）；`36 ≠ 92`

## 报告（≤ 8 行）
接受判据是什么（首句）｜四格表｜短输入拒绝的确认｜数字｜
commit｜行数｜EXIT｜公理表
