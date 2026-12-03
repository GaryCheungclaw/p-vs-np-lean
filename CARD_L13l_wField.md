# CARD L13l · 枚举计数器：给帧加一个 `w` 字段（布局 + 读写规格）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchWField.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchWField.lean`｜**20 分钟**
- 背景：L13g 如实报了多圈的死结 —— 帧里只有 `c` 字段（深度），**没有枚举进度**，
  所以「还有下一个中点吗」没法判，只能无条件回圈（会死循环）。
  本卡只做前置件：给帧加一个 `w` 字段的**布局与读写规格**，不动机器。

## 只读这几个
- `PvsNP/SavitchLapLoop.lean`（死结陈述 `second_lap_not_enc13`）
- `PvsNP/SavitchCounterAudit.lean`（`cField` 的写法，照它复制一份 `w` 版）
- `PvsNP/SavitchFrameDepth.lean`（`frameDepth` 的读法，`1+2w` 偏移）

## 任务（90–130 行）

1. **字段**：
   ```lean
   def wField (w k : ℕ) : List SG          -- 与 cField 同构，避免重名冲突
   def frameW (l : List Alph) (w : ℕ) : Option ℕ   -- 从帧里读 w 字段
   ```
2. **布局（验收 1）**：给出新帧形状 `frame' = md :: l段 ++ r段 ++ c段 ++ w段`，
   并证偏移：`w` 段起点 = `c` 段起点 + W n（写清 `frameW_offset`）。
3. **读写规格（验收 2、3）**：
   ```lean
   theorem frameW_read (w k) (hk : k < 2^w) : frameW (… ++ wField w k) w = some k
   theorem frameW_zero : frameW (… ++ wField w 0) w = some 0
   theorem wField_len : (wField w k).length = w
   ```
4. **记账（验收 4）**：加 `w` 字段后每帧多 `W n` 格；
   给「深度 `k+1 ≤ W n` 时总空间仍 ≤ `spaceBudget`」的可行性判断（引用 `SavitchSpecSpace` 的不等式，**不重证**）。
5. **数字**：`#eval`：`(wField 4 5).length = 4`、`frameW … (wField 4 5) = some 5`；
   证 `(4:ℕ) ≠ 5`、`(5:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；**不加相、不改 δ**
- 编译一过立刻 commit

## 判据
两条命令 EXIT=0；`frameW` 定义 + 读写两定理 + 长度；`4 ≠ 5`

## 报告（≤ 9 行）
字段规格成没成（首句）｜偏移实测｜空间账结论｜数字｜
commit｜行数｜EXIT｜公理表
