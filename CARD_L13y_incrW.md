# CARD L13y · 计数器递增段：`w := w + 1`（带面实现 + 正确性）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchIncrW.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchIncrW.lean`｜**20 分钟**
- 背景：`w` 计数器已能读（`frameW` / `readScratchW`），入口也铺了 0（L13v/L13x）。
  多圈缺的最后一件：**每圈把 `w` 加一**。本卡只做「加一」这个动作本身，环终止判据另卡。

## 只读这几个
- `PvsNP/SavitchScratchDone.lean`（`realTM15w` / 四例读回 `some 0`）
- `PvsNP/SavitchWField.lean`（`wField` / `frameW` / `frameW_read` / `wField_len`）
- `PvsNP/SavitchScratchW.lean`（`scratchW` / `readScratchW`）

## 任务（90–140 行）

1. **带面递增（纯函数层先做）**：
   ```lean
   def incrW (l : List Alph) (w : ℕ) : List Alph   -- 把前 w 位的二进制 +1（LSB 在前）
   theorem incrW_spec (w k) (hk : k + 1 < 2^w) :
       readScratchW (incrW (scratchW w k ++ rest) w) w = some (k+1)
   ```
   若进位溢出（k+1 = 2^w）就写 `incrW_overflow`：返回 `none` 或保持原值，**自己定并说明**。
2. **机器段（验收 1、2）**：在新机上插一段「走到 w 字段、逐位加一、走回来」的临时态段，
   给 `∃ n, run delta15x n 起点` 后读回 `some (k+1)` 的实例（k=0 与 k=1 两个具体值即可）。
   跑不动就只交纯函数层，并如实说明机器段差什么（如「需要双向移动 + 进位态」）。
3. **数字**：`#eval`：`incrW` 在 k=0..3 的结果（应 1/2/3/4）、`w=4` 时溢出点；
   证 `(1:ℕ) ≠ 0`、`(4:ℕ) ≠ 3`。
4. **口径**：文件头写清「本卡不含环终止判据（`w < ?` 的比较），那是下一张」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 溢出行为必须显式定义，不许含糊

## 判据
两条命令 EXIT=0；`incrW_spec` 真证；至少一个 `≠`

## 报告（≤ 9 行）
递增成没成（首句）｜机器段做到哪｜溢出怎么处理｜数字｜
commit｜行数｜EXIT｜公理表
