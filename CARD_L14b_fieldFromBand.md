# CARD L14b · 重排段别写常量：从带面算 `k` 再铺 `cField`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchFieldFromBand.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchFieldFromBand.lean`｜**25 分钟**
- 背景：L13z 全链 k=0 通了（38 步落 44），但 k>0 断在一处：
  **重排段把 `c` 铺成常量 0**（右带 `[z0,z0,z0,blank]`），`k=1` 需要 `[z1,z0,z0,blank]`，差第 1 格 `3 ≠ 2`。
  本卡把「铺常量」改成「从带面读 `k` 再铺」。

## 只读这几个
- `PvsNP/SavitchRewriteSeg.lean`（`delta16y` / 重排 8 步 / 常量 `cField 4 0` / `width_is_W4`）
- `PvsNP/SavitchIncrW.lean`（`incrW` 的写法：逐位处理带面，可复用思路）
- `PvsNP/SavitchWField.lean`（`frameW` 读法）

## 任务（110–170 行）

1. **纯函数层（验收 1）**：
   ```lean
   def copyWtoC (l : List Alph) (w : ℕ) : List Alph   -- 把 w 字段那 w 位复制成 c 字段
   theorem copyWtoC_spec (w k) (hk : k < 2^w) :
       frameDepth (copyWtoC (scratchW w k ++ rest) w) w = some k
   ```
   若 `c` 与 `w` 位宽都能用 `W n`（源码里同宽），直接复制；不同宽就写清怎么对齐（补零/截断），并证。
2. **机器段（验收 2）**：在新机上把重排段的「写常量」换成「逐位搬运」，给两个实例：
   `k=0` 铺出 `[z0,z0,z0]`、`k=1` 铺出 `[z1,z0,z0]`，**落到同一个新相**（不新增落点）。
   搬不动就只交纯函数层 + 如实说明差什么（如需双向移动、需空态）。
3. **k>0 端点（验收 3）**：若机器段成，接上 `k=1 → 110 → 8` 那条已证的 7 步，给出 `k>0 从扫描入口到 pushRd` 的完整链。
4. **数字**：`#eval`：`k=0/1` 铺出来的右带；证 `(3:ℕ) ≠ 2`、`(1:ℕ) ≠ 0`。
5. **口径**：文件头写清「本卡只解决 c 的来路，不改扫描机、不改 depthBr」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 位宽不一致必须显式处理，不许静默截断

## 判据
两条命令 EXIT=0；`copyWtoC_spec` 真证；`3 ≠ 2`

## 报告（≤ 9 行）
从带面算 k 成没成（首句）｜位宽怎么对齐｜机器段做到哪｜数字｜
commit｜行数｜EXIT｜公理表
