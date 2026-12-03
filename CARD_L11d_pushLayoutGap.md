# CARD L11d · 布局缺口审计：pushWr 把头顶到空白，popTst 却要求头顶在栈顶（差一格）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchPushLayoutGap.lean`，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchPushLayoutGap.lean`｜**20 分钟**
- 先读 `PRESTUDY_20261203_driver.md`（3 分钟）

## 只读这几个
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `pushRd/pushWr/popTst/base` 四支，117–150 行）
- `PvsNP/SavitchDepth2.lean`（`delta12` 的 `postPush → popTst`、`pushRd` 两支）
- `PvsNP/SavitchEdgePlan.lean`（`enc8` 的 `popTst` 形状 + `enc8_popTst` 定理，约 130–160 行）
- `PvsNP/SavitchRealTM.lean`（`TM.move` 的 `right` 空右带行为在 `TuringMachine.lean:66`）

## 任务（120–170 行）

### 1. 事实：pushWr 之后头顶在哪
```lean
-- 从 pushRd 读到非空白开始，2 步后：
theorem push_one_layout (L : List Alph) (a : Alph) (c : SG) (h : a ≠ blankA) :
    realTM12.run 2 ⟨st11 (.p10 .pushRd) c, L, a, []⟩ =
      ⟨st11 (.p10 .pushRd) (sgOf a), a :: L, blankA, []⟩
```
（`a :: L` 这里用 `symOf (sgOf a) = a` 的引理，已有 `symOf_sgOf` 在 `SavitchDriverEntry.lean`——**别 import 那个文件（L11a 在写）**，自己局部证一个 `symOf_sgOf_local` 或直接用 `symOf (sgOf a)` 形态，报告说明。）

### 2. 事实：popTst 的编码形状要求头顶在栈顶
`enc8_popTst`（`SavitchEdgePlan.lean`）逐字：
`⟨popTst c, stack.tail, headSym stack, scratch⟩` —— 头格 = 栈顶符号，左带 = 栈尾。

### 3. 事实：popTst 读空白一律进 base（不看左带）
```lean
theorem popTst_blank_ignores_left (c : SG) (L R : List Alph) :
    delta12 (st11 (.p10 .popTst) c) blankA = (st11 (.p10 .base) c, blankA, Dir.stay)
```
再写 `realTM12.step` 形态一条：`⟨popTst c, L, blankA, R⟩` 一步 → `⟨base c, L, blankA, R⟩`（任意 L）。

### 4. 核心 `≠` 见证（验收）
取 `stack = [SG.z1]`：
- 机器实际构型（push 循环结束）：`⟨popTst c, [3], 4, []⟩`（头=空白 `4`）
- 编码要求的构型：`⟨popTst c, [], 3, []⟩`（头=`symOf z1 = 3`）
- 证：`head 4 ≠ 3`；左带长度 `1 ≠ 0`。写成定理 `layout_gap_witness`（用 `Fin` 值 + `List.length`）。
- 结论：**push 循环结束后头在栈顶右边一格的空白上**，popTst 会把「栈非空」误判成「栈空 → base」。

### 5. 结论定理（把 3+4 合起来）
```lean
theorem layout_gap :
  -- 存在构型：栈非空、头在空白 → popTst 仍进 base
  ...
```
文件头写清：**修法二选一——① 新增一条左移边（相位 `popAlign`，`Dir.left` + `stay`，把头顶回栈顶）② 或重定义 popTst 入口形状。本卡只做审计，不选边。**

## 具体数字（必须有）
`blankA = 4`、`symOf .z1 = 3`、`symOf .z0 = 2`、`headSym [z1] = 3`、`popTst 状态字 = 64+c`；`4 ≠ 3` 证一条。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- `lake env lean PvsNP/SavitchPushLayoutGap.lean` 与 `lake build PvsNP.SavitchPushLayoutGap` 均 EXIT=0，零 error / 零 warning
- **不 import `PvsNP.SavitchDriverEntry`**（L11a 正在写）；只用 `SavitchDepth2` / `SavitchEdgePlan`
- 若发现我这条前提（"头顶到空白"）不成立，以实测为准，报告第一行纠正

## 判据
两条命令 EXIT=0；`layout_gap_witness` 真证（4≠3）；`popTst_blank_ignores_left` 任意 L 真证

## 报告（≤ 10 行）
布局缺口成不成立（首句）｜push_one_layout 成没成｜4≠3 证据｜popTst 忽略左带成没成｜
commit｜行数｜EXIT｜公理表｜对 prestudy 的纠正
