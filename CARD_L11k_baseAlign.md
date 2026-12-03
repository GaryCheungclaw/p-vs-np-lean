# CARD L11k · 对齐验证（一）：`base → backOpen` 在 `enc13` 下逐字成立

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBaseAlign.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBaseAlign.lean`｜**20 分钟**
- 背景：L11d/L11i 是「回边有缺口」；本卡查另一头——`base` 写回并右移后，
  构型能否逐字落回 `enc13` 的 `backOpen` 形状（预期：**能**，这是正面结果）。

## 只读这几个
- `PvsNP/SavitchEnc13Shapes.lean`（`enc13` / `enc13_base` / `enc13_backOpen` 两条形状定理）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15` / `delta15`）
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `base` 支，`st10 .backOpen (carryOf10 q), symOf …, .right`）

## 任务（80–130 行）

1. **单步**：
   ```lean
   theorem step_base_cons (c : SG) (L : List Alph) (b : Alph) (t : List Alph) :
       realTM15.step ⟨st13 (.p11 (.p10 .base)) c, L, blankA, b :: t⟩ =
         ⟨st13 (.p11 (.p10 .backOpen)) c, symOf c :: L, b, t⟩
   theorem step_base_nil (c : SG) (L : List Alph) :
       realTM15.step ⟨st13 (.p11 (.p10 .base)) c, L, blankA, []⟩ =
         ⟨st13 (.p11 (.p10 .backOpen)) c, symOf c :: L, blankA, []⟩
   ```
2. **编码对齐（验收 1，正面结果）**：
   ```lean
   theorem base_align (n : ℕ) (c : SG) (stk : List SG) (scr : List SG) :
       realTM15.step (enc13 n ⟨c, .p11 (.p10 .base), stk, scr⟩) =
         enc13 n ⟨c, .p11 (.p10 .backOpen), c :: stk, scr⟩
   ```
   （用 `enc13_base` / `enc13_backOpen` 形状 + 上面单步；`symOf (carryOf)` 用 `carryOf13_st`。）
   **注意**：这条是 `step ∘ enc13 = enc13 ∘ (设计步)` 的一个真实实例，文件头写清「base→backOpen 对齐成立」。
3. **反面对照（验收 2）**：`#check SavitchPushLayoutGap.layout_gap_witness`（回边不成立），
   文件头写：**两条边一正一负——base→backOpen 对齐，pushRd→popTst 不对齐（差一格）**。
4. **数字（必须有 `≠`）**：`base = 44+c`、`backOpen = 36+c`（**44 ≠ 36**）；
   `#eval`：carry=bl 时 44 vs 36；另 `symOf z1 = 3`、`symOf z0 = 2`（2 ≠ 3）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchEnc13Shapes` + `PvsNP.SavitchPushLayoutGap` + `PvsNP.SavitchDriverBackFix`
- 不改任何已有文件

## 判据
两条命令 EXIT=0；`base_align` 真证（不是 `sorry`）；`44 ≠ 36`

## 报告（≤ 8 行）
`base_align` 成没成（首句）｜两条单步｜`44≠36`｜
commit｜行数｜EXIT｜公理表｜发现
