# CARD A37 · 两条路线交叉验证（DAG 求值 = 截断机输出）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/TwoRoutesAgree.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/TwoRoutesAgree.lean`｜**15 分钟**

## 背景
同一个「`t` 步后的那一行」我们现在有**两条独立算法**得到：
- 路线一（A20）：截断机跑 `t` 步 → `compactValue M c t p`
- 路线二（A33）：`fullDag t` 求值 → `row_general` 给出 `cellAt M c t (-t+j)`
`cellAt` 是同一个对象。**两条路线算出的值必须相等**——这是证明两条线都没写歪的唯一办法，比再证 100 条引理都硬。

## 只读这几个
- `PvsNP/SpaceTimeLayerInv.lean`（`row_general`）
- `PvsNP/SpaceTimeCompact.lean`（`compact_agrees` / `compactValue`）
- `PvsNP/SpaceTime.lean`（`cellAt`）

## 任务（80–110 行）

1. **逐格相等（验收 1，核心）**：
   ```lean
   theorem routes_agree (M) (c) (t) (j) (hj : j < 2*t+1) :
     (eval (fullDag t) 输入) 的投影 = compactValue M c t (-t + j)
   ```
   左右两边各自 `rw` 到 `cellAt`，然后 `rfl`。
2. **整行相等（验收 2）**：
   ```lean
   theorem routes_agree_row (t) : List.ofFn (fun j => eval … j) = List.ofFn (fun j => compactValue …)
   ```
   `funext` + `List.ext`。
3. **数字（验收 3）**：`#eval`：`t=1,2` 两条路线的行值并列打印，**必须逐项相同**；证 `(27:ℕ) ≠ 9`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 这条卡**不许新证任何语义**，只许引用已有定理做拼接；要新证就说明为什么拼不起来
- 🔴 如果两边的 `t`/坐标口径差一位（比如 `-t+j` vs `j-t`），**照实报差在哪**，不许调 `cellAt` 去凑

## 判据
两条命令 EXIT=0；`routes_agree` + 整行相等；两路线 `#eval` 逐项相同

## 报告（≤ 9 行）
两条路线对上了没有（首句）｜各自 `rw` 到哪条定理｜口径差（若有）｜数字｜
commit｜行数｜EXIT｜公理表
