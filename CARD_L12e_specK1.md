# CARD L12e · 规格层起点：抽象 Savitch 递归对 k≤1 的正确性

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSpecK1.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSpecK1.lean`｜**25 分钟**
- 背景：机器侧的缺口（深度语义、接受面不可达）要补，**规格层先得有一份可机检的正确判据**。
  本卡在抽象层定义 Savitch 递归判定器，并对 k = 0、1 证它与「路径长度 ≤ 2^k 可达」等价。
  **不涉及真机**，纯图论 + 归纳。

## 只读这几个
- `PvsNP/DblEval.lean`（`evalDbl` / 邻接表的现有定义，尽量复用类型）
- 若 `evalDbl` 依赖太重，就自建最小图定义（下面任务里给），只 `#check` 一下 DblEval 作对照

## 任务（120–180 行）

1. **图与路径**：
   ```lean
   variable {n : ℕ}
   def Adj (G : Fin n → List (Fin n)) (u v : Fin n) : Prop := v ∈ G u
   inductive Path (G : Fin n → List (Fin n)) : Fin n → Fin n → ℕ → Prop
     | nil (u) : Path G u u 0
     | step {u w v k} : Adj G u w → Path G w v k → Path G u v (k+1)
   ```
2. **递归判定器（Props，可 decide）**：
   ```lean
   def reach : (G : Fin n → List (Fin n)) → ℕ → Fin n → Fin n → Bool
     | G, 0, u, v => decide (Adj G u v)
     | G, k+1, u, v => (List.finRange n).any fun w => reach G k u w && reach G k w v
   ```
3. **正确性（验收 1、2）**：
   ```lean
   theorem reach_zero (G) (u v) : reach G 0 u v = true ↔ Adj G u v
   theorem reach_one (G) (u v) :
       reach G 1 u v = true ↔ (u = v ∨ ∃ w, Adj G u w ∧ Adj G w v)
   ```
   （`reach_one` 的右边就是「路径 ≤ 2 步」，含零长路径 `u=v`。）
4. **具体例子（验收 3）**：n=3 的三角形图 + 一条链图，`#eval` 打：
   - 三角形：`reach 1 0 2 = true`；链 0→1→2：`reach 0 0 2 = false`、`reach 1 0 2 = true`
   - 给 `≠`：`false ≠ true` 的具体化（`decide` 证两值不同）
5. **数字**：`#eval` 全部打出来；至少 3 个具体布尔值；证 `(0:ℕ) ≠ 1`、`(2:ℕ) ≠ 1`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.DblEval`（若需要）；不改任何已有文件
- **本卡不碰真机、不碰 δ**；纯规格层

## 判据
两条命令 EXIT=0；`reach_zero` / `reach_one` 真证；三个 `#eval` 布尔值与预期一致

## 报告（≤ 9 行）
k=0/k=1 正确性成没成（首句）｜路径定义｜三角形/链图实测值｜数字｜
commit｜行数｜EXIT｜公理表｜与 evalDbl 的关系
