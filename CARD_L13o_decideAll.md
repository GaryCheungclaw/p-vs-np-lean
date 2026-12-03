# CARD L13o · 组装：递归判定器 `decideAll` 对全 `k` 等价于 `reach`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDecideAll.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDecideAll.lean`｜**18 分钟**
- 背景：基例（L13k，k=0 无前提）+ 归纳步（L13m，`decideK_correct`）都齐了。
  本卡把两者拼成**一个递归判定器**，并证它对全 `k` 等价于 `reach` —— 规格层的完整判定器到此完成。

## 只读这几个
- `PvsNP/SavitchBridgeStep.lean`（`decideK` / `decideK_correct` / `decideK_one`）
- `PvsNP/SavitchSpecGeneral.lean`（`reach` / `reachZ`）

## 任务（90–130 行）

1. **递归判定器**：
   ```lean
   def decideAll : (G : Fin n → List (Fin n)) → ℕ → Fin n → Fin n → Bool
     | G, 0, u, v => decide (Adj G u v)
     | G, k+1, u, v => decideK (decideAll G k) G u v
   ```
2. **主定理（验收 1）**：
   ```lean
   theorem decideAll_correct (G) (k) (u v) : decideAll G k u v = true ↔ reach G k u v
   ```
   对 `k` 归纳，基例用 `reach_zero`，步用 `decideK_correct`。
3. **一致性（验收 2）**：给 `decideAll` 与 `reach` 的**同一性**（若真能证 `decideAll = reach` 就证，证不动就只保留 ⟺）。
4. **数字**：`#eval` 链 0→1→2→3（n=4）上 `decideAll 0/1/2` 的几个值；
   证 `(2:ℕ) ≠ 1`、`(3:ℕ) ≠ 2`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchBridgeStep` + `PvsNP.SavitchSpecGeneral`
- 不改任何已有文件；纯抽象层，不碰真机
- 编译一过立刻 commit

## 判据
两条命令 EXIT=0；`decideAll_correct` 真证；`2 ≠ 1`

## 报告（≤ 9 行）
全 k 等价成没成（首句）｜同一性证没证｜链图实测值｜数字｜
commit｜行数｜EXIT｜公理表
