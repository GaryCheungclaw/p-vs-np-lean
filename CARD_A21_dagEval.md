# CARD A21 · DAG 求值机：规模 `s` 的电路能在 `O(s)` 步内算完

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/DagEval.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/DagEval.lean`｜**25 分钟**

## 背景（A20 刚拼完的那条）
- `spaceTimeSize t = 9·t·(2t+1)`，`t=1..5 = [27, 90, 189, 324, 495]`；`compact_bundle` = 规模 ∧ 窗口内逐格一致 ∧ 窗口外静止。
- **现在缺反向**：给了这个 DAG，得能用一台 TM 在 `O(规模)` 步内把它算出来。不然「规模小 ⇒ 可在 P 里算」这一半接不上。

## 只读这几个
- `PvsNP/SpaceTimeCompact.lean`（`spaceTimeSize` / `compact_bundle`）
- `PvsNP/SpaceTimeBridge.lean`（`stepGate` / `totalGatesClosed`）

## 任务（110–160 行）

1. **DAG 结构（验收 1）**：定义
   ```lean
   structure Dag where
     n : Nat            -- 门数
     arity : Fin n → Nat
     src : (i : Fin n) → Fin (arity i) → Fin i   -- 边只指向更小的下标（拓扑序内置）
     gate : (i : Fin n) → (Fin (arity i) → Bool) → Bool
   ```
   用下标递增保证无环，不用另证无环性。
2. **求值机（验收 2，核心）**：
   ```lean
   theorem eval_time_le (D : Dag) : ∃ (M : TM) (c : Nat), ∀ 输入, run (c * (D.n + 1)) M 输出 = D 的值
   ```
   写不动就弱化成「存在一台 TM，步数 ≤ `c·n²`（重复扫描式实现）」，**给出 `c` 的具体值**。
3. **与 A20 对接（验收 3）**：
   ```lean
   theorem spaceTime_eval (t) : ∃ (M : TM) (c : Nat), 步数 ≤ c * spaceTimeSize t
   ```
   把 `spaceTimeSize` 代进去，给出次数（`27` 时是多少步）。
4. **数字**：`#eval`：`spaceTimeSize 1 = 27`、`spaceTimeSize 5 = 495`；证 `(27:ℕ) ≠ 495`、`(495:ℕ) ≠ 45`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 求值机写不出来就报「卡在拓扑序的哪一步（存中间值 / 随机访问 / 门类型编码）」，不许用「显然可以」带过
- 🔴 步数界必须给具体常数，不许写「某个多项式」

## 判据
两条命令 EXIT=0；`eval_time_le`（含具体常数）或精确卡点；`27 ≠ 495`

## 报告（≤ 9 行）
求值机成没成（首句）｜步数界与常数｜与 A20 的对接结果｜卡点（若没成）｜数字｜
commit｜行数｜EXIT｜公理表
