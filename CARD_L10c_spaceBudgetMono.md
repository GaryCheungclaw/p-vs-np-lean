# CARD L10c · `spaceBudget` 单调 + 旧 `GapHSpaceReal` 是假命题

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchSpaceBudgetMono.lean`｜**35 分钟**
- 🔴 只读下面 2 个文件

## 只读这两个
- `PvsNP/SavitchGapBridge2.lean`（`W` / `spaceBudget` 定义）
- `PvsNP/SavitchSliceGapFinal.lean`（`NSize` / `HSpace` / `GapHSpaceReal`，文件末尾 §5）

## 背景（已核实，别再验）
- `GapHSpaceReal x := ∃ n, NSize n x ∧ HSpace realTM11 n x`
- `Cfg.space (M.init x) = max 1 |x|`
- `spaceBudget 1000 = 374`（`W 1000 = 11`，`11*34`）
- 所以 `|x| = 1000` 时 `init` 就占 1000 格，**任何** `n ≤ 1000` 的预算都不够
- ⇒ 旧 `GapHSpaceReal` 在长输入上是假命题，不能当「还缺的第三项」

## 任务（150–220 行）
1. **`log2_mono`**：`n ≤ m → Nat.log2 n ≤ Nat.log2 m`
   - 用 `Nat.le_log2`：`k ≤ log2 m ↔ 2^k ≤ m`（`m ≠ 0`）
   - 取 `k = log2 n`，再证 `2^(log2 n) ≤ n`（同一引理的 `mpr`/`mp` 自反用法）
   - `n = 0` 单独处理
2. **`W_mono`**、**`spaceBudget_mono`**：`n ≤ m → spaceBudget n ≤ spaceBudget m`
3. **`spaceBudget_le_374_of_le_1000`**：`n ≤ 1000 → spaceBudget n ≤ 374`
   - 只需 `spaceBudget 1000 = 374`（`decide`）+ 第 2 条
4. **`init_space_eq`**（本文件自带一份，泛型 `M : TM (Fin k) (Fin m)`）：
   `Cfg.space (M.init x) = max 1 x.length`
5. **`gapHSpaceReal_false_len1000`（唯一验收）**：
   对任意 `x : List Bool`，`x.length = 1000 → ¬ GapHSpaceReal x`
   - 假设 `⟨n, hns, hsp⟩`；`hns : n ≤ 1000`
   - `hsp 0` ⇒ `Cfg.space (realTM11.init x) ≤ spaceBudget n`
   - 左边 = 1000，右边 ≤ 374；`omega`
6. 文件头注释写清修正口径：第三项必须改成
   `GapHSpaceInpReal x := ∃ n, NSize n x ∧ HSpaceInp realTM11 n x`（`HSpaceInp` 是 L10a 的口径），
   并说明本文件**不**证明修正版（那需要真机轨迹界），只证明旧版是假的

## 硬要求
- 第 5 条必须带具体数：1000 / 374，不许只写「存在」
- 不许 `sorry` / `admit` / 新 `axiom`
- 不许改 `SavitchSliceGapFinal.lean` 里的旧定义（旧定义保留，反例在外部打）

## 判据
`lake env lean PvsNP/SavitchSpaceBudgetMono.lean` 与
`lake build PvsNP.SavitchSpaceBudgetMono` 均 EXIT=0；
零 error / 零 warning / 零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
反例成了没（首句，带 1000/374）｜`spaceBudget_mono` 成没｜commit｜行数｜EXIT｜公理表｜卡点
