# CARD L10a · 空间口径修正：旧 `HSpace` 是假命题 + 修正版装配

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchHSpaceInput.lean`｜**45 分钟**｜**15 分钟没实质进展先提交已成的部分并报告**
- 🔴 只读下面 3 个（需要时加 `SavitchSpaceBridge.lean` 查 `Cfg.space` 定义）

## 只读这三个
- `PvsNP/SavitchSpaceCount.lean`（378 行：`rightMoves` / `tapeRun` / `space_le_of_depth` / `budget_from_depth`）
- `PvsNP/SavitchDepthBound.lean`（215 行：`depth_le_log`）
- `PvsNP/SavitchSliceGapFinal.lean`（215 行：`RunsInSpace` / `HSpace` / `NSize` / `spaceBudget_le_slice`）

## 背景（已核实，别再验）
- `spaceBudget 1000 = 374`、`W 1000 = 11`、`frameWidth 1000 = 34`（`#eval` 实跑）
- `Cfg.space (M.init x)`：`|x| = 1000 ⇒ 1000`；`x = [] ⇒ 1`（`#eval` 实跑，用 `trivialTM` 验的）
- `HSpace M n x := RunsInSpace M (spaceBudget n) x`，而 `RunsInSpace` 含 `i = 0`（即 `init` 本身）
- ⇒ **旧 `HSpace` 配 `NSize`（`n ≤ |x|`）在 `|x| = 1000` 时对任何机器都为假**：`374 < 1000`，差 **626 格**
- 这是口径错，不是证明难：单带模型输入占带面，Savitch 只该多花 `O(log²n)` 的**工作空间**

## 任务（300–400 行）
1. **`init_space_eq`**：任意 `M`、`x`，`Cfg.space (M.init x) = max 1 x.length`（分 `[]` / `b :: bs`，`simp [TM.init, Cfg.space]` 一类）
2. **`hspace_false_of_budget_lt`**：`spaceBudget n < Cfg.space (M.init x) → ¬ HSpace M n x`（取 `i = 0`，`run 0 = init`）
3. **具体反例（必须有）**：`x.length = 1000 → ¬ HSpace M 1000 x`，任意 `M : TM (Fin 1) (Fin 1)`；注释里写死 `374 < 1000`、差 `626`
4. **修正口径**：`RunsInSpaceInp M n x := ∀ i ≤ configCount k m (spaceBudget n), (M.run i (M.init x)).space ≤ x.length + spaceBudget n`；`HSpaceInp` 同义
5. **`hspaceInp_implies_slice_space`**：`HSpaceInp M n x → NSize n x → (space ≤ |x|^16 + 16)`
   - 需要的算术子引理自己写：`|x| + spaceBudget n ≤ |x|^16 + 16`（`n ≤ |x|`）
   - 建议拆：`log2_mono` 用 `Nat.log2_le_log2`（或 `Nat.log2_mono`）；`W m ≤ m`（`m ≥ 4`）；`4 * W m * W m ≤ m^16`（`m ≥ 2`）
6. **`space_le_init_add_rightMoves`（无条件！不用 `Legal`）**：`(tapeRun t ms).space ≤ t.space + rightMoves ms`
   - 因为 `tapeStep t .left` 在 `t.left = []` 时是恒等（`SavitchSpaceCount.lean` §2），左移永不增空间
7. **`rightMoves_take_le`**：`rightMoves (ms.take j) ≤ rightMoves ms`
8. **`hspaceInp_of_layers`（主验收）**：`start.space ≤ x.length`、`layers.length ≤ d`、`(∀ L ∈ layers, rightMoves L ≤ frameWidth n)`、`d ≤ Nat.log2 n + 1` ⇒
   `∀ j ≤ layers.flatten.length, (tapeRun start (layers.flatten.take j)).space ≤ x.length + spaceBudget n`
9. **紧性（`≠` 证据）**：`n = 4`、`d = 1`、`start = emptyTape`、一层 `List.replicate 13 Move.right` ⇒ 空间 `14 = 1 + frameWidth 4`，且 `14 ≠ 13`（常数 0，界可达）

## 硬要求
- **第 3 条和第 8 条是验收**。第 3 条必须给具体数（374 / 1000 / 626），不许只写「存在」
- 不许把结论写成假设；`HSpaceInp` 只在签名/def 里当口径，别拿来当证明跳板
- 第 6 条不许加 `Legal` / 无左移前提

## 判据
`lake env lean PvsNP/SavitchHSpaceInput.lean` 与 `lake build PvsNP.SavitchHSpaceInput` 均 EXIT=0；
零 error / 零 warning / 零 `sorry` / 零 `admit` / 无新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 14 行）
反例成了没（首句，带 374/1000/626）｜修正口径定理名与步数界｜紧性那条的数｜commit｜行数｜EXIT｜公理表｜没成的那条卡在哪
