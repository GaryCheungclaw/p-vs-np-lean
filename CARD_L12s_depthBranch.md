# CARD L12s · `realTM16` 立项：加两相（判零 / 分叉）的 δ 扩展

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDepthBranch.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDepthBranch.lean`｜**22 分钟**
- 背景：L12p 证了 `scanIsZero`（帧 c 段全零 ⟺ k=0），状态账预估 108 → 116。
  本卡把新机器 `realTM16` **定义出来**：在 `realTM15p` 的 δ 上加两相 `depthTst`（判零扫描）与
  `depthBr`（分叉：k=0 → base，k>0 → pushRd），只加边、不改旧边。

## 只读这几个
- `PvsNP/SavitchPopAlignFix.lean`（`realTM15p` 的 δ 形状、相号约定）
- `PvsNP/SavitchDepthZero.lean`（`scanIsZero` 的签名，供 docstring 引用）
- `PvsNP/SavitchEnc13b.lean`（状态字编码，确认相号 = 4×相位 + carryIdx）

## 任务（110–160 行）

1. **新相号**：`depthTst = 108`、`depthBr = 112`（接着 108 往后排；4 的倍数）；
   状态数 `def nStates16 : ℕ := 116`。
2. **δ 扩展（验收 1）**：
   ```lean
   def delta16 (s : Fin 116) (g : Alph) : Fin 116 × Dir × Alph :=
     if h : s.val < 108 then -- 复用旧 δ（cast）
       …
     else -- 两条新边的表
       …
   theorem delta16_extends_old (s : Fin 108) (g : Alph) :
       (delta16 ⟨s.val, by omega⟩ g).1.val = (delta15p s g).1.val
   ```
   （旧 δ 用 `Fin.castLE` 搬进 116。**旧相行为必须逐字不变**，这是本卡主验收。）
3. **新边（验收 2）**：给 2–3 条具体边并 `decide` 验：
   - `descend` 出口 → `depthTst`（进判零）
   - `depthTst` 读到 `z0` → 继续扫；读到 `z1` → `depthBr`（有非零位）
   - `depthBr` 的 k=0 出口 → `base`（这条只在 spec 层，`decide` 一个小例子）
4. **数字（必须有 `≠`）**：`#eval`：`nStates16 = 116`、`depthTst = 108`、`depthBr = 112`；
   证 `(116:ℕ) ≠ 108`、`(112:ℕ) ≠ 108`；`delta16_extends_old` 至少 `rfl`/`decide` 抽样 3 个旧状态。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchPopAlignFix` + `PvsNP.SavitchDepthZero`
- **不改任何已有文件**（`realTM15p` 原封不动，新机是新定义）；
- 文件头写清：`realTM16` 是**候选机**，`depthBr` 的 k 判据还未接 `scanIsZero` 的全称版到 δ 层，
  本卡只证明「旧边不变 + 新边存在」

## 判据
两条命令 EXIT=0；`delta16_extends_old` 真证；三条新边 `decide` 过；`116 ≠ 108`

## 报告（≤ 9 行）
新机定义成没成（首句）｜旧边不变证法｜三条新边｜数字｜
commit｜行数｜EXIT｜公理表｜哪步还没接上
