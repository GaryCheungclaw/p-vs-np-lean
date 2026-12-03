# CARD L13n · `w` 字段的空间修补：不进帧，放 `scratch`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchScratchW.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchScratchW.lean`｜**20 分钟**
- 背景：L13l 把 `w` 字段塞进帧，空间账从 `(k+1)·3W` 涨到 `(k+1)·4W`，**预算撑不住**
  （`n=4,k=3`：64 > 52）。本卡给替代方案：`w` 不进帧、住 `scratch`（每层一份草稿带，深度优先天然复用），
  这样帧大小不变，空间账回到 `(k+1)·3W`，并把这个方案的**代价**写清。

## 只读这几个
- `PvsNP/SavitchWField.lean`（`wField` / `frameW` / `frameW_offset` / 空间账结论）
- `PvsNP/SavitchSpecSpace.lean`（`specSpace_le_budget`）
- `PvsNP/SavitchBandVerdict.lean`（`scratch` 的角色：草稿带，不进帧）

## 任务（100–140 行）

1. **方案**：
   ```lean
   def scratchW (w k : ℕ) : List Alph := (wField w k).map symOf
   def readScratchW (s : List Alph) (w : ℕ) : Option ℕ
   ```
2. **读写（验收 1、2）**：`readScratchW_read`、`scratchW_len`（都照 L13l 的形状，换了载体）。
3. **空间账（验收 3、4）**：
   ```lean
   theorem frame_unchanged : 帧长度不因 w 变（用 L13d 的 frame 公式 + 新增命题陈述）
   theorem space_ok_again (n k) (hk : k + 1 ≤ W n) : (k + 1) * (3 * W n) ≤ spaceBudget n
   ```
   第二条直接由 `specSpace_le_budget` 得到（`exact`），**不重证**。
4. **代价（验收 5）**：写清「`scratch` 必须随层保存 → 每层一份 `W n` 位，但它本来就在每层草稿里」
   —— 并给**必须成立的不变量**陈述（如「进圈体时 `scratch` 前 `W n` 位就是 w」），
   **只陈述不证**（这条属于后面 δ 级的工作），明确标注「未证，是下一步」。
5. **数字**：`#eval`：`(scratchW 4 5).length = 4`、`readScratchW … = some 5`；
   证 `(4:ℕ) ≠ 5`、`(64:ℕ) ≠ 52`（旧方案确实超预算）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchWField` + `PvsNP.SavitchSpecSpace`（+ 需要时 `SavitchBandVerdict`）
- 不改任何已有文件
- 编译一过立刻 commit
- **不变量那条必须写成注释或 `Prop` 陈述，不许写成定理假装证了**

## 判据
两条命令 EXIT=0；读写两定理；`space_ok_again` 由 `exact` 得到；`64 ≠ 52`

## 报告（≤ 9 行）
替代方案成没成（首句）｜空间账回到多少｜不变量怎么陈述｜数字｜
commit｜行数｜EXIT｜公理表
