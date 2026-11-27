# G5g（g5g_261127）：单带一元乘法 `mulTM`（解释器查表要算 `q*m+g`）

## 交付（新文件 `PvsNP/ArithTM.lean`，零 sorry，公理只 propext/Classical.choice/Quot.sound）

1. **计数器计数** `nHw l`（带子里 `hw` 格数）+ `nHw_append` / `nHw_cons_z` / `nHw_rep_hw`，
   以及 `nHw_blocks`：输出形态 `blocks tbl` 的 `hw` 数 = `tbl.sum`。
2. **单段拷贝机** `copyTM b`（= `tabTM 1`）：输入 `o^b z`，`copySteps b = b + 1` 步，
   左带变成 `hz :: (hw^b ++ L)`，读头停在 `rest` 首格 → `copyTM_spec`。
   （转移复用 `HeadTM4.scanGenAll`：`μ = hw`、`σ = hz`、`j = b` 含空段。）
3. **乘法机** `mulTM a`（= `tabTM a`）：外层就是 `a` 次单段拷贝（输入 `a` 段 `o^b z`）。
   `mulSteps a b = tabSteps (replicate a b) = a * (b + 1)`（`mulSteps_eq`），
   主定理 `mulTM_spec (a b) (rest)`：`mulSteps a b` 步后停在状态 `0`、
   左带 `pile (replicate a b) []`、读头在 `rest` 首格。
4. **乘法结果**：`mulCount (a b)`：停机左带反过来读，`hw` 格数 = `a * b`；
   `mulTM_tape_count`：整条停机带子上 `hw` 格数 = `a * b`（正是查表要的那个值）。
5. **解码** `mulTM_decodes`：停机带子读 `a` 段回来正好是 `replicate a b`（尾部 `rest` 原样）。
6. **边界**：`mulSteps_zero_left` / `mulSteps_zero_right`、`mulTM_zero_left` /
   `mulTM_zero_right`、`mulCount_zero_left` / `mulCount_zero_right`。

## 口径（必须说清，不是缺陷）

`tabTM` 是**消耗式**读段机（段里的 `o` 改写成 `hw` 写到左侧输出区），所以「`a` 次拷贝」
的输入就是 **`a` 段 `o^b z`**（一元乘法的一元输入：`a` 个高 `b` 的列）。产物是
`(hw^b z)^a` 而不是扁平的一条 `hw^(a*b)`；但**计数器格总数严格 = `a * b`**（`mulTM_tape_count`），
查表口径拿到的就是 `a * b`。要做到「原块保留 + 扁平输出」需要再加搬移/压缩相位，
本文件不做（本轮 15 轮预算内的取舍）。

## 工具/预算
- 4 轮读文件 + 1 轮写 + 3 轮修编译（`lake env lean` 单跑，只看前几条 error）。
- 既有文件只追加：`PvsNP.lean` 加 `import PvsNP.ArithTM`、`Audit.lean` 加 18 条 `#print axioms`。
