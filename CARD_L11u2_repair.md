# CARD L11u2 · 修 `SavitchCounterAudit.lean`（孤儿文件，编译不过）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜写文件前先 `ls`
- 🔴 **本卡唯一允许修改/新建的文件**：`PvsNP/SavitchCounterAudit.lean`（未提交的孤儿文件，无其他线引用）
- 🔴 只 `git add PvsNP/SavitchCounterAudit.lean`，**严禁 git add -A**
- 🔴 **20 分钟**；超时就报告「剩下几条错误」并停下

## 现状（我实测）
`lake env lean` 报 4 处错（至少）：
1. **:75–76** `cField_eq_map` 的 succ 案：`∀ a < w` 的 simp 没收成（`bitAt` 的除法移位方向），且 `:76` 报 `No goals to be solved`（tactic 多写了一条）
2. **:87** `frameC_offset`：`List.drop` 展开没收成（`encVal_length` 用得不对，`drop (1+2W)` 落在 `encVal` 的三段拼接上）
3. **:107 起** `incScan_carry_chain` 的 succ.inl 案没收（`k%2=0` 时进位链要重新组织）
4. 可能还有 `decScan` 相关的错误（`depthDec_not_decrement` / `inc_dec_roundtrip` 依赖它）

## 任务
- 修到 `lake env lean` 与 `lake build` 都 **EXIT=0**、零 error、零 warning
- **优先保结论，可以换证法**：`cField_eq_map` 若 `simp` 硬啃不动，改用 `List.ext` + `List.mem_range` 逐点证；
  `frameC_offset` 可用 `List.drop_append_of_le_length` 或直接 `omega` 分长度；
  进位链用「二进制加一」的标准引理（`Nat.bit0/bit1` 或对 k 归纳）。
- **不许删定理**：现有定理名与结论全部保留；证不动的允许弱化成更窄的实例（如 k<16），但要在文件头注明「弱化」
- **保留发现**：`depthDec_not_decrement`（减法实现与理想减法不等）是本卡最重要的结论，不许删
- 末尾公理表保留；补一条 `#print axioms depthDec_not_decrement`

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- 不改任何其他文件
- commit message 用中文：L11u2 计数器审计修复: cField/frameC_offset/incScan 修通, depthDec 减法与理想不等(保留); 数字56/60; 零sorry零axiom lake env lean+build EXIT=0

## 判据
`lake env lean` + `lake build` 双 EXIT=0；`depthDec_not_decrement` 在；`56 ≠ 60`

## 报告（≤ 8 行）
修通了几处 / 还剩几处（首句）｜有没有弱化｜`depthDec_not_decrement` 结论｜
commit｜行数｜EXIT｜公理表
