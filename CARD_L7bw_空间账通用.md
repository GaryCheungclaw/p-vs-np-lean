# CARD L7bw · 通用 k 第一刀：空间账 `SpaceLedgerV3`（审计里的「易」档）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`SpaceLedgerV3.lean` 只 import）｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/SpaceLedgerGeneral.lean`

## 依据（`AUDIT_K_GENERAL.md`，`9a224c4`）
审计结论：`SpaceLedgerV3` 两条属「易」档 —— 签名已通用，只差拼装；
三条 k=1 记账引理属「中」档（设计如此，不用修）。
审计建议顺序：**SpaceLedgerV3 → 原语组 → 扫描组 → 读机组 → WriteEntryFull → 最后才碰 StepFinal 系谱**。

## 任务（100–180 行）
1. 读 `SpaceLedgerV3.lean`，把 `tapeLen` 那两条**推广成显式 `∀ k m n`**（若审计判断正确，这一步应该很便宜）
2. 证 `tapeLen` 的**下界也紧**：`tapeLen k m n ≥ 所需的实际格数`（若现在的 C=10 只是上界，补一条下界或说明为何不需要）
3. 给一条**通用 k 的空间账主定理**：`stepV2_space`（模拟一步要多少格，k 通用）
4. 若发现审计的「易」判断错了，**明说错在哪**

### 硬要求
- 先读文件，确认 k 是否真的已经自由；**如果已经是通用的，就只补第 2、3 条，别重证**
- 第 3 条的量级对不上就报数，不要凑

## 判据
单文件 `lake env lean` + `lake build PvsNP.SpaceLedgerGeneral` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
审计「易」判断对不对（首句）、推广成没成、空间公式、commit、行数、EXIT、公理表。
