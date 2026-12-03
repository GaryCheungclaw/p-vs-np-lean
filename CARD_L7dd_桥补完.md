# CARD L7dd · 补完 `c6g_eq…c9g_eq`（最后四条桥）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应在 `06c40d7` 或更新）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 20 分钟额度｜改的仍是 `PvsNP/StepV2RunGeneralBridge.lean`（**这是本人上一轮的文件，允许续写**）
- 🔴 改 `.lean` 用整文件 `write`

## 已完成（`7b48c3c`、`06c40d7`，181 行）
- ✅ 三个长度引理：`junk_length`、`seen_length`、`wsLeft_len`
- ✅ 桥 `c2g_eq` / `c3g_eq` / `c4g_eq` / `c5g_eq`
- ✅ 辅助 `seen_nil`
- ⬜ 剩 `c6g_eq` / `c7g_eq` / `c8g_eq` / `c9g_eq`

## 🔴 上一轮踩的坑（照抄，别重踩）
1. **`Qph k p` 是普通 `def`**：手搓 `Cfg` 字面量后 `simp/rw/cfg_ext` 在 implicit transparency 下报 "not type-correct" / "did not find occurrence"
2. **正解**：照抄 `StepFinal2.c2_eq/c3_eq` 的写法：
   `refine cfg_ext rfl ?_ ?_ ?_` + 每个分量 `unfold c*g nextCfg stepV2; dsimp [Mph, Ph.next]; rw [c(k-1)g_eq]; exact (congrArg Cfg.left hRun).trans (simp [...])`
   **不手写结构字面量**
3. **`c5g` 的 RHS 是 `(bits k v).reverse`**（k=1 时 reverse 恒等，模板里看不出来）

## 任务
1. `c6g_eq`：签名**必须加 `(hs : s' < 2^k)`**（不能从 `hv` 用 omega 推）
2. `xs3g_ok`：照 `xs3_ok` 机械搬（sep / 位 / hd 三类）
3. `c7g_eq` / `c8g_eq` / `c9g_eq`：同法（`writeHeadV3_run_cfg` / `writeStateV3_run_cfg` + `wsLeft`）
4. 四条都成后，写 `stepV2_run_general_fully_closed`（不再带 `c*_eq` 前提的版本）

### 硬要求
- **一条一 commit**
- 20 分钟做不完就交已完成的，写明补到哪条
- 不许为了绿而放宽陈述

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2RunGeneralBridge` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
补到第几条（首句）、`fully_closed` 成没成、commit、行数、EXIT、公理表。
