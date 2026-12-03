# CARD L7z · 补三块桥（`writeHeadV3` 的 zipper 形态 + 四台原语的「不提前停」）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 分段提交：每块桥证完就 commit
- 新文件 `PvsNP/StepBridges.lean`

## 1. 缺口原文（`2fa2ed5` L7x）
九段全串完但八段带假设，卡在：
1. **4 台读写原语**（`readHeadV3` / `readStateV3` / `writeHeadV3` / `writeStateV3`）的 `hne`：
   「前 m 步不提前 accept/reject」全段不变量 —— 现有 `run` 定理只给**终点**形态
2. **`writeHeadV3_run` 只给 state + 扁平带面，没有 zipper 三件套**（`left` / `head` / `right`），
   所以 `writeH → rew4` 的桥②落不了地
3. 终局带面接 `encodeV3 1 ⟨L,v,R,s'⟩` 需要 1 和 2 同时到位

## 2. 任务（250–350 行）
**只做桥，不碰 `stepV2`。**
1. 给上面四台各补一条 `*_run_cfg`：结论写成 zipper 三件套（`left`、`head`、`right` 显式列出），
   而不是只给扁平带面。`writeHeadV3` 优先。
2. 给四台各补 `*_not_accept_before` / `*_not_reject_before`（按 `hne` 需要的那一种），
   形式：`∀ j < m, (run j c).state ≠ accept`
3. 每块桥单独 `decide` 小测

### 2.1 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改 `StepTMV2.lean` / `StepTMV2Run.lean`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.StepBridges` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
哪几块桥成了（逐条列）、还缺哪些、`writeHeadV3_run_cfg` 的三件套长什么样、commit、行数、EXIT、公理表。
