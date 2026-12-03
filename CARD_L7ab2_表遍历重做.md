# CARD L7ab2 · 表遍历机重做（上一版跑了 16 分钟断线，留下重复声明，已隔离）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 **5 分钟一检**：每 5 分钟确认文件仍可编译、无重复声明，再继续
- 🔴 15 分钟硬时限
- 新文件 `PvsNP/ScanTableV3.lean`（换名字，避免跟隔离副本撞）

## 1. 上一版死因（重要）
跑了 16 分钟、写了两遍定义，出现：
`val_le_rejV` / `val_lt_of_div` / `succ_lt_N` / `scanΔ` / `scanδ` / `scanTableV3TMat` **already declared**，
另有 4 处 `unsolved goals`。整份已移到 `archive/20261202_L7ab_broken/`，不进树。
⇒ 本卡纪律：**定义只写一次**；每完成一段立刻 `lake env lean` 单文件验，绿了再往下。

## 2. 范围（这次只做骨架，不做整套语义）
```lean
def scanTableV3 (k m : ℕ) : TM (Fin (…)) (Option V3Sym)
```
- 状态带「已扫项数」（不许 `List`）
- 每项：跳 `5*(k+1)` 格，计数 +1
- 计满 `m` ⇒ reject；中途若被外部置位则 accept

### 2.1 只交这三条
1. `scanTable_step`：单步语义（δ 化简成可判定的 if）
2. `scanTable_ctr_succ`：每扫完一项计数 +1
3. `scanTable_reject_full`：m 项扫完 ⇒ reject，步数 `m*(5*(k+1)+1)`

**比对留孔**，文件头写清「比对由 MatchScanTM 外部完成，本机只做游标」。

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态不许 `List`；不许重复声明

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ScanTableV3` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
三条成没成（逐条）、每项步数、commit、行数、EXIT、公理表。
