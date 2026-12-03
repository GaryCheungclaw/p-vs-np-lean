# CARD L7be · 封口机（读机出口带面 → 写机入口带面）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/SealTape.lean`

## 上一线的结论（`023090b`，直接吃）
- 状态桥**部分通**：`handoffMap k` 把 `QF k` 送到写机起始态，`rfl`；出口三槽 `(q',a',d)` 可逐字读，但**不能留在状态里，必须随带面走**
- 带面桥**否定式成立**：`read_exit_flat`（`sep` 分隔的 `blk` 串，头压 `sep`）vs `write_entry_flat`（`start` 起头）；`no_tape_handoff` 证两侧读头必不同 ⇒ `seqTM` 不成立
- **缺一台「封口机」**：读头 `sep→start`、前补 `start`、`sep` 链改写成 `cells`、尾补 `hd·cell k s·endCfg·endSt`

## 任务（200–300 行）
造这台封口机 `sealTM`（能走 t 步、带面两端都要动，所以可能要来回扫）：

### 分两段做，每段一 commit
1. **段 A：头部**（读头 `sep` → 改写成 `start`，左侧补/搬一格）
   - 定理：`sealHead_run`，步数常数
2. **段 B：尾部**（补 `hd·cell k s·endCfg·endSt`）
   - 定理：`sealTail_run`
3. （够时间）`seal_run`：整条，出口 = `write_entry_flat` 逐字

### 硬要求
- **别试图一次做完**，两端分别证
- 如果发现封口机根本不需要（比如可以改成让读机直接产出写机格式），**明说**，这比硬做更值钱
- 做不完交段 A + 缺口

## 判据
单文件 `lake env lean` + `lake build PvsNP.SealTape` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
段 A 成没成（首句）、段 B 成没成、要不要封口机、commit、行数、EXIT、公理表。
