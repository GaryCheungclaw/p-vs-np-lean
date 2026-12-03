# CARD L6u · V3 上的读头值机 `readHeadV3TM`

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/ReadHeadV3TM.lean`

## 1. 背景（L6o 审计结论）
`TapeV3` 布局：`start · 左带格… · hd · 头值格(cell k c.head) · 右带格… · endCfg · 状态格 · endSt`
`hd` 是**无载荷位置标记**；头值在紧跟的 k 位格 `cell k c.head` 里，逐格可读。
⇒ V3 解决了 V2 读不到头值的问题。本卡把读头值机器做出来。

## 2. 任务（250–350 行）

```lean
def readHeadV3TM (k : ℕ) : TM (Fin (2^k + 3)) (Option V3Sym)
```
- 相位 1：右扫到 `hd`（`0` = 扫描）
- 相位 2：跳过 `hd` 右边可能的 `sep`（按 V3 实际格结构定），逐位读 `cell k c.head` 的 k 位
- 位序按 V3 实际存储：**先 grep 确认**（`cell k n` 里是 `stateBlock` 还是 `stateBlockR`），报告里写明，不许猜
- 读满 k 位 ⇒ accept，状态值 = 头符号编号；遇 `endCfg`/空白/坏位 ⇒ reject
- 带子一字不改

### 2.1 定理
1. `readHeadV3_find`：扫描 `d` 步到 `hd`
2. `readHeadV3_run`：总步数与值（给精确步数）
3. `readHeadV3_tape_eq`
4. `readHeadV3_reject`（坏位 / 撞 `endCfg`）
5. `readHeadV3_wf`
6. `decide` 小测：k=2, head=3

### 2.2 禁止
不引 new axiom；不用 `native_decide`；状态不许塞 List

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadHeadV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
V3 头值格真实位序（必须答）、状态类型、步数、commit、行数、EXIT、公理表。
