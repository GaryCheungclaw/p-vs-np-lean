# CARD L7n · V3 右挪头机 `shiftRightV3TM`（照左移的逐格互换技巧）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/ShiftRightV3TM.lean`

## 1. 现成技巧（`7e037c5`，`ShiftLeftV3TM.lean`）
左移机证明了：**不用缓冲整格**。左移 = 反复「`hd` 与左邻一格相邻换位」，
每次只把漏出来的一枚符号装进状态（3 类编码 `z/o/s`），10 个状态、与 k 无关，`|pre|+4k+8` 步。
右移完全对称，照抄这套做法即可。

## 2. 任务（400–600 行）

```lean
def shiftRightV3TM (k : ℕ) : TM St (Option V3Sym)
```
- 起点：读头在 `hd` 上
- 右移成功：`hd` 与右邻整格互换，长度不变，结果对齐纯函数 `shiftRightV3`
- 右邻是 `endCfg`（无右格）⇒ reject，带面逐字不变
- 头注写清步数公式与状态数

### 2.1 定理
1. `shiftRightV3TM_run`：步数精确 + 带面 = `emb (encodeV3 k ⟨A, x, h::R, s⟩)` 的右移形态（对齐 `TapeV3.shiftRightV3_encode`）
2. `shiftRightV3TM_cells_eq`
3. `shiftRightV3TM_reject`（右侧到头）
4. `shiftRightV3TM_wf`
5. `decide` 小测：k=1 端到端 + 直接比对 `shiftRightV3` 结果

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改 `ShiftLeftV3TM.lean` / `TapeV3.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ShiftRightV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
步数公式、状态数、是否对齐纯函数、commit、行数、EXIT、公理表。
