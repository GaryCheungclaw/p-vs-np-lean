# CARD L6y · 表宽定案（`5k+1` vs `5(k+1)` 差 4 格，必须定死）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/EntryWidth.lean`

## 1. 冲突（L6x 设计审计发现）
- `TapeV3`/`TableV3`：`encodeEntry3_length = 5k + 1`
- `SkipEntryTM`：`skipN k = 5*(k+1) = 5k + 5`
- **差 4 格**。接链必错位。

可能的解释（要你查证，不许猜）：
- `5k+1` 里没算 `sep`？还是算了分隔符但块本身是 k 位不含 sep？
- `cell k n = blk ++ [sep]` 宽 `k+1`，五项应是 `5(k+1)`，那 `5k+1` 就少了 4 个 sep
- 或者 `TableV3` 的分隔符只在项首一枚（`sep` + `stateBlock k _` 只有 k 位），项宽 = `1 + 5k`

## 2. 任务（150–250 行）

1. **查证**：从源码读出两项定义，写出事实结论（哪个对、哪个错、错在哪）
2. `entryWidth_eq`：把正确宽度证成定理（形如 `(encodeEntry3 k e).length = 1 + 5*k` 或 `= 5*(k+1)`，按真实情况）
3. `skipN_correct`：正确跳项步数引理
4. `width_mismatch`：**若是真错**，显式证明 `5k+1 ≠ 5(k+1)` 的实例（如 k=1 时 6 vs 10），并说明 `SkipEntryTM` 用在 `TableV3` 表上会越界/漏格
5. 给出修正建议：改跳项机参数还是改表编码（只写建议，不改文件）
6. `decide` 小测：k=1 时实际项宽

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改任何已有文件

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.EntryWidth` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 15 行）
**首句：到底哪个宽度是对的**、差在哪、修哪边、commit、行数、EXIT、公理表。
