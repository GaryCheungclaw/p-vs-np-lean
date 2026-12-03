# CARD L6m · 状态块位序统一（`stateBlockR`，解决 L6h 卡点）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/StateBlockR.lean`

## 1. 背景（L6h 实测卡点）
`ReadStateTM` 用 Horner 正向读（`q ← 2q + b`）时要求块**高位在前**，
但 `StateBlock.stateBlock` 是**低位在前**。结果 `readState_run` 只能吃「反转过的块」。
两条路：让读机倒着读（多一个相位、状态变 `2^k+3`），或**统一块位序**。
本卡走第二条：定义高位在前的版本，并证明两者只差一次 `reverse`。

## 2. 任务（150–250 行，纯函数）

```lean
def stateBlockR (k n : ℕ) : List LSym := (stateBlock k n).reverse
def stateBlockRVal (l : List LSym) : Option ℕ
```
### 2.1 定理
1. `stateBlockR_length`：`= k`
2. `stateBlockR_eq_reverse`：`stateBlockR k n = (stateBlock k n).reverse`（rfl 级）
3. `stateBlockR_injective`：界内单射
4. `stateBlockR_val`：`n < 2^k → stateBlockRVal (stateBlockR k n) = some n`
5. `stateBlockR_val_iff`：值域刻画
6. **与 L6h 对齐**：`readState_block_align`：说明 `ReadStateTM.readState_run` 的带子前提里那块就是 `stateBlockR k n`
   （若无法直接引用 L6h 的内部表述，就写成「`(stateBlock k n).reverse`」，并注明等价）
7. 小测：k=3, n=5 ⇒ `[st 1, st 0, st 1].reverse = [st 1, st 0, st 1]`（回文，换个 n 再测一个非回文）

### 2.2 禁止
不造 TM；不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.StateBlockR` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 12 行）
位序结论、与 L6h 的对接方式、commit、行数、EXIT、公理表。
