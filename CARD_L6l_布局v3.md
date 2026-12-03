# CARD L6l · 布局 v3（`hd`/`d` 的载荷改成 k 位块）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`TapeV2.lean` 保留）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit
- 新文件 `PvsNP/TapeV3.lean`

## 1. 为什么必须做（L6i 实测结论）
`TapeV2` 里 `V2Sym.hd (n : ℕ)`、`d (n : ℕ)` 的载荷是**裸 ℕ 编号**。
δ 一次只看一格，机器**读不到也写不进**这个数 ⇒ V2 布局上的机器只能「找到」它，不能「处理」它。
唯一出路：载荷本身摊成 k 位块（`StateBlock` 已经证明块与数字互逆、位序与 `Code.code` 一致）。

## 2. 任务（350–500 行，纯函数）

```lean
inductive V3Sym | blk (List LSym) | hdBlk (List LSym) | start | endCfg | endSt
-- 你也可用扁平设计（blk 摊平成多格 + 长度由 k 决定），二选一，文件头写明理由
def encodeV3 (k : ℕ) (c : XCfg) : List LSym
def decodeV3 (k : ℕ) (l : List LSym) : Option XCfg
```
- `d n` → `stateBlock k n`；`hd n` → 一个标记 + `stateBlock k n`（或 `blk` 加标志位）
- 前提：`∀ 载荷 n, n < 2^k`（写显式假设）

### 2.1 定理
1. `decodeV3_encodeV3`：往返（带界前提）
2. `encodeV3_injective`
3. `encodeV3_length`：长度公式（用 `stateBlock_length`）
4. `wfV3_encode` / `wfV3_iff_exists`：良形判定（照 `LayoutInv` 写法）
5. **移位语义**：`shiftLeftV3` / `shiftRightV3` 在块表示下的同格改写，证明：
   - 结果 = 头移位后配置的编码
   - **长度不变**（块等宽，互换不改变总长）
6. 小测：k=2 时小带子往返 + 移位一例（`decide`）

### 2.2 禁止
不造 TM；不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.TapeV3` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 18 行）
符号设计选择与理由、长度公式、移位在块宽相等时为什么不需要搬带子、commit、行数、EXIT、公理表。
