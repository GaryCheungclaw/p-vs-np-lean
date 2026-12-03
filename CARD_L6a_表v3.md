# CARD L6a · 表区 v3（五字段改定长 k 位块）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`TableLayout.lean` 保留原样）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit
- 新文件 `PvsNP/TableV3.lean`

## 1. 背景
`SPEC_MATCH.md` 定了方案 C：编号一律存定长 k 位块。
`StateBlock.lean`（已机检）给了 `stateBlock k n`、`stateBlockVal`、`stateBlock_length`、`stateBlock_injective`、`stateBlockVal_block`。
现在把**表项**也改过来。

## 2. 任务（300–400 行，纯函数）

```lean
inductive T3Sym | sep | endT | blk (List LSym)   -- 或你更扁平的设计，写清
def encodeTable3 (k : ℕ) (T : List TableEntry) : List LSym
def decodeTable3 (k : ℕ) (l : List LSym) : Option (List TableEntry)
```
- 每项：`sep` + 五个 `stateBlock k _` 连排（不加内部记号，靠定长切分）
- 表尾 `endT`
- 前提：`∀ e ∈ T, e.1 < 2^k ∧ e.2.1 < 2^k ∧ …`（五个字段都界内），写成显式假设

### 2.1 定理
- `decodeTable3_encodeTable3`：往返（带界前提）
- `encodeTable3_injective`：定 k 下单射
- `encodeTable3_length`：`|T| * (5k + 1) + 1`（自己核对，写清）
- `encodeTable3_field_split`：定长 ⇒ 五个字段可唯一切分（这是机器能读的前提）
- 与旧版关系：`encodeTable3_k1`（k=1 时字段只有 0/1，与 `TableLayout.encodeTable` 的差别在哪，写清）
- 小测：空表、单表项、两项、k=2 全字段 0..3（`decide`）

### 2.2 禁止
不造机器；不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.TableV3` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 20 行）
编码形状、长度公式核对结果、`field_split` 怎么证、与旧版的关系、commit、行数、EXIT、公理表。
