# CARD L7b · 表的带面布局定稿 `TableOnTape`（纯函数，消歧义）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/TableOnTape.lean`

## 1. 背景（L6y 定案，`e183a1d`）
- 表**语法**宽度 `5k+1`（`TableV3.encodeEntry3`：前置 1 枚 `sep` + 五块连排，块间无记号）
- 带**面**宽度 `5(k+1)`（`TapeV3.cell` 每格自带尾 `sep`）
- 两者差 4，不是错，是取景不同。但**带子上到底长什么样，现在没有唯一定义** ⇒ 必须定死。

## 2. 任务（180–260 行，纯函数）

```lean
def entCell (k : ℕ) (e : TableEntry) : List V3Sym   -- 一格的带面形态
def entTape (k : ℕ) (e : TableEntry) : List V3Sym   -- 一项在带上的样子 = 5 格连排
def tableTape (k : ℕ) (T : List TableEntry) : List V3Sym
```
（若 `TableEntry` 的真实名字不同，按源码取；报告里写清实际类型名）

### 2.1 定理
1. `entTape_length`：`= 5*(k+1)`
2. `tableTape_length`：`= |T| * 5*(k+1)`
3. `entTape_inj`：项 → 带面串 单射
4. `tableTape_inj`：表 → 带面串 单射
5. `cell_decomp`：`entTape` 逐格拆得出 5 个 `cell k _`，且顺序与 `TableV3` 的字段顺序一致
6. **与 `skipN` 对齐**：`skipN_eq_entTape_length`（`SkipEntryTM.skipN k = (entTape k e).length`）
7. `decide` 小测：k=1 一项 = 10 格，k=2 一项 = 15 格

### 2.2 禁止
不引新 axiom；不用 `native_decide`；不改任何已有文件

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.TableOnTape` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
`TableEntry` 真实类型名、宽度公式、与 `skipN` 对齐是否成立、commit、行数、EXIT、公理表。
