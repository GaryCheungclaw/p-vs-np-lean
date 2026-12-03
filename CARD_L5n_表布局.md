# CARD L5n · 转移表的带布局（`encodeTable` 往返互逆）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3` 确认真实 HEAD
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件 `PvsNP/TableLayout.lean`

## 1. 依赖
`TapeL5g.lean`（`LSym`）、`SimStep.lean` 或 `TableLookup.lean`（`TableEntry` 五元组真类型）、`SimStepExact.lean`（`encTM`）

## 2. 任务（250–400 行，纯函数）
把整张转移表放到带子上，并用独立记号标边界，避免与配置布局冲突。

### 2.1 定义
```lean
inductive TSym | e (q : ℕ) (a : ℕ) (q' : ℕ) (a' : ℕ) (d : ℕ) | sep | endT
def encodeTable (T : List TableEntry) : List TSym
def decodeTable (l : List TSym) : Option (List TableEntry)
```
要求：`sep` 只出现在表项之间，`endT` 收尾；空表也要能唯一解码。

### 2.2 定理
- `decodeTable_encode`：`decodeTable (encodeTable T) = some T`
- `encodeTable_injective`
- `encodeTable_length`：长度公式（每个表项占几格，写清）
- 边界：空表、单表项、含 `d = 0/1/2` 三种方向、`q = 0` / `a = 0` 的极端（`decide` 小测）
- `encodeTable_nodup`（可选）：`T` 无重复键 ⇒ `encodeTable T` 的键段无重复（若太绕可略，报告里说明）

### 2.3 禁止
不造机器；不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.TableLayout` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
（⚠️ 若 `TableLayout.lean` 已被占用，改用 `TableL5n.lean` 并在报告里说明）

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
`TSym` 形状、编码顺序、长度公式、空表处理、commit、行数、EXIT、公理表。
