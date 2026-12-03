# CARD L5p · 整机带布局（表区 + 配置区同一带）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件 `PvsNP/MachineLayout.lean`

## 1. 依赖
`TapeL5g.lean`（`LSym`、`encode`、`decode`、`decode_encode`）、`TableLayout.lean`（`TSym`、`encodeTable`、`decodeTable`、`decodeTable_encode`、`encodeTable_length`）

## 2. 任务（250–400 行，纯函数）
把表区和配置区放到同一条带子上，并保证两边记号不串。

### 2.1 定义
选一个统一的符号类型（例如 `USym | t (TSym) | c (LSym) | edge`），定义：
```lean
def encodeUniv (T : List TableEntry) (c : XCfg) : List USym
def decodeUniv (l : List USym) : Option (List TableEntry × XCfg)
```
顺序要求写死在文件头（建议 `edge · 表区 · edge · 配置区` 或表在前配置在后，你定）。

### 2.2 定理
- `decodeUniv_encodeUniv`：`decodeUniv (encodeUniv T c) = some (T, c)`
- `encodeUniv_injective`
- `encodeUniv_length`：长度公式（用 `encodeTable_length` 和 L5g 的 `encode_length` 拼）
- 记号分离：`t`/`c`/`edge` 互不相等（`DecidableEq` + 具体引理）
- 边界：空表 + 空带配置的极端小测（`decide`）

### 2.3 禁止
不造机器；不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.MachineLayout` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
`USym` 形状、编码顺序、长度公式、commit、行数、EXIT、公理表。
