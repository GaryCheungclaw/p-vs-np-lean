# CARD L5z · 状态区定长块 `stateBlock`（方案 C 的地基）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit，不许攒着
- 新文件 `PvsNP/StateBlock.lean`

## 1. 背景（`SPEC_MATCH.md` 已定）
- 机器只能比「有限符号」，不能比裸自然数（δ 只看一格）
- 推荐方案 C：所有编号（状态 q、符号 a、表里的 q'/a'/d）与配置区状态，一律存成 **定长 k 位块**
- 已知不一致：`TapeL5g.encode` 状态区是**单个** `st c.st`，而 `Unary.cmpSt_accept_un` 假设是 `un n`（n 个 `st 0`）。本卡把状态区钉成定长块。

## 2. 任务（250–350 行，纯函数）

```lean
def stateBlock (k n : ℕ) : List LSym := (List.range k).map (fun i => st (n / 2^i % 2))
def stateBlockVal (l : List LSym) : Option ℕ   -- 只吃 k 个 st 0/st 1
```
（位序与 `Code.code` 一致：低位在前，**必须**）

### 2.1 定理
- `stateBlock_length`：`= k`，与 n 无关
- `stateBlock_injective`：`n < 2^k → m < 2^k → stateBlock k n = stateBlock k m → n = m`
- `stateBlockVal_block`：`n < 2^k → stateBlockVal (stateBlock k n) = some n`
- `stateBlockVal_some_iff`：值域刻画（畸形输入返回 none）
- **与旧表示的关系**：`stateBlock_k1`：`k = 1` 时 `stateBlock 1 0 = [st 0]`、`stateBlock 1 1 = [st 1]`，说明单个 `st n`（`n ∈ {0,1}`）是 k=1 特例
- **替换引理**：`encodeSt_v3`：用 `stateBlock k c.st` 取代 `[st c.st]` 后的解码互逆（对 `k` 与 `c.st < 2^k` 显式前提）
- 小测：`k=3` 下 0..7 往返（`decide` 全覆盖）

### 2.2 禁止
不造机器；不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.StateBlock` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 20 行）
`stateBlock` 与 `Code.code` 位序是否一致（要证出来）、`encodeSt_v3` 前提形式、commit 列表、行数、EXIT、公理表。
