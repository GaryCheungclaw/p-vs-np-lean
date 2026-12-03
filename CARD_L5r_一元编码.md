# CARD L5r · 一元数值编码 `un`（让 `cmpSt` 能比数字）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件 `PvsNP/Unary.lean`

## 1. 依赖
`TapeL5g.lean`（`LSym`、`st n`）、`CmpStateTM.lean`（`cmpSt`、`cmpSt_accept`、`cmpSt_reject`）

## 2. 任务（250–400 行）
表项里的 `q / a / q' / a'` 都是自然数。`cmpSt` 只能比 `List LSym`，所以先把数字变成可比的串。

### 2.1 定义
```lean
def un (n : ℕ) : List LSym := List.replicate n (st 0)
def unTag (n : ℕ) : List LSym := List.replicate n (st 1)   -- 或你自己的标记方案
```
（用哪种写清；要求：不同 `n` 得到不同长度，且不与已有记号冲突）

### 2.2 定理
- `un_injective`：`un m = un n → m = n`
- `un_length`：`(un n).length = n`
- `un_ne_nil_iff`：`un n = [] ↔ n = 0`
- **桥接**：`cmpSt_accept_un` / `cmpSt_reject_un`
  —— 把 `cmpSt (un n)` 的行为对到「状态区是不是正好 n 个」，前提形式照 `cmpSt_accept` 抄
- `un_inj_on_codes`（可选）：两个字段连排时不会歧义（例如 `un a ++ un b` 与 `un a' ++ un b'` 相等 ⇒ 对应相等；若定长方案更简单就说明并采用定长）

### 2.3 禁止
不造新机器；不引新 axiom；不用 `native_decide`（小测 `decide`）

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.Unary` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
选的编码方案（一元 vs 定长）、歧义怎么处理、桥接定理名、commit、行数、EXIT、公理表。
