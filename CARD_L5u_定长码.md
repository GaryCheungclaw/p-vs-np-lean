# CARD L5u · 定长二进制码 `code`（配合 `writeSt` 的定宽语义）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（**特别是 `WriteStateTM.lean`，那是别人未收口的文件，别碰**）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 新文件 `PvsNP/Code.lean`

## 1. 依赖
`TapeL5g.lean`（`LSym`、`data n`）、`Unary.lean`（对照参考）

## 2. 任务（250–350 行）

`Unary.lean` 是变长（n 个记号），但 `WriteStateTM` 用的是**定宽**覆盖语义。
本卡补定长码：宽度 `k` 固定，每个数字占正好 `k` 格。

### 2.1 定义
```lean
def code (k n : ℕ) : List LSym := (List.range k).map (fun i => data (n / 2^i % 2))
def codeVal (l : List LSym) : ℕ := …   -- 反向聚合，遇到非 data 怎么办写清
```

### 2.2 定理
- `code_length`：`(code k n).length = k`
- `code_injective`：`n < 2^k → m < 2^k → code k n = code k m → n = m`
- `codeVal_code`：`n < 2^k → codeVal (code k n) = n`
- `code_succ_overflow`（可选）：溢出时的行为
- **定宽拼接**：`code_app_inj`：`code k a ++ code k b = code k a' ++ code k b' → a = a' ∧ b = b'`（宽度定长，直接由 `List.length` 切分）
- 小测：`k=3` 时 0..7 全部往返（`decide` 全覆盖，不用 `native_decide`）

### 2.3 禁止
不造机器；不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.Code` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
`code` 位序（低位在前还是高位在前）、`codeVal` 对畸形输入的行为、`code_app_inj` 怎么证、commit、行数、EXIT、公理表。
