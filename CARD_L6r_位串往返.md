# CARD L6r · 收口 `decodeV3S_iff_exists`（位串往返 + `readCells` 结构逆）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`TapeV3.lean`、`TapeV3Sound.lean` 都不动）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/BitsRoundTrip.lean`

## 1. 上一轮留下的缺口（原文照抄）
`decodeV3S_iff_exists` 只证了正向（encode→decode）。
逆向（decode 成功 → 存在 c' 使 encode c' = l）需要：
1. `bits k (bitsVal cur) = cur`（位串往返）
2. `readCells` 的结构逆

建议先做 `codeR_codeVal_map` / `bits_bitsVal`（约 30 行，机械但要 omega 处理 `(X*2+d)/2`）。

## 2. 任务（200–300 行，只做这三块，按顺序）

### 2.1 位串往返
- `bits_bitsVal`：合法位表（长度 k、每位 `≤ 1`、`< 2^k`）⇒ `bits k (bitsVal …) = 原表`
- 需要的算术引理：`codeR_codeVal_map`（低位/高位序对应关系），omega 处理除法

### 2.2 `readCells` 结构逆
- `readCells_cells`：块宽 k+1、内容 `cell k n` ⇒ 读出 `(n, 余下)`，且 `cell k n ++ 余下` 逐字相等
- 前提要把「格内有 `sep` 且前面恰好 k 位」写清

### 2.3 双向收口
- `decodeV3S_iff_exists`：`decodeV3S k l = some c ↔ ∃ l', encodeV3 k l' = l`（或按源码里 decode 的实际形状调整右侧）
- 若发现命题形状与源码不符，**先报告**，不要硬凑

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改 `TapeV3*.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.BitsRoundTrip` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 15 行）
三块各自完成与否、`decodeV3S_iff_exists` 是否真双向、commit、行数、EXIT、公理表。
