# CARD L6p · 修 V3 良形（`wfV3_iff_exists` 补全 + `b` 收窄）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`TapeV3.lean` 保留原样）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/TapeV3Sound.lean`

## 1. 问题（L6o 审计，待你这线坐实）
`TapeV3` 的 `V3Sym.b (x : ℕ)` **不收窄**，`readBits` 也**不查 `x ≤ 1`**。
于是 k=1 时 `.b 2` 会被 `decodeV3` 接受，却不是任何 `encodeV3` 的像 ⇒
`wfV3_iff_exists`（decode 成功 ⇔ 是某编码）**大概为假**。

## 2. 任务（200–320 行）

### 2.1 先坐实
写一条反例引理（真的证出来，或证明它其实为真 —— 两种结论都要）：
- 若为假：`wfV3_not_iff`：显式给出 `l` 使 `decodeV3 k l = some c` 但 `∀ c', encodeV3 k c' ≠ l`
- 若为真：直接证 `wfV3_iff_exists`，并把「为什么 `.b 2` 不破坏它」写清

### 2.2 再修（在同一文件里，不改原文件）
```lean
def bitOf (x : ℕ) : Option Bool / 或 inductive bit := b0 | b1
def decodeV3S (k : ℕ) (l : List LSym) : Option XCfg   -- 严格版：拒 .b x (x ≥ 2)
```
- 定理：`decodeV3S_encodeV3`、`decodeV3S_iff_exists`（**完整双向**）、`decodeV3S_eq_decodeV3`（在"干净"带子上两者一致）

### 2.3 禁止
不引 new axiom；不用 `native_decide`；不改 `TapeV3.lean`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.TapeV3Sound` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
反例成立与否（这句最重要）、修法、`decodeV3S_iff_exists` 是否双向证完、commit、行数、EXIT、公理表。
