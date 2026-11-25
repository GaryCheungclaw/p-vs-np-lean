# T1 · 表在带子上的布局定义（2026-11-25 19:0x）

目标：把 `CodeCodec.codeBits` 写在带子上的那段编码，定义成「解释器可以直接查的一张表」，
并把「带上确实摆着这张表」写成一个可归纳的不变式。T1 只做定义和长度账，不造机器。

## 1. 现状

`codeBits s z S`（`PvsNP/CodeCodec.lean`）已经是**自定界一元十二段 + 表段**：

```
|S| 0  len z 0  z  k 0  m 0  d 0  start 0  accept 0  reject 0  blank 0  inpF 0  inpT 0  encNats(tableFlat s)
```

- 每段是 `1^n 0`（`CodeBits.unary`），所以**扫到第一个 0 就知道这段多长**，不需要数总数。
- `tableFlat s` 是 `k·m` 项，每项三段 `(q', g', dirCode)`，行主序。
- 已有：`codeBits_inj`、`codeOracle_codeBits`、`unary_inj_cons`、`idx_lt/div/mod`。

## 2. `stepData` 要什么

`PvsNP/SpaceSim.lean:67`：

```lean
abbrev TMData (k m : ℕ) := Fin k × Fin k × Fin k × Option Γ × Γ × (Fin k → Γ → Fin k × Γ × Dir)
```

`UnivKernel.stepData d c` 只用 `d.2.2.2.2.2 c.state c.head`（转移函数）与 `d.2.2.2.1`（blank）。
所以解释器真正需要的只有两件：**当前状态号**、**当前格内容**，然后查一次表。

## 3. 带子上的三种区域

摆好之后带子（从左到右）固定分成三段，中间用 `0` 隔开：

| 区域 | 内容 | 用途 |
|---|---|---|
| A 头部 | 12 段一元元数据（含 `|S|`、`k`、`m`、`d`、起点/接受/拒绝态） | 一次性读，决定表的大小 |
| B 表 | `k·m` 项 × 3 段一元 | 查表时线性扫描 |
| C 工作区 | 原输入 `x` + 模拟用的计数器 | 与表用 `0` 隔开，读写头在 C 里跑 |

**不变式 `TableOnTape d l`**：`l` 以 A 段开头、紧跟 B 段、B 段后是 `0`，且 A 段解出来的
`(k, m, d, 起止态)` 与 `d` 一致，B 段解出来的 `k·m` 项与 `d` 的转移表逐项一致。

## 4. T1 交付物（本文件配套代码）

文件 `PvsNP/TapeTable.lean`，只做四件事（零 sorry）：

1. `layoutOf (d : TMData k m) : List Γ`：把 `d` 按第 3 节布局写成一串符号（定义侧）。
2. `readHead (l : List Γ) : Option (ℕ × ℕ × ℕ)`：从左读 A 段前三段，拿到 `k, m, d`。
3. `readEntry (l : List Γ) (i j : ℕ) : Option (Fin k × Γ × Dir)`：跳到第 `i·m+j` 项读三元组。
4. 三条账：`layoutOf_length`（长度 ≤ 18 + 3km 段上界）、`readHead_layoutOf`、`readEntry_layoutOf`（读到的是 `d` 本来那一项）。

第 4 条是 T2 线性搜索的正确性前提：**查表机只要按 `i·m+j` 走到第几项，读出来的东西就是 `d` 那一项**，
不需要任何算术，只需要「数段」的循环。

## 5. 为什么这步值得单独做

T2 的 250 行里，最难的不是扫描，是**说服 Lean 扫到的东西就是 `d` 的那一项**。
把 `readHead` / `readEntry` 先定义成纯函数并证明它们与 `layoutOf` 相容，T2 就退化成
「机器逐段走，每走一段消掉一个 `readEntry` 的前缀」，每段一条引理，结构完全一致。

## 6. 下一步

- T2：查表机 `lookupTM`（输入：状态号 + 格内容；输出：三元组），线性扫 B 段。
- T3：写格 / 移头 / 换态（复用 `RenameTM` 那套「向左走用界碑、向右走靠左端全非空白」的手法）。
- T4：与 `UnivKernel.stepData` 对齐，接 `runData_toData`。
