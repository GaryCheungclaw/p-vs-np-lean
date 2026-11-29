# L22 · 有限状态通用模拟机 —— 第 1 段（状态索引 + 取指令）

交付文件：`PvsNP/UniversalFinS1.lean`（**671 行，EXIT=0，零 error / 零 sorry / 零 admit**，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`，文末 `#print axioms` 逐条核对）
**不改任何已存在 `.lean`。**

---

## 0. 本段边界（先说清楚）

`UniversalSpaceSimFin`（`∃ k, TM (Fin k) (Option Bool)` 的忠实通用机）**不在本段，本段也不写它的陈述**。

| 交付 | 内容 | 状态 |
|---|---|---|
| **A** `Code` | `TM (Fin k) (Fin m)` 的 δ 全表 ↔ `List Bool`：编码 / 解码 / 取指正确性 | ✅ 全证 |
| **B** `stateIdx` | 工作带上「当前状态编号」的布局读写 + 往返律 / 覆写律 | ✅ 全证 |
| **C** 走位原语 | 4 台 `TM (Fin 3) (Option Bool)` 小机，**精确步数 + 空间** | ✅ 全证 |
| **D** 账本 | 码长多项式上界、取指步数线性界、空间界 | ✅ 全证 |

`fetchDelta` 的**语义**本段以函数形式给出并证明对**任意** `TM (Fin k) (Fin m)` 正确；
把它落成一台走带子的机（相位表见 §4）是**第 2 段**。第 1 段把第 2 段要用的**走位原语全部备齐并量好步数**。

---

## 1. 编码格式

### 1.1 一元段

```
U(n) = 1^(n+1) 0        -- n+1 个 true，一个 false 收尾（至少 1 格、自定界）
```

> **为什么一元不是二进制**：`k`、`m` 是常数，`U(k)` 长 `k+2` 也是常数，对「多项式时间 / 空间」的
> 渐进结论零影响。一元换来了**解析唯一性**可以一行 `omega` 证完；二进制要把除 2 搬上带子，那是后话。
> （第 2 段若要省常数，换成定宽二进制只需改 `encU`/`readU` 两处 + 重证 §1 的五条引理。）

### 1.2 表项 / 行 / 整份代码

```
Ent        = ⟨dst, sym, dir⟩                  -- 新状态号、写入符号号、方向号（0=left,1=right,2=stay）
encEnt e   = U(e.dst) U(e.sym) U(e.dir)
encRow r   = U(|r|) ++ (r.map encEnt).flatten  -- 行 = 长度前缀 + 表项串联
header c   = [k, m, start, accept, reject, blank, inp0, inp1]     -- 恒 8 个数
encCode c  = (header.map encU).flatten ++ (c.rows.map encRow).flatten
rows       = List.ofFn (fun q : Fin k => List.ofFn (fun a : Fin m => entryOf M q a))
```

`rows` 用 `List.ofFn` 生成，是为了让取指正确性只靠 **`List.getElem?_ofFn` 两下**，
完全不做 `q*m+a` 的下标算术（那类引理要在 `List.flatten` 上掰，且对结论零贡献）。

### 1.3 解码

`readU`（读一元段）/ `readEnt`（读 5… 实为 3 个一元段）/ `readEnts n`（燃料 = 项数）/
`readRows k`（燃料 = 行数）/ `readN 8`（8 个头部数）→ `decode : List Bool → Option Code`。

**定理**：`readU_encU`、`readEnt_encEnt`、`readEnts_flatten`、`readRows_flatten`、`readN_flatten`、
`decode_encCode`（`c.rows.length = c.k` 时 `decode (encCode c) = some c`）。

### 1.4 取指

```
fetchDelta c q a = (c.rows[q]?) >>= (·[a]?)          -- 越界给 none
fetchDelta_codeOf M q a = some (entryOf M q a)      -- 对任意有限机正确
```

---

## 2. `stateIdx`：工作带上「当前状态编号」

工作带（符号 `Option Bool`，`none` = 空白）从左到右：

```
[空白] U(s) [空白]  码区（encCode 的位串） [空白] …
        ^^^^ s = 当前状态号（一元，同一规约）
```

```
readState w        = (readU w).map Prod.fst            -- 坏格式当 0
writeState v w     = U(v) ++ (readU w 的余尾)          -- 只动这一段，码区一字不动
```

**定理**：`readState_writeState`（写完读回原值）、`writeState_writeState`（连写两次后者说了算）、
`writeState_length`（长度只由 `v` 和原尾决定）。

⚠️ **诚实标注**：`Fin K` 装不下 `ℕ`，有限控制的机器**不能**把状态号「读进状态集」。
通用机的标准做法是**原地比较**（一元块逐位对消）。所以第 2 段的协议是「**擦 + 复制**」：
`eraseTM` 擦旧号，新号从表项 `dst` 字段**复制**（复制一元段 = 逐格搬运，一格一步）。

---

## 3. 走位原语（真机，已证，步数精确）

| 机 | K | 干什么 | 精确步数 | 空间（`Cfg.width` = `|left|+|right|`） |
|---|---|---|---|---|
| `leftHomeTM` | **3** | 左走，撞空白停（accept） | `|l| + 2` | `|l| + 1 + |r|`（只多 1 格） |
| `rightHomeTM` | **3** | 右走，撞空白停 | `|r| + 2` | `|r| + 1 + |l|` |
| `eraseTM` | **3** | 向右擦成空白，撞空白停 | `|w| + 2` | `|l₀| + |w| + 2 + |r|`（一格不多记） |
| `writeOneTM s` | **3** | 写一格 `s` 并右移 | **1** | `+1` |

主引理：`leftHome_go` / `leftHome_run` / `leftHome_width`、`erase_go` / `erase_width`、
`rightHome_go` / `rightHome_run`、`writeOne_run`。

`writeFixTM`（写**定长** `c` 格块）在相位表里需要 `c+3` 个状态（计数器装控制里）——
本段**没写**这个机：理由是**变量长度的一元段不能靠控制计数**（`v` 不固定 ⇒ 有限控制没地方放），
只能用复制；而「定长块、计数器在控制里」这件事的状态数账已经算在 §4。

---

## 4. 第 2 段相位表 + 状态数账（本段算出来的）

取指一次 = 下面这些相位的串联（各相状态不共享时直接相加）：

```
相位                     状态数              说明
────────────────────────────────────────────────────────────────
P1 leftHome               3                  走到状态块左端空白
P2 skip 状态块            3                  rightHome 到码区首（复用同一台）
P3 行跳过（q 行）          2m + 2             m 个「项计数」装在控制里（定宽行才可行）
P4 项跳过（a 项）          3                  定宽项 ⇒ 三项各 K0 格，无需计数
P5 取三项                  3                  读 dst / sym / dir
P6 比较状态号              3                  一元块对消（原地）
P7 写新号 + 移位           3 + 3              eraseTM + writeOneTM
P8 胶水/停机              4
────────────────────────────────────────────────────────────────
合计                      ≈ 2m + 27          （K₂ 只依赖被模拟机的 m）
```

⚠️ **P3 的关键前提：定宽**。行前缀 `U(m)` 读出的数是常数，但**项**长度随 `q` 变
（`dst < k` 是常数上界，具体值可变）。所以第 2 段必须先把码改成**定宽字段**
（每段 `K0 = k + m + 2` 格，不足补 `0`），否则「数着跳 n 项」的计数器必须知道 n —— 有限控制放不下。
定宽化后码长上界变成 `8(k+m+2) + k·(m+1) + k·m·3K0`，仍是 `O(km(k+m))`，多项式不变。
若不定宽而改用「格计数器」，还要 +`3K0` 状态，`K₂ ≈ 2m + 3k + 30`。

**`UniversalSpaceSimFin` 只要求 `∃ k, TM (Fin k) …`，`k` 允许依赖 `(k, m)`** —— 所以上面这些
「状态数随被模拟机增长」的构造是合法的（这正是通用机的标准形态：机器随码变）。

---

## 5. 账本（常数写清，全部已证）

```
encU_length        |U(n)| = n + 2
encEnt_length      |encEnt e| = dst + sym + dir + 6
encEnt_length_le   dst<k, sym<m, dir≤2  ⇒  |encEnt e| ≤ k + m + 6
encRow_length_le   |encRow r| ≤ (m + 2) + m(k + m + 6)
codeLen_le         |encCode (codeOf M)| ≤ 8(k+m+2) + k(m+2) + km(k+m+6)      ← 多项式
prefixCells_le     目标项之前的码格数 ≤ 码长
fetchSteps_le      取指步数账 ≤ 2·码长 + 行数 + 1                            ← 线性
spaceNeed          = 码长 + k + 4（状态块 + 2 空白界 + 码区）
```

即：**取指一次 = 时间 `O(码长) = O(km(k+m))`、空间 `码长 + k + 4`**。

---

## 6. 第 2 段要做什么（估计 ≈ 520 行）

1. **定宽重编码** `encCodeW` + 与 `encCode` 的一致性（≈180 行）
2. 相位表拼成一台 `TM (Fin K₂) (Option Bool)`，每相一条 `run` 引理（≈260 行）
3. `fetch_run`：`run (fetchSteps …) cfg = cfg'`（步数用本段账本）+ `fetch_space`（≈80 行）
4. 然后才是把 `fetch` 接上「写符号 / 移动头 / 回到取指」→ `InlineSimSpecB` 需要的机器

L22 总计估计：本段 671 行 + 第 2 段 ≈520 行 ≈ **1200 行**。
