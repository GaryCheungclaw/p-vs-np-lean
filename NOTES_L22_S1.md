# L22 · 有限状态通用模拟机 —— 第 1 段（状态索引 + 取指令）

文件：`PvsNP/UniversalFinS1.lean`（**零 sorry / 零新 axiom / 不改任何已存在 .lean**）
本文：编码格式 + 相位表 + 状态数账 + 第 2 段接口。

---

## 0. 这一段的边界（先说清楚，别误读）

`UniversalSpaceSimFin`（`∃ k, TM (Fin k) (Option Bool)` 的忠实通用机）**不在本段**，本段也**不写**它的陈述。
本段交三样东西：

| 交付 | 内容 | 状态 |
|---|---|---|
| **A** `Code` | 有限机 `TM (Fin k) (Fin m)`（含 `δ` 全表）↔ `List Bool` 的编码、解码、取指正确性 | ✅ 全证 |
| **B** `stateIdx` | 工作带上「当前状态编号」的布局读写（`readState`/`writeState` + 往返律） | ✅ 全证 |
| **C** 走位原语 | 4 台 `TM (Fin K) (Option Bool)` 小机（左走到底 / 右走到底 / 擦一元段 / 写定长一元段），**精确步数与空间** | ✅ 全证 |

`fetchDelta` 的**语义**（按「状态号 + 符号」查出三元组）在第 1 段以**函数**形式给出并证明对**任意** `TM (Fin k) (Fin m)` 正确；
把这条函数落成一台**走带子**的机（相位表见 §4）是第 2 段。第 1 段把第 2 段要用的**走位原语全部备好并量好步数**。

---

## 1. 编码格式（`List Bool` 上的位串）

### 1.1 一元段

```
U(n) = 1^(n+1) 0        -- n+1 个 true，一个 false 收尾
```
自定界：`U(n)` 至少 1 格（`n = 0` 就是 `0`），所以一串 `U(·)` 拼接可以唯一地从左往右解析。

> 为什么不用二进制：`k`、`m` 是**常数**（模拟机自己的参数），一元段的长度 `k+1` 也是常数；
> 代价只是常数因子。换成二进制能省常数，但要把「除以 2」的算术搬上带子 —— 那是第 2 段以后的事，
> 对「多项式时间 / 多项式空间」的**渐进**结论毫无影响。第 1 段选一元 = 换取可证的解析唯一性。

### 1.2 表项与行

```
Ent  = ⟨to, sym, dir⟩            -- 新状态号、写入符号号、方向号（0=left, 1=right, 2=stay）
encEnt e = U(e.to) U(e.sym) U(e.dir)
encRow r = U(|r|) ++ (r.map encEnt).flatten      -- 行 = 长度前缀 + 表项串联
```

行前缀 `U(|r|)` 让解析器**不需要**数到哪儿停：读一个数当燃料，正好读那么多项。

### 1.3 整份代码

```
header c = [c.k, c.m, c.start, c.accept, c.reject, c.blank, c.inp0, c.inp1]   -- 长度 8
encCode c = (c.header.map encU).flatten ++ (c.rows.map encRow).flatten
rows      = List.ofFn (fun q : Fin k => List.ofFn (fun a : Fin m => Ent! (δ q a)))   -- k 行、每行 m 项
```

`rows` 用 `List.ofFn` 生成，是为了让**取指正确性**只靠 `getElem?_ofFn` 两下 —— 不做任何
`q*m+a` 的下标算术（那类引理在 `List.flatten` 上要掰很久，且对结论零贡献）。

**编码长度（算给 Gary 看）**：

* `|U(n)| = n+1`
* `|encEnt e| = to + sym + dir + 3`
* `|encRow r| = (|r|+1) + Σ_{e∈r}(to+sym+dir+3)`
* 因此 `|encCode c| = Σ_{header}(n_i+1) + Σ_{rows}[(m+1) + Σ_{entries}(...)]`
  `≤ 8(k+m+2) + k(m+1) + 3km(k+m+1) = O(km(k+m))`

即：**码长对 `(k,m)` 是多项式，常数写在上面**（`3km(k+m+1)` 里那个 3 是每个表项 3 个字段）。

### 1.4 取指

```
fetchDelta c q a = (c.rows[q]?) >>= (·[a]?)      -- q、a 是 ℕ；越界返回 none
```

---

## 2. `stateIdx`：工作带上「当前状态编号」的布局

工作带（`Option Bool` 符号）从左到右：

```
[空白] 1^(s+1) 0  [空白]  码区（encCode 的位串）  [空白]   ...
        ^^^^ 状态编号 s，一元，与 §1.1 同规约
```

布局函数（不是机器，是 `List Bool → …`）：

```
readState w        = (readU w).map Prod.fst        -- 读状态号，坏格式给 0
readState (writeState v w) = v                     -- 往返律（本段定理）
writeState v w     = U(v) ++ (readU w 的余尾)      -- 覆写而不动后面的码区
writeState v (writeState v' w) = writeState v w    -- 幂等/交换（本段定理）
```

⚠️ **诚实标注**：有限控制的机器**不能把状态号「读进」状态集**（`Fin K` 装不下 `ℕ`）。
通用机的标准做法是**原地比较**：把「目标状态号」留在带上，用一元块逐位对消来判定相等。
所以第 2 段的协议是「**擦 + 复制**」而不是「读进内存」：`eraseTM` 擦掉旧号，
从表项的 `to` 字段**复制**出新的号（复制一元段 = 逐格搬运，一格一步）。

---

## 3. 走位原语（本段已证，步数精确）

全部 `TM (Fin K) (Option Bool)`，`none` = 空白。

| 机 | K | 干什么 | 精确步数 | 空间 |
|---|---|---|---|---|
| `leftHomeTM` | 3 | 左走，撞空白停（accept） | `|l| + 1` | 右带 `+1`（走到空白格时把当前格压进右带） |
| `rightHomeTM` | 3 | 右走，撞空白停 | `|r| + 1` | 左带 `+|r|+1` |
| `eraseTM` | 3 | 从一元段左侧起，向右把 `1` 全擦成空白，撞空白停 | `n + 2` | 不变（`left` 只增 1） |
| `writeFixTM c` | `c + 4` | 向右写 `1^(c+1) 0`，停在段尾空白 | `c + 1` | `+c+1` |

`writeFixTM c` 的**状态数随常数 `c` 长**（计数器装在控制里）——这正是为什么「写一个**变量** `v` 长度的一元段」
不能这么做：`v` 不固定 ⇒ 有限控制里没有位置放它。第 2 段必须用**复制**（源在带上）。
这条账写在 §4。

---

## 4. 第 2 段（取指落成机器）相位表 —— 状态数账

协议（每次取指）：

```
阶段                       状态数   说明
──────────────────────────────────────────────
P1  leftHome               3      走到状态块左端空白
P2  skipBlk                4      跨过状态块（一元 + 收尾），停在码区第一格
P3  atRow                  2      码区首：跳 `q` 行 —— 每行 = 跳 1 个长度数 + 数着跳 n 项
                                  「数着跳 n 项」需要计数器 ⇒ 计数器在控制里 ⇒ 不行！
```

⚠️ **P3 的真实困难**（本段算出来的，第 2 段必须先解决）：行前缀 `U(|r|)` 读出来的数是**变量**，
有限控制装不下。三条出路：

1. **改成定宽行**：每行恒 `m` 项（`m` 是常数）⇒ 不需要长度前缀，`Fin K` 里放 `m` 个计数器即可，
   `K` 随 `m` 长（与 `writeFixTM` 同款）。**推荐**，状态数 `≈ 3m + 12`。
2. **改成「数格不数项」**：一行 `m` 项共 `L` 格，`L` 也是常数（`m` 项 × 每项字段长 ≤ m(k+...)`)
   —— 但字段长随 `q` 变（`to < k` 是常数上界，逐项长度可变）⇒ 不行，除非**定宽字段**。
3. 复用 `writeFixTM` 的思路：把 `m` 直接写死进相位表。

⇒ **第 2 段方案（定宽行 + 定宽字段）**：
每项字段宽度用常数上界 `K0 = k + m + 2` 格（含收尾），行宽 `m·3·K0` 常数，全部装进 `Fin (m*3*K0 + 20)` 的相位表。
状态数上界 `K₂ ≈ 3mK0 + 20`，**常数只依赖 `(k,m)`**，不影响通用性（模拟机自己随被模拟机变，这是允许的：
`UniversalSpaceSimFin` 只要求 `∃ k, TM (Fin k) …`，`k` 可以是码长的函数）。

**第 2 段估计**：定宽重编码（`encCodeW` + 解码一致性）≈ 180 行；
取指机相位表 + 每相 `run` 引理 ≈ 260 行；`fetch_run`（步数 `O(codeLen)`）+ `fetch_space` ≈ 80 行；
合计 **≈ 520 行**。加上本段 480 行，L22 总计 ≈ 1000 行。

---

## 5. 本段定理清单（全部零 sorry）

* `readU_encU` / `readEnt_encEnt` / `readEnts_flatten` / `readRows_flatten` / `readN_flatten`
* `decode_encode`（`decode (encCode c) = some c`）
* `fetchDelta_codeOf`（对任意 `TM (Fin k) (Fin m)`：`fetchDelta (codeOf M) q a = some (entryOf M q a)`）
* `readState_writeState` / `writeState_writeState`
* `leftHome_run` / `rightHome_run` / `erase_run` / `writeFix_run`（精确步数）+ 各自的宽度（空间）界
