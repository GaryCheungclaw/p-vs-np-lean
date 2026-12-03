# SPEC_MATCH · 表项匹配机：现状、三条绕法、精确规格（L5x）

只读 `grep -nE '^(def|theorem|structure|inductive)'` + 文件头，未写 `.lean`、未 build、未 commit。
读了 `TableLayout` `Unary` `Code` `CmpStateTM` `TapeV2` `MachineLayout`，另看 `TableLookup`
`SpaceBudget` `SeekTM` `WriteTM` `SeqTM` 的接口，并对照 `PLAN_UNIV.md`（L5q，09:09）。

---

## 1. 表在带上长什么样（结论先行）

**一格装一整项，五个数是载荷、不是串。** `encodeUniv T c = edge :: (encodeTable T).map USym.t
++ [edge] ++ (encode c).map USym.c`，而 `encodeTable` 每项恰吐**一个** `TSym.e q a q' a' d`
（`encodeTable_length = 2 * T.length`：`n` 个 `e` + `n-1` 个 `sep` + `endT`）。所以第 i 项
就是**单个格子** `t (e q a q' a' d)`，`q a q' a' d : ℕ` 是载荷。

**能不能直接比两个裸数字？不能。** 两条理由，都可验：

1. δ 一次只看一格。要比「表项的 q」与「配置区的 `st s`」，就得把其中一个数**记在状态里**，
   第二步再用它去比另一格。状态带一个任意 ℕ = **无界寄存器**；`SpaceBudget` 的
   `univTapeLen_encTM_le` 需要 `[Fintype Q] [Fintype Γ]`，无界载荷直接把它作废。
   `TableDeckTM` 敢用 `TM ℕ Γ`（`tblTM`），只是因为它的 ℕ 状态是**程序计数器**，
   可达集有限。
2. 也不能「把载荷搬到别格」（`PLAN_UNIV.md` §4 已机检论证过）：`FindHeadTM`/`SeekTM`/`WriteTM`
   全都靠「δ 原格回写同一个载荷」绕开搬运，`TapeV2` 的挪头也只做**同格改写**。

**能做的只有两件**：① 拿带上一格比**机器参数里定死的常量**（`cmpSt target` 正是如此，
`δ_cmp_cons_eq` 一行判 `some b = some g`）；② 把数值换成**有限码表的下标**在状态里搬
（下标 ∈ `Fin codes.length`，状态仍有限）。设计必须落在这两条里，否则等于把计算塞进 δ。

## 2. 三条绕法（改动面 / 行数 / 对下游）

| | 内容 | 文件数 | 预估行数 | 对 `MachineLayout` / `SpaceBudget` |
|---|---|---|---|---|
| **A** 一元字段 | `TSym` 改吐 `un q ++ [fsep] ++ …` | 5 | 400–450 | 表长 `2\|T\|` → `Σ(4·field+5)`，`univTapeLen_explicit`/`spaceBound` 重证；且**配置区 `st s` 与头符号也必须改一元**，否则两侧不可比 → `TapeL5g.encode`/`decode`/`encode_length`、`LayoutInv` 全动 |
| **B** 展开机 | 不改表，新机把一格 5 个 ℕ 展开成 5 段一元串 | 1 新文件 | 450–600 | 布局零改动；但「一格→多格」= 跨格搬载荷（§4 判死）：要么无界寄存器（空间账废），要么先引 `codes`——那就不必展开，产物白造，之后仍要匹配 ⇒ A 的代价 + 500 行 |
| **C** 定长码块 | 每字段 = `Code.code k n` 的 `k` 个位格，项宽 `5k+5` | 4 | 280–330 | 表长 `\|T\|·(5k+5)`，常数重推（仍多项式）；**收益**：`k` 位寄存器只取 `2^k` 值 ⇒ 状态有限、Γ 被界住，且与 `WriteStateTM` 的**定宽前提**天然兼容 |

A 的额外硬伤：一元**变长**，与已落盘的 `WriteStateTM`（定宽、`writeSt_accept` 写
`markS :: target ++ rest`）正面冲突。

## 3. 推荐（一句）

**走 C，且 `k` 位块必须同时用于表区五字段与配置区的 `st`/头符号**——只有它同时满足
「状态有限」「`WriteStateTM` 定宽兼容」「空间账仍是多项式」。

> 若只求先跑通、暂不修空间账：用弱形式 **C\***（布局一字不改，只加有限参数 `codes : List ℕ`，δ 里
> 用 `g = some (e codes[i] _ …)` 做**有限**多路分支，五个数换成下标搬）。约 350 行；代价是
> 「一格 = 一个物理符号」的假设继续悬着（这笔债全库已欠，非本卡引入）。

## 4. 匹配机精确规格（按 C）

### 4.1 签名

```
inductive MQ                        -- 相位 × 寄存器（只取 < 2^k 或 < 3 的值）
def matchEntTM (k : ℕ) : TM MQ (Option USym)   -- k = 字段位宽，C 的构造参数
```
不设 `(qB aB)` 参数：运行时 `(s,h)` **不能**当参数（`seqTM` 只拼静态机器），机器必须
自己**读**配置区两块进寄存器。C\* 例外：才可用 `codes` 常量分支。

### 4.2 状态（每个一句）

- `rdSt (acc j)`：头在 `markS` 右邻 `st` 块**最右格**，向左读 `k` 位，`acc ← 2·acc + b`。
- `rdHd (acc j)`：头在 `markH` 左邻 `data` 块最右格，同法读头符号。
- `goTbl (j)`：左行跨过第二个 `edge`，头落 `t endT`；清寄存器。
- `rdF (f acc j)`：逐项**右→左**读第 `f` 块（`f = 0..4` 对应 `d,a',q',a,q`）。
- `cmp`：`a,q` 已进寄存器，与 `s,h` 比；不等 → `rdF 0` 上一项；相等 → `wr`。
- `wr (…)`：右行回配置区，`q'` 写进 `st` 块、`a'` 写进头格块、按 `d` 改 `markH` 位置。
- `acc`/`rej`：`stay` 自环（`SeqTM.WF` 要求）。

读向必须**右→左**：`codeVal` 是尾→头 Horner（`codeVal (s::rest) = codeVal rest * 2 + symVal s`），
从右端读恰好 `acc ← 2·acc + b`；从左端读要乘 `2^j`，机器做不了。

### 4.3 不变量

- **I1 只动配置区**：表区逐字不变（C 不需要 hit 标记，匹配与 apply 同机）。
- **I2 位置**：处理完第 m 项后，头在该项首格，`[头, endT]` 恰含 m 项。
- **I3 寄存器**：`xReg < 2^k` 且 `xReg = codeVal (已读位)`（`codeVal_codeR`）；读满 `k` 位
  且在界内 ⇒ `xReg = 原值`（`codeVal_code`）。
- **I4 语义**：命中项 = `lookup T s h` 的**第一项**（`lookup_some_iff`）；全程无命中 ⇔
  `lookup T s h = none`（`lookup_none_iff`）。

### 4.4 步数

项宽 `W = 5k+5`（5 块 + 4 字段分隔 + 1 项分隔/项首）。读配置两块 `2k`；匹配段
`≤ |T|·W + 2k + c₀`（每失败项 `W`，命中项至多 `W`）；含回程与写入整机 `≤ 2|T|·W + 4k + c₁`。
即 **步数 = 表项数 × 项宽 + O(k)**，`W = 5k+5`，`k = O(log(max cardQ cardΓ))`。

### 4.5 依赖（全部已机检存在，逐条）

`Code.codeR`/`codeVal`/`codeVal_codeR`/`codeVal_code`/`code_length`/`code_app_inj` ·
`TableLayout.decodeTable_encode`/`encodeTable_injective`/`encodeTable_length`/
`encodeTable_filterMap`/`encodeTable_keys_nodup` · `TableLookup.lookup_some_iff`/
`lookup_none_iff`/`lookup_det`/`NoDupKeys` · `MachineLayout.decodeUniv_encodeUniv`/
`encodeUniv_length_append`/`takeT_map_encodeTable`/`stripC_map_c`/`encodeUniv_inj_pair` ·
`TapeL5g.decode_encode`/`encode_length` · `SeekTM.seek_run`/`seek_tape_eq`/`seek_cells_eq_reach` ·
`WriteTM.writeTM_run`/`writeTM_cells`/`writeTM_wf` · `SeqTM.WF`/`seqTM`/`seqTM_run`/`seqTM_cells_le` ·
（C\* 才用）`CmpStateTM.cmpSt_accept`/`cmpSt_steps_le`/`cmpSt_wf`。

### 4.6 明确做不到

1. **同机做加法/乘法/进位**：只有 `EnumTM.incTM`（+1）；`TableDeckIter` 明写「不做一元乘法」，
   靠嵌套循环消费代替。
2. **跨格搬任意载荷**：δ 只能原格回写；搬须先把载荷变串（A）或变下标（C/C\*）。
3. **比两个「都在带上」的数**：要无界寄存器，`Fintype Q` 无法满足。
4. **匹配机独立成 `TM` 再 `seqTM` 接 apply**：`seqTM` 只交带子不交状态，`q',a',d` 无处安放；
   带上也没有「结果格」可写（写索引 = 写任意 ℕ）。⇒ **匹配只能是 `stepTM` 的一个相位。**
5. **不带 `k` 反解 `decodeTable`**：`encodeTable` 类型里没有 `k`；C 之后须
   `decodeTable (k) : List TSym → Option (List TableEntry)` + 前提 `∀ e ∈ T, field < 2^k`
   （可从 `encTM` 的 `[Fintype Q][Fintype Γ]` 解，但不免费）。

## 5. 两条硬风险（本卡看到、不在本卡范围）

- `Unary.cmpSt_accept_un` 假设状态区是 `un n`（n 个 `st 0`），而 `TapeL5g.encode` 写**单个**
  `st c.st`：两套表示不兼容，谁先接 `cmpSt` 谁先撞；C 改块后 `Unary` 六条桥接定理作废。
- `SpaceBudget.univTapeLen_explicit = 2|T| + cells + 7` 依赖「一项一格」：A 或 C 一成立，它和
  `budget`/`spaceBound` 的常数都要重推——本卡之外唯一必跟着改的账。
