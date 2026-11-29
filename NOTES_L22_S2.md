# L22 · 第 2 段：定宽重编码 + 取指机（相位表落地）

交付文件：`PvsNP/UniversalFinS2.lean`（**EXIT=0，零 error / 零 sorry / 零 admit**，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`，文末 `#print axioms` 逐条核对）
**不改任何已存在 `.lean`。**

---

## 0. 交付清单

| 条目 | 内容 | 状态 |
|---|---|---|
| 1 `FixedCode` | 定宽重编码（每段固定 `w` 位）+ 定宽解码全套 + `fixed_iff_orig` 语义等价 | ✅ 全证 |
| 2 `refixTM` | 把定宽码写进带子的机器：**单步已证**（`writeBits_step` / `writeBits_accept`），多步 `run` 未证（见 §4 route） | ⚠️ 部分 |
| 3 `fetchTM` + `fetchTM_run` | 项相位取指机（`Fin (2m+27)`），`q a → entryOf M q a` | ✅ 全证 |
| 4 `fetchTM_states` | `m+4 ≤ 2m+27` + 状态类型就是 `Fin (2m+27)` | ✅ 全证 |
| 5 本文件 | 第 3 段路线 | ✅ |

**小例核对（2 状态 2 符号手写表，`w = 6`）**：
```
定宽码长 = 132          （= 8·6 + 2·(6 + 2·18)，与 fixedEnc_length 的公式一致）
定宽码解回原 Code = true（decodeW_fixedEnc）
取指机实跑 a=0,1     = [true, true]
   a=1 时：state=1（接受）、|左带|=19（=3w+1）、头位置读回 = entryOf M2 0 1 ≠ entryOf M2 0 0
```

---

## 1. 定宽方案（`§1`，已证）

```
padU w n = 1^(n+1) 0^(w-(n+1))        -- n+1 < w 时共 w 格、首格 1、自定界
readUw w l = (readU l) 再按位置 drop (w-n-2)   -- 补零长度 = w-n-2，**精确不多不少**
```

关键决策：**用「按位置 drop」而不是「跳过零」**（`skipZeros`）。
理由：`drop` 的往返律是纯算术（`drop_replicate_append`），不引入「下一段必须以 1 开头」
这类格式侧条件；而定宽码里补零个数恰是 `w-n-2`，机器也知道（码长是常数），
所以定宽解码与机器走位**用的是同一个数**。

由此变长解码协议逐条照搬到定宽层（全部证完）：

```
readUw_padU           readUw w (padU w n ++ rest) = some (n, rest)
readEntW_padEnt       readEntW w (padEnt w e ++ rest) = some (e, rest)     [EntFits w e]
readEntsW_flatten     readEntsW w r.length (flatten of padEnt) = (r, rest)
readRowW_padRow' / readRowsW_flatten / readNW_flatten
decodeW_fixedEnc      decodeW w (fixedEnc c w) = some c
fixed_iff_orig        (decode (encCode c) = some c) ↔ (decodeW w (fixedEnc c w) = some c)
fixedEnc_length       |fixedEnc c w| = 8w + k·(w + m·3w)      ← 多项式，常数显式
```

`PadFits w c` 把「装得下」一次说清（头部 8 个数、行长度前缀、每项 3 个字段）。
`padFits_codeOf`：`k+1 < w`、`m+1 < w`、`3 < w` ⇒ `PadFits w (codeOf M)`（第三个数是因为
`dir ≤ 2`，`m` 可能不到 2）。

---

## 2. 取指机 `fetchTM`（`§2`，已证）

### 2.1 带上的码形

```
[空白] U(s) [空白]   item_0  ␣  item_1  ␣ … ␣  item_{m-1}  ␣  [下一行 …]
                     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
item = 3 个定宽段（dst / sym / dir）连写 = 3w 格；项与项之间**一格空白 none**
```

用**空白当项分隔符**（不用 `0 0`：补零区里本来就有 `0` 串，分不开）。
空白不出现在项内部 ⇒「走到下一项」= S1 的 `rightHome` 语义，零计数。
**定宽的作用**是让「一项 = 3w 格」这个数**是常数**，于是项串长度、空间账都是精确式。

### 2.2 状态表（`Fin (2*m+27)`，实际用 `m+4` 个）

```
状态        含义
──────────────────────────────────────────────────────────
1           接受（停机）
2           拒绝（停机）
3 + i       还剩 i 项要跳，头正好在某项首格（i = 0 ⇒ 下一步就地接受）
其它        （2m+27 里剩下的空位，δ 一律给 reject）
```

δ：`3+i`（`i ≥ 1`）读 `some` ⇒ 右移、状态不变（走过项内格子）；
读 `none` ⇒ 状态降为 `3+(i-1)`、右移（跨过分隔符，落在下一项首格）。

### 2.3 主定理（`fetchTM_run`）

```
run (a·(3w+1) + 1) ⟨3+a, l, c, r⟩ = ⟨1, (itemsCells w (items.take a)).reverse ++ l, c', r'⟩
   其中 itemsCells w (items.drop a) = c' :: r'
```
证明栈：`walk_some_go`（走 `some` 串到空白）→ `skipOne_go`（跳一项 = 走 + 跨）
→ `skipItems_go`（对 `a` 归纳，`a < items.length`）。

账本（全部是等式，不是估计）：
```
fetchTM_steps_eq    a·(3w+1)+1 = |走过的格| + 1
fetchTM_space_le    宽度 ≤ |左带| + |项串|
```

### 2.4 语义（`fetchTM_entry`，这就是「`q a → entryOf M q a`」）

```
readEntW w (deOption (itemsCells w ((rowItems M q).drop a))) = some (entryOf M q a, _)
```
即：机器停在 `entryOf M q a` 的定宽编码**首格**，定宽解码器在那里读出来的正是
`entryOf M q a`（`rowItems M q = List.ofFn fun a => entryOf M q a`，只有
`List.getElem_ofFn` 两下，无下标算术 —— 沿用第 1 段的做法）。

### 2.5 ⚠️ 状态数 `2m+27` 只覆盖**项相位**（诚实标注）

`fetchTM` 不管「怎么走到第 q 行」。行相位（跳 `q` 行）**不能**用 `m` 个状态数：
`q < k`，计数到 `k` 需要 `k` 个状态（或有别的手段）。三条可选路，代价都写清：

| 方案 | 状态数 | 步数 | 备注 |
|---|---|---|---|
| (a) 行计数器（同 `fetchTM` 的写法，只是计数器到 `k`） | `k+3` | `q·(行长+2)` | 最省事；合成后总状态 `≈ 2m+k+30` |
| (b) 把状态号写在带上当游标（每过一行擦掉一个 `1`） | 常数 | `O(k·码长)` | 状态数最优，但每次要往返，证明长 |
| (c) 内容匹配（行首放 `U(q)` 标签，逐行对消比较） | 常数 | `O(k·码长)` | 同 (b)，且要写「两段一元对消」 |

**第 3 段建议走 (a)**：`skipRowsTM (k) : TM (Fin (k+3))` 与 `fetchTM` 是同一台机器的
不同实例化（把「项」换成「行块」、计数器上限换成 `k`），`skipItems_go` 的证明可以
**原样复制**（改 `Ent → 行块`、`m → k`）。合成两台机器需要一次标准 glue（`Fin (a+b)` 分派），
本段没做。

---

## 3. `refixTM`（`§3`）

### 3.1 已证的

```
writeBitsTM bs : TM (Fin (|bs|+4))     状态 3+j 写 bs[j]，写完进 1；2 = reject
writeBits_step  run 1 步：⟨3+j⟩ → ⟨3+(j+1)⟩，写 some (bs[j])，右移
writeBits_accept ⟨3+|bs|⟩ → ⟨1⟩（就地接受）
refixTM c w := writeBitsTM (fixedEnc c w)      （K = |定宽码|+4）
refixTM_step / refixTM_accept                   （原样转发）
FixedCode / FixedCode.bits / FixedCode.decode_bits / fixedCodeOf / fixedCodeOf_decode
padFits_codeOf
```

### 3.2 没证完的：多步 `writeBits_go`（目标陈述，照抄即可用）

```lean
theorem writeBits_go (bs : List Bool) :
    ∀ (j : ℕ) (hj : j ≤ bs.length) (l : List (Option Bool)) (rest : List (Option Bool)),
    (writeBitsTM bs).run (bs.length - j)
        ⟨⟨3 + j, by omega⟩, l, none, List.replicate (bs.length - j) none ++ rest⟩
      = ⟨⟨3 + bs.length, by omega⟩, ((bs.drop j).reverse.map some) ++ l, none, rest⟩
```
**卡点**：`j = bs.length` 那一支用 `rw [hjeq]` 会报 `motive is not type correct`
（陈述里 `⟨3 + j, by omega⟩` 的 `Fin` 证明依赖 `j`）。**修法**：用 `subst`/`obtain rfl`
而不是 `rw`；或干脆对 `bs.drop j` 做 `Nat.rec`（把 `j` 从陈述里消掉，改成
「对任意 `bits`，从 `bits.length` 步写下 `bits`」）。修好后 `refixTM_run` 就是
`writeBits_go (fixedEnc c w) 0 …` 再接 `writeBits_accept`，步数 `|定宽码|+1`、
空间 `≤ |左带| + |定宽码| + |右带|`。

### 3.3 旧码区怎么办

本段的 `refixTM` 是**写**定宽码（往空白区），不是「原地改旧码区」。原地改写 =
`UnivFinS1.eraseTM`（已证，K=3，精确步数 `|旧码|+2`）+ `refixTM`，两台机器状态空间不同，
需要一个 `Fin (a+b)` 的 glue（第 3 段一起做，或直接绕开：`init` 是自由的，
`fixedCodeOf M w` 直接在 `init` 里放定宽码，机器根本不必算编码 —— 见 §5 建议）。

---

## 4. 第 3 段要什么（写符号 / 移头 / 回取指 / 循环不变量）

第 3 段的目标是 `InlineSimSpecB` 需要的整台模拟机。按依赖顺序：

1. **行相位** `skipRowsTM (k)`（§2.5 方案 (a)）：
   `run (q·(行块+2)) ⟨3+q⟩ → ⟨3⟩`，头停在行 `q` 首格。证法 = 复制 `skipItems_go`。
   ≈ 90 行。
2. **glue**：把 `skipRowsTM (k)`（`Fin (k+3)`）、`fetchTM m`（`Fin (2m+27)`）、
   `writeOneTM`（`Fin 3`）串成一台 `Fin (k+2m+33)` 的机器：
   进相位的写法定型（`state < a ⇒ 第一台；…`），每相位一条 `run` 引理。≈ 80 行。
3. **读 `sym` 字段 → 写符号**：`sym` 是定宽段，要「读出一个数」不可行（有限状态），
   **做法是复制**：把 `sym` 段的 `w` 格逐格搬到工作带当前格上方（一格一步，`|w|` 步）；
   这要求工作带与码区之间有固定布局 —— 这是第 3 段的主要设计量。≈ 100 行。
4. **移头**：`dir` 段三个值（0/1/2）⇒ 用「读到第一个 `1` 的位置」区分（一元段的长度就是值）：
   `dir = 0` ⇒ `0` 紧跟 `1`；`dir = 1` ⇒ 两个 `0`；`dir = 2` ⇒ 三个 `0`。
   转成 3 个状态分支即可（`left`/`right`/`stay`）。≈ 50 行。
5. **写状态号 + 回取指**：`dst` 段复制到状态块（`stateIdx` 布局，第 1 段已有 `readState`/
   `writeState`），然后跳回相位 1。≈ 60 行。
6. **循环不变量**（最花时间的一项）：`Code` 语义 ⇄ 带上布局的对应关系
   （「码区 = `fixedEnc (codeOf M) w`、状态块 = `U(s)`、工作带 = 模拟机的带」），
   以及每一步保持它。≈ 120 行。

**估计：第 3 段 ≈ 380–450 行**（比 NOTES_L22_S1 里估的 520 少，因为定宽解码与项相位
已经落地，不用再算下标）。

---

## 5. 给第 3 段的两条建议

1. **`init` 是自由的**（`TM.init : List Bool → Cfg`），所以**定宽码不必在带上算出来**：
   `init` 里直接铺 `fixedCodeOf M w` 的位串，`refixTM` 就只是「有备无患」的构造。
   这样第 3 段完全不必背「refix 多步证明」这个包袱。
2. **状态数别硬追 `2m+27`**：`∃ k, TM (Fin k) …` 里 `k` 可以依赖 `(k, m)`。
   行相位用 `k+3` 个状态最省事（方案 (a)），总状态 `≈ 2m+k+33`，仍然是「机器随码变」的
   标准形态，对多项式结论零影响。
