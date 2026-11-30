# NOTES_L71_HOF — 泛 `q` 的 `H` 站：结论、接口、估计

日期：2026-11-30 · 交付文件：`PvsNP/SliceFamilyHof.lean`（248 行，`lake env lean` EXIT=0，零 sorry）

## 0. 一句话结论（先给要报的三件事）

| 问题 | 答案 |
|---|---|
| `mulVarTM`（有限状态、`Option Bool`）造没造 | **没造**（理由见 §3，精确估计 700–1000 行） |
| `Hof` 成没成 | **没成**；但 `\|cs\| ≤ 2` 区间**早就成了**（`HStation`，见 §5） |
| `Kof` 多少 | `Kof cs = 15 + \|cs\|·(kmv + kref + 9) + Σ_{c∈cs} c`，**不含 n**（§4，已证） |
| 步数几次 | `hofCost = Σ_{j} (mv A_j n + 2·A_j·n + 3c_j + 5 + 2)`，层数 = `\|cs\|`；**次数取决于 mv**，若照 `MulU` 的 `O((a·b)²)` 则总时间 `O(\|cs\|·n²·polyEval²)`（§4.2，注意比任务里估的 `O(\|cs\|·n²·max cs)` **高两阶**） |

## 1. 本文件真交付了什么（全部可引用）

`PvsNP/SliceFamilyHof.lean`：

* **代数**：`polyEval_append`（`polyEval (cs++ds) n = polyEval cs n + n^|cs|·polyEval ds n`，折叠的算术根据）、
  `polyEval_singleton`（`[c] ↦ c`）、`polyEval_pair'`、`polyEval_quadratic`（`[0,0,1] ↦ n·n`）。
* **证否**：`no_deg1_equals_quadratic : ¬ ∃ c₀ c₁, ∀ n, polyEval [0,0,1] n = polyEval [c₀,c₁] n`
  —— **`HTM` 这台一次多项式机在数学上不能冒充 `Hof [0,0,1]`**。这是本次最硬的一条：
  泛 `q` 不是「补空间账」的事，缺的是真机。
* **账目**：`hofK` / `Kof` / `hofK_succ` / `Kof_closed`；`hofCost` / `hofCost_succ` /
  `hofCost_ge_two_mul_length`（`2|cs| ≤ hofCost`：乘数次数 = 系数个数）/ `hofCost_pair`。
* **接口**：`MvSpec`（乘变数原语规格）、`RoundSpec`（一层规格），逐字带形 + 步数上界。
* **对照**：`hofStation_deg_le_one`（= `HStation`，两系数特例）、`hofStation_deg_zero`（`HTM c 0` 覆盖 `[c]`）、
  `hofK_pair_vs_HTM`（同口径下 `hofK 8 0 [c₀,c₁] = KHh c₀ c₁ + 14`，**常数差如实记**）。

## 2. 代数事实（折叠为什么是 `|cs|` 层）

`polyEval` 是 `foldr (fun c acc => acc*n + c) 0`，即 `cs = [c₀,…,c_k]` 时
`polyEval cs n = c₀ + n·(c₁ + n·(…))`。所以从**最高次往下**每折一层 = 一次 `A := A·n + c`。
第 `j` 层的累积值恰为 `polyEval (cs.drop (j+1)) n`。共 `|cs|` 层，不多不少。
每层需要：`mv`（乘变数，`A·n`）+ `addC c`（补常数）+ 回栅。
`|cs| ≤ 2` 时 `mv` 退化成 `mulTM c₁`（乘**常数**），这就是 §5 的 `HTM`。

## 3. 卡点：为什么 `mvTM` 不能「顺手造出来」（两条硬发现）

### 3.1 仓里唯一的乘变数机不可用（类型级不符）

* `MulU.mulU : TM ℕ ΓH`（`PvsNP/MulU.lean`，1208 行，D5/D6/D19/D21/D26 六个 notebook 才绿）。
* **状态类型是 `ℕ`**——「状态里存计数器」的程序机，**无限状态**。而 `Station` 与
  `sliceChainFront` 的 `K'` 是**状态个数**，要**有限** `Q`。
* **字母表 `ΓH = Fin 10`**（`hw hx hz hs hm hy ho …`），`Station` 要 `Option Bool`（3 符号）。
  `SliceFamilyH` 开头已记：「`ΓH ↪ Option Bool` 不存在单射编码」。
* ⇒ **不能 reindex、不能移植**，只能按 3 符号重设计。`MulU` 的 10 个标记里有 5 个是「角色标记」
  （模板/计数器/拷贝/哨兵/已消耗），3 符号下必须靠**栅栏分区 + 空白当已消耗标记**
  （`mulTM` 用的正是这招：`B = none`），所有不变量要重写。

### 3.2 折叠还缺两台**搬移机**（本次新发现，原计划里没有）

`Station.comp` 要求前半出口带形**逐字**等于后半入口。于是除了 `mv` 还要：

1. **插栅栏**：`1^n ␣`（acc 为空）→ `1^n Z ␣`：只需在最右空格写一格，**1 步**，便宜；
   但第二层起 acc 非空，**在 `1^n` 与 `1^{A}` 之间插 `Z`** = 把 `1^A` 右移一格 = 单带移位机，
   每格搬一次 ⇒ `O(A)` 步，证明要「右端先挖空、左端补」的双指针不变量（约 80–150 行）。
2. **去前缀压缩**：最后一层出口是 `1^n Z 1^{A} ␣`，而 `oneEntry p = ⟨[], Z, 1^p ␣⟩`——
   必须**删掉 `1^n Z` 这 `n+1` 格**：单带不能删格，只能把 `1^A` **整体左移 `n+1` 格**
   （越过的格子改写空白）。这是 `O(n·A)` 步的搬块机，证明最烦（约 120–250 行）。

（备选：把「n」放在最左并在 `mv` 里就地消耗掉、让 acc 从右侧长出——能省掉 1，但 2 仍是必需，
因为 `oneEntry` 的左带必须是空、头必须落 `Z`。）

### 3.3 总量估计（照 `MulU.lean` 的行数密度折算）

| 件 | 估计行数 | 依据 |
|---|---|---|
| `mvTM`（3 符号，有限状态，精确 run 引理） | 700–1000 | `MulU` 1208 行 / 10 符号；3 符号抹掉角色标记要更多 case |
| 插栅栏移位机 | 80–150 | 单带移位 |
| 去前缀压缩机 | 120–250 | 单带搬块 + 边界 |
| 折叠管线（`List ℕ → Type` 的 Σ 型状态 + 归纳 `Station.comp`） | 100–200 | 每层状态类型嵌套 `⊕` |
| 合计 | **≈ 1000–1600 行** | 多会话；不是一次能收口的量 |

⇒ 结论：`Hof` 的**阻塞不在空间账**（L69 已指 `hPsp`），而在**这台机本身不存在且造价 ≈ 1–1.6k 行**。
建议：要么接受 `q` 只到一次（`SliceFamilyCorrect` 的 `∀ q` 降级并明说），要么单开一条
「`mvTM` 专线」（可先只交 `mvTM` + `MvStation`，不接折叠），再接折叠。**不要**在一个会话里硬推全链。

## 4. 账目（已证的公式）

### 4.1 状态数

```
hofK kmv kref cs = 5 + Σ_{c∈cs}(kmv + (c+7) + kref + 2) + 10
                 = 15 + |cs|·(kmv + kref + 9) + Σ c        （Kof_closed，已证）
```
* `5` = `markTM`（`Fin 5`）；`10` = `cleanTM`（`Fin 10`）；`c+7` = `addTM c`（`MA c = Fin (c+1) ⊕ Fin 6`）；
  `+2` = 两次 `seq` 交接。
* **无 `n`**：`Kof` 只依赖 `cs`（和机器常数 `kmv,kref`），满足「状态数与 `n` 无关」。
* `|cs| ≤ 2` 对照：`KHh c₀ c₁ = c₀+c₁+35`；`hofK 8 0 [c₀,c₁] = c₀+c₁+49`（差常数 14，`hofK_pair_vs_HTM`）。

### 4.2 步数（以及为什么比任务里估的高两阶）

```
layerCost mv c A n = mv A n + (2·A·n + 3·c + 5)
hofCost = Σ_{j=0}^{|cs|-1} ( layerCost mv c_j (polyEval (drop (j+1) cs) n) n + 2 )
```
* `2·A·n + 3c + 5` 是 `addTM` 的既定账（`addStation`）。
* `mv A n` 若照 `MulU` 的实现（每吐一格都要走到输出末端再回来）：`mv A n = O(A²·n²)`
  ⇒ `hofCost = O(|cs| · polyEval² · n²)`。**这比任务里写的 `O(|cs|·n²·max cs)` 高两阶**，
  因为「乘变数」无法像「乘常数」那样用 push 寄存器 O(A) 计数，必须每轮重扫模板。
  这是**真实代价**，做预算时要用 `polyEval²`，不是 `polyEval`。
* `hofCost ≥ 2·|cs|`（`hofCost_ge_two_mul_length`）：乘数次数 = 层数 = 系数个数。

### 4.3 空间（对接口的预估，未证）

`mv` 保留 `a` 段、`b` 段改写后只剩空白，输出就地长出 ⇒ 出带 ≈ `O(a + A·n)`，
折 `|cs|` 层后 ≈ `|polyEval cs n| + O(n + |cs|)`，与任务目标一致（这是 `MvSpec` 里写死的带形）。

## 5. 跟 `SliceFamilyH.HStation` 的关系

* `HStation c0 c1 : Station (HTM c0 c1) oneEntry (oneEntry ∘ polyEval [c0,c1]) (hHSteps c0 c1)`。
* **两系数就是泛 `cs` 的特例，逐字**：`hofStation_deg_le_one = HStation`（本文件 §1 重导出）。
* 常数项 `[c]`：`hofStation_deg_zero`，用 `HTM c 0`（因 `polyEval [c] n = polyEval [c,0] n`）。
* `HTM` 靠「乘**常数** `c₁` + push 寄存器」把每层压到 `O(1)` 状态，
  这是**只有 `|cs| ≤ 2` 才有的红利**；`|cs| ≥ 3` 每层必须乘**变数**，红利消失（§3）。

## 6. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"
$ lake env lean PvsNP/SliceFamilyHof.lean > /tmp/l71.log 2>&1; echo EXIT=$?
EXIT=0
（stderr 仅有 mathlib 本地改动 warning，无 error / 无 sorry）
```
