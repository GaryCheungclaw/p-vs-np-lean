# L240 · `land_multi_run`：多轮展开的几何闭合（设计已闭合，胶水部分交接）

**文件**：`PvsNP/InterpBTranscribeFin4Multi.lean`（新；不改任何已存在 `.lean`）
**commit**：`719bcea`（+ 本卡）
**import**：`InterpBTranscribeFin4LandmarkRun`（`landStepTM` / `land_step_run` / `ins1_*`）

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Quot.sound]`（逐条 `#print axioms` 已跑）。
**`land_multi_run` 本身仍未写**，但 L234 NOTES §4 的两个缺口里，**缺口 1（扫描段）已证完**，
**缺口 2（回位）的机件已证完、且发现并解决了原方案的三个隐藏障碍**（见 §2）。剩下的是纯
`run_add` 记账（§5 给了逐轮步数与不变量，可直接抄）。

## 1. 已证（本文件）

| 定理 | 内容 |
|---|---|
| `lx_step_sc_left / _nil / _mark` | `landStepTM` 的 `sc` 相位单步（与 `landTM` 同相） |
| **`lx_scan_run`** | `sc` 相位左扫到 `▷`：`|pre|+1` 步，纸带步与 `land_scan_run` 相同 |
| `lx_step_ad_cons / _nil` | `ad` 相位右移一步落到 `▷` 右侧格 |
| **`lx_reach_next`** | `|pre|+3` 步扫到 `▷` 再右移到下一未展开符号（出口 `ck` 相） |
| `scTM` + **`sc_run`** | 回扫机：`fix`（头格空白 ⇒ 写成 `sep`）+ 左走到 `▷`，`|pre|+3` 步 |
| `goTM` + **`go_run8`** | 从 `▷` 盲走右 8 格（`= 块4 + ⊥⊥⊥ + 1`），落到下一未展开符号 |
| `regSeq` / `expSeq` / `expSeq_append` | 未展开区（`s sep sep sep`）/ 已展开区（`块 ⊥⊥⊥ ▷`）纸带串 |

## 2. 三个隐藏障碍与解法（**这是本卡的主要产出**）

L234 §4 写的「回扫到 `▷` 再 `ins1_allCells (a := mark)`」直接做**会坏**，三处：

### 障碍 1：未展开区的分隔格不能用 `⊥`
`exStep`（L226 `ins3` 段）的 `run` 只对**全非空白后缀**有闭式（`exStep_run` 的 `hR`）；
`ins1_run` 同样（`hR`）。若分组是 `s ⊥ ⊥ ⊥`，`ins3` 会在第一个 `⊥⊥` 对提前停、把 `s'` 冲掉。
**解法**：用第三个符号 `sep`（`sep ≠ ⊥`、`sep ≠ ▷`）作分隔格：分组 `s sep sep sep`，
**未展开区全非空白** ⇒ `exStep` 与 `ins1` 的 `hR` 都满足。手上有唯一约束 `▷ ∉ range ι`，
再加 `sep ∉ {⊥, ▷}` 即可（`sep` 是自由参数，总可选到）。

### 障碍 2：每轮结束时头停在**新写的空白**上
`exStep_run` / `ins1_run` 的出口都是「头在尾部空白、右带空」。这个 `⊥` 会留在纸带末尾，
下一轮 `exStep` 的后缀就不再全非空白（障碍 1 复发）。
**解法**：回扫机 `scTM` 的第一步 `fix` 相位：**头格是空白 ⇒ 写 `sep`**（1 步）。
之后纸带尾部全是 `sep`，不变量闭合。`sc_run` 已证。

### 障碍 3：`▷` 与新块之间是**定长 7 格**，不是 1 格
`▷` 在块**左**边，回位要把「边界标记」从「块左」挪到「块右」= 跨过 `块4 + ⊥⊥⊥` = 7 格，
再落到下一符号 = **8 格**。`landTM` 的 `ad` 只右移 1 格，且 `ins1` 是「在头处插入」——
所以必须先走到插入点。
**解法**：`▷` 是绝对基准，8 是常数 ⇒ **盲走 8 格**（`goTM`，`go_run8` 已证）。
有限状态数不需要数距离，只需要一个可识别符号 + 一个常数位移。

### 回位的完整几何（每轮，`ws = s :: rest`，`v = regSeq rest ++ T`）
```
纸带 = J ++ [▷] ++ expSeq ds ++ s sep sep sep (v) ++ [pad]        （头 = 尾部 pad）
1) sc_run      : 1 + (|regSeq ws|+|T|) + 2 步 ⇒ 头在 ▷，且 pad 被改成 sep
2) lx 两步     : sc → ad → ck                ⇒ 头在 s，左 = [▷]
3) land_step_run: 1 + (4+1+(|R₂|+1+3)) 步     ⇒ 纸带 = J ++ [▷] ++ expSeq ds ++ 块(s) ⊥⊥⊥ (g::R₂) ++ [pad]
                                                  其中 (g::R₂) = v ++ [sep]（全非空白 ✓）
4) sc_run      : 回扫到 ▷（|块|+|v|+1+3 步）
5) go_run8     : 8 步 ⇒ 头 = v 的第一个符号（或 T 的头）
6) ins1_run (a := ▷, 头在 v 头, 后缀 = v 全非空白 ✓)
               : 纸带 = J' ++ [▷] ++ 块(s) ⊥⊥⊥ [▷] ++ v ++ [sep] ++ [pad]
```
即不变量恢复：`ds ↦ ds ++ [s]`、`T ↦ T ++ [sep]`、`J ↦ J ++ [▷] ++ 块(s) ⊥⊥⊥`。

**最后一轮**（`ws = [s]`，即 `rest = []`）：走 5) 会落在 `T` 的头（`T` 非空 ⇒ `g ≠ ⊥` ✓、
`hR` 空 ✓），`ins1_run` 同样适用 ⇒ 纸带 `... ++ T ++ [▷] ++ [pad]`，
于是**下一轮 `ck` 立刻见 `⊥` 而停机**（出口 = 停机相 `ht`，头在 `▷`，右 = `[pad]` + 空白）。

## 3. 不变量（下一张卡直接抄）

```
Inv ds ws T c  :≡  ∃ J, c = ⟨⟨LxPh.sc, lxStart pad⟩,
     (regSeq sep ws).reverse ++ T.reverse ++ (expSeq mark pad blk ι ds).reverse ++ mark :: J, pad, []⟩
```
（即纸带 `J ++ [▷] ++ expSeq ds ++ regSeq ws ++ T ++ [pad]`，头 = pad，右带空）
假设：`∀ x ∈ ws, x ≠ ⊥ ∧ x ≠ ▷`、`∀ x ∈ T, x ≠ ⊥ ∧ x ≠ ▷`、`T ≠ []`、
`⊥ ≠ ▷`、`sep ∉ {⊥, ▷}`、`▷ ∉ range ι`。

初始态：`ws = 输入符号列`、`ds = []`、`T = [sep]`、`J = []`。

## 4. 步数账（每轮，`s = |ws|`，`k` = 已展开数）

| 段 | 步数 |
|---|---|
| `sc_run`（回扫 + fix） | `1 + (4s + |T| + 2)` |
| `lx` 两步 | `2` |
| `land_step_run` | `1 + (4 + 1 + (|R₂|+1+3))`，`|R₂| ≈ 4s + |T|` |
| `sc_run`（回位回扫） | `1 + (7 + |v| + 2)`，`|v| ≈ 4s + |T|` |
| `go_run8` | `8` |
| `ins1_run` | `|v| + 1 + 1` |

每轮 `≈ 16s + 3|T| + c`（`|T| = k`）⇒ `Σ_{k=1..L} (16(L−k+1) + 3k) = 8L² + 1.5L² + O(L) ≈ 9.5L²`
`≤ 16L² + 16L = transcribeCost L`（`L ≥ 1`）**闭合**。要落成 Lean：`land_multi_cost` 的
`Σ(2s+8)` 太窄，需新引理 `Σ_{i<L}(8(L−i)+3i+16) ≤ transcribeCost L`（`nlinarith` + `Finset.sum` 上界）。

## 5. 出口带形（诚实说明）

出口 = `J ++ [▷] ++ expSeq ds ++ [▷] ++ [pad]`（`ds` = 全部符号）——**含 `⊥⊥⊥` 分隔与
每轮的旧 `▷`**，不是 `encList4` 的裸 4 格串。所以 `hInterpB` 总装还需要一段**收尾压缩**
（删 `⊥`/`▷`，把块拼紧），或把「带 `⊥⊥⊥` 分隔的编码」直接接到下游（若下游吃 `bz`/`encLeft4`
的自带分隔格式，则无需压缩——需对 `InterpBTranscribeWide.stepPhaseIn` 的入口假设核一次）。

## 6. 剩余工作（估算）

* 轮引理（上面 §2 的 6 段拼接）：约 120 行，纯 `run_add` + 三个已证 `run` 闭式；无新想法。
* 折叠归纳：约 40 行（`List` 归纳 + `expSeq_append` + `T` 增长账）。
* 步数总账引理：约 25 行（`Finset.sum` + `nlinarith`）。
* ⚠️ 不要退回「无地标的 `backTM`」：停在最右空白正是障碍 B。
