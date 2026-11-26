# NOTES · `codeOracle` 路线收尾：两件算完了，但**接不上**（2026-11-26 夜）

接手 `NOTES_CODEOR_ROUTE.md` 的「卡在哪」两条。结论先说：

| 件 | 状态 |
|---|---|
| ② 空间单调（`runInSpace` 同 `c'` / `acceptsInSpace` 小⇒大） | **上一轮已经做完了**，在 `CodeEmit.lean`（`TM.runInSpace_some_mono_space` / `acceptsInSpace_mono_space`）。NOTE 那条是过时的 |
| ① `n^d + d ≤ padLen (d+1) n` | **本轮证完** → `PvsNP/SpaceMono2.lean` |
| ③ `PSPACE ⊆ OracleP codeOracle2` | **不是「只剩这两步」** —— 这两条只够一半，反方向是**假命题**，见 `PvsNP/BudgetGap.lean` |

## 一、证完的

`PvsNP/SpaceMono2.lean`（零 sorry，公理只三条白名单）：

* `pow_le_padLen (d n) (1 ≤ n) : n^d ≤ padLen d n`
  （`n < 2^(log₂n+1)` ⇒ `n^d ≤ 2^(d(log₂n+1)) ≤ 2^(m+2) ≤ blk ≤ padLen`）
* **`pow_add_le_padLen_succ (d n) (1 ≤ n) : n^d + d ≤ padLen (d+1) n`**
  * `n ≥ 2`：`d ≤ n^d`（`d ≤ 2^d ≤ n^d`），故 `n^d + d ≤ 2·n^d ≤ n·n^d = n^(d+1) ≤ padLen (d+1) n`
  * `n = 1`：`1^d + d = d+1`，而 `padLen (d+1) 1 = 6·2^(d+3) - 2 ≥ 2^(d+3) ≥ d+3`（`Nat.lt_two_pow_self`）
* `acceptsInSpace_eq_of_le_of_halts`：**双边版**（前提：小预算的运行真的停机）
  `runInSpace S t0 = some c'` + `halted c'` ⇒ `acceptsInSpace M x S' = acceptsInSpace M x S`

## 二、为什么 ③ 接不上（这是本轮的主要发现）

上一轮的计划是：打印机在非空输入上吐的预算 `S₁ = padLen (s.d+1) |x|`，而 `PSPACE` 口径是
`S₀ = |x|^(s.d) + s.d`；由 ① 得 `S₀ ≤ S₁`，再由 ② 得「`S₀` 接受 ⇒ `S₁` 接受」，于是认为两口径等价。

**第二步的反方向是假的**：`S₁` 接受 ⇏ `S₀` 接受。`acceptsInSpace` 在空间越界时返回 `false`，
所以一台在 `S₁` 里靠「多出来的空间」才接受的机器，在小预算是 `false`。

`PvsNP/BudgetGap.lean` 里给了**显式反例**（kernel `decide` 算出来的，零 sorry）：

* `ceTM`：`Fin 3` 状态、一路右移、读到空白就接受。
* `ceTM_acc_one : acceptsInSpace ceTM [true] 1 = false`（一步就撑到空间 2）
* `ceTM_acc_fortySix : acceptsInSpace ceTM [true] 46 = true`（`46 = padLen 1 1`）
* `acceptsInSpace_not_mono_space`：空间单调**没有**反方向（全称形式被这台机器打成 `false`）
* **`naive_padLen_bridge_fails`**：存在合法 `PSPACE` 见证 `s`（`s.d = 0`、`M = ceTM`、
  `L = {x | acc(ceTM,x,1)}`）与 `x = [true]`，使 `acc(s.M,x,padLen (s.d+1) |x|) = true` 但 `x ∉ L`。

也就是说：**同一个见证机**上，「链上预算 `padLen`」语言是 `PSPACE` 口径语言的**真超集**。
①+② 只能给 `L ⊆ 打印机语言`，给不出 `⊇`。

## 三、三条可能的修法（按代价排）

1. **改 `PSPACE` 的定义**（`SpaceSim.lean:130`）为标准 DSPACE 口径：要求见证机在 `S₀` 上**真的停机**
   （不是「跑不完就 false」）。有了这条，`acceptsInSpace_eq_of_le_of_halts` + ① + ②
   就把 ③ 变成纯装配（~几十行 + `ODecidesInTime.reindex`）。⚠️ 会动核心定义，
   `PSPACED_subset_PSPACE` 之类要补停机证明，需主会话拍板。
2. **打印机吐精确预算 `|x|^d + d`**（不吃 `padLen`）。技术上无障碍：`OracleP` 只看**时间**，
   机器可以在带上用「双指针来回扫」把一元块乘 `n`（`d` 轮），时间仍是 `poly`。
   但要在本仓库造「乘 n 块」的带子机器（`LenPrinter` 只有基础砖），估 **400–900 行**。
3. **建 clocked 解释器**（跑 `s.M` 带步数/空间上限）：这是切片义务那条也躲不掉的同一块，
   估 1500–2500 行。**两条 Prop 共用**，所以从全局看这才是正路。

## 四、状态

* `PvsNP/SpaceMono2.lean`、`PvsNP/BudgetGap.lean` 已 `lake env lean` 零报错；`Audit.lean` 已登记。
* 本批**没动** `Collapse.lean`，没碰 `CodePrinter.lean` / `CodeOracleRoute.lean`。
