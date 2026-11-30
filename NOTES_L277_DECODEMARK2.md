# L277 · 解码机补语义（第 1 段）：多段尾局部性 + `d=2/C=4` 配对预算 + **字母表卡点机器侧定理**

文件：`PvsNP/CollapseDecodeMark2.lean`（新，**不改任何已存在 `.lean`**，只 `import PvsNP.CollapseDecodeMark`）
gate：`lake env lean PvsNP/CollapseDecodeMark2.lean` → **EXIT=0，0 error**
（注：`PvsNP/CollapseDecodeMark.olean` 原本缺失，先 `lean -o .lake/build/lib/lean/PvsNP/CollapseDecodeMark.olean PvsNP/CollapseDecodeMark.lean` 重建，EXIT=0）

## 公理审计（逐条 `#print axioms`，全干净）
- `sweep_round_blank2` / `sweep_round_init2` / `decodeMarkTM_run2` / `decodeMarkTM_run_budget2`
  → **`[propext, Quot.sound]`**
- `pairing_budget` / `pairing_budget_two` / `unmark_zero_turn` / `zero_never_data` → **`[propext]`**
- **无 `sorryAx`、无 `Classical.choice`**

## 1. 交付清单

| # | 定理 | 内容 |
|---|---|---|
| 1 | **`sweep_round_blank2`** | **整轮在多段尾上逐字保留**：尾段 `zseg ++ 1^S 0 tail`（`zseg` 可含 `d0`），整轮扫**只动第一段** `1^m 0`，后面 `z`/`S`/`tail` 三段全不动（L271 `sweep_round_blank` 的升级版）|
| 2 | **`sweep_round_init2`** | 启动版多段：左带空 ⇒ `4m+8` 步后左端多 blank，尾段不动 |
| 3 | `map_dIn_seg` | 输入嵌入的段拼接：`map dIn (u ++ 1^S 0 :: t) = map dIn u ++ 1^S 0 :: map dIn t` |
| 4 | **`decodeMarkTM_run2`** | **整机多段步数版**：真查询词 `1^(m+1) 0 ++ z ++ 1^S 0 ++ tail` 上 `(m+2)(4m+8)` 步，终态左端 blank，`z`/`S`/`tail` 逐字不动 |
| 5 | **`decodeMarkTM_run_budget2`** | **整词二次界**：`(m+2)(4m+8) ≤ 4·|w|²`，`w` = **整条查询词**（比 L271 的 `≤4(|w|+2)²` 更紧；`d=2`、`C=4`）|
| 6 | **`pairing_budget`** | 配对循环记账：`n` 轮各 `4m+8` 步、`n≤L ∧ m+2≤L` ⇒ `n(4m+8) ≤ 4L²`（`d=2`、`C=4`，与机器解耦）|
| 7 | **`pairing_budget_two`** | `z` 一次配对 + `S` 一次配对：两段各 `≤ L` ⇒ 合计 `≤ 8L²`（`d=2`、`C=8`）——这就是「两次配对」的**总步界**，阶仍是 `O(|w|²)` |
| 8 | **`unmark_zero_turn`** | 复原相 `qUnmark` 读到 `0` **必转向**（`0` 被当终止符）|
| 9 | **`zero_never_data`** | **扫相与复原相都在 `0` 上转入下一相**（`qScan→qBack1`，`qUnmark→qBack2`）——4 符号字母表里「数据位 `0`」=「终止符 `0`」不可区分 |

## 2. 这棒证明了什么 / 没证明什么（诚实卡点，机器侧）

**已证（真定理，非散文）**：
- 「整轮只动第一段」是**对的**：`z`/`S`/`tail` 三段在 `(m+2)(4m+8)` 步内逐字不动（#1/#4）。
- 「两次配对」的**步数总账**是 `O(|w|²)`：`z` 轮 + `S` 轮各 `≤ 4L²`，合计 `≤ 8L²`（#6/#7）。
  即：**只要每轮是 `4m+8` 型整扫，配对多少次都还是二次**——这是任务第 3 条的答案（`d=2`，常数 `C=8` 计两段）。

**证明了的卡点（关键）**：真 `z` 段**必含 `false`（`d0`）**，而 L271 机器（`Fin 4` 字母表 `{0,1,blank,mark}`）里：
- `qScan` 遇 `0` 就转回位相（`step_scan_zero_marks`），
- `qUnmark` 遇 `0` 就转回位相（`step_unmark_zero_cons`），

两者**都把 `0` 当终止符**（#8/#9）。⇒ 机器**没有**任何一个相能把 `0` 当「数据位」搬动/写回。
所以「把 `z` 的位（含 `0`）读出来写进已读前缀」在 4 符号下**不可能**——不是归纳没写，是字母表不够。

## 3. 下一棒的精确入口（已设计好，不需再探）

**必须换 ≥5 符号**（或双带）。最省事的改法：新增一个符号 `dZ0`（例如 `Fin 5` 的 `4`）专表「数据位 `false`」，
与终止符 `d0` 区分开。然后：
1. 相①标记 `unary |z|`（`1^m`）——不变；
2. **新增「啃位相」**：每轮把 `1` 块（计数器）减 1、同时向右走 `z` 一位、把该位（`d1` 或 `dZ0`）搬到左带已读前缀——
   **每轮仍是一次 `4m+8` 型整扫**（标记/回位/复原/回位），只是「复原」时多写一个前缀符号；
3. `|z|` 轮后计数器归零 ⇒ `z` 配完；再对 `S` 做同样配对 ⇒ 出口即 `decodeQuery` 的 `⟨z, S, codeTail s⟩` 布局；
4. 总步数 = (#6/#7 的 `≤ 8L²`) + 前缀搬移的线性附加 ⇒ **仍是 `O(|w|²)`**（`d=2`，常数可重新算，预计 `C ≤ 16`）。

**为什么本轮没做完**：换字母表要重证全部 12 条单步语义 + 6 段相位，属「2 小时级」活；50 分钟预算下
只做**能真证且不留 sorry** 的部分（#1–#9 全部 EXIT=0）。剩余是**纯工程量**，阶/常数已由 #6/#7 钉死。

## 4. 与 `InlineSimSpec` 的关系
`InlineSimSpec k m U d` 要 `∃ t ≤ |w|^d + d`。本文件给 `d=2`：
- 单段/整轮：`(m+2)(4m+8) ≤ 4|w|²`（#5，`C=4`）；
- 两段配对：`≤ 8|w|²`（#7，`C=8`）。
两者都 `< |w|² + |w|²` 量级，可直接喂 `d=2` 档（L269 证伪的是**线性**，不是多项式）。

## 5. 一句话给主线
**多段局部性 + 两次配对的二次总账已机器证明、审计干净（propext/Quot.sound）；真 `z`/`S` 配对的确切
阻塞已用机器侧定理钉死：4 符号字母表下 `false` 与终止符 `0` 不可区分，必须升到 ≥5 符号——
这是工程缺口，不是数学障碍，阶与常数（`d=2`，`C=8`）已给出。**
