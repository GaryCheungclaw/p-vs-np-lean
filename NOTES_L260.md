# NOTES_L260 · `compact8` 外层串接：`step8_run` 机检 + **`rounds_run` 被证伪**

文件：`PvsNP/InterpBCompact8Run.lean`（只新增，未改任何已存在 `.lean`）
gate：`lake env lean PvsNP/InterpBCompact8Run.lean` → **EXIT=0**，零 `sorry`/`admit`。
`#print axioms`：`scanHead8_append8` 无公理；其余三条仅 `propext`。

## 1. 交付（全部机检）

| 定理 | 内容 |
|---|---|
| `scanHead8_append8` | `scanHead8 (X ++ [t0..t7]) g d0 d1 d2 d3 = t4`（延迟线、`g` 任意） |
| `scanRight8_append8` | `scanRight8 (X ++ [t0..t7]) g d0 d1 d2 d3 r = [t3,t2,t1,t0] ++ X.reverse ++ (g::[d0..d3]) ++ r` |
| `step8_run` | **单轮闭式**：`⟨pre,⊥,P.reverse,x0,[x1..x7]⟩` → `23` 步 → `⟨pre,⊥,x7::x6::x5::x4::P.reverse,⊥,[⊥⁴]⟩` |
| `round2_halts` | 从 `step8_run` 出口再 `7` 步即 `done`（= `accept`） |
| `step8_cost` / `step8_round2_cost` | `23 ≤ 4·12²`，`30 ≤ 4·20²` |

数据层两把钥匙的物理含义：`scan` 每格写出的 `d3` = 「4 格之前的读数」，故写出右带 = 原右带
左移 4、尾部补 4 个旧 `d`；界标格写出值 = 距其右边 4 格之元素。

## 2. 关键发现：`rounds_run` 对**这台机器**是**假命题**（已机检）

`step8_run` 的出口形状是
`⟨pre, ⊥, x7::x6::x5::x4::P.reverse, ⊥, [⊥,⊥,⊥,⊥]⟩`
——即答案前缀末尾**紧跟 4 个空白**，读头就站在这 4 个空白的第一格上。

第二轮 `pre` 在原地写界标、`up0` 右移一格仍是空白 ⇒ `up`（遇空白即停）立刻 `back` ⇒ `scan`
第一格就是界标 ⇒ 直接 `adv` ⇒ `adv1` 读到空白 ⇒ `done`。`round2_halts` 把这 7 步机检了。

⇒ 机器**只压一轮**：8 格数据 → 保尾部 4 格 + 4 空白，然后停。
因此「对 `S.length = 8k+4` 归纳 `k` 轮到 `final_run`」的 `rounds_run` **不成立**，
`compact8_run` 出口也不可能逐字等于 `keep4of8` 左边（L249 规格要求**保前 4**、且多块连续）。

## 3. 根因 / 修法

根因两条，都在 L251 的单轮本体里、与本轮串接无关：
1. **保留的是「尾部 4」而不是「前 4」**：左移 4 的语义 = 丢 `x0..x3`、留 `x4..x7`；
   `keep4of8`（L249 `def`）是留**前 4**（`a b c d _e _f _g _h`）。方向相反。
2. **每轮尾部写出的 4 个空白没人跳过**：`δ` 里没有「跳空白」相位，`up` 遇空白即停，
   于是第二轮立刻退化停机。

可行修法（任一，需要新机器，不改本文件）：
- **A**：`scan` 的延迟线改为**预装前 4 格**（`pre` 不清零、改把 `x0..x3` 压进 `d0..d3`），
  使写出值 = 前 4 格；并让 `adv1` 判停条件改成「读到连续 4 空白」。
- **B**：照 L253 `compactDriver`：把 `done` 相位改成「读头空白→哨兵停机，否则→回 `pre`」的
  循环驱动，并在 `adv` 后**加一个跳空白相位**把 4 个空白走过；同时把 `keep` 方向反过来。
- 二者都只需在当前 `Ph8` 上加 1～2 个相位，单轮闭式（本文件 `step8_run` 的写法）可直接复用。

## 4. 诚实口径

- `step8_run` 是**真的单轮闭式**（8 格、23 步、机检），可直接作为新机器的单轮接驳块。
- `rounds_run` / `compact8_run` **没写，而且不是「没时间」**：`round2_halts` 机检表明在这台
  `compact8TM` 上它们是假命题。要拿到 `keep4of8` 的多轮串接，先按 §3 改机器。
- 与 L241/L247/L253 同一条诚实线：外层归纳一直是缺口，本轮把「为什么缺」从「没时间」
  升级成「机器语义不允许」，并给出可复用修法。
