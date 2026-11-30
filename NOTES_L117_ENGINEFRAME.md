# L117 · G1 帧引理：`deltaEngine6` 在「任意 `Sym6` 左帧 + 任意右尾」上的 run

日期：2026-11-30 · 交付：`PvsNP/UniversalEngineFrame.lean`（**332 行**，`EXIT=0`，零 sorry）
`import PvsNP.UniversalStep6` + `PvsNP.UniversalEngineLift`；**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalEngineFrame.lean` → `EXIT=0`（只有 `if_neg` 弃用 / linter 提示）。
`#print axioms`：本文件定理只依赖 `[propext, Classical.choice, Quot.sound]`。

---

## §0 出口判词

| 问题 | 答 |
|---|---|
| `EngineFrame` 证了吗？ | ❌ **没有**，但**降到了唯一一条禁闭条件** `EngineConfined`（§3/§4），并**修掉了 L115 目标形的两个 bug** |
| 步数 | **`7w+3`**（末步 `wr q a (3w)`，`dir = stay`）；早停 `7w+2` 版**未做**（要切 `wr_run` 的最后一步，见 §5） |
| 锚吃没吃 | **不吃**——只要头不出窗口：末步写回 `f6 (dec6 头格)`，头格是窗口格或哨兵格（全在 `f6` 像里）⇒ 写回 = 原值。头若真踩到锚才抹平（L115 `deltaEngine6_step_wr_done_mkA`） |
| `EXIT` | **0** |

---

## §1 L115 `EngineFrame` 有两处 bug（本轮机检/结构分析）

L115（`UniversalStep6Final.lean:263`）写的目标形：

```
run (7w+3) ⟨go1 0, L, f6 (some true), (bitsList w e).tail.map f6 ++ rest⟩
  = ⟨haltAccept, ((bitsList w e').map f6).reverse ++ L, f6 none, rest⟩
```

1. **少了哨兵格 `f6 none`**。窗口 `3w` 格；末相 `wr q a t` 要 `t = 3w` 才结束，那一步**踩在窗口右侧
   相邻那一格上**（`Option Bool` 版就是 `none :: post` 里的 `none`）。所以右侧必须是
   `(bitsList w e).tail.map f6 ++ f6 none :: rest`（窗口 + 哨兵 + 尾巴）。
   长度账：输入 `|L|+3w+|rest|`、输出 `|L|+3w+1+|rest|`，而 `TM.move` 只在**两端**补空白、从不中间插入
   ⇒ 取 `L = [mkA]`、`rest = [mkA]` 时结构上不可能相等（与引擎实现无关）。
2. **少了前提**：`EntFits w e`、`EntFits w e'`、`q+2 < w`、`a+2 < w`。缺了它们 `w` 小时引擎直接
   `haltReject`，等式不成立（`deltaEngine_run` 本来就带这些前提）。

改正形 = 本文件 `EngineFrame'`（`L` 是**存储序**左帧，即 `tapeOf` 里要 `reverse` 的那段）。

---

## §2 本轮机检的四块砖

| # | 定理 | 内容 |
|---|---|---|
| 1 | `engineFrame_proj` | **相位分解（模 `dec6`）**：`7w+3` 步后状态 = `haltAccept`、头 `dec6 = none`、左 `= win'.reverse ++ L.map dec6`、右 `= rest.map dec6`，**帧形状任意** |
| 2 | `mapTM_step_frame` | 通用 `mapTM` **一步**：Sym6 侧 `⟨X.map f ++ Lp, f a, Y.map f ++ Rp⟩` 与投影侧 `⟨X ++ Lp.map g, a, Y ++ Rp.map g⟩` 同步，`(X,Y)` 按 `dir` 变 `(tail/cons)`，帧一字不动 |
| 3 | `mapTM_run_frame` | 上条的 **`n` 步版**（归纳）：只要每步都「不出窗口」（长度条件），两边全程同步、帧全程不动 |
| 4 | `engineFrame'_of_confined` / `engineFrame'_of_engineConfined` | **归约**：`EngineFrame'` ⟸ 两条长度条件（= `EngineConfined`） |

关键点：`mapTM_step_frame` 里的帧 `Lp`/`Rp` 是 **`Sym6` 侧任意列表（可含锚）**；它们只被 `TM.move`
「挪到旁边」，从不被写 ⇒ 锚全程无损。这就是 NOTES_L115 §4 要的「左帧只追加、不改写」的机器版。

---

## §3 剩下的唯一义务：`EngineConfined`

```
EngineConfined k w U q a d0 := ∀ …, (∀ i ≤ 7w+3, |left_i| > |L| ∨ L = []) ∧ (∀ i ≤ 7w+3, |right_i| > |rest| ∨ rest = [])
```

即：投影机 `deltaEngineTM U w` 跑 `7w+3` 步期间**头不出窗口**（左不穿帧、右最多踩哨兵格）。
`EngineConfined → EngineFrame'` 已机检（`engineFrame'_of_engineConfined`）。**没有别的缺口。**

## §4 卡在哪一相（人工分析，没时间机检）

* **左**（唯一风险）：只有 `back q a r` 会左移。进入时 `r = 2w`、位置 `2w`；每步 `r -= 1`、位置 `-= 1`。
  不变量「**位置 = `r`**」⇒ 恰好回位置 `0`（窗口首格）转 `wr`，**到不了 `-1`**。
* **右**：只有 `wr q a t` 的末步 `t = 3w` 可能越界，但它 `dir = stay`（`delta_wr_done`），位置恰在哨兵格、**不前进**；
  `t < 3w` 的 `wr` 步都右移、位置 = `t ≤ 3w`。
* 两相都只需要一条「**位置 = 计数器**」不变量（相位引理里隐式用过）。这就是 L115 NOTES §4
  「窗口位置由相位引理给」的确切含义。

**下一卡建议（L118）**：只做 `EngineConfined`，按相位四段
（`go1/go2` 计数器界、`skip1/skip2` 段内右移、`back` 的「位置 = r」、`wr` 的「位置 = t」），
每段一条 `∀ i ≤ k, |left|/|right|` 的长度引理 + 段内单调性 ⇒ 拼起来 100–200 行。

## §5 `7w+2` 早停版（没做，路线写清）

`deltaEngine_run` 的分解是 `7w+3 = w + (w + (1 + (2w + (1 + (3w+1)))))`；早停 `7w+2` 就是把最后
`wr` 段的 `3w+1` 换成 `3w`（`wr_run` 对步数是参数，但 `deltaEngine_run` 内部 `show` 用了固定形状）。
⇒ 需要复制一遍 `deltaEngine_run` 的 `rw` 链并把末段步数改掉（~90 行）。早停的价值：哨兵格不动
（若布局在块右放的是 `mkA` 而不是 `f6 none`，就必须用早停版 + `wAnchor` 之外的方案）。

## §6 结论

* **不要再试图直接把布局代入 `deltaEngine6_run`**（结构性不可能，L115 §1 已机检）。
* 缺口已从「一条帧引理」精确成「**一条禁闭条件**」，且禁闭的**目标形**（`EngineConfined`）与
  **归约定理**都已机检。L118 只需证 `EngineConfined`。
