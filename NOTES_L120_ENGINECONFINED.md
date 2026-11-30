# L120 · `EngineConfined`：判词 —— **它是假的**

日期：2026-11-30 · 交付：`PvsNP/UniversalEngineConfined.lean`（**218 行**，`EXIT=0`，零 sorry）
`import PvsNP.UniversalEngineFrame` + `UniversalDelta`；**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalEngineConfined.lean` → `EXIT=0`（只剩 linter 未用变量提示）。
`#print axioms`：只依赖 `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）。

---

## §0 出口判词

| 问题 | 答 |
|---|---|
| L117 的 `EngineConfined` 证了吗？ | ❌ **它是假的，证不出**（本卡机检反例：`engineConfined_false`） |
| 为什么假 | `i = 0` 时左栈 = `L.map dec6`，长恰 `|L|`；`EngineConfined` 要 `> |L|`，只能靠 `L = []`。**对任意非空左帧直接失效** |
| 根子在哪 | L117 的 `mapTM_run_frame` 侧条件 `left.length > Lp.length` 太强。起点 `X = []` 时左长 = `|Lp|`，它的归纳在 `hX0 : X = [] → Lp = []` 处需要这条，`>` 在 `i=0` 就给不出 ⇒ 只能 `Lp = []` |
| 结果 | `engineFrame'_of_engineConfined` 对非空左帧**空真**，对装配没用（它把一个假的中间命题当门） |
| 该改成什么 | `EngineConfinedS`（§2，条件落在 `step` 上：「每走一步后左右仍 ≥ 帧长」）。`≥` 版 `EngineConfinedG` 是它的推论（`confinedS_imp_confinedG` 已机检） |
| 已机检的正面结果 | ① `back` 相「位置 = 计数器」**精确**（`back_phase_left_len`）；② 帧是 `f6` 的像时**根本不需要禁闭**（`engineFrame_image`，§5） |

---

## §1 反例（机检）

```lean
theorem engineConfined_false (he he' hq ha) : ¬ EngineConfined k w U q a d0
-- 取 L = [mkA]，看 i = 0：要求 `1 > 1 ∨ [mkA] = []`，两条都假
```

**结论**：L117 §4 写的「唯一剩余义务」不可满足。别再花力气证它；要么改条件，要么换路线。

---

## §2 两处修正形（`Prop` 定义，非公理）

* `EngineConfinedG`：`∀ i ≤ 7w+3, |left_i| ≥ |L| ∧ |right_i| ≥ |rest|`（`≥`，`i=0` 可取等号）。
* `EngineConfinedS`：`∀ i < 7w+3`，**每步之后** `step` 的左右长仍 `≥` 帧长（`L = []` / `rest = []` 退化为平凡）。

**为什么帧引理要 `step` 版而不是点态 `≥`**：`mapTM_step_frame` 在 `X = [] ∧ dir = left` 分支里要 `Lp = []`；
点态 `≥` 在 `X = []` 时恒真（`|left| = |Lp|`），给不出「这一步不是左移」。只有「**这一步之后**左长仍
`≥ |Lp|`」与 `X = []` 合起来才能逼出 `Lp = []`（左移会吃掉一格 ⇒ `< |Lp|`）。所以正确条件是落在 `step` 上。

机检：`confinedS_imp_confinedG`（`step` 版 ⇒ 点态版，一维归纳 `len_ge_of_step_gen`）。

---

## §3 已证单相：`back` 相「位置 = 计数器」（机检）

`back q a` 进入时 `r = 2w`；`back_phase_left_len`：从 `⟨back q a |Lb|, Lb ++ l0, h, r⟩` 走 `j ≤ |Lb|` 步，

```
|left| = (Lb.drop j).length + |l0|
```

`j = |Lb|` 时恰为 `|l0|` ⇒ **永不小于帧长**、到不了 `-1`（头一直踩窗口格）。这就是 L117 §4「位置 = r」的机器版。

---

## §5 免禁闭的替代路：**帧是 `f6` 的像时，什么都不用证**

L117 之所以要禁闭，是因为它要「帧含任意锚」。但若左帧整条是 `f6` 的像（`L = L0.map f6`），
`deltaEngine6_run`（`UniversalStep6.lean:54`，由 `mapTM_run + deltaEngine_run` **无条件**得出）直接给结论。
本卡 `engineFrame_image`：

```lean
run (7w+3) ⟨go1 0, L0.map f6, f6 (some true), (bits e).tail.map f6 ++ f6 none :: rest0.map f6⟩
  = ⟨haltAccept, ((bits e').reverse ++ L0).map f6, f6 none, rest0.map f6⟩
```

**零禁闭前提**（只有 `EntFits` / `q+2<w` / `a+2<w`）。
⇒ 装配若能把左帧安排成 `f6` 的像（即帧里不放裸锚 `mkA/mkB`），帧引理**已经证完**，不需要 `EngineConfined` 的任何版本。
若装配**必须**在帧里放裸锚（L115 `wAnchor` 在头格写 `mkA`），才需要走 §2 的 `EngineConfinedS` + 修正版帧引理。

---

## §6 下一卡要接的（若坚持锚帧版）

1. 重写一步引理 `mapTM_step_frameS`：把 `hX : X = [] → Lp = []` 换成「本步之后左长 `≥ |Lp|`」，
   在 `left ∧ X = []` 分支里**当场**由长度条件逼出 `Lp = []`（约 50 行，照抄 `mapTM_step_frame` 改一处）。
2. 归约 `mapTM_run_frameS`（约 80 行，同 L117 归纳，喂新条件）。
3. 证 `EngineConfinedS`：按相位四段各一条「位置」归纳 —— `go1/go2/skip`（右移，左长单调增）、
   `back`（**本卡 §3 已证**）、`wr`（左长 = `|l| + min t (3w)`，末步 `t = 3w` 是 `stay`）、右侧全程 `≥ |rest|`。
4. 或者直接采用 §5：把布局的帧改成 `f6` 的像，**跳掉 1–3**。
