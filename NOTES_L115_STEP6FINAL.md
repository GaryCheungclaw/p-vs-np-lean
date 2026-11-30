# L115 · `step6TM_run` 第二次总装：**零件齐 ≠ 接得上**，缺件确认在 S1/S2（帧引理）

日期：2026-11-30 · 交付：`PvsNP/UniversalStep6Final.lean`（**276 行**，`EXIT=0`，零 sorry）
`import` 五份段文件 + `UniversalEngineLift`；**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalStep6Final.lean` → `EXIT=0`（仅 `if_neg` 弃用 warning / 两个 unused 提示）。
`#print axioms`：本文件定理只依赖 `[propext, Classical.choice, Quot.sound]`。

---

## §0 出口判词

| 问题 | 答 |
|---|---|
| 五份段文件（S0/S4/S5/S6/S8）都绿吗？ | ✅ 逐个 `lake env lean` 复跑，`EXIT=0` |
| `step6TM_run` 拼成了吗？ | ❌ **没有**，而且**不是接线问题** |
| 卡在哪？ | **S1/S2**：引擎 `deltaEngine6` 的精确 `run` 只对 **`f6` 像带子**成立；布局含 `mkA`，**不是任何 `f6` 像带**（§1 机检） |
| 投影版够吗？ | ❌ `deltaEngine6_run_proj` 只给 `proj6` 相等，反推不出带子（L101 §2 已证否朴素 lift） |
| 引擎末步会吃锚吗？ | ✅ **会**（§2 机检新定理），但 `wAnchor` 一步就能补回（§7 机检）⇒ 真正缺的只剩**帧引理** |
| `K6` 变了吗？ | ❌ 不变：`K6b ≤ 11d+23`（§5 引用 L68 `K6b_le`），状态数仍 `(3d+5)+8+(3k+2w+8)+2` |

**一句话**：本轮把 L101 §2 的两条判断**重写成可引用的机器定理**，并新增两块真砖
（`wAnchor` 一步回锚、`symIdx∘f6∘e3` 值对齐），**把缺口从「一大片」压到「一条帧引理」**。

---

## §1 为什么布局喂不进 `deltaEngine6_run`（机检）

`deltaEngine6_run` / `_tape` 的输入形固定是 `cfgSym f6 c`：**整条带子都在 `f6` 的像里**。
而 `f6 = emb5 ∘ f5`，`f5` 的值域 ⊂ `{0,1,2}` ⇒ **像里永远没有 `mkA`**（`f6_ne_mkA`）。
`layOf6`/`layIso6` 必含 `mkA`。于是：

* `mkA_not_mem_map_f6 : mkA ∉ l.map f6`
* `mkA_mem_layOf6 : mkA ∈ layOf6 w d e L R`
* **`layOf6_no_f6_image : ¬∃ c, layOf6 w d e L R = tapeOf (cfgSym f6 c)`** ← 主结论
* `layOf6_no_f6_image_tape : layOf6 … ≠ t.map f6`

⇒ 任何「把布局直接代入 `deltaEngine6_run`」的写法**结构性不成立**（不是记账笔误）。

> 注：`tapeOf` 在本仓库里被 `Pigeonhole.tapeOf` 遮蔽（`: Cfg (Fin k) (Fin m) → List (Fin m)`）。
> 本文件一律显式写 `PvsNP.UnivFinS4.tapeOf`。**后续卡请注意，否则 `rw` 会神秘失败。**

## §2 引擎末步在锚上（机检）

`deltaEngine6 = mapTM f6 dec6 deltaEngineTM`；`delta_wr_done`：`wr q a (3w)` 相
`δ (wr q a (3w)) g = (haltAccept, g, stay)` —— **写回读到的符号**。抬到 `Sym6`：

* `deltaEngine6_delta_wr_done : δ (wr q a (3w)) g = (haltAccept, f6 (dec6 g), stay)`
* **`deltaEngine6_step_wr_done_mkA`**：`step ⟨wr q a (3w), l, mkA, rest⟩ = ⟨haltAccept, l, f6 none, rest⟩`
* **`deltaEngine6_wr_done_not_preserve_mkA`**：该步 ≠ `⟨haltAccept, l, mkA, rest⟩`
* `deltaEngine6_tape_wr_done_mkA`：摊平 = `l.reverse ++ f6 none :: rest`（**位置不丢、符号丢**）

⇒ `7w+3` 全跑会抹掉目标块右邻的 `mkA`，`decLay6` 直接崩（它靠锚分段）。
两条修法：(a) 早停 `7w+2`；(b) 布局在块右留一格空白。**都还没建**（见 §4）。

## §3 段状态表：`stay` 恰好闭，`right`/`left` 差一个 `sym` 字段（机检）

`layStep6` 用 `e := ⟨step.state, step.head, entryOf.dir⟩` 组新入口块 ⇒ 新 `T` 的 `sym` 字段
必须是**新头格内容**，而引擎 `wr` 写的是 `(entryOf).sym`（= `U.δ` 的写入符号号）。

* ✅ **`stepByEntry_stay_head`**：`dir = stay` 时 `(stepByEntry).head.val = (entryOf).sym`（恒等）
  ⇒ S3 不需要额外机，引擎输出**就是**目标块。
* ✅ **`symIdx_f6_e3`**：`symIdx (f6 (e3 s)) = s.val` ⇒ `symRecode` **值那一半是对的**。
* ❌ **`S5_gap_right`**（反例，机检）：`Ugap`（写 `1`、右移），`(stepByEntry).head.val = 0 ≠ 1 = (entryOf).sym`。
* ❌ **`S7_gap_left`**（镜像反例）：同上，左邻格内容成为新头。

⇒ L101 §3.2 标「待核」的那条**现已机检**：`dir ≠ stay` 必须**重编码 `sym` 字段**，
且**必须先让邻格贴到块右边界、再读它**（否则读到的邻格是 `mkA`——`symIdx mkA = 2` 语义错，
见 `NOTES_L109_SYMRECODE.md`）。顺序：**移位（S4/S6）→ 重编码（S5/S7）→ 回锚（S8）**。

## §4 还差什么（精确清单，按依赖排序）

| # | 缺件 | 依赖 | 估价 |
|---|---|---|---|
| G1 | **帧引理**：引擎在「左帧任意 `Sym6` + 右尾任意 `Sym6`」上的精确 `run`（`7w+3` 或 `7w+2` 早停） | 无（`delta_wr_done`/各相位引理已在 `Option Bool` 上帧通用） | 100–200 行 |
| G2 | 布局改版：块右留一格 `f6 none`（`layOf6'`）**或** 早停到 `wr q a (3w)` | G1 | 40–100 行 |
| G3 | 目标块写入顺序接线：`shift → symRecode → restore`（值那一半已好，§3） | G2、S4/S5/S6/S8 | 60–120 行 |
| G4 | 总装 `K6` 步（`recast` 链 + `decLay6_append_prefix` 前缀吸收） | G1–G3 | 100–200 行 |

**G1 是唯一真卡点**。本轮新增 `EngineFrame`（`Prop`，§7）把 G1 的**目标形**固定下来，供 L116 直接照抄：

```
(deltaEngine6 U w).run (7w+3) ⟨go1 0, L, f6 (some true), (bitsList …).tail.map f6 ++ rest⟩
  = ⟨haltAccept, (bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 none, rest⟩
```

**注意**：`L` 是 `Sym6` 列表（可含锚），`rest : List Sym6`。这条**不能**由 `deltaEngine6_run`
（要求 `cfgSym f6`）直接得出——`L` 里的 `mkA` 就是障碍。

**G1 的可行证明路线**（我评估过、没时间做完，写清给下一卡）：
1. 把 `deltaEngine_run` 的相位分解重切成 `7w+2`（末步 `wr_done` 单独拿走）；
2. 归纳不变量：`c.left = W ++ L₀`（`W` = 已写格，`L₀` = 原左帧）——**左帧只追加、不改写**；
3. 右尾 `rest` 靠「头不出窗口」论证（窗口 = 入口块 `3w` 格），**位置由相位引理给，不由 `CntAnch` 给**。

## §5 `K6` 账（不变）

`K6_unchanged : K6b k w d ≤ 11*d + 23`（`k,w ≤ d`，引用 L68 `K6b_le`）。
状态数**没加**：`K6 = (3d+5) + 8 + (3k + (2w+8)) + 2`（L53 目标账，本卡不动）。
⇒ 本轮**不给** `step6TM_run` 的步数，因为机器还没拼起来；只确认「拼起来也不会改状态数」。

## §6 结论与建议

* **不要再按「零件齐了就拼」这条路重试**——本轮机检证明拦路的不是接线，是 G1 帧引理。
* 建议下一卡 **L116 = 帧引理专项**（≤300 行）：只做 G1，目标直接写 `EngineFrame`（照抄 §4）。
  G1 一过，`dir = stay` 分支即可**完整**拼出（导航 + 引擎 + `wAnchor` + `decLay6_layStep6`），
  `right`/`left` 再做 G3 的移位-重编码接线。
* 本文件同时给出 `Step6Spec`（目标 `Prop`）与 `EngineFrame`（缺件 `Prop`），**都不声称成立**。
