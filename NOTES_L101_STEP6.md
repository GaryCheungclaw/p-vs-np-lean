# L101 · `step6TM_run` 总装尝试：先交判断（含一条机器级证否）

日期：2026-11-30 · 交付：`PvsNP/UniversalStep6Assemble.lean`（**164 行**，`EXIT=0`）+ 本 NOTES
`import PvsNP.UniversalIsolate`，**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalStep6Assemble.lean` → `EXIT=0`（仅 `if_neg` 弃用 warning，与 L83/L88/L92/L97 同款）。
`#print axioms`：本文件所有定理只依赖 `[propext, Classical.choice, Quot.sound]`。

---

## §0 出口判词

| 问题 | 答 |
|---|---|
| L97 §5.6 说「δ 引擎是 `step6TM_run` **唯一**真缺口」成立吗？ | ❌ **不成立**（三处不对，见 §1–§3） |
| `deltaEngine6_run_proj`（L83，零前提）够用吗？ | ❌ **不够**；而且「把 `run` 的落点逐字搬进锚世界」是**假命题**——**本卡机检证否**（§2） |
| `step6TM_run` 拼成了吗？ | ❌ **没拼**。缺件 3 组 + 总装，造价 **约 600–1000 行**（§4），远超本卡 300 行预算 |
| 有正面收获吗？ | ✅ 两条：**(i)** 「摆头/回绕段」这个缺件**可以彻底删掉**（§3.3）；**(ii)** 引擎最后一格会吃锚，这是硬约束，定了布局与引擎步数（§2） |

---

## §1 核对 1：引擎**机器不缺**

`deltaEngine6`（L68，`UniversalStep6.lean:49`）已建成：`= mapTM f6 dec6 deltaEngineTM`，`7w+3` 步，
`deltaEngine6_run / _tape / _steps / _space` 全在（前提：整条带子都是 `f6` 的像 + 头在入口首格）。
L83 又给了 `deltaEngine6_run_proj`（**零前提**、任意带子、任意步数）。

⇒ 「缺一台 δ 引擎」是**假的**。缺的是**精确落点**（不是控制流）。

## §2 核对 2（本卡机检）：投影 lift **不够**，且朴素 lift 是**假命题**

L83 §关键点 4 自己承认：「投影只丢了锚的位置信息，重建真实落点需要锚在哪儿」——即 `_run_proj` 只给
`proj6 (结果) = 应有结果的投影`，**不能反推带子**。本卡进一步把「照着 `deltaEngine6_run` 抄一个锚版」
这件事**证否**了（`UniversalStep6Assemble.lean` §1–§3，全部机检）：

1. **末步是「写回」而不是「只读」**。`delta_wr_done`：`δ (wr q a (3w)) g = (haltAccept, g, stay)`；
   经 `mapTM f6 dec6` 抬升后写回值恒为 `f6 (dec6 g)`（`mapTM` 的定义，`rfl`）。
   对锚 `g = mkA`：`dec6_mkA : dec6 mkA = none` ⇒ 写回 `f6 none` = **空白**。
2. 于是（本卡主定理，机检）：
   `deltaEngine6_step_wr_done_mkA : step ⟨wr q a (3w), l, mkA, rest⟩ = ⟨haltAccept, l, f6 none, rest⟩`
   `deltaEngine6_wr_done_not_preserve_mkA : … ≠ ⟨haltAccept, l, mkA, rest⟩`
   `deltaEngine6_wr_done_tape_mkA : tapeOf (该步) = l.reverse ++ f6 none :: rest`
3. `deltaEngine6_run` 的落点是 `⟨haltAccept, bits.reverse ++ pre, none, post⟩`——**头正停在这一格**
   （`deltaEngine6_tape` 的 `… ++ bits ++ [none] ++ post`）。所以这一格就是「入口块右侧紧邻那一格」。
4. `layOf6` / `layIso6` 的入口块右侧**就是 `mkA`**（`layOf6 = … mkA :: ent6b w e ++ mkA :: …`）。

⇒ **把引擎 `7w+3` 步直接跑在 `layIso6`/`layOf6` 的入口块上，块右侧那个 `mkA` 会被抹成空白**，
锚计数从 2 掉到 1，`decLay6` 直接崩（它靠锚分段）。**任何「逐字 lift」都必须先解决这一格。**

**两条真修法**（都要再做一次工作，不是免费的）：
* **(a) 引擎早停一步**：跑到状态 `wr q a (3w)`（`7w+2` 步）就停，最后那一格只被读数、不被写。
  机检支撑：`deltaEngine6_step_wr_go`（`wr` 相非末步，见下）已把「写的是 `f6 (some (bitAt …))`、
  左帧 `l` 原样保留」写成帧通用的定理（`l`、`rest` 任取，可含锚）。
  代价：`deltaEngine_run` 的相位分解要重切成 `7w+2`，估 **40–80 行**。
* **(b) 布局在入口块右侧留一格可牺牲空白**：`… mkA :: ent6b w e ++ f6 none :: mkA' :: …`，
  即把 `layIso6` 再改一版（`layIso3`？），多一格位移，解码引理要重证一格，估 **60–100 行**。

**无论哪条**，都还要**帧引理**（块内纯、块外任意、头不出窗口，`left = X ++ pre` 形式）才能把
`pre/post : List (Option Bool)` 放宽成 `List Sym6`。这是 L74/L77 一路刻意回避的「下标簿记」，
估 **100–200 行**。本卡的 `deltaEngine6_step_wr_go` 是这条路的**第一块砖**（帧通用、机检、零 sorry）。

## §3 核对 3：段清单（每个 `dir` 分支各一条）——**缺的不止引擎**

目标（逐字来自定义，非猜测）：`tapeOf (总装落点)` 要满足
`decLay6 k w d (tapeOf 落点) = some (cfgSym e3 (stepByEntry U q a L R))`，
即落点骨架 = `pre' ++ mkA :: T' ++ mkA :: R' ++ mkB :: L' ++ [mkB]`，
其中 `T'` 前 `3w` 格解出 **`e = ⟨newstate, newhead, dir⟩`**（`layStep6` 的逐字构造），
`R' = newright.map e3`、`L' = newleft.map e3`（`stepByEntry` 的逐字结果）。

| # | 段 | 逐字要求 | 状态 |
|---|---|---|---|
| S0 | 导航 | 头从 0 号格右走到入口 `T` 首格 | ✅ `navTM n` + 闭式（L68 §5） |
| S1 | 引擎 | 入口 `(q,a)` → `entryOf U q a` | ⚠️ 机器 ✅（L68）、投影 ✅（L83）、**锚世界精确落点 ❌**（§2），且朴素版被证否 |
| S2 | 布局/早停 | 引擎末格不许吃锚 | ❌ 需 (a) 或 (b)，§2 |
| S3 | `dir = stay` 收尾 | `newleft = L`、`newright = R`、`newhead = sym` ⇒ **入口块不动** | ✅ 只等 S1/S2 |
| S4 | `dir = right` 移位 | `newright = R.tail`、`newleft = sym :: L` | ⚠️ 用 `asymShift`+`asymFillTail`（L97）**方向对**，`pad` 符号已解耦可写 `sym`；段件 ✅，**接线 ❌** |
| S5 | `dir = right` 头符号 | 新 `T'` 的 `sym` 字段 = **`R[0]`**（相邻格内容，**不是** `U.δ` 的 `sym`）⇒ 引擎写不出来 | ❌ **新发现**，需「按源格重编码 `sym` 字段」机，估 100–150 行（见 §3.2） |
| S6 | `dir = left` 镜像移位 | `newright = sym :: R`、`newleft = L.tail`、`newhead = L[0]` | ❌ `asymShiftR` **L97 自认未建**（同向机 `asymShift` 的逐字镜像，5 条 step 引理，估 ~120 行） |
| S7 | `dir = left` 头符号 | 新 `T'` 的 `sym` 字段 = `L[0]` | ❌ 同 S5 |
| S8 | 回锚 | `R`/`L` 段右界锚复位 | ✅ `restore_right_mkA`（L92）、`asymCycle4_run` 第四段（L97） |
| S9 | 摆头 / 回绕 | **不需要**（见 §3.3） | ✅ **删掉** |
| S10 | 总装 | 8–10 段 `recast` + `run_add` + `tapeOf` 衔接 + 前置（`EntFits`/块纯度/窗口）层层传递 | ❌ ~200–300 行 |

### §3.2 为什么 S5/S7 是真缺件（读定义，**未机检**，标「待核」）

`stepByEntry M q a l r = TM.move M ⟨dst⟩ l ⟨sym⟩ r dir`，
而 `TM.move … .right` = `⟨dst, sym :: l, b, r'⟩`（`r = b :: r'`）⇒ **新头 = `r` 的第一格 `b`**，
**不是** `sym`。而 `layStep6` 用 `e := ⟨newstate, stepByEntry.head, dir⟩` 组新入口块 ⇒
新 `T'` 的 `sym` 字段必须解成 `b`（相邻格内容），而引擎 `wr` 相只写 `entryOf U q a` 的三个字段
（`sym` 那栏是 `U.δ q a` 的 `sym`）⇒ **`dir ≠ stay` 时新入口块 ≠ 引擎输出**。

> 这条是**读 `stepByEntry` / `layStep6` / `decLay6_layOf6` 的定义**得出的，本卡**没有机检**
> （机检它需要一个「把某格的值写成某字段」的机，正是缺件本身）。**若主线认为存在别的摆法绕过
> （例如不再用「入口块 = 头格」的编码），请指出——本卡不把它写成已证定理。**

### §3.3 「摆头/回绕段」可以删掉（本卡结论，L68 §3 起过头，L77 §3 仍列着）

`decLay6` 只看**第一个 `mkA` 起**的骨架，且 `decLay6_append_prefix`（前缀任意、只要不含 `mkA`）。
总装落点里，头右侧没动过的 `mkA` 仍然在平铺带子上（`tapeOf = left.reverse ++ head :: right`）
⇒ **头不必回到 0 号格**，只要头停在**第一个 `mkA` 右侧**且骨架对，解码就成立。
所以 L68 §2.3 第 5 条 / L77 §3 的「摆头段」**不是缺件，是多余要求**。少一段机（`d+5w` 格左走）。

---

## §4 造价总账（→ 这就是「本卡不开工」的理由）

| 缺件 | 估行数 | 依据 |
|---|---|---|
| 帧引理（引擎块外任意） | 100–200 | §2，L74/L77 一路回避的下标簿记 |
| 引擎早停 `7w+2` 或布局留白一格 | 40–100 | §2 (a)/(b) |
| `sym` 字段按源格重编码（`dir ≠ stay`） | 100–150 | §3.2 |
| `asymShiftR` 镜像（`dir = left`） | ~120 | L97 §1「诚实条目 2」 |
| 总装（10 段接线 + 前置传递） | 200–300 | §3 |
| **合计** | **≈ 600–1000 行** | > 本卡 300 行预算，且每块都是**独立可验证的子卡** |

**建议切卡顺序**（每卡都 ≤300 行、可独立 gate）：
1. **L102 帧引理**：`deltaEngine6` 的「块内纯、块外任意」精确 `run`（用本卡 §2 的 `step_wr_go` 作砖）。
2. **L103 `sym` 重编码机**：读一格、写 `padU w` 到 `sym` 字段（`dir ≠ stay` 要）。
3. **L104 `asymShiftR`**：L97 `asymShift` 的逐字镜像（5 条 step + 主定理 + 四段链）。
4. **L105 总装**：10 段接线，出 `step6TM_run`。

---

## §5 本卡交付清单（全部机检，零 sorry / 零 admit / 零新 axiom）

`deltaEngine6_accept` · `deltaEngine6_reject` · `deltaEngine6_blank` ·
`deltaEngine6_delta_wr_done` · `deltaEngine6_delta_wr_go` ·
**`deltaEngine6_step_wr_go`**（帧通用：`l`、`rest` 任取、可含锚）· `deltaEngine6_step_wr_done` ·
`deltaEngine6_step_wr_done_mkA` · `deltaEngine6_step_wr_done_mkB` ·
**`deltaEngine6_wr_done_not_preserve_mkA`** · **`deltaEngine6_wr_done_not_preserve_mkB`** ·
**`deltaEngine6_wr_done_tape_mkA`** · **`deltaEngine6_wr_done_tape_ne_mkA`**。

## §6 交叉引用

* `PvsNP/UniversalStep6.lean`（L68）：`deltaEngine6`、`deltaEngine6_run/_tape/_steps/_space`、`navTM`、`decLay6_shape`。
* `PvsNP/UniversalEngineLift.lean`（L83）：`deltaEngine6_run_proj`（零前提）、`CntAnch_run_eq`。
* `PvsNP/UniversalDelta.lean`（L55）：`deltaEngineTM`、`delta_wr_done`、`delta_wr_go`、`wr_run`。
* `PvsNP/UniversalShiftCfg.lean`（L92）/ `UniversalShiftAsym.lean`（L97）：移位/填充/导航/回锚四段链。
* `PvsNP/UniversalIsolate.lean`（L77）：`layIso6`、`decLay6_layIso6_step`。
* `NOTES_L53_SYM6.md` §3、`NOTES_L68_STEP6.md` §2.3、`NOTES_L74_STEP6FULL.md` §3、`NOTES_L77_ISOLATE.md` §3、`NOTES_L97_SHIFTASYM.md` §5。
