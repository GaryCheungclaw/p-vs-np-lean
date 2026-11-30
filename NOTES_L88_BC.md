# L88 · `step6` 缺口 (b) 参数化填充段 + (c) 摆头/回锚段

日期：2026-11-30 · 交付：`PvsNP/UniversalStep6BC.lean`（**267 行**，`EXIT=0`，零 sorry / 零 admit / 零新 axiom）
`import PvsNP.UniversalStep6`，**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalStep6BC.lean` → `EXIT=0`（仅 `if_neg` 弃用 warning，与 L83 同款）。

---

## §0 出口判词

| 任务条目 | 状态 | 名字 / 步数 |
|---|---|---|
| **(c) 摆头/回绕段（把头挪回正确槽位）** | ✅ **成** | `deltaEngine6_restore_left_anchor`（+`_tape` 版）：**增量 `3w+2` 步** = 左走 `3w+1` + 写 1 |
| **(b) 参数化移位段（尾填充任意 `s : Sym6`）** | ⚠️ **机器已建、精确引理已证；总装还缺一条「Cfg 级 shift」** | `fillL`/`fillR` + `fillR_run`/`fillR_tape`：填充段 `\|k\|+2` 步；与 shift 合计 `3\|bs\|+6` |
| **(b) 原问「把 `shiftLeft6_gen` 签名里的 `sym0` 换成参数 `s`」** | ❌ **证否（假陈述）** | 填充位是 `shiftTM` 转移**写死**的 `sym0`（`back_run_gen` 的 `s2` 一步）——见 §2 |
| `step6TM_run` 总装 | ❌ **未做（下一棒）** | 缺口清单见 §3 |

---

## §1 (c) 摆头/回锚（完成）

**问题**：`deltaEngine6_run` 的终点头停在「表项之后那一格空白」上；而 `dec6` 把锚压成空白（L83 §2），
所以引擎终点带子里**左锚位置上是空的**。要接下一段（移位段起手头在块内），必须
①把头沿左挪回去 ②**把 `mkA` 写回**该格。

**机器**：`fillL (s : Sym6) : TM ℕ Sym6` —— 状态用 ℕ 计数器（`q=1` 写并停机，`q≥2` 左走 + 计数减一，
`q=0` 停机），`blank = f6 none`。

| 定理 | 内容 | 步数 |
|---|---|---|
| `fillL_step_walk` / `fillL_step_write` | 单步（走 / 写）**Cfg 级** | 1 / 1 |
| `fillL_walk` | 沿左走 `\|k\|+1` 格，`k` 之后那格 `x` 成为头；左上下文 `pre'`、右 `k.reverse ++ 旧头 :: r` | `\|k\|+1` |
| `fillL_run` | 再写 `s`（停在 `q=0`） | `\|k\|+2` |
| `fillL_tape` | `tapeOf = pre'.reverse ++ s :: (k.reverse ++ 旧头 :: r)` | 同上 |
| **`deltaEngine6_restore_left_anchor`** | 引擎 `7w+3` 终点 → `fillL mkA` → **头 = 左锚格、符号 = `mkA`** | **`3w+2`** |
| `deltaEngine6_restore_left_anchor_tape` | 同上 `tapeOf` 版（给「落点=布局」接口） | — |

`k` 取 `(bitsList w e').reverse.map f6`（长度 `3w`，定理 `bitsList_length`），`x` 取投影后的空白，
落在「`pre = none :: prest`」的假设上（`none` 就是 `dec6 mkA`，与 L83 的 `dec6` 一致）。
**空间副作用**：左走只在 `left` 与 `right` 之间搬格子，**格子总数不变**；写回 `mkA` 不改长度。
合计 `7w+3 + (3w+2) = 10w+5`。

`recast`：跨状态类型的「重贴状态标号」（带子一字不动，`recast_tape` = `rfl`），
这是跨机器拼接（`DSt k` → `ℕ`）的必要配件，本身零代价。

## §2 (b) 为什么「只改签名参数化」是假陈述

`shiftLeft6_gen`（`UniversalFinS10.lean:424`）的结论里填充位**字面就是** `PvsNP.UnivFinS6.sym0`；
往上追一步：`shiftLeft_gen ▸ back_run_gen`，而后者的 `bs = []` 分支里有
`s2 : shiftTM.step ⟨1, mk4 :: p0, b, mk4 :: rest⟩ = ⟨carry b, p0, mk4, sym0 :: mk4 :: rest⟩` ——
**`sym0` 是 `shiftTM` 的 δ 写死的**，不是参数、不是 `blank` 字段。
⇒ 任何「同一个 `shiftTM6` + 改签名接受任意 `s`」的引理都是**假命题**，不能写。

## §2' (b) 替代方案（已建）

用一台**新的**填充机：

| 定理 | 内容 | 步数 |
|---|---|---|
| `fillR_step_walk` / `fillR_step_write` | 单步（右走 / 写） | 1 / 1 |
| `fillR_walk` | 沿右走 `\|k\|+1` 格，`x` 成为头 | `\|k\|+1` |
| `fillR_run` / `fillR_tape` | 写 `s` 停机；`tapeOf = (k.reverse ++ 旧头 :: l).reverse ++ s :: rest` | `\|k\|+2` |
| `shift_fill_steps` | 总账：`2(n+1)+2 + (n+2) = 3n+6` | — |
| `fillR_shift_shape` | 接口形态：`k:=bs`、`h:=mkA`、`x:=sym0`、`l:=p0` | — |

**语义**：`shiftLeft6_gen` 落点 = `p0.reverse ++ mkA :: (bs ++ [sym0]) ++ mkA :: rest`，
头在块左锚；从那儿沿右走 `|bs|+1` 格正好到填充位（`sym0`），写 `s`。
⇒ **任意 `s` 的「左移 + 填充」总步数 `3|bs|+6`**，填充位任意（含 `mkA`/`mkB`，机器不区分）。

## §3 拼 `step6TM_run` 还差什么（下一棒的清单）

1. **`shiftLeft6_gen` 的 Cfg 级版**（**最关键**）。现有只有 `tapeOf` 级，拿不到「跑完后头在哪」，
   所以 §2' 的 `fillR` 无法与 shift 串成一条链。
   两条路：(i) 把 `scan_run`/`carry_run`（`UniversalFinS6.lean:579` 起）各重证一个 **Cfg 级**版
   （它们的证明本来就在 Cfg 上算，只是结论套了 `tapeOf`，约 2×40 行）；
   (ii) 或者直接对 `shiftTM6` 用 §1 同款「走位+写」分解（先用 `fillL` 把 `sym0` 写回原位再走）。
2. **多锚回绕**：`layOf6` 有两个 `mkA` + 两个 `mkB`，引擎只「看见」它入口左边那个锚；
   还要为**右锚 `mkA`** 与 `R`/`L` 前的 `mkB` 各来一条 §1 式定理（同一模板，换方向/换符号）。
3. **段间状态对齐**：`recast` 已给，但每换一台机要显式写一步 `recast`（否则 `run` 类型不匹配）。
4. **导航到下一个表项**：`_`（现有 `2` 步的导航账，见 `NOTES_L53_SYM6.md` §4 的 `K6`）需要
   一条「沿右走 `3d+5` 格到下一项」的 Cfg 级引理 —— 与 §1 的 `fillR_walk` 同型，直接复用 `k` 分解即可。
5. `K6` 账不变：`3d+5`（搬）+ `8`（shift）+ `3k + 2w+8`（引擎）+ **`3w+2`（本文件 (c)）**
   + `2`（导航）——都在多项式内（`w = 3k+21`，`k` 固定）。

## §4 与任务卡的差异（诚实记录）

- 任务卡说 (b)「改成接受参数 `s`，并保留原引理」；实际**不可行**（§2 的写死），
  已按「做不到就证否 + 说清」处理，并给出可行替身（§2'）。
- (c) 的落点被定成**左锚格**（而不是「表项首格」）：因为 `dec6` 把锚压成空白，
  不写回 `mkA` 的话下一段的 `seekAt mkA` 会跳过整个表项。写回后 `decLay6` 的锚搜索才对齐。
- `fillL`/`fillR` 的状态是 `ℕ`（不是 `Fin n`）：省掉一堆 `Fin` 边角，`q-1` 只在前驱已知时用，
  计数器归零前一定进停机态（`accept = reject = 0`）。
