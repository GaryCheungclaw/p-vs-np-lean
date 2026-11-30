# L92 · `shiftLeft6_gen` 的 Cfg 级版 + 导航引理 + 多锚回绕模板

日期：2026-11-30 · 交付：`PvsNP/UniversalShiftCfg.lean`（**397 行**，`EXIT=0`，零 sorry / 零 admit / 零新 axiom）
`import PvsNP.UniversalStep6BC`，**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalShiftCfg.lean` → `EXIT=0`（仅 `if_neg` 弃用 warning，与 L83/L88 同款）。
axioms 审计（`#print axioms`）：五条主定理都只依赖 `[propext, Classical.choice, Quot.sound]`。

---

## §0 出口判词

| 任务条目 | 状态 | 名字 / 步数 |
|---|---|---|
| **1. `shiftLeft6_gen` 的 Cfg 级版** | ✅ **成** | `shiftLeft_gen_cfg`（Sym4，`2|bs|+4`）+ `shiftLeft6_cfg`（Sym6，同步数） |
| **1'. Cfg 级「左移 + 任意填充」一条链** | ✅ **成（比原估少 1 步）** | `fillR_after_shift` + `shiftFill6_run`：**`3|bs|+5` 步**（不是 L88 估的 `3|bs|+6`，见 §3） |
| **2. 「沿右走 `3d+5` 到下一表项」Cfg 级导航** | ✅ **成** | `walkR` + `walkR_walk`（`|k|+1` 步）+ `walkR_three_d_five`（`3d+5` 步实例） |
| **3. 右锚 `mkA` + 两个 `mkB` 的同模板回绕** | ✅ **成（模板实例，零新机）** | `restore_right_mkA(_tape)` / `restore_right_mkB` / `restore_left_mkB` / `restore_left_mkA` |
| `step6TM_run` 总装 | ❌ **仍未做**（不在本卡范围） | 缺口见 §5 |

**一句话**：L88 点名的「最关键缺口」——`shiftLeft6_gen` 只有 `tapeOf` 级、拿不到头在哪——
已经补上：现在**移位段的终点是完整的 `Cfg`**，而且 `fillR` 已经和它串成一条 `run` 链。

---

## §1 任务 1：Cfg 级左移（Sym4 底层重证 + Sym6 抬升）

L88 §3 给了两条路，本卡走「(i) 各重证一个 Cfg 级版」（它们的证明本来就在 Cfg 上算）。

| 定理 | 内容 | 步数 |
|---|---|---|
| `carry_run_cfg` | `carry_run` 的 Cfg 版：左搬一段，头停在**移位后块首格** | `\|cells\|+2` |
| `back_run_gen_cfg` | `back_run_gen` 的 Cfg 版（右扫 + 回身 + 左搬） | `\|bs\|+3` |
| `shiftLeft_gen_cfg` | `shiftLeft_gen` 的 Cfg 版（`scan_run` 本来就是 Cfg 级，直接用） | `2\|bs\|+4` |
| `shiftLeft6_cfg` | `shiftTM6` 的 Cfg 版（`mapTM_run` 抬两次 `emb4`/`emb5`） | `2\|bs\|+4` |

**结论里的头位置（这是 L88 缺的那个信息）**：

```
⟨6, mkA :: p0.map f6', (Bs ++ [F]).headD F, (Bs ++ [F]).tailD ++ (mkA :: rest.map f6')⟩
  where Bs = bs.map f6', F = f6' sym0, f6' = emb5 ∘ emb4
```

* `bs = []` ⇒ 头 = **填充格**（`sym0` 的像）；
* `bs ≠ []` ⇒ 头 = **移位后块的首格**（不是左锚格！左锚在头的左边、在 `left` 里）。

配角：`headD_tail_cons` / `tailD_tail_cons`（块尾两格的 list 拼接账）、
`map_headD_pad` / `map_tailD_pad`（`headD`/`tailD` 与 `List.map` 交换，`Sym4 → Sym6` 抬升用）。

## §2 任务 1'：填充与移位的串联（`fillR_after_shift` + `shiftFill6_run`）

`fillR_after_shift`：从「头 = 块首格、右 = `bs.tail ++ F :: …`」出发，
沿右走 `|bs|` 格正好到填充格，写任意 `s : Sym6`，头停在 `s` 上：

```
(fillR s).run (|bs| + 1) ⟨|bs|+1, A :: p0, (bs ++ [F]).headD F, (bs ++ [F]).tailD ++ (A :: rest)⟩
  = ⟨0, bs.reverse ++ A :: p0, s, A :: rest⟩
```

`shiftFill6_run`：把 `shiftTM6` 的 Cfg 级落点经 `recast` 填进 `fillR` 的起点状态，
**一条 `run` 链**，总步数 `2|bs|+4 + (|bs|+1) = 3|bs|+5`（`shiftFill6_steps` 记账）。
`shiftFill6_tape`：落点 `tapeOf = (p0.map f6').reverse ++ mkA :: (Bs ++ s :: mkA :: rest.map f6')`。

## §3 与 L88 §2' 的差异（**诚实记录，重要**）

L88 §2' 估「shift 之后头在**块左锚**，从那儿沿右走 `|bs|+1` 格到填充位」，总账 `3|bs|+6`。
Cfg 级重证后发现：**头在块首格**（左锚格的右边一格），所以只需走 `|bs|` 格，
总账是 **`3|bs|+5`**（`bs = []` 时头已在填充格，`1` 步写完，公式仍成立）。
L88 的 `fillR_shift_shape` / `shift_fill_steps`（`3n+6`）**没错但不紧**——它们假设的起点
（头在左锚格）不是 `shiftTM6` 的真实落点。本文件给的是真实落点上的紧账。

## §4 任务 2 / 3：导航与多锚回绕

**任务 2（导航）**：

| 定理 | 内容 |
|---|---|
| `walkR` | 纯右走计数器机（`fillR` 去掉写步）：状态 = 剩余步数，`q = 0` 停机 |
| `walkR_step` | 单步（Cfg 级） |
| `walkR_walk` | 沿右走 `\|k\|+1` 格，头落到 `k` 之后的 `x`；`k` 全进左上下文 |
| `walkR_three_d_five` | **`3d+5` 步**实例：从 `3d+4` 格填充区左端起，落在**下一表项首格 `x`** |

口径说明：`walkR_walk` 的步数是 `|k|+1`（走 `|k|` 格 + 落格 1 步）。
`3d+5` 是**总步数**，所以填充区取 `3d+4` 格。`K6` 里的「导航 2 步」是短导航，
用 `walkR_walk` 取 `k = [1 格]` 即得；跨段的长导航用 `walkR_three_d_five`。

**任务 3（多锚回绕，同模板）**：左锚已在 L88（`deltaEngine6_restore_left_anchor`）。
本文件把「沿走 + 写锚 + 头停锚上」抽成三处直接实例（`fillR_run`/`fillL_run` 的实例，零新机）：

| 定理 | 锚 | 方向 | 步数 |
|---|---|---|---|
| `restore_right_mkA` / `_tape` | `mkA` | 右走 `\|k\|` + 写 | `\|k\|+2` |
| `restore_right_mkB` | `mkB` | 右走 `\|k\|` + 写 | `\|k\|+2` |
| `restore_left_mkB` | `mkB` | 左走 `\|k\|` + 写 | `\|k\|+2` |
| `restore_left_mkA` | `mkA` | 左走 `\|k\|` + 写 | `\|k\|+2` |

组装时把 `k` 换成对应段长（`T` 段 / `R` 段 / `L` 段）即可，无需重证。

## §5 拼 `step6TM_run` 还差什么（更新版清单）

1. ✅ ~~Cfg 级 shift~~（本卡补上：`shiftLeft6_cfg`）。
2. ✅ ~~Cfg 级导航~~（本卡补上：`walkR_walk`）。
3. ✅ ~~多锚回绕模板~~（本卡补上：`restore_*`，含右锚 `mkA` / 两处 `mkB`）。
4. ❌ **δ 引擎**（`NOTES_L53_SYM6.md` §3.1 的硬缺口，本卡未动）：
   `U.δ` 的**新状态号 `dst`、被写符号 `sym`、方向 `dir`** 都不在带子上，必须由机器求值。
   这是 `step6TM_run` 唯一真正没被消掉的机器级缺口（`3k + 2w+8` 状态账）。
5. ❌ **非均匀锚移位机**（`dir = left` 时 `R` 段两侧是 `mkA`…`mkB`，不是同符号）：
   现有 `shiftTM6` 只对**同符号**锚成立；`NOTES_L53_SYM6.md` §2 的 `≈ 8+4` 那台还没建。
   本卡的 `restore_*` 给了「写任意锚」的零件，但「不同符号做两处终止判据的移位」仍需新机。
6. ⚠️ **段间 `seq`**：`recast` 已有，本卡 `shiftFill6_run` 是第一个跨状态类型
   （`Fin 8 → ℕ`）的真实串联样板，照抄即可。
7. 账：shift+fill 用 `3|bs|+5`（本卡紧账），引擎 `3k + 2w+8`，导航按段长取 `|k|+1`；
   `w = 3k+21`、`k` 固定 ⇒ 仍 `O(d)`，`K6` 量级不变（`3|bs|+5` 代替 `3|bs|+6`）。

## §6 交叉引用

* `PvsNP/UniversalStep6BC.lean`（L88）：`fillL`/`fillR`、`fillL_run`/`fillR_run`、`recast`、
  `deltaEngine6_restore_left_anchor`（本文件 §4 左锚的直接来源）。
* `PvsNP/UniversalFinS6.lean`：`shiftTM`、`scan_run`、`carry_run`、`back_run_gen`、`mapTM_run`、`cfgSym_comp`。
* `PvsNP/UniversalFinS9.lean`：`shiftLeft_gen`；`PvsNP/UniversalFinS10.lean`：`shiftTM6`、`shiftLeft6_gen`、`layOf6`。
* `NOTES_L53_SYM6.md` §2/§3.1、`NOTES_L88_BC.md` §3：缺口来源清单。
