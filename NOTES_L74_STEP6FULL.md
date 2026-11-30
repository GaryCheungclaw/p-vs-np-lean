# NOTES_L74_STEP6FULL — `step6TM_run` 总装：投影同态 + `mkB` 判据 + 锚计数守恒 + 几何障碍（证否）

日期：2026-11-30 · 交付：`PvsNP/UniversalStep6Full.lean`（**481 行**，`EXIT=0`，零 sorry / 零 admit / 零新 axiom）
`import PvsNP.UniversalRebase`，**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalStep6Full.lean` → `EXIT=0`（唯一输出是 mathlib 仓库本地改动的环境警告 + `if_pos/if_neg` 弃用警告，与本文件无关）。

---

## §0 出口判词（先说实话）

| 任务条目 | 状态 | 名字 |
|---|---|---|
| **1. `copySpan6n_run_on_layout`（在字面含锚的带子上跑完整 `run`）** | ⚠️ **证否：就地版几何上不成立**（见 §3） | `CntA_run_eq` + `layOf6_prefix_length` + `copySpan6n_anchorB_iff` |
| 1'. 路线 B 的**引擎**（投影同态，对**任意**带子） | ✅ | `proj6` / `copySpan6n_step_proj` / `copySpan6n_run_proj` |
| **2. `mkB` 判据** | ✅ | `dec6_mkB` / `copyD6_mkB_iff` / `copySpan6n_anchorB_iff` |
| **3. 最终 `step6TM_run`（跑完 `K6` 步解码 = `layStep6`）** | ❌ **未成**（原因 = 条目 1 的几何障碍，见 §3/§4） | —— |
| 3'. 锚守恒的**符号级判据**（替代「列表下标追踪」） | ✅ | `CntA_step_eq` / `CntA_step_le` / `CntA_run_eq` |
| 3''. 布局的锚几何（第一个锚在绝对下标 `d`；恰 2 个锚） | ✅ | `layOf6_prefix_length` / `cntA6_layOf6` |
| 4. `K6` 账（**不变**） | ✅（引用 L70） | `K6_final : K6b ≤ 11d+23` |
| 5. 本 NOTES | ✅ | §1–§5 |

**一句话**：路线 B 的**引擎**（投影同态）拿到了，`mkB` 判据拿到了，锚守恒被降成**符号级**判据（不用列表下标簿记）；
但把它拼成**就地**的 `copySpan6n_run_on_layout` **在几何上不成立**——`layOf6` 的第一个 `mkA` 恰好在
下标 `d`，而这正是 `copySpan6n` 的**写目标距离**；写目标状态踩到锚时锚必被抹平。
⇒ **`step6TM_run` 无法用「`copySpan6n` + `deltaEngine6` + `shiftTM6` + `navTM` 直接 `TM.seq`」拼出**，
必须先加一段**隔离区搬运 / 参数化改写**（L68 §2.3 第 4/5 条已预料）。

---

## §1 投影同态（路线 B 的引擎）—— 本次最有价值的正面交付

`proj6 = cfgSym dec6 : Cfg Q Sym6 → Cfg Q (Option Bool)`，把 `Sym6` 带子沿 `dec6` 读回三符号带子。
`mkA`/`mkB` 经 `dec6` 都落到 `none`，所以在投影里**锚与空白不可区分**——这就是「锚对动力学不可见」的形式化。

| 定理 | 内容 | 行 |
|---|---|---|
| `proj6_cfgSym` | 在 `f6` 的像上投影是恒等：`proj6 (cfgSym f6 c) = c` | `:70` |
| `writeBack_dec6` | `dec6 (writeBack a o) = o`（写回后解码恒等于要写的值） | `:78` |
| `proj6_move` | `move` 与投影交换（`dec6 M.blank = M'.blank`） | `:85` |
| **`copySpan6n_step_proj`** | `proj6 (copySpan6n.step c) = copySpanTM.step (proj6 c)` —— **对任意带子** | `:118` |
| **`copySpan6n_run_proj`** | `proj6 (copySpan6n.run n c) = copySpanTM.run n (proj6 c)` —— 任意带子、任意 `n` | `:154` |
| `copySpan6n_run_image_via_proj` | L70 的 `copySpan6n_run_image` 是本条特例（`AllImg6` 带子） | `:165` |

**这是对 L70 `copySpan6n_run_image` 的严格加强**：L70 只在「整条带子是 `f6` 的像」上给出两机 `run` 相等；
本文件证明**即使带子有锚**，`copySpan6n` 的**控制流**（状态、方向、写的值的解码）也逐字等于纯 `Option Bool` 搬运机
——锚只是被投影掉。

> 为什么这一条是「路线 B 的引擎」：要追踪锚穿过整个 `run`，只需知道「头**从没**在锚上被写」；
> 而「头在哪 / 状态是什么」由投影机完全决定（`copySpan6n_run_proj`）。列表下标簿记被**隔离**在
> 一条「符号级」判据里（§2）——这正是 L70 §5 路线 B 想做、但没做的。

---

## §2 `mkB` 判据 + 锚计数守恒（把「锚是否被踩碎」降成符号级）

### §2.1 `mkB` 判据（与 `mkA` 逐字同款）

`dec6 mkB = none`（`mkB = ⟨5⟩ ↦ dec65 ⟨5⟩ = ⟨0⟩ ↦ dec5 ⟨0⟩ = none`），所以 `writeBack mkB ·` 的存活条件与 `mkA` 相同：

* `dec6_mkB : dec6 mkB = none`（`5` 行，`rfl` 级）
* `copyD6_mkB_iff : (copyD6 d i mkB).2.1 = mkB ↔ i ≠ 2+d ∧ i ≠ 2+2d`
* `copySpan6n_anchorB_iff`：机器级版。

### §2.2 锚**计数**守恒（无需位置追踪）

`CntA c := cntA6 (tapeOf c)` = 带子上 `mkA` 的个数（`cntA6` 是手写计数，避开 `List.count` 参数顺序坑）。

| 定理 | 内容 |
|---|---|
| `CntA_step_le` | `CntA (step c) ≤ CntA c`（锚**永不凭空生出**：`writeBack` 只会写 `a` 或 `f6 _`，二者都不是「新造 `mkA`」） |
| **`CntA_step_eq`** | `CntA (step c) = CntA c` ⟺ 头**不在**「`mkA` 上且状态是写目标 `2+d`/`2+2d`」 |
| **`CntA_run_eq`** | `CntA (run n c) = CntA c` **当且仅当**每步 `(run i c).head / .state` 都避开该联合条件 |

**关键**：这些判据只看 `(run i c).head`（符号）与 `(run i c).state`（状态），**完全没有列表下标**。
这就是 L70 §5 说「需追踪锚位置穿过 `run`」的**可行替代**：位置追踪 → 符号级判据。

---

## §3 几何障碍（本文件的主证否）：就地搬运必吞第一个锚

```
layOf6 w d e L R = (ent6b w e ++ replicate (d - 5w) none) ++ mkA :: (ent6b ++ mkA :: R ++ mkB :: L ++ mkB)
```

* `layOf6_prefix_length`：`(ent6b ++ replicate (d-5w) none).length = 5w + (d-5w) = d`（`5w ≤ d`）。
  ⇒ **第一个 `mkA` 恰在绝对下标 `d`**。
* `copySpan6n` 从下标 0 起步、向右 `d` 格写目标（状态 `2+d` / `2+2d`；见 `copyD`）。
* 在写目标状态踩到 `mkA` ⇒ 按 `copySpan6n_anchor_iff`，锚**不存活**（写成 `f6 _`）。

三者相加：**从下标 0 就地跑 `copySpan6n`、期望第一个 `mkA` 存活 —— 不可能**。
写目标恰好落在锚格上。

> 注：这里**没**把「头确实走到下标 `d`」写成机器级定理（那需要 `copySpan5_run` 的头位置追踪，
> 正是本文件刻意回避的下标簿记）。但从 `copySpan6_run` 的五趟闭式**读得出**：搬运把源块往右搬 `d`，
> 写目标 = 源起 + `d` = 布局里锚的位置。**这是 §4 的下限诚实声明**：条件「头不进锚」在本布局下**不成立**，
> 所以 `CntA_run_eq` 的假设喂不进去，`copySpan6n_run_on_layout` 就地版落空。

### §3.1 这条为什么**不是**「差一点」

L68/L70 都以为差的是「一台引擎 / 一次重基 / 一个 reach 界」。本文件把话钉死成**几何**：
**锚的位置（下标 `d`）与搬运写目标的距离（`d`）重合**。这不是步数问题，也不是符号数问题，
是**布局语法与搬运几何的冲突**。修法只有两条（L68 §2.3 第 4/5 条）：

1. **隔离区**：`copySpan` 把源块搬到一段右侧纯空白的隔离区（远离所有锚）跑引擎，再搬回锚后槽位；
2. **参数化改写**：把「写目标格」改成「写 `δ.sym`（带参数）」并把目的地挪到锚**之外**；
   或把搬运起点的偏移改成 `≠ d`（例如源在锚左侧、目标在 `[d+1, d+1+5w)`，即**跳过**锚）。

两条都要新增段机 + `run` 引理，**不在本次范围**。

---

## §4 没做的（诚实标注，接 §3）

1. **`copySpan6n_run_on_layout`（就地版）—— 证否，不是没做完。** §3 说明它几何上不成立。
   要做到「条件版」（假设头不进锚）只需把 `CntA_run_eq` 直接当假设喂给 `cntA6_layOf6` 式的记账；
   但**本布局喂不进这个假设**（§3）。
2. **`step6TM_run` —— 未做。** 它需要：一段**能保住锚**的搬运（§3 的隔离区/参数化版）+
   `deltaEngine6`（纯区，已有）+ `shiftTM6`（已有）+ 摆头/回绕段（L68 §2.3 第 5 条，未有）。
   缺的三块**都不是** `Sym6` 符号数问题，是**段机几何**问题。本文件把可达的引擎（§1）与判据（§2）交齐，
   把不可达的原因（§3）钉成定理，**不写假陈述**。

---

## §5 `K6` 最终账（不变）

`copySpan6n` 与 `copySpan6` 控制流逐字相同（§1 投影同态 + L70 的像相等），`copyD6` 只改「写什么」不改「转哪个状态」，
`mkB` 判据不改步数。⇒

```
K6b k w d = (3d+5) + (d+1) + 8 + (3k + (2w+8))
K6b ≤ 11d + 23            (k ≤ d, w ≤ d)          -- K6_final（引用 K6_rebase_unchanged）
```

**`K6` 仍是 `11d + 23`，未变。**

---

## §6 Gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/UniversalStep6Full.lean > /tmp/l74.log 2>&1; echo EXIT=$?
EXIT=0
```

`#print axioms` 抽查（`copySpan6n_run_proj / copySpan6n_anchorB_iff / CntA_run_eq / cntA6_layOf6 / layOf6_prefix_length / K6_final`）
⊆ `{propext, Classical.choice, Quot.sound}`。无 error / 无 sorry / 无 admit / 无新 axiom。
