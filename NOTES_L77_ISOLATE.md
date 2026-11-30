# NOTES_L77_ISOLATE — 隔离区/布局移位：把写目标从锚上挪开（+ L74 §3 的机器级版本）

日期：2026-11-30 · 交付：`PvsNP/UniversalIsolate.lean`（**309 行**，`EXIT=0`，零 sorry / 零 admit / 零新 axiom）
`import PvsNP.UniversalStep6Full`，**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalIsolate.lean` → `EXIT=0`。

---

## §0 出口判词（先说实话）

| 任务条目 | 状态 | 名字 |
|---|---|---|
| **1. 隔离区搬运（把表搬进右侧无锚纯区 → 引擎 → 搬回）** | ❌ **未建；且按 L68/L74 的原描述会撞同一类几何**（见 §1.0） | —— |
| **1'. 路线结论：几何冲突是「布局参数」不是「机器性质」** | ✅ **证成**：1 格移位即解耦 | `layIso6` / `decLay6_layIso6` / `layIso6_prefix_length` / `layIso6_anchors_outside_window` |
| **2. 移位布局不破坏解码（装配接口照用）** | ✅ | `decLay6_layIso6` / `decLay6_layIso6_step` / `cntA6_layIso6` |
| **3. L74 §3 的机器级版本（L74 明说「没写成定理」的那条）** | ✅ **新定理**：原地版第 `d` 格被写成 `f6 (some b)`，故必不是锚 | `copySpan6n_drop_target_dec` / `..._ne_mkA` / `..._ne_mkB` |
| **4. `step6TM_run` 总装** | ❌ **未成**（缺三块，见 §3；不是本轮几何，是引擎的锚世界 lift + 移位段的参数符号 + 摆头） | —— |
| **5. `K6`** | ✅ **不变**：`K6b ≤ 11d + 23`（引用 L74） | `K6_unchanged` |
| 6. 本 NOTES | ✅ | §1–§6 |

**一句话**：L74 把「就地搬运必吞首锚」钉成了几何冲突。本轮证明**这个冲突的根源是 `layOf6` 的间距参数选错**
（前缀长 `d` 与搬运写偏移 `d` 撞车）——**把前缀缩成 `d-1`（`layIso6`）就解耦**，解码逐字不变。
另外把 L74 §3 那句「写目标落在锚格上」升成**机器级定理**（不靠逐格追踪，靠投影同态 + 落点读一格）。
但 `step6TM_run` 仍未拼：它卡在**引擎的锚世界 lift** 与**移位/摆头段**，与本轮的搬运几何无关。

---

## §1 主结论：几何冲突是布局参数，不是 `copySpan6n` 的固有性质

### §1.0 为什么「隔离区搬运」的原描述也撞几何（诚实证否）

隔离区要求：把表项**搬到最后一个 `mkB` 之后**的纯空白区（距离头起点 `D ≥ d + 5w + 2 + |R| ≥ d + 2`），
在那跑现成 `deltaEngine6`，再搬回。问题是**段机家族里没有偏移 `D` 的搬运机**：

* `copySpanTM d` / `copySpan6n d` 的写偏移**由状态数焊死**：`R` 段数到 `2+d` 就在**第 `d` 格**写
  （`copyD_W_false` / `copyD_W_true`），`L` 段数到 `2+3d` 回到 `S`。偏移 ≡ `d`，状态集是 `Fin (3d+5)`。
* 要偏移 `D > d` 必须**新造一台机**（或把 `d` 换 `D` 而状态数跟着变），并重证 L68 说的「894 行列表算术」。
* 换句话说：**「搬得远」这一步本身就缺机器**——不是几何新冲突，是 `L68 §2.3 第 2 条`（重基搬运段）的老缺口。
  用现有段机硬拼隔离区，和 L74 的就地版一样会失败（这次失败在「够不到」，不是「踩锚」）。

### §1.1 便宜一百倍的修法：布局移位一格

```
layOf6  = [入口 5w][间隙 d-5w]   mkA [目标 5w] mkA [R] mkB [L] mkB     -- 前缀长 d   ⇒ 锚在 d
layIso6 = [入口 5w][间隙 d-5w-1] mkA [目标 5w] mkA [R] mkB [L] mkB     -- 前缀长 d-1 ⇒ 锚在 d-1
```

搬运写窗口是 `[p+d, p+d+5w)`（`p` = 头起点，本文件 §1.2 的算术；源块宽 `5w`）。于是：

* `layOf6`：锚在 `d`，**在**窗口里（`layOf6_anchor_in_window`）⇒ L74 的冲突；
* `layIso6`：锚在 `d-1` 与 `d+5w`，**都在窗口外**（`layIso6_anchors_outside_window`）⇒ 解耦。

而 `decLay6` **只看锚**（`seekAt mkA` 丢掉前缀），所以前缀长度是自由参数：

* `decLay6_layIso6`：`decLay6 k w d (layIso6 …) = decLay6 k w d (layOf6 …)`（逐字）；
* `decLay6_layIso6_step`：`step6_decode_of_tape` 的「落点 = `layIso6`」版，解码结论照抄；
* `cntA6_layIso6 = 2`：仍是恰两个锚；
* `layIso6_prefix_length`：第一个锚的绝对下标 = `d-1`（对照 L74 的 `= d`）。

**给主线的结论**：`step6TM` 的落点布局**不必**用 `layOf6`；用 `layIso6`（`d ≥ 5w+1`）可以让
`copySpan6n` 的写窗口**正好是目标块 `T`**，两个锚天然在窗口外。**不需要隔离区**（至少对「copy 撞锚」这一条）。

---

## §2 L74 §3 的机器级版本（L74 明说「没做」的那条）

L74 §3 的原话：「这里**没**把『头确实走到下标 `d`』写成机器级定理（那需要 `copySpan5_run` 的头位置追踪，
正是本文件刻意回避的下标簿记）」。本轮给出**不追踪**的证明法：

1. 投影同态（L74）：`proj6 (copySpan6n.run n c) = copySpanTM.run n (proj6 c)`；
2. 纯机闭式（L68/L53 现成）：`copySpan_run` 给出落点带子逐字形状；
3. **在落点读一格**（`drop` 到第 `|L|+d` 格取 `head?`）：纯 `drop` 代数，没有「第几步走到哪」的簿记。

结果（`d ≥ 2`，源区 = 头格 + `bs`，目标区在 `d` 格外）：

| 定理 | 内容 |
|---|---|
| `copySpan6n_drop_target_dec` | 落点带子第 `\|L\|+d` 格**解码成 `some b`**（`L` = 初始左上下文） |
| `copySpan6n_drop_target_ne_mkA` | 那一格 **≠ `mkA`**（`dec6 mkA = none ≠ some b`） |
| `copySpan6n_drop_target_ne_mkB` | 那一格 **≠ `mkB`** |

推论：`layOf6` 里 `L = []`、第 `d` 格正是第一个 `mkA` ⇒ **那个锚必被抹平**。L74 §3 的「几何冲突」由此
*无条件*成立（不再依赖「读闭式能看出」）。

副作用（正面）：这条同时说明**为什么 `layIso6` 安全**——窗口里的第 `d` 格现在装的是目标块首格，
被写成 `f6 (some b)` 正是我们想要的「新表项」；锚 `d-1` 在窗口左侧、只被**读**（回程/去程的写回是恒等
`writeBack a (dec6 a) = a`），锚 `d+5w` 在窗口右侧、从不被写。

---

## §3 `step6TM_run` 还差什么（逐条，诚实）

本轮没做总装。缺的三块（都不是符号数、也不是本轮几何）：

1. **引擎的锚世界 lift（最大缺口）**：`deltaEngine6_run` 的假设是**整条带子** = `cfgSym f6 c`（全像、零锚）。
   要让它跑在 `layIso6` 上，需要 `proj6` 版的引擎同态 + 「引擎的写都落在 `[p, p+3w)` 且都不写锚」的窗口判据
   ——`proj6` 版同态可直接仿 `copySpan6n_run_proj`（`mapTM` 的 `cfgSym`/`run` 交换），窗口判据可仿本文件 §2
   的「落点读格」，**但都没做**。
2. **移位段**：`shiftLeft6_gen` 落点尾部写死 `sym0`；`dir = right` 时要往 `L` 新首格写 `δ.sym`
   ——需要**带参数符号**的移位机（L68 §2.3 第 4 条，仍未建）。
3. **摆头/回绕**：`tapeOf = layStep6` 是逐字相等，头位置被钉死 ⇒ 最后要把头摆回布局约定位置
   （L68 §2.3 第 5 条，仍未建）。注：`decLay6_shape_pre` 已放宽为「骨架对 + 无 `mkA` 前缀」，
   所以这一条的负担比 L68 写的小。

---

## §4 `K6`（不变）

本文件**没有新增段机**，所以不新增状态数断言。现有段集合（`copySpan6n 3d+5` + 导航 `d+1` + `shiftTM6 8`
+ 引擎 `3k+2w+8`）的账仍是

```
K6b k w d = (3d+5) + (d+1) + 8 + (3k + 2w+8)
K6b ≤ 11d + 23        (k ≤ d, w ≤ d)          -- K6_unchanged（引用 L74 K6_final）
```

**`K6` = `11d + 23`，未变。** 若日后把 §3 的引擎 lift 做成，仍**零新增状态**（`mapTM` 系不动状态集）；
移位段参数化会把 `shiftTM6` 的 8 个状态乘常数（≤ 6），量级不变。

---

## §5 文件结构（309 行）

```
§1 layIso6 / layIso6_eq_shape / ent6b_gap_no_mkA / layIso6_prefix_no_mkA
   decLay6_layIso6 / layIso6_prefix_length / cntA6_layIso6 / decLay6_layIso6_step
§1.1 layOf6_anchor_in_window / layIso6_anchor_left_outside_window /
     layIso6_anchor_right_outside_window / layIso6_anchors_outside_window
§2 proj6_left_length / proj6_right_length / proj6_state / tapeOf_proj /
   drop_map_iso / dec6_eq_some / drop_replicate_self / drop_length_append /
   drop_pad_head / copySpan6n_drop_target_dec / ..._ne_mkA / ..._ne_mkB
§3 K6_unchanged
```

## §6 Gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/UniversalIsolate.lean > /tmp/l77.log 2>&1; echo EXIT=$?
EXIT=0
```

`#print axioms` 抽查（`decLay6_layIso6 / cntA6_layIso6 / copySpan6n_drop_target_dec /
copySpan6n_drop_target_ne_mkA / K6_unchanged`）⊆ `{propext, Classical.choice, Quot.sound}`。
无 error / 无 sorry / 无 admit / 无新 axiom。
