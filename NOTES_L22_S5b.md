# L38 · 第 5b 段（`PvsNP/UniversalFinS5b.lean`）：让搬运原语**可重复** + 布局级一步

交付文件：`PvsNP/UniversalFinS5b.lean`（462 行，`lake env lean` **EXIT=0**，零 sorry / 零 admit / 零新 axiom，未改任何已存在 `.lean`）。

---

## §1 判定：走路 A，但「归位程」是**免费的**（缺口在布局不变式，不在机器）

先按题面给出的现象逐字核对：

* `copySpan_run`（S4）收尾 `= ⟨⟨0⟩, (source).reverse ++ l, none, right⟩`——**状态已经回到 `0`**
  （最后那个 `L (d-1)` 转移就是「落位」，`copyD` 里 `hi = 2+3d` 那一支 `→ ⟨0⟩, Dir.left`）。
  所以「一趟收尾回到可再次启动的状态」这件事**机器本来就做了**，不需要额外加归位程。
* 真正缺的是**头格落在哪儿**：`copySpan_run` 的头格是「源区之后第一格」。若源区只有 `w` 格、
  后面就是空白，那么第 2 趟从状态 `0` 读到 `none` ⇒ `copyD_zero_none` ⇒ `⟨1⟩` 接受态 ⇒
  **此后永远不动**（本段把它证明成 `run_stuck_on_blank`：`run (t+1) ⟨0,l,none,r⟩ = ⟨1,l,none,r⟩`）。
  所以 S5 的 `fivePasses`（用 `copyFreeStep` 绕过停机判据）在真实运行下**第 2..5 趟一步不走**。

于是路 A 的正确内容是**布局不变式**，而不是新机器：

> **源区必须是 `p·w` 格连续、全 `some`（字段之间没有空白）；目标区必须是其后 `d` 格处一整段空白。**
> 这时「第 k 趟」的起手格正是第 k 个字段的首格（`some`），于是 `p` 趟就是一次 `p·w` 格的搬运，
> 每趟 `w` 个回合一气呵成，头格直到最后一趟收尾才见到空白。

为什么**不**走路 B（第四符号）：路 B 的用处是给「反向遍」终止判据/给「变长移位」一个标记，
代价是 `copySpan` / `moveHead` / `codeWalk` 的编码表全部重打（S2 的 `padU`/`padEnt`/`readUw`、
S3 的 `codeWalk`、S4 的整段 §2 都要动）。而本段的真缺口（第 2..5 趟白跑）**不需要**标记就能修，
所以走路 A；路 B 只在 §4 剩下的「头格物理移动」那一半才有必要（见 §4.3）。

**没有新机器，也就没有新状态数**：`roundSteps w d := w * (2*d+1)`，机器仍是 `copySpanTM d`
（状态数 `3d+5`，`d ≥ 1`）。我一开始打算照题面加一个「copy + 走回起点」的 `copySpanRoundTM`，
但算下来：走回 `w` 格会把源区**原样写回**（左带里攒着它），于是第 2 趟搬的是**同一段到同一个地方**
（幂等）——那条路可行但**证明要多 200+ 行**（得把 `copySpan_round` 对「目标格内容任意」重证一遍），
而它对第 5 段真正要的「五个字段各自搬到各自的目标」**没有用**（五趟全搬同一段）。
所以本段选择「连续字段」这条等价的、更强的、也更省的路线；`repeat_p` 对**任意** `p` 成立（不止 5）。

---

## §2 核心 ①：`repeat_p`（`p` 趟叠加闭式）

```lean
theorem repeat_p (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (p * roundSteps w d)
        ⟨⟨0, _⟩, l, some b, bs.map some ++ (List.replicate d none ++ after)⟩
      = ⟨⟨0, _⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩
```

逐项（题面要求「头格/带子/状态逐项写清」）：

| 项 | 值 |
|---|---|
| 跑几步 | `p * roundSteps w d = p · w · (2d+1)`（= `(p·w)` 格 × 每格 `2d+1` 步） |
| 状态 | `⟨0⟩`（**不是**接受态；可再次启动） |
| 头格 | `none`，位置 = 源区之后第一格（自源区起点量 `p·w`） |
| 左带 | `(源区).reverse ++ l`（`p` 个字段的逆序全攒在这里） |
| 右带 | `replicate (d-|src|-1) none ++ 源区 ++ after` |

证明路线（很省，因为**不需要**重证任何回合）：`p·roundSteps w d = (|bs|+1)·(2d+1)`（`ring` +
`hpw`），起手格局里 `replicate d none` 拆成 `replicate (d-(|bs|+1)) none ++ replicate (|bs|+1) none`
（`← List.replicate_add` + `Nat.sub_add_cancel`）——注意**拆法对任意 `p` 都一样**
（`(d-pw)+pw = d`），所以 `p` 不出现在起手格局里，一次 `copySpan_run` 就给出全部 `p`。

配套两条（题面的 `space` / `correct`）：

* `repeat_p_space`：`Cfg.width (run …) = Cfg.width 起手`（只在给出的格子上动，不额外占格）；
* `repeat_p_correct`：`(tapeOf (run …)).drop (l.length + d) = 源区 ++ after`
  ——**源区起点量 `d` 格开始的那 `p·w` 格 = 源区本身**（「目标区 = 源区」，逐格）。

---

## §3 核心 ① 之二：`fivePasses` 的修正版（`p = 5`）

```lean
theorem fivePasses_run (d w : ℕ) (hd : 2 ≤ d) (b : Bool) (bs : List Bool) (l after)
    (hlen : bs.length + 2 ≤ d) (hpw : bs.length + 1 = 5 * w) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (5 * roundSteps w d) ⟨0, l, some b, bs.map some ++ (replicate d none ++ after)⟩
      = ⟨0, (srcBlock b bs).reverse ++ l, none, replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩
```

外加 `fivePasses_run'`：把步数写成 `simStepSteps w d - 1`，与 S4 的 `simStepSteps` 逐字对齐
（`simStepSteps_eq : simStepSteps w d = 5 * roundSteps w d + 1`，`ring`）。

**与 S5 的 `fivePasses` 的差别（重要）**：S5 的 `fivePasses` 是
`((copyFreeStep w)^[passSteps])^[5] c₀`，其中 `copyFreeStep` 是**绕过停机判据**的 `δ` 直算——
所以它能在「机器已经进接受态」的配置上继续算，把「五趟」算成了一件并不发生的事。
本段的版本用**真正的 `run`**，并且 `run_stuck_on_blank` 把「为什么真实运行会停住」写成了引理：
这就是原计划跑不通的机理（不是算术错，是布局不变式错）。

---

## §4 核心 ②：布局级一步（`simStepTape`）

### §4.1 布局（本段自定；两个关键位置都在**绝对下标**）

```
[入口 5w 格][间隙 d-5w][目标 5w 格]［|R| 块 w］[R]［|L| 块 w］[L]
  0              d
```

* **入口** = `ent5 w e := padEnt w e ++ padU w 0 ++ padU w 0` = 5 个 `w` 格字段
  （`dst` 块、`sym` 块、`dir` 码块、两条垫）——正好「五趟」搬 `5w` 格；
* **目标区** = 绝对下标 `d` 起 `5w` 格，与入口起点偏移恰为 `d`（搬运机的常数偏移）；
  于是目标区的**前两个字段**就是「状态块」（`d`）与「符号块」（`d+w`）；
* `|R|` 块 / `R` / `|L|` 块 / `L` 全在目标区之外，五趟一字不碰。

起手格局 `layCfg`：头格在入口首格（下标 `0`），左带空。于是 `fivePasses_run` 直接可用
（`bs = (ent5 w e).tail`、`some b = some true`、`after = C`）。

### §4.2 已证的定理

* `lay_run`：五趟之后**整条带子**的闭式
  `= 入口 ++ replicate (d-5w) none ++ 入口 ++ C`
  ——即「目标区 5w 格逐字 = 入口，其余一字不动」；
* `lay_decode`：在「目标区 = 入口」的带子上解码，读出
  `some ⟨⟨e.dst, _⟩, l, decSym e.sym, r⟩`（状态、符号、左右带各自归位）；
* **`simStepTape`**（本段核心 ②）：

```lean
theorem simStepTape {k} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a)) (hw : 2 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : l.length + 1 < w) (hr : r.length + 1 < w)
    (hdir : dirOfCode (entryOf U q a).dir = Dir.stay) :
    decLay k w d (tapeOf ((copySpanTM d).run (5 * roundSteps w d)
        (layCfg w d (entryOf U q a) (l.map e3) (r.map e3))))
      = some (cfgSym (fun x => e3 x) (stepByEntry U q a l r))
```

也就是：**跑完五趟，从布局解码出来的配置 = 被模拟机那一步**（`stepByEntry U q a`），
符号沿 `e3 : Fin 3 ≃ Option Bool`（`0↦␣`、`1↦0`、`2↦1`）换到布局的字母表；
状态号、符号、左右带**三项都对上**（`entryOf_dst` / `entryOf.sym` 经 `decSym_fin3`、
左右带经 `|R|`/`|L|` 块与 `d+5w` 之后的原样区）。

### §4.3 还剩什么：`dir ≠ stay` 的那一半（**诚实说清**）

`simStepTape` 带一个假设 `hdir : dirOfCode … = Dir.stay`。原因不是证明没做完，而是**架构的硬边界**：

* 本布局把「被模拟机的左带」放在**目标区之外的右侧**；`dir = right/left` 意味着
  把「老头格」并进左带（或把左带的末格取出当新头格），也就是**该区域的整体移位一格**；
* 该区域的长度是 `|R|`（或 `|L|`），**随被模拟带子无界增长**，而本机的搬运原语只能搬
  **固定 `p·w` 格**（常数偏移）。所以「整段移位」在 3 符号、常数偏移的架构里做不到；
* 3 个符号（`␣/0/1`）里**没有**能标出「头格」或「区段尾」的符号——`none` 与数据 `some _` 之别
  只能标「一处边界」，而移位需要「边移边认边界」（S4 §4 的结论）。

**最小接口放宽**（给第 6 段的两条路，按代价排序）：

1. **`SimSpecAt` 只在「`dir = stay` 步」上要求布局级一致**（本段已交付，零新代价）；
   其余步长按「`stay` 步 + 一次移头」分解，移头交给下面第 2 条；
2. 要全步长成立就必须走**路 B**：把模拟机字母表从 `Option Bool` 换成 `Fin 4`（第 4 个符号当
   头/尾标记），重打 S2/S3/S4 的编码表与 `moveHead`；此时「整段移位」才可写成「标记 + 反向遍」；
3. 或者**限制被模拟带子宽度**（把 `|R|`/`|L|` 限在常数 `W` 内，`padU` 定宽）——这时移位是
   常数格数、可用 `copySpanTM` 做，但模拟机就只在有界带子上正确（对 `space-bounded` 目标是可接受的，
   对无界带子不行）。

### §4.4 常数/状态数变化（题面要报的）

| 项 | 变化 |
|---|---|
| 机器状态数 | **不变**：仍用 `copySpanTM d`，`3d+5`（没有新增机器/状态） |
| 每趟步数 | `roundSteps w d = w(2d+1)`，与 S5 `passSteps` 同义（`roundSteps_eq_passSteps : rfl`） |
| 整步步数 | `simStepSteps w d = 5·roundSteps + 1`（与 S4 逐字一致） |
| **新布局要求** | `d ≥ 5w + 1`（五趟搬 `5w` 格 + `copySpan_run` 要 `|bs|+2 ≤ d`）；因 `w = 3k+21`，仍 `d = O(w)`，整步 `O(w²)` 多项式 ⇒ 不影响 `P` 侧的步数账 |
| 入口宽度 | `5w` 格（`padEnt` 3 字段 + 两条垫；`ent5_length = 5w`） |
| 新纯函数 | `e3 : Fin 3 ≃ Option Bool`、`decSym`、`cfgSym`、`ent5`、`layTape`、`layCfg`、`decLay`（全是 `def`，**不加公理**） |

---

## §5 入库清单（全在 `PvsNP/UniversalFinS5b.lean`）

| # | 名字 | 用途 |
|---|---|---|
| 1 | `roundSteps` / `roundSteps_eq_passSteps` / `simStepSteps_eq` | 趟步数与 S4/S5 对齐 |
| 2 | `srcBlock` | 「连续全 `some` 的源区」别名 |
| 3 | **`repeat_p`** | `p` 趟叠加闭式（任意 `p ≥ 1`） |
| 4 | `repeat_p_space` | 不额外占格 |
| 5 | `repeat_p_correct` | 目标区逐格 = 源区 |
| 6 | `fivePasses_run` / `fivePasses_run'` | `p = 5` 修正版（真 `run`，非 `copyFreeStep`） |
| 7 | `run_stuck_on_blank` | 原计划陷阱：头格落空白 ⇒ 接受态 ⇒ 永久不动 |
| 8 | `e3` / `decSym` / `decSym_fin3` / `cfgSym` | `Fin 3 ≃ Option Bool` 与符号解码 |
| 9 | `ent5` / `ent5_length` / `ent5_cons` | 5 字段入口（`5w` 格） |
| 10 | `layTape` / `layCfg` | 布局与起手格局（入口 `0`、目标 `d`） |
| 11 | **`lay_run`** | 五趟后整条带子闭式：目标区 = 入口 |
| 12 | `decLay` / `lay_decode` | 解码（状态/符号/两段带子）+ 解码正确 |
| 13 | **`simStepTape`** | **布局级一步：解码 = `stepByEntry`（`dir = stay`）** |
| 14 | `simStepTape_step` | 同一件事的直接写法：解码 = `U.step ⟨q,l,a,r⟩`（非停机时，经 S3 `stepByEntry_eq`） |
| — | `drop_a` / `drop_ABC1` / `drop_ABC2` / `drop_two` / `drop_three` | 右跳工具（`List.drop` 定位） |

## §6 gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/UniversalFinS5b.lean > /tmp/l38.log 2>&1; echo EXIT=$?
EXIT=0
（日志只有一条 mathlib local changes 警告 + 一条 `hl unused` 无关紧要的 linter 提示）
```

## §7 出口规格对照

| 题面条目 | 状态 |
|---|---|
| 1. NOTES 写清选 A 还是 B、为什么 | ✅ 本文件 §1 |
| 2. `copySpanRoundTM`（或重打版）：`run` + `space` + `correct` + `repeat_p` | ✅ **成**（`repeat_p` / `repeat_p_space` / `repeat_p_correct`；机器复用 `copySpanTM d`，理由见 §1；任意 `p`，含 `p ≤ 5`） |
| 3. `fivePasses` 修正版闭式（头格/带子/状态逐项） | ✅ **成**（`fivePasses_run` / `fivePasses_run'`，§3） |
| 4. `simStepTape` 布局级「解码 = `simStepSpec` 结果」 | ✅ **成，但带 `dir = stay` 前提**（`simStepTape` = `stepByEntry` 形；`simStepTape_step` = `U.step` 形）（§4.2）；非 `stay` 的移头半边是架构硬边界，§4.3 给了证否理由 + 三条最小接口放宽 |
| 5. `NOTES_L22_S5b.md` | ✅ 本文件 |

**公理检查**：`#print axioms` 对 `repeat_p` / `lay_run` / `simStepTape` 均只列出
`[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）。

**风险/未做**：§4.3 的三条放宽里只落地了第 1 条；若第 6 段需要全 `dir` 的布局级一步，
必须先做路 B（第四符号重打编码表），不是「再补几十行」的量级。
