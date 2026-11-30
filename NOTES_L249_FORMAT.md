# L249 · 判定卡：地标转写机出口带形能否被 5′ 入口直接吃

**文件**：`PvsNP/InterpBFormatAlign.lean`（新；**不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/InterpBFormatAlign.lean` → 零 error、零 warning；
零 `sorry` / 零 `admit`；四条 `#print axioms` 分别 ⊆ `{propext, Quot.sound}`（无 `Classical.choice` 出现）。

## 判定：**(b) —— 只差一台小的「去 3 个 `pad` + 1 个 `mark`、去首尾 `▷`」的压实机**

而且 **成本不是障碍**（见 §4）：`budget_absorb` 吃的是 `configCount` 型指数松量，
任何多项式常数都能吸收，`transcribeCost` 的 `16L²` 只是个证人，不必守住。

## 1. 两侧形状（逐字核过）

| | 形状 | 出处 |
|---|---|---|
| 5′ 入口 | `stepPhaseIn M e c i j = bz M e (padCfg M c i j)`；右带 `= c1 :: c2 :: c3 :: encList4 e c.right` | `InterpBMachineStep.stepPhaseIn` / `MulVarBlockSim.bz`（全 `rfl`） |
| 转写落点（L200 规格） | 整带 `= (encList4 e s).map ι`，空间 `4·|s|` | `InterpBTranscribe.transcribeTape_allCells_cons` / `_space_cons` |
| 地标机出口（L240） | 每符号 **8 格** = `(Blk4.toList (blk c)).map ι ++ [pad,pad,pad,mark]`；整带 `J ++ [▷] ++ expSeq ds ++ [▷] ++ [pad]` | `InterpBTranscribeFin4.expSeq` / `NOTES_L240 §5` |

⇒ 出口 **不是** 裸 `encList4`：每符号多 4 格（3 `pad` + 1 `mark`），另加首尾 `▷`。

## 2. 为什么 (a) 不可能（结构性，不是口味）

`blockSim` 的跨块定位是 **4 格常数位移**：`Ph.m0 → m1 → m2 → m3` 四相位，
每步方向都取 `moveDir st.d`（`MulVarBlockSim.moveDir`：`right→右4`、`left→左4`、`stay→右2左2`）。
所以**块周期必须恰为 4**。带里每符号 8 格 ⇒ 第 8 步后读头落在 `pad` 上，
`Ph.r0..rw` 把 `pad` 当块格读、`dec` 立刻出垃圾（`bz_run_7` 的出口式 `left = encLeft4 e l`、
`head = (e a').c0` 也证明 4 格周期性是机器内建的）。

`bz` 是**生成**函数（`def … := ⟨st0, encLeft4 …, …⟩`），不是逐格消费者，
所以不存在「`bz` 顺手吸收分隔格」这条路 —— (a) 直接否。

## 3. 本文件证的（真引理，钉死压实规格）

| 定理 | 内容 | 公理 |
|---|---|---|
| `keep4of8` | 纯数据压实算子：位置式「每 8 格留前 4 格」（**不判别符号** ⇒ 8 相位的有限控制态即可实现） | — |
| `keep4of8_cons_eight` | 一组展开式（`rfl`） | propext |
| `keep4of8_length_le` | 长度不增（每 8 砍 4） | propext, Quot.sound |
| **`keep4of8_expSeq`** | **`keep4of8 (expSeq mark pad blk ι ds) = (encList4 blk ds).map ι`** —— 压实后**逐字等于** L200 `transcribeTape_allCells_*` 那条裸带 | propext |
| `Compact8Obligation` | 剩下的唯一真义务（`Prop`）：「某台机把这个纯数据压实走出来」；**未证，不假装证了** | — |

即：`hInterpB` 总装差的**就是一台机**，数学（带内容）已经闭合。

## 4. 能不能复用 L241 `compactTM`？—— 核心能复用，本体要镜像改写

`MvFrontCompact.compactTM` 的核心是**左移压实**：3 格延迟线 + `none` 当界标，
`scan_go`（`|A|+2` 步向左扫）/ `core_run`（`|A|+5` 步整行左移 3）。它是
`pos p ← o(p+3)`（向左扫时未来值已在延迟线里）——正是本处需要的方向。

差别：

* `compactTM` 的周期是「**丢 3 保 1**」（每轮丢行首 3 格）；本处要「**保 4 丢 4**」。
  ⇒ 延迟线 3 格 → **4 格**，再加一个 8 相位（保 4 / 丢 4）的驱动。
* `keep4of8` 是**位置式**的（不看符号）⇒ 不需要 `none` 当界标来判别块边界，
  但要有「带尾」判据（右侧全空白）——这个 `compactTM` 的 `up` 相已经给了（`up_run` 闭式）。

工作量诚实估计：新机 `compact8TM` 约 **150–250 行**（4 格延迟线的 `scan` 镜像
≈ `scan_go` 一半、8 相位驱动 ≈ `round_run` 一半、外层 `run_add` 归纳 ≈ 40 行）。

## 5. 步数（落进松量，不成问题）

* 待压带长 `8L`（`L = |s|`）；每轮核心 ≈ `2·(8L−8j)` 步 ⇒ 总 `≈ 64L²`。
* 目标量级 `O(L²)` 就够：`transcribe_cost_absorbed` 用的是
  `C + 1 ≤ configCount kA mA S`（`InterpBStep1.budget_absorb`，指数松量），
  所以 `64L²` 与 `16L²` 同等可吸收；只需把 witness 改成 `(9(L+1))²` 之类。

## 6. 精确下一步（只此一条，总装前必须定）

1. 写 `compact8TM`（`Option Bool` 带，`MvFrontCompact` 的 4 格延迟线镜像）+
   `run` 闭式：入口 = 地标机出口带、出口 = `keep4of8` 的 `ι`-像（读头在首块 `c0`、左带空）。
2. 用 `keep4of8_expSeq` 把出口直接对到 `transcribeTape_allCells_*` ⇒ `TranscribeObligation` 闭合。
3. 成本重算：`9.5L²（地标）+ 64L²（压实）≤ (9(L+1))²`，替换 `transcribeCost` 的 witness。

**备选（不建议，但更省最终带形）**：把展开改成**从右向左**写裸形（`pos p ← o(p−3)` 向左扫时
未来值已在手里，1→4 展开不需要任何分隔格），直接产 `encList4`，整台地标机 + 压实机都不要。
代价：L234–L240 那套 `⊤⊥⊥⊥▷` 的证明全部作废重写 —— 不划算。

## 7. 不在本卡范围

`⇐ 未写 compact8TM`；`Compact8Obligation` 只是成本口径占位，不是「已证」。
