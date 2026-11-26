# T9 第七批 · `srcShrink` 不停机 + 真 `k` 轮状态推进（5 → 3 → 1）

日期：2026-11-26
分支/起点：`segmv2_261126`，从 `955362a`（第六批）接上
新模块：`PvsNP/T9Loop7.lean`（namespace `PvsNP.T9F`）

---

## 1. 上一轮卡的唯一硬点：解决了

`Search5Run.seq_round` 要 **「全程不停机」** 参数，而 `srcShrink` 只有 `run` 定理。

新证（全部零 sorry / 零新公理，只 `propext` / `Classical.choice` / `Quot.sound`）：

| 定理 | 内容 |
|---|---|
| `srcShrink_step_inl / _z_inl / _mark_inl` | 三个相位 `step` 的**状态**（不碰带子） |
| `srcShrink_state_walk` | `Sum.inl m` 出发，`j ≤ m` 步后状态 `Sum.inl (m-j)` |
| `srcShrink_state_mark` | `Sum.inr (Sum.inl n)` 出发，`j ≤ n` 步后状态 `Sum.inr (Sum.inl (n-j))` |
| `srcShrink_pred_state` | `k+1` 步后停在 `Sum.inr (Sum.inl 0)`（涂相最后一格） |
| **`srcShrink_safe`** | `k+2` 步之内不进接受/拒绝态，入口左文**任意** |

手法：状态只与状态机有关（`TM.step` 的状态 = `(δ q g).1`），所以「不停机」只需状态轨迹，
再套 `RunSafe.not_halted_run_le`（最后一步之前没停机 ⇒ 前面全都没停机）。

**同样的活顺手给两台导航机补上**（第六批也缺）：
`walkR_state` / `walkL_state` / **`walkR_safe`** / **`walkL_safe`**。

⚠ 一个容易栽的细节：`walkR`/`walkL` 的入口状态是 `|X|+1`，走 **`|X|+1` 步**进接受，
所以 `run` 总步数 = `|X|+2`，但「不停机」只到第 `|X|+1` 步（`t-1` 时状态是 `Sum.inl 0`）。
照注释「2W+2 步」写会差一格（实测 `W=8`：`walkR` 走 19 步、`walkL` 走 26 步）。

## 2. 拼接：`advTM = 一轮 ▸ walkR ▸ srcShrink ▸ walkL`

入口 `roundGenIn W q mir src L R` → 出口 `roundGenIn W q src c L (w^(src-c) ++ R)`。
**镜像格 `mir ↦ src`、源段 `src ↦ c`、头回游标、带长逐字不变**（`w^(src-c)` 缓冲吸收差额）。

步数（`#eval` 量过，`W=8`）：

| 段 | 定理 | 步数 |
|---|---|---|
| 一轮 | `roundGen_run` | `roundGenSteps W mir src` |
| 走右 | `walkR_adv` | `2W + 3` |
| 缩短 | `srcShrink_adv`（= `srcShrink_run_g` 实例） | `src + 2` |
| 走左 | `walkL_adv` | `2W + src + 5` |
| 交接 | `seq_round` ×3 | `+3` |

`advSteps W mir src = roundGenSteps W mir src + 1 + ((2W+3) + 1 + swSteps W src)`，
`swSteps W src = (src+2) + 1 + (2W+src+5)`。

**前置条件（真限制，不是证明技巧）**：`R ≠ []`——源段 `o^(src+1) z` 后面至少一个符号。
`srcShrink` 的 `z` 之后要涂 `w`，没格子它就是坏机器（`srcShrink_step_z` 的形状要求）。

## 3. `k = 3` 真状态推进（5 → 3 → 1）

`full3TM = adv(5→3) ▸ adv(3→1) ▸ 一轮`，`W=8, q=1, mir=0, L=[], R=[x]`：

```
round1  L=[s] <o> R=[o z w w w w w | s | o o o o o o z w | s | o o o o o o z | x]     镜像=5 源段=5
adv1    ...                | s | o o o o o o z w | s | o o o o z w w | x               镜像=5 源段=3
round2  ...                | s | o o o o z w w w | s | o o o o z w w | x               镜像=3 源段=3
adv2    ...                | s | o o o o z w w w | s | o o z w w w w | x               镜像=3 源段=1
round3  ...                | s | o o z w w w w w | s | o o z w w w w | x               镜像=1 源段=1
```

* 三个镜像值 **5 / 3 / 1 两两不同**：`states_531_distinct`（用 `encCellW_inj` 硬证，
  不是只 `#eval`）。
* 总步数 **641** = 264（adv 5→3）+ 1 + 245（adv 3→1）+ 1 + 130（最后一轮）。
  上界 `5 × (roundGenSteps 8 0 5 + 1) = 1050`（**多项式**，每轮含交接 ≤ 一轮 + 1）。
* 出口状态 = `full3TM.accept`（`#eval decide` = true），左文 `[s]`、头 `o`（回游标）。

## 4. T9 循环现在到什么程度

| 环节 | 状态 |
|---|---|
| 一轮 `roundTM`（状态格/镜像格解耦） | ✅ `roundGen_run` |
| 一轮 → 下一轮的接缝 | ✅ `roundGen_feeds_next`（无条件） |
| **换源段值（状态推进）** | ✅ `adv_run`（本轮；不需要搬段机） |
| **真 `k` 轮 + 源值递减** | ✅ `full3_run`（k=3，5→3→1，全程不停机） |
| `oneStep ▸ roundTM` 那一缝（搬段机） | ⚠ 仍未接：第六批判定它是**置换**、格块恒非空，`advTM` 的 `walkL` 出口与它无关 |

**结论**：循环本体（轮 + 状态推进 + 接得上）**闭环了**；`oneStep` 那条缝（把
`oneStep` 出口喂给 `roundTM` 入口）依然是 `B` 与 `s│src` 的原地对调，仍是未接的一段。
也就是说：`roundGen` 意义上的 `k` 轮循环已经能真跑、真换状态、真不停机；
但「`oneStep` 产生的带子怎么进这个循环」还没接上。

## 5. 判据

* `lake build PvsNP`：绿（3317 jobs）
* `bash tools/gate.sh`：1/3 绿、2/3 干净（302 条定理，公理全在白）、3/3 文档绿
* 本模块零 sorry / 零 admit / 零新公理（`#print axioms` 只在 `propext / Classical.choice / Quot.sound` 上）
