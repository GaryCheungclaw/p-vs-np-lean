# L139 · 切片线定稿：`sliceFamilyCorrectOn_v6c`（零数值前提）

状态：`lake env lean PvsNP/SliceFamilyV6C.lean` **EXIT=0**（零 sorry / 零假定理 /
未改任何已存在 `.lean`）。

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyV6C.lean
warning: mathlib: repository has local changes: …/.lake/packages/mathlib
'PvsNP.SliceFamilyV6C.sliceFamilyCorrectOn_v6c' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
```

## 1. 做了什么

`SliceFamilyV6B.sliceFamilyCorrectOn_v6b` 的签名里只剩一条数值前提

```lean
hp : ∀ W ∈ OracleP A, ∀ q, coeffsOf q = [0, c1] →
  1 + (l.sum + l.length) + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n)
      (ctSteps (tabOf l).length) [] + 3
  ≤ dV6 c1 csp ksp (l.flatMap CodeBits.unary)
```

`SliceFamilyFrontSteps.hp_v6b` 已把它证成定理（纯闭式：空输入上左边 `= 5·|tab|+41`，
右边 `normE [0,c1] tab ≥ 5·|tab|+45`）。本文件就一行装配：

```lean
  PvsNP.SliceFamilyV6B.sliceFamilyCorrectOn_v6b (Qb := Qb) (QCT := QCT) Bof l hl A hCTsp a as htab
    hblank hne hsA hsR hbrW b hclean hb hWit
    (fun W _hW q hq => PvsNP.SliceFamilyFrontSteps.hp_v6b l q hq)
```

结果 `sliceFamilyCorrectOn_v6c` 与原定理**同结论**，前提少了 `hp` 一条。

实现注记（两处真踩过的坑）：

* `ℕ[X]` 的 `X` 要 `open Polynomial`，否则 `autoImplicit false` 下报 `Unknown identifier X`；
* `QCT` 在 `sliceFamilyCorrectOn_v6b` 的签名里**不出现于任何显式参数**，位置传参时
  `Fintype ?m` 卡住 → 必须 `(Qb := Qb) (QCT := QCT)` 命名供给。
* 依赖的 `SliceFamilyFrontSteps.olean` 之前缺失，先 `lake env lean -o …/SliceFamilyFrontSteps.olean PvsNP/SliceFamilyFrontSteps.lean`（EXIT=0，未改源码）。

## 2. 前提三分表（诚实清单）

结论：`SliceFamilyCorrectOn A Qfam (selW Bof l (HofPin 0 c1) (ctTMOf l hl) (dV6b c1 csp ksp tab (b 0)))`
其中 **`Qfam = {q : ℕ[X] | coeffsOf q = [0, c1]}`**（只读、定点：一族固定系数向量 `[0,c1]`，
即 `q = c1·X`，不随 `A`/`l` 变化）。

| # | 前提 | 类 | 说的是什么 | 为什么不是机器义务 |
|---|---|---|---|---|
| 1 | `hl : l ≠ []` | 数据 | 码表非空 | 输入形状 |
| 2 | `htab : l.flatMap CodeBits.unary = a :: as` | 数据 | 码表 = 首项 `a` 接尾巴 `as`（非空性显式化） | 输入形状 |
| 3 | `hblank` | 数据 | `Bof W` 的 blank 槽是 `none` | 机器**编码约定**（由 `Bof` 的构造给） |
| 4 | `hne` / `hsA` / `hsR` | 数据 | `Bof W` 三态 `accept/reject/start` 两两不等 | 同上 |
| 5 | `hcoeffs`（不在前提里，在 `Qfam` 里） | 数据 | `coeffsOf q = [0, c1]` | 定义 `Qfam`；`hp_v6b` 消费它 |
| 6 | `hCTsp` | 接口（数值参数） | `ctTMOf l hl` 跑 `j ≤ ctSteps … m` 步时空间 `≤ csp·m + ksp` | 对**库内既有** CT 机的空间记账，`csp/ksp` 由使用者选；不涉及切片机语义 |
| 7 | `hbrW` | 接口 | `RejB (Bof W) y ↔ y ∈ W` | 口径不同：`RejB` 讲 plain `B.run`（无 oracle），`ODecidesInTime` 讲 `M.orun A` ⇒ 不能由它推出（`NOTES_L95_SELW.md` §3(c) 的 `hbrW_eq_rejLang` 钉死差在哪；`NOTES_L119_HNP.md` §8 摘要），必须外供 |
| 8 | `hclean` | 接口 | `CleanHaltsPTB (Bof W) m (b m) 1`：内层在 `b m` 步内干净停机 | 内层预算 `b` 的契约 |
| 9 | `hWit` | 接口 | `Witness (Bof W) (b (q.eval |x|)) (q.eval |x|)`：见证串存在 | 与 `hclean` 配套的见证供给 |
| 10 | `hb` | 接口 | `b (q.eval |x|) + 2·q.eval |x| + 7 ≤ C·(q.eval |x|)^E0` | `b` 的多项式增长（把预算折进 `O(n^k)`） |
| 11 | `b : ℕ → ℕ` | 接口 | 内层停机界函数本身 | 预算选择 |

**机器义务：空。**

逐条确认（「机器义务」= 需要外部证明「切片机在这套构造下确实接受/拒绝」的那类前提）：

* `hzeroM`（零预算等价）—— **不在前提里**；已由 `SliceFamilyV6B.hzeroM_pin_budget` 内部消成显式轨迹 `T0`（`step_fix` + `chainTM_space_zero_budget`）。
* `htrace`（零预算链的显式轨迹）—— **不在前提里**；`hzeroM_pin_budget` 自己造。
* `hp`（前端步数装进 `dV6`）—— **不在前提里**；本文件用 `hp_v6b` 填掉。
* 「接受 ⇒ 语言」半 —— **不在前提里**；`sliceFamilyCorrectOn_v6b` 内部用 `accepts_q`（对任意 `d` 免费）。
* 正分支「语言 ⇒ 接受」—— **不在前提里**；内部走 `correct_pos_v6` + `OAcceptsInSpace_mono_d`。
* 空间/步数增长估计（`normE_ge`、`dV6_pos`、`dV6_le_dV6b`、`tab_length`）—— **不在前提里**，全是 `V6B`/`FrontSteps` 里的定理。

即：**结论里没有任何一条槽需要外部去证「这台机器关于 `A` 对不对」**；剩下的 11 条全部是
（i）输入数据的形状/编码约定，（ii）给定 oracle 族 `Bof` 的契约，（iii）可以自由挑选的
预算参数 `b/csp/ksp`。`#print axioms` 佐证：只用 `propext / Classical.choice / Quot.sound`。

## 3. 一句不夸大的英文陈述（论文用）

> Let `A` be a Boolean predicate on inputs and `Bof` an oracle family over `OracleP A` obeying
> the tabulation, blankness, state-distinctness and reject-language conventions, and let `b` be a
> halting budget satisfying the cleanliness, polynomial-growth and witness conditions. Then the
> pinned slice family — run with budget `dV6b = dV6 + b 0` — correctly decides, for every input `x`
> and every `q` in the fixed, read-only family `Qfam = {q | coeffsOf q = [0, c1]}` (i.e. `q = c1·X`),
> whether `x` lies in the slice `sliceOf W q`, within the stated space bound; no numerical side
> condition on the front-end step count or on the zero-budget chain remains to be proved.

（不夸大：这是**切片族在给定 oracle 族契约下的正确性 + 预算闭合**，不是 P≠NP，也不声称
`hbrW`/`hclean`/`hWit` 可去。）
