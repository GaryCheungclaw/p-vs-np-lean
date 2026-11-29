# D46 · 消掉 `singleTM5_run` / `iterStep_single` 的前提（相一~五不停机）

日期：2026-11-29 · 文件：`PvsNP/SingleClosed.lean`（新，未改任何已存在 `.lean`）
验证：`lake env lean PvsNP/SingleClosed.lean` → EXIT=0；零 sorry / 零 admit；
公理 ⊆ `{propext, Quot.sound, Classical.choice}`（逐条 `#print axioms` 核对）。

## 0. 结论

D44 留下的唯一前提

```
(1) ∀ i < singleSteps a n c, ((singleTM4 n c).run i (roundIn a n L)).state < 70+c+n
```

**已证**（`singleTM4_run_below`，无条件），于是：

* `singleTM5_run'` —— 整趟端点等式，无条件；
* `iterStep_single'` —— 物理一拍 = 这一台单机，无条件；
* 附带 `roundSteps5 = roundSteps + 1`（单机比三段两台多整整 1 步，仅相六合并的代价）。

`singleTM4_run` / `singleTM5_run` / `iterStep_single` 原样保留（带前提版仍可用），
新文件只**补前提的证明**，不改旧定理。

## 1. 状态闭合（§1）

`PvsNP.SinglePhase.lift` 是关键：它要么给 `o + r.1`（且 `< bnd`）、要么给 `bad`。
于是只要 `bnd ≤ 70+c+n`、`bad ≤ 70+c+n`，输出就 `≤ 70+c+n` —— **不需要任何子机状态界**。

* `lift_fst_le`：`bnd ≤ 上界 → bad ≤ 上界 → (lift o bnd bad r).1 ≤ 上界`（by_cases，omega）。
* `singleδ2_le`：`singleδ2` 的 `if` 链逐支（12 支：`q=9`、`q<31`、`q=32`、`q=33`、
  `q<43+c`、`q=52+c`、`q<53+c`、`q=54+c`、`q=55+c`、`q<65+c+n`、`q<70+c+n`、兜底），
  每支要么是字面量、要么是 `lift`（用上引理）。**无条件**，对所有 `q`（含 `q ≥ 70+c+n`）。
* `singleδ3_le`：`31→32`、`53+c→54+c` 两个例外都在范围内，其余归 `singleδ2_le`。
* `singleδ4_else`：`¬ q<65+c+n → q≠65+c+n → q≠69+c+n → δ4 = δ3`（unfold + 三次 `if_neg`）。
* `singleδ4_le`：唯一的「出块跳跃」只有 `69+c+n → 70+c+n`（`singleδ4_69`），
  `65+c+n` 上两分支（`→69+c+n` / 原地）也在界内。**这是 D44 缺口钉住的那一点**。
* `singleTM4_step_le` / `singleTM4_run_le`：`state ≤ 70+c+n` 是 `singleTM4` 的**不变式**
  （`TM.step` 停机则冻结、否则 `move_state` + `singleδ4_le`）。

## 2. 排掉 `= 70+c+n`（§2）——真正的活

光有 `≤` 不够：`singleTM4` 的**停机态就是** `70+c+n`，而停机后 `run` 冻结，端点看不出「早停」。
所以必须证明停机只发生在**最后一步**：

1. `roundIn_state`：入口态 `= 0`。
2. `singleTM4_penult` ★：`run (singleSteps - 1) (roundIn a n L)` 的态恰是 `69+c+n`
   （书的来源：`singleSteps` 拆成 `K + ((a*n+c)+n+2) + 1`；
   用 `singleTM4_upto_65`（`b := n`）+ `singleTM4_run` 同款 `conv_lhs`
   （`rep_succ'` + `cons_append` + `cfH_cons`）+ `cross4_run`，收在块内 `4`）。
3. `singleTM4_run_below`：反证 —— 若某 `i < singleSteps` 上态 `= 70+c+n`，
   则 `halted4_iff` 给停机，`TM.run_of_halted` 让后段冻结，
   `run (singleSteps-1)` 也得 `70+c+n`，与 2 冲突（`69+c+n ≠ 70+c+n`）；
   加上 `singleTM4_run_le` 的 `≤`，得严格 `<`。

**坑（给下一棒）**：
* `run` 的拆分方向是 `run (i+d) = run d (run i)`，`rw [TM.run_add (m := i)]` 要同时给
  `(c := roundIn a n L)` 才稳；
* `.1` 投影下的 `if` 用 `rw [if_pos/if_neg]`；**若 rw 顺手 rfl 收掉目标**，
  紧跟的 `omega` 会报 “No goals to be solved” —— 一律写 `; all_goals omega`；
* `(cfH 0 L t).state = 0` 不能靠 `exact Nat.zero_le _`（`cfH` 在非 cons 上是 stuck 的），
  先 `cases t <;> rfl` 得 `∀ t, ... = 0` 再用；
* `if_pos`/`if_neg` 在本工具链已 deprecated（`ite_eq_left`/`ite_eq_right`），不影响编译。

## 3. 回填（§3）与步数账（§4）

* `singleTM5_run'` = `singleTM5_run … (singleTM4_run_below …)`；
* `iterStep_single'` = `iterStep_single … (singleTM4_run_below …)`；
* `roundSteps5_eq`：`roundSteps5 a n c = roundSteps a n c + 1`（两个 def 直接 unfold + omega）。

## 4. 剩余

本次范围内 **无剩余**。D44 列的那条「唯一剩余」已清零；
`singleTM5`/`iterStepS` 现在与 `singleTM4`/`iterStepP` 并列时**无任何前提**。
下一棒可选：把 `iterStepS` 的 K 拍账（`iterStepsKP` 的单机版）照 `IterPhysical` 的账本重写一遍。
