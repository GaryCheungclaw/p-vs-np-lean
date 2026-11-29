# L50 · 换极性机器 `swapHalt` + 前端步数账 + 两半合口

**文件**：`PvsNP/SliceFamilyHalt.lean`（新文件，**不改任何已存在 `.lean`**，345 行）
**依赖**：`PvsNP.SliceFamilyLang`、`PvsNP.SliceFamilyFront`、`PvsNP.SliceFamilyAssembly`、
`PvsNP.CollapseFinal`（复用其中的 `TM.swapOut` / `swapOut_step` / `swapOut_halted`）
**gate**：`lake env lean PvsNP/SliceFamilyHalt.lean` → **EXIT=0**
**公理**：九个 `#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`，**无 `sorryAx`**
（`swapHalt_orun` / `swapHalt_accepts_iff` / `CleanHaltsB_O_swapHalt` 甚至是**零公理**）

---

## 0. 交付对照

| # | 要求 | 结果 |
|---|---|---|
| 1 | `swapHaltO : OTM → OTM`（accept/reject 互换，其余原样） | **成**：`OTM.swapHalt`（`:44`）。**没有重标 `Fin 2`**——`accept`/`reject` 是 `TM` 的**字段**，`OTM` 直接结构性更新 `{ M with accept := M.reject, reject := M.accept }` 即可，无需 `reindex`。`δ`/`ask`/`yes`/`no`/`wr` 全 rfl 不变 |
| 2 | `swapHaltO_accepts_iff` | **成**：`OTM.swapHalt_accepts_iff`（`:93`）`∃T 换极机接受 ⟺ ∃T 原机拒绝`；另有 `swapHalt_orun`（`:80`，**轨迹逐字相同**，任何步数）与 `swapHalt_acceptsInSpace`（`:108`，连空间口径一起翻） |
| 3 | `selChain_lang`（**不带 `ᶜ`**） | **成**：`selChain_lang`（`:224`）`selChain B.swapHalt` 接受 ⟺ `x ∈ sliceOf V q`。前提都是**原机 `B`** 上的（`CleanHaltsB_O B`、`DecidesHome B A V`、形状条件），不是换极机的 |
| 4 | `frontSteps ≤ configCount k mw (n^d+d)` | **成**：逐点版 `frontSteps_le_configCount`（`:264`）+ `∃d` 版 `exists_d_frontSteps_bound`（`:287`） |
| 5 | 两半合并 | **成（装配层）**：`SliceFamilySpace_of_bufBudget`（`:317`）+ `sliceFamilyCorrect_of_lang_budget`（`:333`）。**但对 `selChain` 本身套不上**，原因见 §4 |
| 6 | 本 NOTES | 就是这份 |

---

## 1. `swapHalt` 为什么这么短（以及为什么不用 `Fin 2` 重标）

仓库已有 `TM.swapOut`（`CollapseFinal.lean:60`）与三条搬运引理
（`swapOut_halted` / `swapOut_step` / `swapOut_run`）。`OTM` 是
`structure OTM (Q Γ) extends TM Q Γ`（`Relativization.lean:24`），`accept`/`reject` 是
**继承字段**，所以：

```lean
def OTM.swapHalt {Q Γ : Type} (M : OTM Q Γ) : OTM Q Γ :=
  { M with accept := M.reject, reject := M.accept }
```

`orun` 只依赖 `toTM.halted`、`toTM.step`、`ask`、`answer`（= `yes`/`no`）、`plain`（= `step` + `wr`），
这五样全部原样；所以 `swapHalt_orun` 是「`ostep` 相等 + 归纳」两步（`:67`、`:80`）。

**任务书建议的 `Fin 2` 重标是没必要的**：重标只在「状态型不是同一套」时才需要
（如 `SelChain` 的 `Fin (stateCard …)` 与 `Fin (k)` 的实例问题，见 L48 §7）。
同一状态型内换两个指定状态，就是字段更新。**这也是 L48 §6.2 猜测「约 40–60 行」的实际样子
（我们用了 ~90 行，多出来的在 `DecidesHome_swapHalt`）。**

### 1.1 唯一的技术坑：`halted` 的 `Or` 次序

`unfold OTM.ostep` 后两个 `if` 的条件是 `state = accept ∨ state = reject`，换极后变成
`state = reject ∨ state = accept`——**不是 defeq**（`Or.comm` 是证明不是定义）。所以
`swapHalt_ostep` 必须 `by_cases h : M.toTM.halted c.cfg` 再两边用 `swapOut_halted` 对齐，
不能 `simp` 一把梭。

---

## 2. 干净停机 / 判定器规格的搬运（`DecidesHome_swapHalt`）

* `CleanHaltsB_O_swapHalt`（`:134`）：零公理。只是把每个候选的 `(接受出口 ∨ 拒绝出口)`
  换成 `(拒绝出口 ∨ 接受出口)`、`(≠accept ∧ ≠reject)` 换成 `(≠reject ∧ ≠accept)`。
* `DecidesHome_swapHalt`（`:159`）：原机干净接受 ⟺ `∈ V` ⇒ 换极机干净接受 ⟺ `∈ Vᶜ`。

**这里不是形式上的补集搬运**——它用了 `CleanHaltsB_O` 的**出口唯一性**：
若拒绝出口在 `k` 步达成、`y ∈ V` 又在 `t' ≤ b` 步达成接受出口，则用
`orun_le_const` 把两条轨迹对齐到较早那侧，得
`ohomeAt accept y [] = ohomeAt reject y []`，与 `hne : reject ≠ accept` 矛盾
（`ohomeAt_accept_ne_reject`）。这就是 L48 `rejO_iff_not_mem` 的同一套论证，
方向反过来用（「拒绝 ⇒ 不在 V」两边都写了一遍：`:180` 起）。

⇒ 换极机**没有**破坏干净停机的出口唯一性（这是任务书点名的失败模式，实测不成立：
`CleanHaltsB_O` 只依赖「停机态集合」{accept, reject}，集合不变）。

---

## 3. `selChain_lang`：语言半搬回原口径 `V`

L48 的 `selChain_lang_compl`：

```
(∃T, selChain B 接受)  ↔  x ∈ sliceOf Vᶜ q      （B 判定 V）
```

本文件对 `B.swapHalt` 用它（换极机判定 `Vᶜ`，所以右端是 `sliceOf (Vᶜ)ᶜ q`），
再用 `sliceOf_compl_compl`（`:210`，双向 `Set.compl` 消去）拿到 `sliceOf V q`：

```
selChain_lang :
  (∃T, selChain B.swapHalt 接受)  ↔  x ∈ sliceOf V q
```

**注意陈述的机器变体**：右端口径是 `V` 的代价是**喂进去的机器换成了 `B.swapHalt`**。
这是正确的落点：`sel` 族本来就由调用方点名（`SliceFamilyCorrect A sel`），
调用方要「内层是补判定器」就传 `B.swapHalt`。前提仍是 `B` 上的原条件
（`CleanHaltsB_O B A m b` + `DecidesHome B A V m b`），换极机那边需要的 8 个形状条件
（`blank`/`start≠accept`/…/`wr`）全部由 rfl + `Ne.symm` 从原条件搬过去（`:240` 起）。

---

## 4. 步数账（L36 §5 缺口 5）

### 4.1 公式

```
frontSteps coeffs hsteps ctsteps x
  = unarySteps x + 1 + (hsteps |x| + 1 + ctsteps (polyEval coeffs |x|))
  = 2|x| + 6 + hsteps |x| + ctsteps (polyEval coeffs |x|)          （frontSteps_eq'）
```

记 `m := polyEval coeffs |x|`。两条仓库已有的算术事实：

1. `2^m * (b + 2m + 7) + (b + m + 2) ≤ 2^(3m + b + 8)`（`enum_steps_le_two_pow`）；
2. `2^(3m+b+8) ≤ configCount k mw S`，只要 `3m + b + 8 ≤ S`（`two_pow_le_configCount_of_le`）。

### 4.2 交付

* `frontSteps_le_configCount`（`:264`，逐点）：前提
  + `hfront : 2|x| + 6 + hsteps |x| + ctsteps m ≤ 2^m*(b+2m+7) + (b+m+2)`（**枚举那一截的步数界**，
    实际由 `CertEnum` 的 Horner/计数器界给，本文件不当它是免费的）
  + `hS : 3m + b + 8 ≤ |x|^d + d`（`d` 的预算）
  ⇒ `frontSteps … x ≤ configCount k mw (|x|^d + d)`。
* `exists_d_frontSteps_bound`（`:287`，`∃d` 版）：`d` 由
  `exists_d_le_of_polyStep (fun n => 3 * polyEval coeffs n + b + 8)` 造出
  （**与 `enum_budget_fits` 同一个引擎**；`enum_budget_fits` 是把这引擎作用在 `3 q.eval n + b + 8` 上，
  这里作用在 `polyEval` 上，因为缺 `coeffsOf`）。前提只有
  `hpe : PolyStep (polyEval coeffs)` + 逐点 `hfront`。

⇒ 「`hT`（接受时间 ≤ `T`）」现在只剩**一个**真正的假设：枚举那一段的步数界 `hfront`。
`configCount` 那一侧（G4 的 `2^(3m+b+8)` 塞指数）**已证完**。

---

## 5. 两半合口（`sliceFamilyCorrect_of_lang_budget`）

`SliceFamilyCorrect`（`FinalBGS.lean:126`）=
「`x ∈ sliceOf W q` ⇔ `T|x|` 步停在接受态 ∧ 全程 `space ≤ S|x|`」。

* 语言半：`SliceFamilyLang`（L48 已拆成「∃T 接受」+「T0 ≤ T」）；
* 空间半：L47 交付的是 `SliceFamilyBudget`（`BufBudgetRun`，`space + buf ≤ S`），
  比仓库装配器要的 `SliceFamilySpace`（`space ≤ S`）**强一格**。

桥：`SliceFamilySpace_of_bufBudget`（`:317`，`omega` 一行）。合口：
`sliceFamilyCorrect_of_lang_budget hL hB : SliceFamilyCorrect A sel`（`:328`）。

### 5.1 为什么不能直接对 `selChain` 套（精确陈述）

`SliceFamilyCorrect` 对**所有** `q : ℕ[X]` 量化，而 `selChain` 的 `m` 是常数参数；
`not_lang_of_fixed_m`（L48 `:439`）机检了「`m` 固定的机族必然认不出非常数切片」。
要套必须换 `SliceFamilyFront.sliceMachineFront`（`m = polyEval coeffs |x|` 由机器物化），
并把 `q` 转成 `coeffs`——仓库没有 `coeffsOf : ℕ[X] → List ℕ` 与
`polyEval (coeffsOf q) n = q.eval n`（L36 §5 缺口 1）。**这条不在本轮，未做，也不假装做了。**

### 5.2 本轮之后，`SliceFamilyCorrect` 的完整前提清单

| # | 前提 | 状态 |
|---|---|---|
| L-a | 前端机物化 `m = q.eval |x|`（`coeffsOf`） | **缺**（G-F 最后一里） |
| L-b | `CleanHaltsB_O B A m b` | 接口（真验证器满足） |
| L-c | `DecidesHome B A V m b` | 接口；换极由 `DecidesHome_swapHalt` 自动给 `Vᶜ` |
| L-d | 语言半 `∃T 接受 ⟺ ∈ sliceOf V q` | **有（`selChain_lang`，原口径）** |
| L-e | 步数账 | **有（`frontSteps_le_configCount` / `exists_d_frontSteps_bound`），只剩 `hfront`** |
| P-a | 预算半 `SliceFamilyBudget` | 有（L47 `sliceMachineOracle_bufBudgetFinal`） |
| 合口 | lang + budget ⇒ correct | **有（`sliceFamilyCorrect_of_lang_budget`）** |

---

## 6. 坑（给后续）

* `Or.comm` 不是 defeq：换极后 `halted` 的两个 `if` 条件要 `by_cases` + `swapOut_halted` 对齐，
  `simp` 不会自动过（`swapHalt_ostep`）。
* `M.swapHalt.orun` 与 `M.orun` 是**逐字相等**（`swapHalt_orun`），但 `simpa` 需要先把
  `ohomeAt B.swapHalt.accept` 用 `OTM.swapHalt_accept` 重写成 `ohomeAt B.reject`
  （`ohomeAt` 的两个参数都能 rfl 化简，`simp only` 不会替你展开 `swapHalt` 的字段投影）。
* `Set.compl_compl` 这个名字在本版 Mathlib 里**不存在**；用 `ext x; simp only [sliceOf,
  Set.mem_setOf_eq, Set.mem_compl_iff, not_not]`。
* `polyEval` 在 `PvsNP.EvalPolyTM` 命名空间里，`SliceFamilyHalt` 必须
  `open PvsNP.EvalPolyTM (polyEval)`（`SliceFamilyFront` 也是这么干的）。
* `enum_budget_fits` 的第一个合取项是**空间**（`q.eval n + 2 ≤ n^d+d`），**不是**指数项——
  想拿 `3m+b+8 ≤ n^d+d` 得自己从 `exists_d_le_of_polyStep` 造 `d`（本轮做法）。
