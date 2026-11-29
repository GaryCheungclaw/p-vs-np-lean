# D52 · 把全无条件桥接到 `whole2` 整趟起点（D 线最后一格）

> 文件：`PvsNP/Whole2Bridge.lean`（新，只 import `PvsNP.SeamBridge2` + `PvsNP.CrossSeam`，不改任何已存在 `.lean`）
> 验证：`lake env lean PvsNP/Whole2Bridge.lean` → **EXIT=0**
> 公理：`seamMap_apply / seamIn_of_exit / blankIn_of_exit / chR_steps / blankPhase_run_add /
> whole2BridgeSteps_row` ⊆ {propext}；`whole2BridgeSteps_eq` 无公理；
> `whole2_then_bridge_run` ⊆ {propext, Classical.choice, Quot.sound}。
> 零 sorry / 零 admit。

## 1. 口径差 —— **零**（逐字对上了）

D51 判词担心的「要动 `whole2Steps` 口径」，实查结果：**不用动**。原因：

* `whole2` 的出口右文就是 `eExitLeft`/`eExitRight`（`CrossSeam.eExit_shape` 早就 `exact` 对上，定义相等）；
* 桥的入口 `seamIn` 恰好就是「`eExitLeft` 反转嵌入 + `embSym z` 读头 + `eExitRight` 逐符嵌入」，
  只差**状态**：E 侧 `Sum.inr⁵ (2:Fin4)` → 接缝机 `0`。

所以「差量」= 一个状态重置，**不是机器步数**，是一张格局映射：

```
seamMap {Q} (c : Cfg Q ΓL) : Cfg ℕ ΓH := ⟨0, (embList c.left).reverse, embSym c.head, embList c.right⟩
```

* `seamIn_of_exit`（rfl）：`seamIn W mb mn kb kn a A J R6s y₀ s₀ L`
  `= seamMap ⟨PUnit.unit, eExitLeft mb s₀ L, z, eExitRight W mb mn kb kn a A J R6s y₀⟩`
* `blankIn_of_exit`（`rw [blankIn, seamIn_of_exit]`）：桥抹白入口 `blankIn`
  = `seamSh` 跑 `(W-mb-3) + 2·mb + 9` 步，起点就是上面那个接缝像。

`whole2Steps` 一个字符没改；两边步数是**两条 run 的计数直接相加**（名义口径，同 D49 机无复合算子的约定）。

## 2. `blankPhase` 里面真的用了一次 `TM.run_add`

抹白相 `chL ▸ (bkR ▸ chR)` 的头尾都是 `chL`（中间夹 `bkR`），所以两段 `chL` 可以合并：

* `chL_run_merge {k₁ k₂} X : chL.run k₁ (chL.run k₂ X) = chL.run (k₂ + k₁) X`（`(TM.run_add chL k₂ k₁ X).symm`）
* `blankPhase_run_add`：`blankPhase mb b c = chL.run (b + K) (bkR.run b (chR.run K c))`，
  `K = ((hx :: hw^{mb+1} ++ [hz]).reverse).length + 1`
* `chR_steps : (hx :: hw^{mb+1} ++ [hz]).length + 1 = mb + 4` ⇒ 抹白段步数
  `K + b + (b + K) = 2b + 2mb + 8`（`blankPhase_steps_arith`，omega）

注意仓库里 `blankPhase` 的两处 `K` **不是同一个式子**：外层 `chL` 用 `.reverse.length + 1`，
内层 `chR` 用 `.length + 1`（`List.length_reverse` 才连起来）。照抄定义再 `unfold`，
别自作主张统一（我第一次就是照 `show` 写错，报 "not definitionally equal"）。

## 3. 成品

```
whole2BridgeSteps W mb nA kn t cs T
  = whole2Steps W mb nA kn
  + ((t + 2*mb + 9)                     -- ① 接缝机 seamSh：sh_run 口径
   + (2 * blankW T + 2*mb + 8)          -- ② 抹白相：blankPhase 口径（blankW T = |T|+1）
   + (accFK (mb+1) cs 1 + (mb+1) + 3))  -- ③ D 总装：runFK ▸ streamEnd 口径
```

**`whole2_then_bridge_run`**（`W = mb+3+t`，D 线最后一格）：四条合取

1. `(whole2 (mb+3+t) mb mn kb kn nA a).run (whole2Steps …) ⟨init⟩`
   `= ⟨Sum.inr⁵ 2, eExitLeft mb s L, z, eExitRight (mb+3+t) …⟩` ← `CrossSeam.eExit_shape`
   （`hW/hW2/hmb/hmb3` 全由 `mb+3 ≤ W` 用 `omega` 自动满足，没进前提）
2. `seamIn (mb+3+t) … = seamMap ⟨PUnit.unit, eExitLeft …, z, eExitRight …⟩` ← `seamIn_of_exit`
3. 桥 `.state = 9` ← `bridgeThenEval_run''''.1`（全无条件）
4. `streamEnd.halted` ← `bridgeThenEval_run''''.2`

前提只剩 E 侧自身的参数域 `hq/hmn/hkb/hkn/ha/hA/hAn/hJ/hv/hp/hrest`，**桥侧零前提**。

`bridgeTail mb mn kb kn t A J R6s y₀ := replicate t hw ++ embList (eRest (mb+3+t) mb mn kb kn (t+1) …)`
+ `bridgeTail_len_row : (mb+3+t)-mb-2-1 = t`、`bridgeTail_head_row : (mb+3+t)-mb-2 = t+1`
（把 `bridgeThenEval_run''''` 里那两处 `-mb-2-1` 归到 `t`/`t+1`，供之后接整体复算用）。

## 4. 剩余 / 交接

* 语义那一层还是老的：D 线现在从 `whole2` 起点一路到 `state = 9 ∧ halted` 全绿，
  但**没有**「整机 TM 单次 run」的物理复合（仓库无复合算子，`run_add` 只对同一台机），
  所以「一条 run」= 逐段嵌套 + 名义步数，和 D49/D50 同一口径。
* 若要把 D 线接进主定理（`PvsNP.lean` 的总装），需要的是：
  `whole2_then_bridge_run` 的 ③④ 与 accept 语义对齐（`streamEnd.accept = 9`）——
  本轮没碰 `PvsNP.lean`（按规矩）。
* `blankW` 仍是 `|尾巴|+1`（数据依赖），若将来要纯机器计数，按 D51 的粗上界换掉即可，`hb` 只是不等式。
