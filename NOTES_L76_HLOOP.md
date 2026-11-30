# L76 · `hloop` / `hnr` / `hch`：从「接口前提」变成「定理」

文件：`PvsNP/EnumChainTMHloop.lean`（287 行，新增；**未改动任何已存在 .lean**）
gate：`lake env lean PvsNP/EnumChainTMHloop.lean` → **EXIT=0**
（前置：先 `lake env lean -o .lake/build/lib/lean/PvsNP/EnumChainTMClose.olean PvsNP/EnumChainTMClose.lean`，那台 olean 之前没建）

## 0. 结论一句话

**三条全成，而且不需要造任何新机器。** 关键发现：`EnumLoop.loop_found_poly`（`EnumLoop.lean:1159`）
的结论里**早就带着** `∀ i < K, ¬ (loopTM B).halted (run i …)`——「`K` 之前不停机」。
而 `TM.halted c := c.state = M.accept ∨ c.state = M.reject`（`TuringMachine.lean:54`），
所以「不停机」**直接给出** `state ≠ reject`。L75 把 `hnr` 当独立前提收，是因为
`loop_homeBlanks_found_space` 这条**包装层**把 `¬halted` 丢掉了——底下一直在。

## 1. 三条各来自哪

| L75 前提（`chainTM_space_le_ideal` 的逐字形状） | 来源 | 出处 |
|---|---|---|
| `hnr : ∀ i < K, (loopTM B).run i (homeBlanks …) .state ≠ reject` | `loop_found_poly` 的 `∀ i < K, ¬ halted` + `halted` 定义（`Or.inr`） | `EnumLoop.lean:1159`；`TuringMachine.lean:54` |
| `hch : (loopTM B).halted ((loopTM B).run K (homeBlanks …))` | `loop_found_poly` 的 `run K = homeAt (Sum.inr 4) s₀` ⇒ `Or.inl (homeAt_state_self …)`，再经 `padded_halted_iff` 搬到 `homeBlanks` 入口 | 同上 + `EnumStrip.lean:224` |
| `hloop : ∀ i ≤ K, (loopTM B).run i (homeBlanks …) .space ≤ m + 3` | `homeAt_space_le (Sum.inr 4) s₀` 给终点 `≤ m+2`（用 `incN_length` 得 `s₀.length = m`）→ `run_space_le_of_final` 抬成 `0..K` 全程 `m+2`（`homeAt` 入口）→ `padded_space_run` + `homeBlanks_rep_slack`（slack ≤ 1）搬到 `homeBlanks … 1` 入口得 `m+3` | `SpaceBoundTM.lean:218`、`:162`；`EnumChainTM.lean:170`、`:368/`homeBlanks_rep_slack`` |

三条全是 `loopTM B` 的**结构事实**，对泛型 `B` 无额外约束（只吃 `hacc` 那套
「每候选 ≤ b 步、干净停机」接口，和 `loopTM_found_halt_space` 完全同一套输入）。

**顺带多拿一条**：`K` 有显式上界 `K ≤ 2^m · (C · m^D)`。所以整链的步数预算
`N := (2m+2) + 1 + (2^m · (C·m^D))` 也是显式的，不用再对 `K` 存在量化。

## 2. 本文件的定理

| 定理 | 内容 |
|---|---|
| `loop_homeBlanks_found_full` | **三合一**：`∃ K ≤ 2^m·(C·m^D)`，停 + 全程 `space ≤ m+3` + `i<K` 不停机（= `hch` ∧ `hloop` ∧ `hnr` 的源头） |
| `loop_noHalt_state_ne_reject` | `¬halted ⇒ state ≠ reject`（`homeBlanks` 入口） |
| `loop_noHalt_state_ne_reject_homeAt` | 同上，`homeAt` 入口版 |
| `chainTM_space_le_handoff'` | **`hideal` 零前提版**：语义输入（`hacc`/`k₀`/`hbody`/`hsafe`）→ `∀ i ≤ s, space ≤ Bsp0`（`s` 任意；`hB` 只需 `2(|x|+1) ≤ Bsp0`） |
| `chainTM_ideal_halted_budget'` | **`hhalt` 零前提版**：`s ≥ (m+1)+(l.sum+l.length)+1+((2m+2)+1+(2^m·C·m^D))` ⇒ 整链已停 |
| `chainTM_halt_and_space_poly` | 上面两条的合体，`s` 显式写死（喂 `acceptsInSpace`） |
| `chainTM_space_le_dT5'` | `n^dT5 + dT5` 形（和 L75 的 `chainTM_space_le_dT5` 对齐，但零前提；`2(n+1) ≤ n^dT5+dT5`） |

公理：四条都是 `[propext, Classical.choice, Quot.sound]`（`#print axioms` 实测）。
零 sorry / 零 admit。

## 3. `1 ≤ m` 的位置

**本文件三条前提一次都没用 `1 ≤ m`。** `homeAt_padded_homeBlanks_rep` 有 `m = 0` 分支
（`⟨rfl,rfl,0,1,rfl,rfl⟩`），`homeAt_space_le` / `padded_space_run` 对空候选也成立，
`run_space_le_of_final` 与 `m` 无关。也就是：**`hloop`/`hnr`/`hch` 在 `m = 0` 时同样可满足**。

`hm : 1 ≤ m` 只在**搬进 `chainTM_*`** 时才需要——那是 `stripTM` 的剥段账和
`replicate_false_cons`（把「`m` 位全零」拆成 `c :: cs`）的账，属 L75 / `NOTES_L72_FRONT0.md`
的范围（`m = 0` 是零预算前端另一支）。L76 的 6 条定理里，`hm` 只出现在 §2–§4 那四条
`chainTM_*` 的形参位置上，**证明正文里没有一处消耗它**（它被原样转交给
`chainTM_space_le_handoff` / `chainTM_ideal_halted_budget`）。

## 4. 还欠什么（不是本文件的范围）

* `hl : l ≠ []`、`htab : l.flatMap CodeBits.unary = a :: as` —— 编码形状，前端 `stripTM` 的账。
* `hacc`（每候选 `≤ b` 步 + 干净停机）—— 由 `hPsp`（多项式可判定）/ `InnerOK` 那条线供给，本文件只当接口。
* `hclean`（`B` 干净停机）同上。
* `m = 0` 的整链账：`NOTES_L72_FRONT0.md`。
* 剩下真正要证的：`hacc` 本身对具体 `B` 成立（即 `B` 是多项式时间判定器）——那是
  `PolyRouteB` / `spaceDecider` 那条线，不是枚举段的机器账。

## 5. 一句提醒给下游

`hloop`/`hnr`/`hch` 现在可以直接由 `loop_homeBlanks_found_full` 一次性取到（`obtain ⟨K, hK, hhalt, hsp, hnh⟩`），
`hnr := loop_noHalt_state_ne_reject B hnh`。不要再把它们写成前提——否则会看起来像
「枚举段还欠三条」，其实一条都不欠。
