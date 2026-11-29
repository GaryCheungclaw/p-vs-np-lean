# E21 · 四条「尾巴闭式」的判决：3 假 1 真（真那条还只是实例）+ 空白尾巴通用定律

仓库 `frontier/p-vs-np-lean`，基线 HEAD `9906112`。
新文件：`PvsNP/TailForms.lean`（**不动**任何已存在 `.lean`）。
验证：`lake env lean PvsNP/TailForms.lean` → `EXIT=0`；零 sorry / 零 admit；
`#print axioms` 全部 ⊆ `[propext, Quot.sound, Classical.choice]`。

## 0. 一句话结论（这是本轮最重要的更正）

E20 把 `hIter` 的 `T ≠ []` 缺口钉成「四条机器尾巴闭式」。**这四条字面版有 3 条是假命题**，
`decide` 已判（§2）。所以「补齐四条 ⇒ `hIter` 全消」这条路**不能照原样走**：
不是缺工作量，是命题本身不成立。

## 1. 为什么假（机器几何，只需看四台机的入口/出口位置）

| 机器 | 出口块写在哪 | 尾巴可不可留 |
|---|---|---|
| `mulU` | 乘积块写在「块尾 `hz` **右侧的空白**」里（每轮 `ho` 拷贝堆在右端） | ❌ 会覆写 `T` |
| `roundMove` / `tmplReemit` | 在块尾空白里吐 `c`/`n` 格 `hw` | ❌ 会覆写 `T` |
| `addU` | 和块写在 `p`/`q` 原来的格子里（**原地压缩**），从不越过 terminator | ✅ 天然惰性 |

`T = []` 时这些格子「恰好是空白」（四台机 `blank = hz`），所以无尾定理成立；
`T ≠ []` 时机器踩上去读到的是 `T` 的首格而不是空白，`δ` 直接走错分支。

## 2. 反例（全 `decide`，`EXIT=0`；括号里是真值，便于复现）

小例一律 `a = b = 1`（`an/c/m/n = 1`）、`T = [hw]`：

| 定理 | 断言 | 真值 |
|---|---|---|
| `mulU_tail_form_refute` | 出口 `cfH 9 [hz³] [hw,hz,hw]` | state 对（`9`），但 `left = [hw,hz,hz,hz]`、`head = hw`、`right = []` —— 整条带是废的 |
| `roundMove_tail_form_refute` | 出口 `cfH 0 [hz] [hw,hx,hw,hz,hw]` | state 对（`0`），但 `left = [hx,hw,hz]`、`right = []` |
| `roundMove_tail_form_left_refute` | `left ≠ [hz]`（加固版） | ✓ |
| `mulU_tail_form_left_refute` | `left ≠ [hz,hz,hz]`（加固版） | ✓ |
| `tmplReemit_tail_form_refute` | 同 `roundMove`（`tmplReemit n = roundMove n`，定义级相等） | ✓ |
| **`addU_tail_form_decide`** | `addU(1,1)` 在 `T=[hw]` 下出口**逐字等于** `cfH 9 [hz] ([hw,hw] ++ hz :: [hw])` | **✅ 真** |

**注意「state 还对」这个坑**：`mulU`/`roundMove` 在 `T=[hw]` 下**停机状态仍然命中**
（`9`/`0`），只有带子全歪。所以任何只核 `state` 的「尾巴容忍」检查都会假绿；
必须核 `left`/`right`（`roundMove_tail_form_left_refute` / `pad_ex_hwTail_len1` 就是为这个钉的）。

## 3. 正面交付：空白尾巴的机器通用定律（这才是能用的工具）

`PvsNP/TailForms.lean` §1–§4，对**任意** `TM Q Γ`，与任意 `j : ℕ`：

| 定理 | 内容 | 前提 |
|---|---|---|
| `step_pad_rep` | 右带加 `j` 个 `blank`，跑一步后状态/左带/读头**不变**，右带只多「≤ `j` 个 blank」 | 无 |
| **`run_pad_rep`** | 跑 `n` 步同上（右带多出的空白数单调不增） | 无 |
| `run_pad_state` / `run_pad_left` / `run_pad_head` | 三项投影 | 无 |
| **`run_pad_halted`** | **停机/accept 判定对空白尾巴不变** | 无 |

推论（§6，零重证，全是现有无尾定理 + `run_pad_state/left`）：
`mulU_run_blankTail` / `roundMove_run_blankTail` / `addU_run_blankTail` /
`tmplReemit_run_blankTail` —— 四台机在 `T = replicate k hz` 下 `state` 与 `left` 都对。

`decide` 小例（§7）：`pad_ex_len0`（尾长 0 ≡ 无尾）、`pad_ex_blankTail_len1`（空白尾长 1，
`roundMove` 仍 `state 0`）、`pad_ex_hwTail_len1`（`T=[hw]` 时带子不同 —— 尾巴不惰性）。

## 4. `hIter` 全消没：**没有**，而且路线要改

- `T = []`：E20 的 `hIter_nil` + `polyEvalNoIter_run`，已消。
- `T ≠ []`：原计划（补四条尾巴闭式）**不成立**（§1/§2）。三条可行的替代路线：
  1. **空白尾巴**：把 `roundInT a n L T` 的契约缩到 `T = replicate k hz`，则 `hIter`
     由 §3 的 `run_pad_*` 直接给出（四条闭式一条都不用证，全是现有无尾定理的提升）。
     代价：E19 `seamShiftThenEval_run` 的 `T = hw :: r` 要改成空白尾巴 —— 得回到接缝那台
     机看能不能让它吐空白而不是 `hw :: r`。
  2. **变体 `addU` 式惰性**：给 `mulU`/`roundMove` 各造「带尾巴工作区」的变体机
     （先 `tailShift` 把 `T` 右移 `an`/`c` 格再开工、完工再移回）——`tailShift`/`carry_run`
     已有，但要把「移 `k` 格」一般化成 `tailShiftN`，再逐台重证一段。
  3. **只救 `addU`**：`addU` 是唯一惰性的（§1），它的尾巴版**应该**能一般化（现在是
     `decide` 实例）；但 `hIter` 一拍里 `mulU`/`roundMove` 挡在前面，单独救 `addU` 不够。
- 建议：走路线 1（成本最低，且 §3 已经把工具做完了）。

## 5. 备注（复用时要小心）

* `blanks` 不是「`T` 逐字保留」：`run_pad_rep` 只保证右带 = 无尾右带 `++ replicate j' blank`
  （`j' ≤ j`），**会少格**。要「逐字」必须额外证明「原跑程右带从不被读空」；本轮没证。
* `pad` 的尾巴必须是 `replicate j M.blank`。一般 `p`（`∀ g ∈ p, g = M.blank`）可由
  `eq_replicate_of_forall` 归到这一形（本文件 §1 已证，留给需要的人）。
* `cfH q L r` 在 `r` 不是 `cons` 字面时**不约简** —— 现成的 `cfH_state_ne` / `cfH_left_ne`
  （`r ≠ []` 即可解）比 `rfl` 稳。
* `template` 反例里 `T=[hw]` 之所以「状态还对」：`mulU` 收尾是「标记→`hz`」，踩到 `hw`
  会被当成未标记格，一路 `stay` 到 `9`；`roundMove` 的 `emit` 段踩到 `hw` 直接 `(0,g,stay)`。
* olean：本文件只提交源码；要用到它的文件先
  `lake env lean -o .lake/build/lib/lean/PvsNP/TailForms.olean PvsNP/TailForms.lean`
  （本轮已生成过一次，不跑 `lake build`）。
