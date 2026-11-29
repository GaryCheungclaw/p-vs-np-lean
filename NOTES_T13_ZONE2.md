# T13 · `n = 0` 正式支持（`zδ2` / `zoneTM2`）+ 奇偶约束下的 `q` 实例

文件：`PvsNP/ZoneControl2.lean`（新文件，未改任何已存在 `.lean`，包括 `CandidateZone.lean`）。
验证：`lake env lean PvsNP/ZoneControl2.lean` → `EXIT=0`，零 sorry/admit。

## 1. 为什么改机（而不是绕开）

`ZoneControl.lean` 的 `zone_contract` 只对 `n ≥ 1`：`init [] = ⟨g (t+1), [], none, []⟩`，
而 `zδ` 对 `(g _, none)` 落默认分支 `(rej, _, stay)` → 1 步 `reject`（`zone_empty_rejects`）。
空输入**一格都没有**，标记相位没处踩，所以「宽度 `0 → 2(t+1)`」这件事原机做不到。

## 2. 补法：只加 1 条转移

`zδ2` = `zδ` 再加

```
(Sum.inr (.g (j+1)), none) ↦ (Sum.inr (.w (j+1)), some false, Dir.right)
```

即「`g` 遇空白先补一格 `false`、右行进 `w`」——正是 `m` 遇空白那条（`m_blank_step`）的形状，
所以补两格、进回程，与常规一轮的收尾**完全同形**。`zoneTM2 t q` 只是把 `δ := zδ2 q`。

**关键观察**：`n ≥ 1` 的整条路径上，所有 `g` 态的头都是 `some _`（`homeAt` 形），
从不碰 `(g _, none)`；故 `zδ2` 与 `zδ` 在该路径上**逐步同值**。于是
`fwd_run / bwd_run / round_run / all_run / zone_run` 对 `zoneTM2` 逐条重放（`simp` / induction，
与原文件一对一），全部一次通过。

## 3. 空输入整趟（实测段）

`init []` 4 步：`g (t+1)` 遇空白 → 写 `false`、进 `w (t+1)` → `w` 再补 `false`、左行进 `b (t+1)`
→ `b` 左文空（`b_step_empty`）→ `b_end_step` 落 `homeAt (nx q t) (0^2)`。

* `t = 0`：`nx q 0 = Sum.inl q`，直接是 `homeAt (Sum.inl q) (0^2)` = 终点（`m = 2`）。
* `t ≥ 1`：`nx q t = Sum.inr (g t)`，再 `all_run` 跑 `t` 轮补到 `0^(2+2t) = 0^(2(t+1))`。

合计 `4 + (2t²+6t) = 2t²+6t+4` —— 恰是 `zone_run` 公式 `2n+2tn+2t²+6t+4` 在 `n = 0` 处的值。

## 4. 交付

| 定理 | 内容 |
|---|---|
| `g_blank_start` | 那条新转移的单步展开 |
| `zone_empty_start` | `init []` →（4 步）`homeAt (nx q t) (0^2)` |
| `zone_empty_run2` | `init []` →（`2t²+6t+4` 步）`homeAt (Sum.inl q) (0^(2(t+1)))` |
| `zone_run_all` | **所有** `n`：`1^n → 0^(n+2(t+1))`，`2n+2tn+2t²+6t+4` 步 |
| **`zone_contract2`** | `m = n+2(t+1)` ⇒ 落 `homeAt (Sum.inl q) (0^m)`，**所有** `n`（含 0） |
| `threeX_eval` / `threeX_parity` | `q = C 3 * X`：`q.eval n = 3n`，`q.eval n - n = 2n` **恒偶** |
| `threeX_contract_rounds` | `t := n-1` 满足 `q.eval n = n+2(t+1)` |
| **`zone_contract2_threeX`** | `zone_contract2` 在 `q = 3X`、`m = q.eval n = 3n`、`t = n-1` 上实例化 |

奇偶实例的意义：`zone_contract2` 的宽度义务 `m = n+2(t+1)` 等价于「`m - n` 偶且 `≥ 2`」。
`q = 3X` 给出 `q.eval n - n = 2n` 恒偶，`t = n-1` 反解成立 —— 契约确有**非空**满足者，
且不是靠 `t = 0` 的退化情形（`t` 随 `n` 走）。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms` 逐条）。

## 5. 边界 / 剩余

* 本轮**没动** `CandidateZone.lean`；`zδ2`/`zoneTM2` 摆在 `PvsNP.ZoneCtl2` 命名空间，
  与原 `zδ`/`zoneTM` 并存。若上游要合并，「把 1 条转移并进 `zδ` + 重跑 CandidateZone 6 条」
  仍是一次可选的收口（不在本轮）。
* 严格 `noHalt` 只对 `zoneTM`（`n ≥ 1`）证过；`zoneTM2` 的空输入路径的 `noHalt` 未证
  （空路径只有 4 步、终点前都是 `w`/`b` 非停机态，可直接套 `NH` 小件；本轮未做，非阻塞）。
* 步数上界：`zone_run_all` 的同一条 `2n+2tn+2t²+6t+4 ≤ 8(n+t+1)²`（`n=0` 时是 `2t²+6t+4`），
  由 `ZoneControl.zone_steps_le` 原样覆盖，无需重证。
