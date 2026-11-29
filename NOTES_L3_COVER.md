# NOTES_L3_COVER — 覆盖式空间账（`PvsNP/CoverLedger.lean`）

日期：2026-11-29 · 棒：L3 · 新增文件 1 个，不改任何已绿件。

## 开工前口径

* `cellCount c = c.left.length + 1 + c.right.length`（`ChkStateH.cellCount`），
  与 `SpaceLedger` 同口径。
* 复用（open）自 `SpaceLedger.Layout`：`cellCount_of_blocks`（追加式 `= 1+g·W`）、
  `append_overflows_budget`、`exponent_must_exceed`、`pow_lt_pow_succ`。
* 新定义一个覆盖式步函数 `iterTape`（自己写的 `Nat` 递归，避开 `^[ ]` 记号依赖）。

## 交了四条（全部真定理，EXIT=0，零 sorry）

| # | 定理 | 命题 |
|---|---|---|
| 1 | `coverCellCount` | `cellCount ⟨q,[],a,blk++cnt⟩ = 1 + (blk.length + cnt.length)`；记 `W=blk.length, c=cnt.length` 即 `coverCellCount_eq : = 1 + W + c`；上界版 `coverCellCount_le` |
| 2 | `cover_cellCount_of_blocks` | `cellCount` 在覆盖式跑 `g` 圈后 **= 初值**（与 `g` 无关）。内核 `iterTape_length`：`∀g, (iterTape f g t).length = t.length`（`f` 长度保持）。不变式版 `cover_bound_of_invariant : ≤ 1 + W + c`，任意 `g` |
| 3 | `cover_no_exponent_increase` | `n≥2, D≥1, W≤n, c≤D ⇒ 1+W+c ≤ n^d + d`，**`d = D+1`**。更锋：`cover_le_pow_succ : ≤ n^(D+1)`（连 `+d` 余量都不用）。算术引理 `linear_le_pow_succ : n+D+1 ≤ n^(D+1)` |
| 4 | `cover_vs_append` | `n≥2, D≥1, c≤D, g≥n^D ⇒ n^(D+1) < 1+g·n ∧ 1+n+c ≤ n^(D+1)`（同一预算，追加爆、覆盖装下）。`append_cover_le`/`append_minus_cover` 给两账差；`cover_vs_append_concrete` 给真数反例 |

## 关键答复（任务问的三件事）

1. **压回成没成立：成立。** 覆盖式把追加式的 `g·W` 压回 `W + c`，
   再靠「长度保持的步函数」证到 `1 + W + c` **与圈数 `g` 无关**
   （`iterTape_length` + `cover_cellCount_of_blocks`）。
   ⚠️ 诚实边界：`1 + W + c` 这个带长**形式**是无条件的（`coverCellCount`），
   但「机器真的只复写不追加」这一前提，本文件用**长度保持假设**（`iterTape_length` 的
   `hf`）显式承载。要把它从一台真覆盖式机器里导出来，需要那台机器——
   本仓 `LoopInstantiate` 目前是追加式布局，没有覆盖式机器可引。这一点在文件头
   和本节都写明，**没有把假设藏进结论**。

2. **`d`–`D` 关系式：`d = D + 1`**（定理里作为显式参数 `hd : d = D + 1`）。
   对比追加式 `exponent_must_exceed : D < E`（严格抬一格）：
   覆盖式在 `n^D` 时间下，空间只要 `n^(D+1) + (D+1)`，且实际更紧
   （`≤ n^(D+1)`，本质是 `≤ n + D + 1`，即线性 + 常数）。

3. **反例给没给：给了。** `cover_vs_append_concrete`：
   `n=2, D=1, W=2, c=1, g=2`，预算 `n^(D+1)=4`：
   * 追加 `1+g·W = 5 > 4`（爆）；
   * 覆盖 `1+W+c = 4 ≤ 4`（不爆）。
   边界点 `g = n^D = 2` 取等，由 `cover_vs_append_witness` 再验一遍。

   **注意（不许糊）**：最开始我写成「`g ≥ 2 ⇒ 追加 > 覆盖`（严格）」，
   Lean 直接反驳：`g=2, c=W` 时两式相等（`1+2W = 1+2W`）。已改成
   `append_cover_le`（非严格）+ `append_minus_cover`（`c < W` 才严格），
   如实记录这个边界。

## 公理

`#print axioms` 全部落 `propext / Classical.choice / Quot.sound`，**无 `sorryAx`**。
（`Classical.choice` 只出现在用到 `Nat.lt_two_pow_self` / `Nat.pow_lt_pow_*` 的三条里，
是库引理自带，属白名单。）

## gate

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/CoverLedger.lean > /tmp/l3.log 2>&1 ; echo EXIT=$?
```
→ `EXIT=0`，零 error，零 sorry。未跑 `lake build` / `tools/gate.sh`（按交接卡）。
