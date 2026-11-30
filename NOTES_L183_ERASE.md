# L183 · 末轮抹模板 `mvErase`（设计兑现）

日期：2026-11-30 · 文件：`PvsNP/MulVarErase.lean`（新，不改任何已存在 `.lean`）
gate：`EXIT=0`（只编本文件）；axioms ⊆ `[propext, Classical.choice, Quot.sound]`；零 sorry/admit

---

## 1. 交付（机检）

| 定理 | 内容 | 公理 |
|---|---|---|
| `mvErase (b) : TM ℕ ΓH` | 末轮抹模板机：4 相 + 末态，`start=0`、`accept=5+b`、`reject=6+b`、`blank=hz` | — |
| `mvEraseSteps m b` | `2*m + 2*b + 4` | — |
| `mvErase_run` | **主定理**：`run (2m+2b+4) (cfH 0 (hz::P') (hw^m ++ hx :: hw^b ++ [hz])) = cfH (4+b) (hz::P') (hw^m ++ hz^{b+2})` | propext, Quot.sound |
| `mvErase_not_halted` | 末态 `4+b` 不是停机态 | propext, Quot.sound |
| `mvErase_run_not_halted` | **出口不停机**：跑满步数后 still not halted（上层可续跑） | propext, Quot.sound |
| `mvErase_end_stay` | 末态是静默态：`δ (4+b) g = (4+b, g, stay)`，多跑几步无副作用 | propext, choice, Quot.sound |
| `meδ_fst_ne_accept` / `meδ_fst_ne_reject` | **`δ` 永不输出停机号**（`5+b`/`6+b`）：任何前缀都不会意外停机 | propext, Quot.sound |
| `walkR_hw` / `blankR` / `walkL_hz` / `walkL_hw_pad` | 4 条走路引理 | propext, Quot.sound |
| `phase1/phase2/phase3_pos/phase3_zero/phase4_pos/phase4_zero` | 四相分相引理（`m=0` 与 `m≥1` 各一套） | propext, Quot.sound |
| `mvErase_run_0_0 … _3_1` | 6 条 `decide` 真跑（b,m ∈ {0,1,2,3}） | — |

## 2. 相对 L179 NOTES §2 设计的一处更正（已按实 trace 改）

§2 的表格里相 3 只写了 `hz → (q+1,hz,L)`，相 4 从 `q=3+b` 起。
实 trace 后 `δ` 就是这张表、**不需要**相 3 的 `hw` 规则，理由：

* `walkL_hz b` 走完 `hz^b` 后读头停在**右带首格 `hz`**（就是我们刚写回的那格，状态
  `2+b`），所以「第 `b+1` 步」读的仍是 `hz`（规则 `hz → (3+b,hz,L)` 落在相 3 区间内，合法），
  左移后读头 = 块末 `hw`、`left = hw^{m-1} ++ hz::P'`——与 NOTES 的人工 trace 完全一致。
* `m=0` 时同一 `walkL_hz` 用 `k=b+1` 一次走完（多走的 1 格正是左垫空白）。

另：末态 `4+b` 显式给了 `(4+b,·,stay)` 规则（NOTES 只写「终点态」），保证「多跑若干步不改变配置」，
对上层 `Station`/`PaddedTape` 续跑更安全。

## 3. 关键坑（给后来者）

1. **状态号算术不是 defeq**：`2+b+1` 与 `3+b` 命题相等但**不**定义相等 → 用
   `simpa [show 2+b+1 = 3+b from by omega]` 或 `.trans (by rw [...])` 显式搬运。
   同理 `s+(k+1)` vs `s+1+k` 必须在 `walkL_hz` 归纳步末尾 `rw [show ... from by omega]`。
2. **`rw` 的 positional 参数别多写**：`walkR_hw b 0 (by omega) …`（`q` 只有一个位置），
   多写一个 `0` 会被当成 `hq` 的证明参数，报「numerals are data…」这种看不懂的错。
3. **`replicate k x ++ [x]` 与 `x :: replicate k x`**：文件里立了 `rep_head` 引理专治；
   `List.replicate_succ`（cons 形）与 `List.replicate_succ'`（append 形）别混。
4. `cfH q L []` 会补出 `hz`（`cfH_nil`），`step_right` 的 `R=[]` 分支要吃 `TM.move` 的空白补齐。

## 4. 交接（给总装层）

* 机器侧已就绪：`mvErase_run` 给出**精确出口** `cfH (4+b) (hz::P') (hw^m ++ hz^{b+2})`；
  尾部多出的 `b+1` 个 `hz` 正是 `PaddedTape` 该吃的（同 `MulVarAddEnc.addU_run` 出口语义）。
* `mvErase_run_not_halted` + `mvErase_end_stay`：出口不停机、且静默 ⇒ 与
  `MulVarStationWire.station_of_padded_in` / `mulVar_comp_station` 直接可接。
* 步数账：`mvEraseSteps m b = 2m+2b+4`（线性），总账用 `mvSteps_le` 的四次界即可。

## 5. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"
$ nice -n 10 lake env lean PvsNP/MulVarErase.lean > /tmp/l183.log 2>&1; echo EXIT=$?
EXIT=0
（warning 仅 2 条：mathlib 仓库本地改动、TM.step 的 if_neg 弃用提示，均与本次无关）
```
