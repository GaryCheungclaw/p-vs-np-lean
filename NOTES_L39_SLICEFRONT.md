# NOTES_L39_SLICEFRONT · 前端机接切片链：`m = q.eval |x|` 由机器物化（2026-11-30）

**一句话**：`SliceMachine` 缺口 1 的**接口已全部落成**——
`PvsNP/SliceFamilyFront.lean`（572 行，EXIT=0，零 sorry，`#print axioms` 只有
`propext/Classical.choice/Quot.sound`）给出

* `ChainFront` 实例 `sliceChainFront`：`mOf x = polyEval coeffs |x|`，
  机器 `frontTM := unaryTM ▸ (H ▸ CT)`，状态集 `Fin 6 ⊕ (QH ⊕ QCT)`（**不依赖 `|x|`**）；
* 语言定理 `sliceChainFront_accepts_iff`：**接受 ⟺ `x ∈ rejectedCandLang B (q.eval |x|)`**（右端真带 `q.eval`）；
* `SliceMachine` 实例 `sliceMachineFront`：`k = |FrontState| + 1`、`m = 3`、`d` 留参。

**还差的**：两段真机 `H`（站 H：`1^n ↦ 1^{polyEval coeffs n}`）与 `CT`（站 C+T：
`1^m ↦ entryTape B l m`）。它们现在以 `Station` 契约形式被**精确固定**，接上即整条通。

---

## 1. `K'` 显式

```
K' = |front| = 6 + |QH| + |QCT|                    （frontCard，只依赖码）
整链 |FrontState| = K' + (l.length + 6) + (4 + (|Qb| + 6))
k（SliceMachine）= |FrontState| + 1                （末尾 +1 = 「永不进」的问态，otmOfTM 的 Sum.inr 0）
```

机检：`frontCard_eq`、`frontState_card`、`sliceMachineFront_k`。

## 2. 前端机的三段（全在 `Option Bool`）

| 段 | 入口 → 出口（`Triple`） | 步数 | 状态 |
|---|---|---|---|
| `unaryTM` | `init x` → `oneEntry |x|` | `unarySteps x = 2|x|+4` | `Fin 6`（已有，`ChainFrontUnary`）|
| `H` | `oneEntry n` → `oneEntry (polyEval coeffs n)` | `hsteps n` | `QH`（**契约**）|
| `CT` | `oneEntry m` → `entryTape B l m` | `ctsteps m` | `QCT`（**契约**）|

`oneEntry n := ⟨[], some false, 1^n ++ [none]⟩`（头在标记 `0`，一元块在右、远端一格空白）。

`frontSteps coeffs hsteps ctsteps x = unarySteps x + 1 + (hsteps |x| + 1 + ctsteps (polyEval coeffs |x|))`
（`frontSteps_eq`；`frontSteps_eq'` 展开成 `2|x|+4+1+hsteps+1+ctsteps`）。
之后整链再接 `EnumChain.chainTM`：前端 `p x` 步 → 交接 1 步 → 链 `s` 步。

## 3. 缺口 1 的剩余部分（为什么 `H`/`CT` 没在本次落）

1. **站 H 不能用 `EvalPolyFin.evalPolyFinTM` 直接接**（本文件 §1 报告里点名的路）。
   `evalPolyFinTM` 的入口要**左带**上有模板块 `hm^n ++ hy`（reemit 相每轮从它复制 `n`），
   即要先把 `1^n` 复制成 `hm^n` 放左边（duplication），再把它与右边 `hx :: hw^n` 对齐；
   这不是一次 `mapSym` 能做的（带形 choreography），等价于站 H 自带的「duplicate」相。
   另一条路（`NOTES_D2_FRONTUNARY` 的规划）是从 `1^n` 直接跑 `d` 次倍增再 Horner，
   估算 400–700 行、两段（复制相 + Horner 相）。
2. **站 C+T（`1^m ↦ 1^m 0 tab 0^m`，即 `entryTape`）**：`tab = l.flatMap CodeBits.unary`
   是码上的固定字（O(|tab|) 个状态可写）；难点是**两次写 `m` 个单元**（`1^m` 保留 + `0^m` 新写），
   要做「无计数复制」（源块打标记、逐格推进前沿）或复用 `EvalPolyFin.reemitTM`
   （它正是「8 状态、保留源、复制 n 格」的机器，`reemitTM_run` 已绿，但要搬到 `Option Bool`
   并对齐带形）。估算 550–900 行。
3. `m = q.eval |x|` 与 `polyEval coeffs n` 的桥：`hq : ∀ n, q.eval n = polyEval coeffs n`
   （`coeffs` 是 `q` 的系数表，`EvalPolyTM.polyEval` 用反序表；`evalPolyFinTM_run` 里是
   `coeffs.reverse`，本文件统一让 `H` 的 `Out` 直接用 `polyEval coeffs`，桥由 `hq` 显式携带）。

## 4. 本文件导出的引理（可复用）

* `Station`（单段精确接口：`blank_none` / `exit`（`PaddedTape`）/ `safe`）
* `Station.comp_exit` / `comp_safe` / `Station.comp`：两段复合（步数 `p n + 1 + q n`）
* `InitStation` + `InitStation.comp`（从 `TM.init x` 起步的第一段）
* `init_state` / `init_ofTap` / `initTriple_seq`（`init` 是 `match`，投影不等价的桥）
* `run_padded_safe`（`run_padded` 的 safe 搬运版）
* `frontTM` / `frontSteps` / `frontCard` / `FrontState` / `sliceChainFrontGamma`
* **`sliceChainFront`**（`ChainFront` 实例）
* **`sliceChainFront_accepts_iff`**（`x ∈ rejectedCandLang B (q.eval x.length)`）
* `sliceMachineFront`（`SliceMachine` 实例）+ `_k` / `_alph` / `_d`

## 5. 下一棒建议

1. 先做 `CT` 的「写 `tab`」骨架（`emitTM`：状态 `i` 写 `v[i]` 右移，`O(|v|)` 状态、精确步数）——
   这是站 C+T 的一半，且对任意固定字都可用。
2. 再用 `reemitTM` 的 `Option Bool` 移植版做 `0^m` 的复制（保留 `1^m` 源），
   与 `emitTM` 拼成 `Station CT`（`Out := entryTape B l m`）。
3. 站 H：按 `NOTES_D2_FRONTUNARY` 的两相（复制 + Horner），或把 `evalPolyFinTM`
   包上一个「先把 `1^n` 铺成 `hm^n ++ hy :: []` 在左带」的前相（一个 duplication Station）。
4. 两段 `Station` 一给，`sliceChainFront_accepts_iff` / `sliceMachineFront` 立刻实例化，
   缺口 1 关闭；再与 `SliceFamilyCorrect` 的空间/时间账（`d` 的取值）对接。
