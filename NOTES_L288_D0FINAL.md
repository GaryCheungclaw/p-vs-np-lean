# NOTES · L288 —— 义务 A 的 `d = 0` 分支收口 + `ExactGapSmallD` 装配

新文件：`PvsNP/CollapseExactD0Final.lean`（**402 行**，零 sorry / 零 admit，未改任何既有 `.lean`）
oleans：已补 `CollapseExactD0.olean`（此前缺失），本文件自身 `.olean` 亦已产出。

## 1. 为什么 `CollapseExactD0` 不够

`CollapseExactD0.chain_gen` 的形状是

```
∃ K ≤ 3 * ys.length + 8, front.orun … K … = 终点
```

而 `PrintsExactQueryAt`（`ExactPrinter.lean:84`）要求**恰好** `T |x|` 步时停在询问态。
`K` 是存在量词 ⇒ 没法把 `T` 写成只依赖 `|x|` 的函数。
`chain_emit_bits`（`Chain1.lean:173`）的证明里见证本来**就是**闭式
`(n+2)+1+1+1+((l'+2)+1)+(|l'.reverse++[g']|+1)`，只是被 `∃ K` 藏掉了。
所以这里把它重做一遍、常数写死。

## 2. 定理清单（`namespace PvsNP.D0Proof`，最后一个在 `PvsNP`）

| 定理 | 内容 |
|---|---|
| `OTM.orun_inp_irrel` | 只改 `inp` 字段不改 `orun`（`d0OTM` 是 `front.oseq …` 加上 `inp` 覆盖，需要这条来桥） |
| `chain_gen_exact_nil` | 空块：恰好 **8** 步（`8 = 3·0+8`）到询问态，缓冲 `pre ++ unary 0 ++ []` |
| `chain_gen_exact_cons` | 非空块：恰好 **`3|ys|+8`** 步（`chain_emit_bits` 的闭式常数版） |
| `chain_gen_exact` | 合体：任意非空白块，恰好 `3|ys|+8` 步 |
| `d0_accept_ne_reject` | `(d0OTM s).accept ≠ reject`（`codeEmitOTM` 的 `|C|+1 ≠ |C|+2`） |
| `d0OTM_run` | 整机在 `3|x|+8+1+|d0Tail s|` 步时给**具体**终点 `⟨⟨ask,l,a,r⟩, codeQuery s x 1⟩` |
| `printsExactQueryAt_const1` | `PrintsExactQueryAt s (fun _ => 1)`（`reindex` 打包，`T = d0Steps s`） |
| `ExactGapSmallD_d0` | `s.d = 0 ⇒ PrintsExactQuery s` |
| **`ExactGapSmallD_final`** | `ExactGapSmallD` |
| **`pspace_subset_OracleP_unconditional_final`** | `PSPACE ⊆ OracleP codeOracle2`（**无条件**） |

`d0Steps s n = 3n + (8 + |d0Tail s| + 1)`，多项式界用现成的 `D0Proof.d0Steps_poly`。

## 3. gate

```
$ export PATH="$HOME/.elan/bin:$PATH"; nice -n 10 lake env lean PvsNP/CollapseExactD0Final.lean
EXIT=0
```

`#print axioms`（全部）：

```
'…OTM.orun_inp_irrel'                      does not depend on any axioms
'…chain_gen_exact_nil'                     [propext, Classical.choice, Quot.sound]
'…chain_gen_exact_cons'                    [propext, Quot.sound]
'…chain_gen_exact'                         [propext, Classical.choice, Quot.sound]
'…d0_accept_ne_reject'                     [propext, Quot.sound]
'…d0OTM_run'                               [propext, Classical.choice, Quot.sound]
'…printsExactQueryAt_const1'               [propext, Classical.choice, Quot.sound]
'…ExactGapSmallD_d0'                       [propext, Classical.choice, Quot.sound]
'…ExactGapSmallD_final'                    [propext, Classical.choice, Quot.sound]
'…pspace_subset_OracleP_unconditional_final' [propext, Classical.choice, Quot.sound]
```

## 4. 逐字陈述

```
PvsNP.ExactGapSmallD : Prop
PvsNP.ExactGapSmallD_final : PvsNP.ExactGapSmallD
PvsNP.pspace_subset_OracleP_unconditional_final : PvsNP.PSPACE ⊆ PvsNP.OracleP PvsNP.codeOracle2
```

被闭的义务（`CollapsePrinterExact.lean:78` 原文，逐字）：

```lean
/-- **义务 A**：`s.d ∈ {0, 2}` 时的精确预算打印机（需新机器：预算是常数 `1` / `|x|^2+2`）。 -/
def ExactGapSmallD : Prop :=
  ∀ s : SpaceDecider, (s.d = 0 ∨ s.d = 2) → PrintsExactQuery s
```

那个括号里写的「需新机器」现在只剩 `d = 0` 这台（`d = 2` 早已是 `ExactGapD2`）：

```lean
theorem ExactGapSmallD_final : ExactGapSmallD :=
  fun s h => h.elim (fun h0 => ExactGapSmallD_d0 s h0) (fun h2 => ExactGapD2 s h2)

theorem pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_of_smallD ExactGapSmallD_final
```

## 5. 现状：`pspace_subset_OracleP_unconditional` 的两条参数义务都闭合了

* 义务 B（`3 ≤ s.d`）：`CollapseExactBigDSmall.ExactGapBigD_uncond`（已在主干）；
* 义务 A（`s.d ∈ {0,2}`）：本文件 `ExactGapSmallD_final`。

所以 `pspace_subset_OracleP_unconditional (hA) (hB)` 现在可以直接喂这两个；
`pspace_subset_OracleP_of_smallD`（`CollapseExactBigDSmall.lean:759`）就是「只喂 A」的版本，
本文件 §4 用它与 `ExactGapSmallD_final` 得到**无参数**的 `PSPACE ⊆ OracleP codeOracle2`。

## 6. 未闭合 / 边界

* 本文件不再留任何义务参数；`PSPACE ⊆ P^{codeOracle2}` 这条路③从「拼装面」变成真定理。
* ⚠️ 这不等于 `P ≠ NP`：`codeOracle2` 是**某个具体 oracle**，`PSPACE ⊆ P^A` 对构造出来的 `A`
  成立本身不矛盾（`PSPACE ⊆ P^A` 与 `P^A ≠ NP^A` 可共存）。
* 未做的事（不需要做）：`CollapseExactD0` 里的 `∃ K ≤ …` 形式**保留原样没动**（硬规矩：不改既有文件）；
  本文件只是并排给出精确版。
