# L15 · 精确 `n^d + d` 块，`d = 1` 切片（`PvsNP/ExactBlockD1.lean`）

承接 `ExactPrinter.lean`（`ecf71f2` 之前）的缺口：

> 需要一台把 `x` 变成「长度正好 `|x|^d + d` 的连续非空白块」、并把
> `codeQuery s x (|x|^d+d)` 打进查询缓冲的机器。

本线补 **`d = 1`**：预算变成 `g n = n + 1`，从而 `PrintsExactQueryAt s (fun n => n+1)`，
再经 `ExactPrinter.pspace_subset_oracleP_codeOracle2_of_prints` 得
`PSPACE ⊆ OracleP codeOracle2`（前提只有 `s.d = 1`）。

## 1. 机器（`exactBlockCore`，状态 `Fin 23`，字母 `Γ₅`）

不用链、不用乘法机、不用复制块。扫三遍位块，逐格发一位：

| 段 | 状态 | 步数 | 缓冲增 |
|---|---|---|---|
| 检查 + 第一遍（`1^n`） | `0,1` | `n+1` | `1^n 0` |
| 回卷① | `2,3` | `n+2` | — |
| 第二遍（`x`） | `4,5` | `n+2` | `x` |
| 回卷② | `6,7` | `n+2` | — |
| 第三遍（`1^{n+1} 0`） | `8,9,10` | `n+3` | `1^{n+1} 0` |

合计 **`5n + 10`** 步；空输入走守卫支 `12,13 + 常数延迟 14..20`，也是 `10` 步
（`5·0+10`），缓冲 `[false,true,false] = unary 0 ++ unary 1`，与主公式**同一**。

终点：状态 `11`（询问态，不是停机态），带子 `left = block.reverse ++ [0]`、`head = blank`、
`right = []`，缓冲 = `block.map true ++ [false] ++ block.map bitOf ++ block.map true ++ [true] ++ [false]`。

## 2. 缓冲对齐（「差一格」问题的实答）

**不差。** 上面原始串在 `block = x.map d1Enc` 下逐段化简：

* `block.map (fun _ => true) = replicate n true`（`map_true_encBits`），
* `block.map bitOf = x`（`map_bitOf_encBits`），

于是原始串 = `replicate n true ++ [false] ++ x ++ replicate n true ++ [true] ++ [false]`，
而 `unary n = replicate n true ++ [false]`、`unary (n+1) = replicate n true ++ [true] ++ [false]`
（`List.replicate_succ'`）。所以**逐字等于** `unary n ++ x ++ unary (n+1)`。
第三遍补的那一位 `true` 正是 `unary (n+1)` 比 `unary n` 多出来的那一位，`false` 是它的尾符；
没有多余或缺失的符号。

## 3. 交付清单（全部零 sorry / 零 admit）

1. `exactBlockCore`（`Fin 23` 机器）+ 逐格单步 `core_*` + 逐段 run `A_run..E_run`
2. `core_run_cons` / `core_run_nil` / `exactBlock_run`（`∃ l a r`，缓冲整理成
   `unary|x| ++ x ++ unary(|x|+1)`）
3. `exactBlockOTM s = exactBlockCore ▸ codeEmitOTM (codeTail s)`（`abbrev`，便于 `rw`）
4. `exactBlockOTM_run`：`5n + 11 + |codeTail s|` 步停在复合机询问态，缓冲 = `codeQuery s x (n+1)`
   （经 `OSeqProof.run_oseq` + `codeEmit_run`，`Good` 由 `good_of_endpoint_ask` 给出）
5. `printsExactQueryAt_succ : PrintsExactQueryAt s (fun n => n+1)`
   （状态集经 `Fintype.equivFin` 重标定到 `Fin K`，`K = card (Fin 23 ⊕ Fin (|codeTail s|+3))`；
   多项式界 `T n = 5n+11+|codeTail s|`）
6. `exactQueryPrinter_of_one`（`s.d=1`，`g` 点值 `n↦n+1`）、
   `printsExactQuery_of_one : s.d = 1 → PrintsExactQuery s`
7. `pspace_subset_oracleP_codeOracle2_d1 (h : ∀ s, s.d = 1) : PSPACE ⊆ OracleP codeOracle2`

公理：`{propext, Classical.choice, Quot.sound}`（`#print axioms` 四条主定理均只用这些）。

## 4. 边界（照实）

* **只证了 `d = 1`**。一般 `d`（真正的 `n^d`）不在本文件；L17 `ExactBlockDn.lean`
  走乘法链另起，与本机器不共享构造。
* 机器是 **`Γ₅` 单带、单次运行 `5n+10` 步**，因此「精确」是**步数精确**、不是「至少」：
  一旦多跑一步就进 `ask` 被 oracle 清空缓冲，所以出口步数必须是这个值（非上界）。
* 前提只有 `s.d = 1`；若某个 `SpaceDecider` 的 `d ≠ 1`，本线不覆盖（`d = 0` 也会落到
  `g n = n^0+0 = 1` 的另一支，不在本文件）。
