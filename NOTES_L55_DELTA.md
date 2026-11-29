# NOTES_L55_DELTA —— L55 · δ 引擎

## 结论一句话

`PvsNP/UniversalDelta.lean`（894 行，`lake env lean` **EXIT=0**，零 `sorry`/`admit`/新 `axiom`，不改任何已存在 `.lean`）
造出 L53 一直缺的那台 **δ 引擎**：读定宽入口 `padEnt w ⟨q,a,d₀⟩` 上的 `(q,a)`，在**控制**里查有限表
`U.δ`（`k·3` 支硬连线），把 `(dst,sym,dir)` 逐位写回 `padEnt w (entryOf U q a)`。四项交付全绿：

- `deltaEngineTM`（引擎）
- **`deltaEngine_run`（主定理：`7w+3` 步逐字改写，对全 `q a`，已证）**
- `deltaEngine_steps`（`7w+3` 步后进接受态）/ `deltaEngine_space`（带子长度 `|pre|+3w+1+|post|`）
- 12 条 `delta_*` + 13 条 `step_*` 单步、4 条走位 `run` 引理、`back_run_gen`/`back_run2`/`wr_run`、`field1_run`/`field2_run`

## 表编码口径（`U.δ` 从哪来）

- `U : TM (Fin k) (Fin 3)`，`δ : Fin k → Fin 3 → Fin k × Fin 3 × Dir` 是**有限函数**。
- 本引擎**不把表摊到带子上**，而是把「查表」编译进**控制**：`wr q a t` 相的第 `t` 位
  直接写 `bitAt U w q a t = (padEnt w (entryOf U q a)).getD t false`，其中
  `entryOf U q a = U.δ q a`（`S1:233`）。
- 这正是 L53 缺的那一半：`δ.dst / δ.sym / δ.dir` 过去**不在带子任何一格上**，`TM.seq` 传不了；
  本引擎把它们**生成到带子上**（`T` 段的前 `3w` 格变成新入口），于是后续 `shiftR6/shiftL6`
  能像读普通入口一样读它。

## 状态集与 K

`DSt k`：
| 构造子 | 含义 | 可达规模 |
|---|---|---|
| `go1 c : ℕ` | 数 `dst` 段 `1` 串 | `c ∈ [0,w]` ⇒ `w+1` |
| `skip1 q : Fin k` | 走 `dst` 段补零 | `k` |
| `go2 q c` | 数 `sym` 段 `1` 串 | `c ∈ [0,3]` ⇒ `4k` |
| `skip2 q a : Fin 3` | 走 `sym` 段补零 | `3k` |
| `back q a r : ℕ` | 左走回头 | `r ∈ [0,2w]` ⇒ `3k(2w+1)` |
| `wr q a t : ℕ` | 写回 | `t ∈ [0,3w]` ⇒ `3k(3w+1)` |
| `haltAccept / haltReject` | 停机 | `2` |

> ⚠️ 计数器用 `ℕ`（不是 `Fin`）**只为简化证明**（`Fin` 的 proof-term 重写极痛）；**可达状态是有限集**。
> 显式大小：`K = (w+1) + k + 4k + 3k + 3k(2w+1) + 3k(3w+1) + 2`，即 **`K = O(k·w)`（多项式）**。
> 若要接要求 `Q = Fin K` 的 `UniversalSpaceSimFin`，用 `DSt k ≃ Fin K` 的 `Fintype` 枚举打包即可；
> 本文件主定理对**任意 `k`、任意 `U`** 成立，不依赖此重打包。

## 主定理（逐字）

```
deltaEngine_run :
  (deltaEngineTM U w).run (7w+3)
    ⟨go1 0, pre, some true, (bitsList w ⟨q,a,d₀⟩).tail ++ none :: post⟩
  = ⟨haltAccept, (bitsList w (entryOf U q a)).reverse ++ pre, none, post⟩
```
前提：`EntFits w ⟨q,a,d₀⟩`、`EntFits w (entryOf U q a)`、`q+2<w`、`a+2<w`（由 `w=3k+21`、`q<k`、`a<3` 保证）。
分相步数：`w`(field1) + `w`(field2) + `1`(skip2→back) + `2w`(back) + `1`(back→wr) + `3w+1`(wr) = **`7w+3`**。

## 怎么接 L53（`rewriteT` / `shiftR6` / `shiftL6`）

1. **入口已就位**：`layOf6` 的 `T = ent5 w e`（`5w` 格，前 `3w` 是 `padEnt w e`）。本引擎作用在**前 `3w` 格**，
   要求其后紧跟一格 `none`。`ent5` 的 `3w..5w` 是 `padU w 0 ++ padU w 0`（以 `some true` 起），
   故实际布局在 `3w` 处不是 `none`——**接 L53 时先把 `T` 段单独截成「`padEnt` + 一格 `none`」再喂本引擎**，
   或把 `skip2_true`/`wr` 的终止条件从 `none` 改回 `2w`/`3w` 计数（`back` 已是计数版 `back q a r`）。
2. **之后**：`dst / sym / dir` 已是带上的 `padEnt` 三段，`decLay6_parts`（S10:318）可直接把 `(T,R,L)` 解码，
   `shiftR6`/`shiftL6`（S10:456 一带）再做「写 `sym`、按 `dir` 在 `R`/`L` 取新头符号、把 `T` 更新成 `⟨dst, 新头, dir⟩`」。
   本引擎只负责**产生** `(dst,sym,dir)`，不让它们出现在控制外——这就是 L53 的 `step6TM_run` 缺的那台机器。

## 已证清单（全部零 sorry，`axioms` 仅 `propext, Quot.sound, Classical.choice`）

- `deltaEngineTM`、`DSt`、`bitAt`、`bitsList`、`bitsList_eq`、`bitsList_getElem`
- `delta_*` 12 条 + `step_*` 13 条 + `step_go1_false_q`、`step_go2_skip2`
- 走位 `go1_run_gen`、`skip1_run_gen`、`go2_run_gen`、`skip2_run_gen`（各 `n+1` 步）
- `back_run_gen` / `back_run2`、`wr_run`、`field1_run`、`field2_run`（各 `w` 步）
- **`deltaEngine_run`（`7w+3` 步）、`deltaEngine_steps`、`deltaEngine_space`**

## notes on encoding

- 用 `List.replicate n (some true)` 表示带上字符串（避开 `map_replicate` 重写脆弱）。
- `padU w n = 1^(n+1) 0^(w-n-1)`，每段以 `some true` 起 ⇒ 段内无需计数器；只有 `back`（`2w`）与 `wr`（`3w`）用计数。
- `wr_run` 对 `cells : List (Option Bool)` 归纳；`wr` 在 `t=3w` 时转接受（不写、不动），故 `wr` 相 = `3w` 写步 + 1 收工步。
