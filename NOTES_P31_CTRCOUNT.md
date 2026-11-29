# P31 · C13：真计数机 `cntTM`（数 `hw` 得 `q` → 吐 `o^(q+1)`）+ 长度对齐

文件：`PvsNP/CtrCount.lean`（新；只 `import PvsNP.FetchToCtr`，未改任何一个已有 `.lean`）
起点：`cb65372`（C11 `CtrRewrite.lean` 已绿：`ctrRewrite_run` + `transportHyp_holds`）。

## 1. 补的是哪一块

C11 的缺口（`NOTES_P31_CTRREWRITE.md` §7 第 1 条）：`ctrTM q K p₀ pref` 里 `q`/`K`/`p₀` 是**机器参数**，
`hw` 碎料被整段覆盖——**没有「数 `hw` 得出 `q`」**。

本线交出：一台**零参数**的机器 `cntTM`（状态 `go / scan k / back k / emit r / halt`），
`q` 完全由带子上的 `hw` 个数决定，出口是 `o^(q+1)` 的形。

## 2. 带上编码（只用 `ΓH` 现有 10 个符号，不新增）

| 记号 | 含义 |
|---|---|
| `hw`(8) | 块标记（被数的东西） |
| `hz`(0) | 分隔 / 空白 |
| `hx`(3) | **已数**标记（`markC : hw ↦ hx`，复用） |
| `hs`(9) | 深端哨兵**兼**归位标记 home |
| `ho`(1) | 输出（一元 `o`） |
| `hk1`,`hm`,… | 未用 |

`segC q = [hw, hz, hw, hz, …]`（`q` 块，每块 `hw` + 一个 `hz` 分隔，近端在前）。

入口：`⟨go, segC q ++ [hs], hs, []⟩`（头格 = home；左边是「段 + 深端哨兵」）。

## 3. 算法（四拍，线性）

1. `go`：离开 home（写回 `hs`），左移进段；
2. `scan k`：一路左扫：`hw` → `k+1` 且写 `hx`；`hz` 照写；`hs`（深端）→ 转头 `back k`；
3. `back k`：一路右行（原样写回），撞上 home（`hs`）→ 在 home 写第一个 `ho`，转 `emit k`；
4. `emit r`：再往右写 `r` 个 `ho`（写进空白区），`r = 0` → 停机。

关键：**没有 `q` 出现在转移表里**。`k` 是状态里的计数器，只在数 `hw` 时加一。

## 4. 主定理（逐字）

```lean
theorem ctrCount_run (q : ℕ) :
    cntTM.run (5*q + 4) ⟨go, segC q ++ [hs], hs, []⟩
      = ⟨halt, List.replicate (q+1) ho ++ ((segC q).map markC ++ [hs]), hz, []⟩
```

步数 `5q + 4`（线性）：`1`(go) + `2q`(左扫) + `1`(深端转头) + `2q`(右回) + `1`(home 写首 `o`)
+ `q`(补写) + `1`(停机)。

分段引理（都是逐字）：

* `scan_run`：`run |W| (cfC (scan k) (W++[hs]) r) = ⟨scan (k+cntHw W), [], hs, (W.map markC).reverse ++ r⟩`；
* `back_walk` / `turn_back`：右行 `|B|+2`（含 home 步）落到 `⟨emit k, o :: (B.reverse ++ …), hz, []⟩`；
* `emit_run`：`run (r+1) ⟨emit r, l, hz, []⟩ = ⟨halt, o^r ++ l, hz, []⟩`；
* `rep_ho_shift`：`o^n ++ (o :: X) = o^(n+1) ++ X`。

`q = 0` 单独一句（`ctrCount_run_zero`，`by decide`）；`q = k+1` 走上面四段（`ctrCount_run_succ`）。

## 5. 还差什么（诚实清单）

1. **一般 `q` 的 `noHalt`**：目前 `ctrCount_noHalt_small` 只对 `q ≤ 2` 用
   `interval_cases + decide` 逐拍核对（`t < 5q+4` 期间状态 ≠ `halt`）。
   **一般 `q` 未做**。卡点很具体：`halt` 只能从 `emit 0` 进来，而要证「`emit 0` 不在 `N-1` 之前出现」
   就必须知道「home 步是第几步」——即 `scan`/`back` 两段的 **partial-run 记账**
   （`run j` 对每个 `j ≤ 段长` 的精确形态：`cfC (scan (k+cntHw (W.take j))) (W.drop j ++ [hs]) ((W.take j).reverse.map markC ++ r)`，
   back 段要跟踪「右边还剩几格」）。两个 partial 引理各 ~25 行，本轮没展开。
2. **`ΓH` 满 10 符号**：本机只借现有符号（`hx` 标记、`hs` 双用途），没有新增符号——
   这也意味着「段里不能出现 `hs`」（`segC_ne_hs` 显式列出），是编码前提，不是机器限制。
3. 把 `cntTM` 接到真管线（`fetchExitRest` 带 → `dropEntry` 带）仍是 C11 的 `transportHyp_holds` 那条路；
   本机给出的是「`q` 从带子上读出来」这一段，替换 C11 的 `hw` 覆盖。

## 6. 长度对齐（纯算术，`§6`）

`fetchExitRest pre s L0 = (segsH pre).reverse ++ hx^s ++ hctr :: L0`，故

`|fetchExitRest| = |segsH pre| + s + 1 + |L0|`。

取 `s = |cntRev q m g| + 1`（这就是 C11 的 `K`，即带子上 `hx` 的真实个数），
**唯一**能对上 `q + K + p₀ + 3` 的 `p₀` 是

```lean
def p₀Of (pre) (q) (L0) : ℕ := (segsH pre).length + L0.length - (q + 2)
```

定理：

```lean
theorem fetchExitRest_align (hpad : q + 2 ≤ |segsH pre| + |L0|) :
    |fetchExitRest pre (|cntRev q m g| + 1) L0|
      = q + (|cntRev q m g| + 1) + p₀Of pre q L0 + 3
```

即 `transportHyp_holds` 的 `hlen` 前提**可以构造性地消掉**：`p₀` 不是参数，是余料长度的函数；
条件 `q + 2 ≤ |segsH pre| + |L0|` 正好是「余料够长」（`q` 个 `o` 计数区 + `hctr`/锚格吃掉 `q+2` 格）。
余料不够时 `fetchExitRest_align_deficit` 记账：差 `q + 2 - (|segsH| + |L0|)`。

## 7. 验证

```
export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CtrCount.lean   # 绿
```

零 `sorry` / 零 `admit`；`#print axioms ctrCount_run` = `[propext, Quot.sound]`。
