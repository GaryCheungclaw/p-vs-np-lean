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

## 5. `noHalt`：一般 `q` 已证（`ctrCount_noHalt`）

`ctrCount_noHalt (q) : ∀ t, t < 5q+4 → (run t ⟨go, segC q ++ [hs], hs, []⟩).state ≠ halt`

做法：三段**相位内状态族不变**引理（这是 C11 没做的那层「partial-run 记账」的最小版本）：

* `scanL_state`：`j ≤ |P|` 时状态仍在 `scan` 族（`P` 全 `≠ hs`）；
* `back_state`：`j ≤ |B|+1` 时状态恒为 `back k`（home 步在第 `|B|+2` 步，正是转 `emit` 那步）；
* `emit_state`：`emit r` 起 `i ≤ r` 步状态是 `emit (r-i)`（第 `r+1` 步才可能 `halt`）。

再配四条相位边界（`go` 后 / 扫描后 / 转头后 / `emit` 入口）与步数账
`5q+9 = (2+|W|) + (|B|+2) + (cntHw W + 1)`（`W = segC (q+1)`，`(W.map markC).reverse = a :: B`），
用 `omega` 分四段拼起来。`q = 0` 走 `decide`（`ctrCount_noHalt_zero`）。
另有 `ctrCount_noHalt_small`：`q ≤ 2` 时用 `interval_cases + decide` 逐拍复核（交叉验证）。

## 5′. 还差什么（诚实清单）

1. **`ΓH` 满 10 符号**：本机只借现有符号（`hx` 当「已数」标记、`hs` 双用途：深端哨兵 + home），
   没有新增符号——代价是「段里不能出现 `hs`」（`segC_ne_hs` 显式列出），这是**编码前提**。
2. 把 `cntTM` 接到真管线（`fetchExitRest` 带 → `dropEntry` 带）仍走 C11 的 `transportHyp_holds`；
   本机给出「`q` 从带子上读出来」这一段，替换 C11 那层 `hw` 整段覆盖。
3. `scanL_state`/`back_state` 只给了「状态族」不是「逐格精确形态」；若要更强的逐拍形态
   （例如把 `cntTM` 与别的机器逐拍对接），还需要把 `W.take/drop j` 的精确带子写出来（本轮没写）。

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

零 `sorry` / 零 `admit`；`#print axioms`：
`ctrCount_run` = `[propext, Quot.sound]`，`ctrCount_noHalt` = `[propext, Classical.choice, Quot.sound]`，
`fetchExitRest_align` = `[propext, Quot.sound]`。
