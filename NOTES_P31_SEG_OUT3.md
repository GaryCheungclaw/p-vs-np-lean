# NOTES_P31_SEG_OUT3 · `o` 块段 → 状态段搬运机 `segOut3TM`（C5b 线，2026-11-29）

仓库 `projects/frontier/p-vs-np-lean`，HEAD 起点 `f443c19`。
本棒只**新增**两个文件：

- `PvsNP/SegTransportOut3.lean`（484 行，**零 error / 零 sorry / 零 admit**）
- `PvsNP/FetchPhaseNoHalt.lean`（上一棒写的读表相位闸门 + 整步不停机，本棒复核编译绿，一并提交）

没改任何已存在的 `.lean`（`UniformStepFetch` / `UniformStepWire` / `UniformStepDL` /
`PhaseNoHaltD` / `Fetch3H` / `PvsNP.lean` / `Audit.lean` 一个字没动）；`PvsNP.lean` /
`Audit.lean` 未登记（按分工只加自己的文件）。

## 0. 一句话

`fetch3H` 出口左带是 `o` 块段（`out3 q' g' dcode` 形），`stepRTM` 入口左带是状态段
`entryL n q q'`。本棒造一台真机 `segOut3TM` 把「`q'` 块 + 旧状态块 + 长度计数区」搬成
`entryL`，交**逐字出口 + 闭式步数 + 不停机 + `decide` 真跑**。
零 `sorry`、零 `admit`；`#print axioms` 只有 `propext / Quot.sound / Classical.choice`。

## 1. 机器（`SegTransportOut3.lean`）

```
入口左带：z · ho^q' · z · ho^(q+1) · (hx^n ++ [hctr])        读头在段右侧任意格
出口左带：z · hw^q' · z · ho^(q+1) · z^(n+2)  =  entryL (n+2) q q'
```

状态 `0..6`（只有 `6` 是停机态，`accept = reject = 6`）：

| 状态 | 干什么 |
|---|---|
| 0 | 写 `hs`、左移一格 |
| 1 | 过第一格 `z` |
| 2 | 读 `q'` 块：`ho ↦ hw` |
| 3 | 读旧状态块：`ho ↦ ho`（原样保留，留给 `setStateFrom` 之后才擦） |
| 4 | 数计数器：`hx ↦ hz` |
| 5 | 右行回 `hs` |
| 6 | 停机 |

**长度记账全在带上**：状态里只有相位数字 `0..6`，`n` 一格都没进状态——
`hx^n` 是 `fetch3H` 计数器 `hx^(len+1)` 的形状，`hctr` 是计数器哨兵；
`hx^n ++ [hctr]`（`n+1` 格）搬成 `hz^(n+2)`（= `entryL` 末尾长度区）。

## 2. 主定理（`K = n+1`，计数器非空）

```lean
theorem segOut3_run_pre (q q' n : ℕ) (hq' : 1 ≤ q') (x : ΓH) (r0 : List ΓH) :
    segOut3TM.run (2 * (n + 1) + 2 * q + 2 * q' + 9)
      ⟨0, srcSeg q q' (n + 1), x, r0⟩ = ⟨5, entryL (n + 2) q q', hs, r0⟩

theorem segOut3_run_succ (q q' n : ℕ) (hq' : 1 ≤ q') (x : ΓH) (r0 : List ΓH) :
    segOut3TM.run (2 * (n + 1) + 2 * q + 2 * q' + 10)
      ⟨0, srcSeg q q' (n + 1), x, r0⟩ = ⟨6, entryL (n + 2) q q', hs, r0⟩
```

- `srcSeg q q' K = [z] ++ (ho^q' ++ ([z] ++ (ho^(q+1) ++ (hx^K ++ [hctr]))))`，本棒取 `K = n+1`。
- 出口左带**逐字**是 `entryL (n+2) q q'`（`hz_two`：`hz^n ++ [hz,hz] = hz^(n+2)` 收尾）。
- 读头压着 `hs`（`stepRTM` 入口就读头在 `hs`）。
- 闭式步数：`2·(n+1) + 2q + 2q' + 10`；停机前一步（状态 `5`）是 `−1` 那版（`segOut3_run_pre`）。

### 2b. 一般 `K ≥ 1` 形（计数器长度不进状态）

`K = n+1` 只是 `obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero` 一层包装：

```lean
theorem segOut3_run (q q' K : ℕ) (hq' : 1 ≤ q') (hK : 1 ≤ K) (x : ΓH) (r0 : List ΓH) :
    segOut3TM.run (2 * K + 2 * q + 2 * q' + 10) ⟨0, srcSeg q q' K, x, r0⟩
      = ⟨6, entryL (K + 1) q q', hs, r0⟩

theorem segOut3_NoHaltG' (q q' K : ℕ) (hq' : 1 ≤ q') (hK : 1 ≤ K) (x : ΓH) (r0 : List ΓH) :
    NoHaltG segOut3TM ⟨0, srcSeg q q' K, x, r0⟩ (2 * K + 2 * q + 2 * q' + 10)
```

`K = 0`（目标 `entryL 1`）没做：那格相位账要多算一层（`s4 0` + 回扫长度只差 1），
要单独一条链；本棒按 `1 ≤ K` 交付，`hK` 摆在签名里不藏。

> 实务上 `K = 0` 不出现：计数器段是 `hx^(cnt+1) ++ [hctr]`（`cnt ≥ 0`），
> 所以 `K = cnt+1 ≥ 1` 恒成立；`hK` 是免费的。

## 3. 出口逐字 / 步数拆解

| 段 | 步数 | 定理 |
|---|---|---|
| 0 写 `hs` | 1 | `s0` |
| 1 过 `z` | 1 | `s1` |
| 2 `q'` 块 `ho↦hw` | `q'` | `s2`（`scanMark` 通用扫） |
| 2→3 撞非 `ho` | 1 | `s2x` |
| 3 旧状态块原样 | `q+1` | `s3` |
| 3→4 撞非 `ho`（stay） | 1 | `s3x` |
| 4 计数器 `hx↦hz` | `n+1` | `s4` |
| 4→5 撞 `hctr`、右移掉头 | 1 | `s4x` |
| 5 右行回 `hs` | `&#124;C5&#124;+1` | `retPrev` |
| 5→6 撞 `hs` 停机 | 1 | `s5_hs` |

`|C5| = n+q+q'+3`（`hlen`），合计 `2(n+1)+2q+2q'+10`。

## 4. 不停机

```lean
theorem segOut3_noHalt (q q' n : ℕ) (hq' : 1 ≤ q') (x : ΓH) (r0 : List ΓH) :
    ∀ i < 2 * (n + 1) + 2 * q + 2 * q' + 10,
      (segOut3TM.run i ⟨0, srcSeg q q' (n + 1), x, r0⟩).state ≠ 6
```

`noHaltG_iff_state : halted c ↔ c.state = 6`（只有 `6` 停）；手法是「停机前一步状态是 `5`」
（`segOut3_run_pre`）+ `TM.not_halted_run_le` 倒推全段——与 `FetchPhaseNoHalt` 同一手法。
上界 `2(n+1)+2q+2q'+10`（不含终点）。仓库口径的 `NoHaltG` 包装：

```lean
theorem segOut3_NoHaltG (q q' n : ℕ) (hq' : 1 ≤ q') (x : ΓH) (r0 : List ΓH) :
    NoHaltG segOut3TM ⟨0, srcSeg q q' (n + 1), x, r0⟩ (2 * (n + 1) + 2 * q + 2 * q' + 10)
```

## 5. `decide` 实例（真跑，逐字对照）

| 参数 | 步数 | 出口 |
|---|---|---|
| `q=2, q'=1, n=0` | 18 | `entryL 2 2 1` |
| `q=0, q'=1, n=1` | 16 | `entryL 3 0 1` |
| `q=1, q'=3, n=2` | 24 | `entryL 4 1 3` |

## 6. 不能假装的地方（如实）

真正的 `out3 q' g' dcode` 段里，`q'` 块**外侧**还有 `dcode`、`g'` 两个 `o` 块（`out3 a b c`
的 `c` 在近端）。这两块进不了 `entryL`，得去右带参数区（`regionRight W g' q' d`）。
把它们删掉 = 把整段向读头方向挪 `dcode+g'+2` 格，那是「弃置区」那台机的活。
本机入口是**已经清掉那两块**的带形；`srcSeg` 就是这个显式断言，不藏。

## 7. 还剩什么

1. **弃置区删格机**：把 `dcode`、`g'`（及其 `hz` 隔）从 `q'` 块外侧删掉/挪走，
   即 `fetch3H` 真出口 `out3 q' g' dcode` → 本机入口 `srcSeg` 的那一棒（§7 缺口 1 的剩余部分）。
2. **右带参数区落位**：`q'`、`g'`、`dcode` 进 `regionRight`（本机只处理左带，右带原样带着）。
3. **好/坏分支**：本机是单出口（无条件搬到 `entryL`）；`setStateFrom` 的上层分流（接受/拒绝）
   仍未接（那在 `stepRTM` 里）。
4. 整步 `NoHalt` 已由 `FetchPhaseNoHalt.stepFetch_noHalt_{right,stay,left}` 交出（本棒复核绿，
   未改一字）；本文件补 `segOut3_noHalt` + `NoHaltG` 包装。
5. **`K = 0`**（`entryL 1`）没做，见 §2b。
