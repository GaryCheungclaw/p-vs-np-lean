# P31 · C11：那台计数改写机（`ctrTM`）——`TransportHyp` 变成定理

文件：`PvsNP/CtrRewrite.lean`（新，只读 `FetchToCtr.lean` / `DropSegOut3.lean` 的手法，未改任何一个已有 `.lean`）

## 1. 一句话

C10 留下的唯一带形缺口 `TransportHyp`（读表出口带 → 删格入口带）**不再是规格**：
本线造了机器族 `ctrTM q K p₀ pref`，并在 `transportHyp_holds` 里把它实例化，
`TransportHyp` 在该机器上**是定理**（前提只剩一条长度簿记 `|T| = q + K + p₀ + 3`）。

## 2. 机器（三态）

```lean
inductive CSt | left : ℕ → CSt | write : List ΓH → CSt | halt
```

* `left k`：左行 `k` 步到深端（不写）。
* `left 0` 的转移：`(.write W, hz, Dir.stay)` —— **原地不动**，把整段 `W` 交给第二趟（这正是本线把证明做短的
  关键改动：不再在转移步里「先写一格、右移一格」，于是第二趟就是干净的「整段覆盖」）。
* `write (a :: w)`：写 `a`、右移；`write []`：在当前格写 `hk1` 并 `halt`。

`W = wFull q K p₀ pref = wPhys q K p₀ ++ pref.reverse`（物理左→右序），
`wPhys = hz^p₀ ++ (hctr :: (hx^K ++ (ho^(q+1) ++ [hz])))`，`wOut = wPhys.reverse`
（`wOut = ctrSeg q K ++ hctr :: hz^p₀`）。

## 3. 主定理（逐字）

```lean
theorem ctrRewrite_run (pref Tl : List ΓH) (b x : ΓH) (Rb : List ΓH)
    (hT : Tl.length + 1 = q + K + p₀ + 3) :
    (ctrTM q K p₀ pref).run (2 * (pref.length + (q + K + p₀ + 3)) + 3)
      ⟨CSt.left (pref.length + 1 + (q + K + p₀ + 3)), hz :: (pref ++ (Tl ++ [b])), x, Rb⟩
    = ⟨CSt.halt, pref ++ wOut q K p₀, hk1, x :: Rb⟩
```

* 入口带 = `hz :: (pref ++ T)`，`|T| = q+K+p₀+3`（这就是 `out3 … (fetchExitRest …)` 的形状）。
* 出口左带 = `pref ++ wOut`（`pref` = 深端 pad 里那截**原值保留**的前缀；`wOut` = 目标区 + `hctr`）。
* **步数闭式**：`2 (|pref| + |T|) + 3 = O(段长)`（两趟各一遍 + 转相 + 收尾；
  老实说：不是常数，机器族按 `(q,K,p₀,pref)` 索引，段长由入口带长度给定）。

`ctrRewrite_noHalt`：同一入口、`t < 2 (|pref| + |T|) + 3` 期间**状态恒 ≠ `halt`**。
做法：`stN`（只看状态的单步函数）+ `run_state_total`（状态轨迹 = `stN` 迭代，无需「未停机」前提，
因 `stN halt = halt`）+ 两条纯组合迭代引理 `iter_left` / `iter_write`。

## 4. `TransportHyp` 实例化

```lean
theorem transportHyp_holds
    (hlen : (fetchExitRest pre ((cntRev q m g).length + 1) L0).length = q + K + p₀ + 3) :
    TransportHyp (ctrTM q K p₀ (delBlk dcode g' ++ List.replicate q' ho))
      (2 * ((delBlk dcode g' ++ List.replicate q' ho).length + (q + K + p₀ + 3)) + 3)
      q m g pre L0 q' g' dcode K p₀ x Rb
```

即 C10 的 `stepRTM_full_run'` 里那条 `htr : TransportHyp …` **可以消掉**（前提从「一台机器的规格」
降为「入口带长度簿记」，而后者由 `fetchExitRest` 的定义直接给出）。
`pref := delBlk dcode g' ++ o^q'`（深端 pad 覆盖 `hz` 的那一截，`p₀` 自由），
出口左带 `= delBlk ++ (o^q' ++ wOut) = delBlk ++ (o^q' ++ (ctrSeg q K ++ hctr :: hz^p₀))`，
与 `dropEntry_left` 完全对齐。

## 5. 与 C10 交接卡的关系（诚实声明）

* C10 的结论「必须是**计数改写机**：数 `hw` → 吐 `o^(q+1)+x^K` → 补 `hctr`」在**物理上**被本线实现为
  「逐格覆盖」：机器把整段 `wPhys ++ pref.reverse` 从左到右重写进深端，`hw` 碎料**不参与计算**（被覆盖）。
* 因此这里的 `q`（以及 `K`、`p₀`）是**机器参数**，不是机器在带子上数出来的。
  本线**没有**做到「数 `hw` 的个数得到 `q`」（那需要真正的计数器/`hm` 记账），这条仍留着；
  但 `TransportHyp` 作为「出口带 = `ctrSeg` 形态」的接口**已经是定理**，这正是 C10 缺的那一块。
* 零 `sorry` / 零 `admit`；`#print axioms` 只有 `propext` / `Classical.choice` / `Quot.sound`。

## 6. `decide` 小实例（`q = 0,1,2`，`K = 1`）

| 定理 | q | K | p₀ | pref | 入口 `left` | 步数 |
|---|---|---|---|---|---|---|
| `demo_run_zero` | 0 | 1 | 1 | `[]` | 6 | 13 |
| `demo_run_one` | 1 | 1 | 1 | `[ho,hz]` | 9 | 19 |
| `demo_run_two` | 2 | 1 | 0 | `[hz]` | 8 | 17 |

全部 `by decide`，逐字对上 `pref ++ wOut q K p₀`。

## 7. 还剩什么

1. **真计数**：`hw` → `q`（`mod 3m` 记账），把 `q` 从参数变成带子上读出来的量（`hm` 标记法，C10 §4）。
2. 右带换相段（改写机出口 → 删格机入口的 `hk1`/`x` 对齐已在 `transportHyp_holds` 里落地，其余段按 C9/C10 拼）。
3. 把 `stepRTM_full_run'` 的 `htr` 换成 `transportHyp_holds`，得到**前提里没有 `TransportHyp`** 的整链
   （机械替换，本线未改 `FetchToCtr.lean`：铁律不许动已存在文件）。
