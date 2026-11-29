# F8 · `N` 圈 ask 循环（圈数计数版）+ 空间账修正

文件：`PvsNP/AskLoopN.lean`（658 行，零 sorry / 零 admit，公理只有 `propext` / `Quot.sound`）。

验证：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AskLoopN.lean`（零报错）。

## 1. 做法：单状态空间 + `Fin (N+1)` 圈数（不再嵌套 `seq`）

`askPair_run` 是 `askRound.seq askRound`，状态类型随圈数嵌套；N 圈那样叠会爆。
这里改成一台机器：

```
SL  Q Qs := (Q ⊕ Ctl Qs) ⊕ Fin 4                 -- askRound 的状态
LSt N Q Qs := (Fin (N+1) × SL Q Qs) ⊕ Fin 2      -- (已完成圈数, 内部状态) ⊕ 停机标签
```

* `start = Sum.inl (0, askRound.start)`，`accept = Sum.inr 0`，`reject = Sum.inr 1`；
* δ 在 `(k, Sum.inr 1)`（= `askRound` 的接受态 = 写回可续态）处：
  `k+1 < N` ⇒ `Sum.inl (k+1, askRound.start)`（带子停在「答案格 + 余带」上，正是下一圈入口）；
  否则 ⇒ `Sum.inr 0`（接受）。**这一步 `Dir.stay`，带子不动**；
* 其它 `(k, s')` ⇒ 原样用 `askRound.δ s'`（一字不改）。

关键技术点：**提升引理**（`step_lift` / `run_lift`）——`askRound` 在非停机态下跑 `n` 步，
循环机在同一带上、同一计数标签下跑 `n` 步，配置逐位对应（状态外层套 `Sum.inl (k, ·)`）。
`step_lift` 靠通用小引理 `move_map`（同带子同方向同空白符下 `move` 可随意改状态名）绕开
`move` 的边界分支展开。

## 2. 定理清单

| 名字 | 内容 |
|---|---|
| `halted_iff` / `not_halted_inl` | 停机 ⟺ 状态是 `Sum.inr` 标签 |
| `init_eq` | `init x` 的状态写成 `Sum.inl (0, Sum.inl (Sum.inl (M.init x).state))` |
| `step_lift` / `run_lift` | 一圈内：循环机 = `askRound` 原地提升 |
| `round_run_from` | **一圈真跑**（计数 `k`、内部起始格局 `c` 任意）：`Tr` 步 → `(k, Sum.inr 1)` |
| `round_noHalt_from` | 一圈 `Tr` 步内不停机 |
| `handoff_more` / `handoff_final` | 圈尾一步：`k → k+1` 回入口 / 进接受态（带子不动） |
| `nohalt_concat` | 停机沿 `run` 拼接（前段不停 + 后段不停 ⇒ 整段不停） |
| `iter` | **中间 `n` 圈**：计数 `N-1-n → N-1`，`n*(Tr+1)` 步，**且全程不停机**（run 与 noHalt 一次归纳出） |
| **`askLoopN_run`** | **N 圈一条 `run`**：步数 `Tr₁ + 1 + (N-1)*(Tr+1)`，落 `Sum.inr 0` |
| **`askLoopN_noHalt`** | 同长步数内不落接受/拒绝 |
| `space_of_run` | 出口格数 `cells = 1 + |r_N|`（无条件、精确） |
| `space_linear` | `|r_N| = |x| + N` ⇒ `cells = 1 + |x| + N` |
| `space_le` | `|r_N| ≤ |x| + N` ⇒ `cells ≤ 1 + |x| + N` |
| `space_poly` | **多项式合成**：`N ≤ |x|^d` ∧ `|r_N| ≤ |x| + N` ⇒ `cells ≤ 1 + |x| + |x|^d` |

其中 `Tr t kb bb = (t + 1 + (kb + 2) + (1 + bb + 1)) + 1 + 1`（= `askRound` 整趟步数）。

步数账：第一圈 `Tr₁` + 圈尾 1 步 + 中间 `(N-2)*(Tr+1)` + 最后一圈 `Tr+1`
= `Tr₁ + 1 + (N-1)*(Tr+1)`。N=1 时退化成 `Tr₁ + 1`（第一圈就是最后一圈）。

## 3. 空间账：F7 的 `1 + |x| + N` 要打折

F7 §5 说「N 圈后 cells = 1 + |x| + N」。**这句在底数上差一**：

* `init x` 的头格就压在第一个输入符号上，所以初始 `cells = |x|`（空输入是 1），不是 `1 + |x|`；
* 一圈把 ⟨[], a, r⟩ 变 ⟨[], ans, a :: r⟩，右带 `+1`，所以 N 圈后 `cells = |x| + N`（非空输入）。

所以本文件**不写死** `= 1 + |x| + N`，而是：

1. `space_of_run`：`cells = 1 + |r_N|`（精确，不依赖任何增长假设）；
2. `space_le` / `space_linear`：**把「每圈 +1 累计成 `|r_N| ≤ |x| + N`」当调用方假设**（F4/F5 那边
   要么从 hangHalt 几何证 `r' = head :: r`，要么直接用它自己的增长界）；
3. `space_poly`：`N ≤ |x|^d` ⇒ `cells ≤ 1 + |x| + |x|^d` —— 多项式，给 F4 自指账兜底。

严格说 `1 + |x| + N` 作为**上界**仍然成立（多一枚松弛格），这点在 `space_le` 里保住了。

## 4. `decide` 小例（真跑）

* 三圈（`oneAsk`/`idleAcc`/`ans = true`/输入 `[true]`）：**27 步**（8 + 1 + 9 + 9），
  落 `⟨Sum.inr 0, [], true, [true, true, true]⟩`，`cells = 4 = 1 + |r₃| = |x| + N`。
* 两圈对照：**18 步**（8 + 1 + 9），`⟨Sum.inr 0, [], true, [true, true]⟩` —— 与 F7 `askPair_run` 的
  `T₁ + 1 + T₂` 一致（同一台机器，不是 `seq` 拼的）。

## 5. 还剩什么（诚实）

- ❌ 「每圈 +1」的**几何证明**（`r' = a :: r`）没做：`askRound_run_from` 只给 `∃ r'`，
  要拿精确形得下到 `AskHang` 的扫描/收尾几何（F2/F3 那层）。所以增长界是**假设**，见 §3。
- ❌ 循环机的 `SpaceDecider` 包装（`Fin` 状态 + 多项式时间/空间判据）没做；
  本文件只给 run/步数/格数，`askSingleDecider` 那种 `TM.reindex` 收口留给下一棒。
- ❌ 自指那步（decider 喂回自己）、`SliceGap`/`CollapseFinal` 接线没碰（同 F5/F6/F7 §末）。
- ⚠️ `iter` 的「每圈同参数 `(t, kb, bb)`」是均匀假设（`h₂ : ∀ r'`）；若要每圈不同代价，
  得把 `iter` 改成带一族 `(tⱼ, kbⱼ, bbⱼ)` —— 簿记，无新数学。

## 6. 名字清单（给下一棒 grep）

`PvsNP.AskLoopN`：`SL` · `LSt` · `askLoopN` · `TM.run_succ'` · `move_map` ·
`askRound_accept_eq` · `askRound_reject_eq` · `askRound_start_eq` · `halted_iff` ·
`not_halted_inl` · `blank_eq` · `init_eq` · `step_lift` · `run_lift` · `Tr` ·
`round_run_from` · `round_noHalt_from` · `handoff_more` · `handoff_final` · `nohalt_concat` ·
`iter` · `askLoopN_run` · `askLoopN_noHalt` · `space_of_run` · `space_linear` · `space_le` ·
`space_poly` · `Smoke`（2 条 decide：三圈 27 步 / 两圈 18 步）
