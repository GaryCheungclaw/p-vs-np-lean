# F5 · 把 ask 设备接成一台带 oracle 的 `SpaceDecider`

> 起点：F4 `AskSpace.lean`（格数/查询块/度账三条定理）、F3 `askAnswer_run`、F2 `hang`/`hang_run_st`。
> 本棒：`PvsNP/AskDecider.lean`（311 行，零 sorry / 零 admit，
> 公理实测 ⊆ `{propext, Quot.sound, Classical.choice}`）。

## 0. 一句话

把 `hang M ask S` 用 `TM.reindex` 换名装进**现成的** `SpaceDecider`（不自定义近似版），
交出它的三条账：无 ask 时判定与内层机一致；问到 ask 时整段落 `Ctl.after`；
整台空间吃下 F4 的显式多项式。

## 1. `askDecider`（定义）

```
askDecider (M : TM (Fin k) (Fin m)) (ask : Fin k) (S : TM (Fin sk) (Fin m)) (d : ℕ) : SpaceDecider
  k := Fintype.card (Fin k ⊕ Ctl (Fin sk))       -- = k + (sk + 3)
  m := m
  M := (hang M ask S).reindex (eState k sk)      -- eState = Fintype.equivFin
  d := d
```

* 复用现成 `PvsNP.SpaceDecider`（`k/m/M/d` 四格），**没有**造「近似 decider」。
* `AskHang.Ctl` 原文件只 `deriving DecidableEq`，本文件补一行
  `deriving instance Fintype for AskHang.Ctl`（不改原文件，grep 名字：`eState`）。

## 2. `askDecider_accepts`（无 ask 分支，绿）

前提：内层机在 `T` 步内不进 `ask`（`hnoask`）。结论：

```
(askDecider M ask S d).M.acceptsInSpaceBound x SB T = M.acceptsInSpaceBound x SB T
```

证明链：`acceptsInSpaceBound_reindex`（换名不改判定）→ `runInSpace_mirror`
（本文件新证：`hang` 与内层机在 `inl` 半边的 `runInSpace` 逐位同步，归纳，
单步用 `AskHang.step_inl` + `halted_inl`）→ `decide` 相等（`Sum.inl.injEq`）。

含义：**oracle 没被问到 → 答案无关**，判定器就是内层机。

## 3. `askDecider_run` / `askDecider_space`（问到 ask 分支，绿）

吃 F3 `hang_run_st` 的全部前提（检测假设 + `hbl` + 子机 `b` 步内不撞 accept/reject +
`Restores` 归位）：

* `askDecider_run`：整台（换名后）跑 `t+1+(k+2)+(1+b+1)` 步落
  `⟨e (Sum.inr Ctl.after), [], blank, r'⟩`——带子逐字是子机交还的带子（查询块原样）。
* `askDecider_space`：同一条出口，`cells = 1 + |r'|`（**精确**，一条带），并
  `|r'| ≤ n^e + e ⇒ 1 + |r'| ≤ spaceCoef d e D · n ^ spaceDeg d e D`
  ——**直接吃 F4 的 `space_bound`**（`d'=max d (e·D)`、`c'=1+d+(e+1)^D+D`）。
  `cells` 走 `AskSpace.cells`，换名不改格数（`Cfg.reindex` 只动 state）。

## 4. 为什么**没有** `.seq writeAns`（诚实记账，重要）

`TM.seq` 的交接条件是「前段进**接受态**」。`hang` 的 `accept = Sum.inl M.accept`，
跑完子机后故意停在**非停机**的 `Ctl.after`（`AskHang.step_finish` 原地不动）。
所以 `hang.seq writeAns` 的第二段**永远不会启动**（seq 一直停在 phase 1 的 `after` 上空转），
写回只能像 F3/F4 那样在**语句层面**接（`askAnswer_run`），不是机器层面。

要把三段真正压进**一台**机器，得改 `hang` 的 `after` 出口（把 `after` 变成接受态，
或在 `after` 上加「写回 ans 再停机」的转移）——那是 `AskHang.lean` 的地盘，本棒红线不许改。
**留给下一棒**：`hangHalt`（`after` 即 accept）+ `seq writeAns`，证明 `run` 前 T 步与 `hang` 逐字相同
（状态要么在 `inl`、要么在 `inr scan/pending/sub`，最后才到 `after`），从而白拿 `hang_run_st` 的结论。

## 5. 小例（decide）

`inner`（Fin 4 / Fin 2 字母表，一步接受）+ `subTM`（Fin 3，一步接受）：
`askDecider inner 3 subTM 2` 是 `SpaceDecider`；`.k = 10`（4 + 3 + 3）；`.d = 2`；
`inner_run_one`（一步后原地）；`acceptsInSpaceBound` 与内层机相等（`3` 格空间、8 步）；
`spaceDeg 2 1 1 = 2`、`spaceCoef 2 1 1 = 6`。

## 6. 名字清单（给下一棒 grep）

`PvsNP.AskDecider.askDecider` · `askDecider_k/m/d` · `step_mirror` · `halted_inl` ·
`runInSpace_mirror` · `askDecider_accepts` · `askDecider_run` · `askDecider_space` ·
`Smoke.inner` · `Smoke.subTM` · `Smoke.inner_run_one` · `eState`

## 7. 还剩什么（诚实）

- ⚠️ `askDecider_space` 的「`|z| ≤ n^e+e`」是**调用方给的假设**（查询长有界），本棒不证——
  靠检测段/子机设计给（F1 §2 的 `q(n)=n^e+e`）。
- ❌ 三段没压成一台（原因见 §4）；写回仍在语句层面。
- ❌ 没碰 `SliceGap` / `CollapseFinal`；自指那步（decider 喂回自己）留给下一棒。
- ❌ 多 ask（循环回内层机）没做——`hang` 是一次性的，多次问要外层循环机。
