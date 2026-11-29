# F6 · `hangHalt`：三段压成一台机器

> 起点：F5 `AskDecider.lean`（`hang` 装的 `SpaceDecider`）+ F3 `AskWriteBack`（`writeAns`/`askAnswer_run`）。
> 本棒：`PvsNP/AskSingle.lean`（~640 行，零 sorry / 零 admit，公理实测 ⊆ `{propext, Quot.sound}`）。

## 0. 一句话

F5 §4 的缺口是「`hang` 停在非停机的 `Ctl.after`，所以 `hang.seq writeAns` 第二段永不启动」。
本棒交出 `hangHalt`（子机 accept/reject 各换相到**本机自己的**接受/拒绝态，真停机），
于是 `askSingle = hangHalt.seq writeAns` 是**一台**机器，整趟 `run` 一条定理。

## 1. `hangHalt`（定义）

状态 `Ctl Qs`：`scan | pending | sub qs | dead | acc | rej`（6 个，`deriving DecidableEq`）。

- `scan` / `pending` / `sub` 与 `AskHang.Ctl` 语义一字不变（扫描判空白、交接起子机、子机逐字跑）。
- `sub S.accept → acc`、`sub S.reject → rej`：**换相到本机自己的停机态**（`Dir.stay`，带子不动）。
- `accept = Sum.inr acc`、`reject = Sum.inr rej`：都在 `inr` 半边 ⇒ `step` 到这儿就真停。
- `dead`：只用来安放对照机 `hang` 的 `Ctl.after`（在 `hang` 里是不动点）。`dead` 不是停机态、也没有入边。

## 2. 证明路线（为什么不用重抄 F1/F2 的检测段）

状态类型不同，但有嵌入 `emb : Q ⊕ AskHang.Ctl Qs → Q ⊕ Ctl Qs`（`scan/pending/sub` 同名对应，
`after ↦ dead`），带子不动（`mapEmb`）。

- `step_emb`：只要状态不是 `inl accept`、`inl reject`、`sub accept`、`sub reject` 这四个换相点，
  单步图交换：`hangHalt.step (emb c) = emb (hang.step c)`（6×case 全展开；`scan` 双分支、`sub` 用 `hbl`）。
- `run_emb`：归纳成整段交换。
- `scan_state_le`：从 `scan` 起 `l.length+1` 步内状态仍是 `scan`（cons 归纳）。
- `hang_detect_prov`：`i < t+1+(k+2)` 时 `hang` 的状态避开四个换相点
  （`i ≤ t`：`run_mirror` + `h`/`hask`/`hacc`/`hrej`；`i ≥ t+1`：`run_to_scan` + `scan_state_le`）。
- `hangHalt_pre_run`：`run_emb` + `AskHang.hang_pre_run` ⇒ `t+1+(k+2)` 步落 `⟨inr pending, [], blank, r'⟩`。

于是**检测段零重抄**，只有挂机段（交接 + 子机 + 换相）自己写单步引理。

## 3. 主定理

- `hangHalt_run`：`t+1+(k+2)+(1+b+1)` 步（与 `hang_run` 同式）落
  `⟨Sum.inr Ctl.acc, (S.run b ⟨S.start,[],blank,r'⟩) 的三段带子⟩` —— 出口是**真停机**。
- `hangHalt_noHalt`：到 `t+1+(k+2)+(1+b)` 步为止都没落进 `acc`/`rej`（不含最后换相），
  检测段用 `run_emb` + `emb_ne_acc/emb_ne_rej`（`emb` 的像里没有停机态），挂机段用 `run_dispatch_sub` + `not_halted_sub`。

## 4. 合机

```
askSingle M ask S ans := (hangHalt M ask S).seq (AskWriteBack.writeAns ans M.blank)
```

* `askSingle_run`：`(t+1+(k+2)+(1+b+1)) + 1 + 1` 步落 `⟨Sum.inr 1, [], ans, r'⟩`
  ——`1` 是 `seq` 的交接步，最后一个 `1` 是写回步；整趟是**一台机器的 run**，不是两段语句。
  吃 `Seq.seq_run_accept_from'`（`hM` = `hangHalt_noHalt`，`hN` = `writeAns_noHalt`，`hbl` = `rfl`）。
* `askSingle_space`：整趟出口 `AskSpace.cells = 1 + |r'|`。口径吃 F4 `AskSpace.restores_cells`：
  挂机段出口 `⟨acc, [], blank, r'⟩` 恰是 `1+|z|`，写回只改头一格。

⚠️ 拒绝侧：`hangHalt.reject = Sum.inr rej`，而 `Seq.seq` 的 δ 在 `M.reject` 处直接交到 `N.reject`
（`Seq.lean` 的 δ 有 `if q₁ = M.reject then Sum.inr N.reject`），所以 reject 路径的语义是**整体拒绝**，
不会误写答案位。`step_reject` 带前提 `S.accept ≠ S.reject`（两个态撞在一起时无从区分）。

## 5. 小例（decide）

`oneAsk`（Fin 4，一个 ask）+ `idleAcc`/`idleRej`（子机一步接受/拒绝）：
`hangHalt.run 6 init [true] = ⟨acc, [], false, [true]⟩`；`idleRej` 同 6 步落 `⟨rej, [], false, [true]⟩`；
`askSingle.run 8 init [true] = ⟨inr 1, [], true, [true]⟩`；`5` 步时还没停机。

## 6. 名字清单（给下一棒 grep）

`AskSingle.Ctl` · `hangHalt` · `emb` / `mapEmb` · `emb_inl/scan/pending/sub/after` · `halted_inl_iff` ·
`halted_inr_iff` · `not_halted_scan/pending/sub/dead` · `scan_ne_sub` · `emb_ne_acc` / `emb_ne_rej` ·
`step_emb` · `run_emb` · `scan_state_le` · `hang_detect_prov` · `hangHalt_pre_run` ·
`step_pending` / `step_sub` / `step_accept` / `step_reject` / `acc_fixed` · `run_dispatch_sub` ·
`hangHalt_run` · `hangHalt_noHalt` · `askSingle` · `askSingle_run` · `askSingle_space`

## 7. 还剩什么（诚实）

- ❌ `|z| ≤ n^e + e` 仍是**调用方假设**（查询长有界），本棒不证（同 F5 §7）。
- ❌ 多 ask（循环回内层机）没做：`hangHalt` 是一次性的，多次问要外层循环机。
- ❌ 没碰 `SliceGap` / `CollapseFinal` 接线，也没做自指那步（decider 喂回自己）。
- ⚠️ 本文件没有把 `askSingle` 直接装成 `SpaceDecider`（F5 的 `askDecider` 仍用 `hang`）——
  「一台机」这一层已就位，装 `SpaceDecider` 的换名（`Reindex`）留给下一棒，工作量很小。
