# L33 · 一元打印机的有限状态版（哨兵扫）—— 出口规格

**文件**：`PvsNP/UnaryPrinterFin.lean`（567 行，新文件，不动任何已存在 `.lean`）
**gate**：`lake env lean PvsNP/UnaryPrinterFin.lean` → **EXIT=0**，零 sorry / 零 admit
**公理**：`propext` / `Classical.choice` / `Quot.sound`（仅此三条）

---

## 0. 病灶与救法（一句话）

`FiniteState.writeTM_needs_input_length`：旧机的 `erase k` / `back k` 每个计数格一个状态，
`erase 0 … erase |x|` 全可达 ⇒ `K ≥ |x|+1`。救法：**擦除/回程两相去掉计数器**，
用「哨兵 + 停止条件」做成**单状态扫**：

| 相 | 旧机（`UnaryPrinter`）| 新机（`UnaryPrinterFin`）|
|---|---|---|
| 1 | `erase k`，每格 `k+1`（`|x|+1` 个状态）| `seed`（写 `some true` 到第 0 格、右移）+ `eraseR`（见非空→改空白、右移；见空白→停）|
| 2 | `back k`，每格 `k-1`（`|x|+1` 个状态）| `backR`（一路左行；见**非空**＝哨兵→停、抹哨兵）|
| 3 | `fwd k`（`|W|` 个）| `fwd (Fin |W|)`（`k` 递增，`|W|` 个）**未变** |
| 4 | `writeR (W.reverse.drop k)`（`|W|+1` 个，**列表在状态里**）| `wR (Fin (|W|+1))`（只存下标，符号现从 `W.reverse.drop j` 读）|

哨兵 `some true` **在字母表内**（`Option Bool`），相 1′ 之后是带上唯一非空格，
所以 `backR` 一读到非空就是到站。相 1′/2′ 的**状态数与 `|x|` 无关**。

## 1. `K` 的账（第 1 条）

```
StF n  =  seed | eraseR | backR | fwd (Fin n) | wR (Fin (n+1)) | acc | rej
card   =  1   +   1    +   1   +     n      +      (n+1)     +  1  +  1  = 2n + 6
```

* `card_StF : Fintype.card (StF n) = 2 * n + 6` —— 用 `StF.proxyTypeEquiv` + `Fintype.card_congr`。
* **`K = 2|W| + 6`**，只依赖码（`W`），与 `|x|` 完全无关。
* 机器 `mkTM W : TM (StF |W|) (Option Bool)`；`writeTMF W : TM (Fin (2|W|+6)) (Option Bool)`
  ＝ `(mkTM W).reindex (stEquiv W)`，其中 `stEquiv = Fintype.equivFin _ |>.trans (finCongr (card_StF _))`。
* `writeTMF` 的状态集是 `StFin |W| := Fin (2|W|+6)`：**所有可达状态按构造都 < K**，
  这正是 `OracleP` 入口闸要的东西（不需要再证可达集有界——状态类型本身就是界）。

## 2. 第 3 条：出口带形（**成了，且是同一条带形，不只是 `PaddedTape`**）

`mkTM_run (W) (hW : W ≠ []) (x)`：

```lean
∃ T Q, T ≤ 2|W| + 2|x| + 5 ∧ Q ≤ |x| + 2 ∧
  (mkTM W).run T ((mkTM W).init x)
    = ⟨.acc, [none], hdOf W, W.tail.map some ++ List.replicate Q none⟩
```

与 `UnaryPrinter.writeTM_run` 的出口**逐字同形**（`⟨acc, [none], hdOf W, W.tail.map some ++ 0^Q⟩`），
所以下游把 `writeTM` 换成 `mkTM`/`writeTMF` 时，带形引理不用改。

`W = []` 的退化情形：`mkTM_run_nilW (x)` →
`⟨acc, [], none, 0^Q⟩`，`T ≤ 2|x| + 5`，`Q ≤ |x| + 1`（与 `writeTM_run_nil` 对齐）。

`Fin K` 版：`writeTMF_run` / `writeTMF_run_nilW`（`TM.reindex_init` + `TM.reindex_run`，带形逐字不变）。

## 3. 步数账（**精确值**）

| 输入 | 相 0′ | 相 1′ | 相 2′ | 相 3′+4′ | 合计 |
|---|---|---|---|---|---|
| `x = b :: bs`（`|x| ≥ 1`）| 1 | `|bs|+1` | `|bs|+2` | `2|W|+1` | **`2|x| + 2|W| + 3`** |
| `x = []` | 1 | 1 | 2 | `2|W|+1` | **`2|W| + 5`** |

* 相 1′＝`bs.length + 1`：`bs` 是被哨兵盖掉后剩下的尾巴（`|bs| = |x|-1`）。
* 相 2′＝`bs.length + 2`：`|bs|` 步左行 + 1 步「读到哨兵」+ 1 步「抹哨兵、转 `fwd`」。
* 相 3′+4′＝`2|W|+1`：`(|W|-1)` 步右行 + 1 步转 `wR` + `|W|` 步倒写 + 1 步右挪接受。
* 定理里用**统一界** `T ≤ 2|W| + 2|x| + 5`（空输入情形取等；非空多 2 步余量，
  超过 `acc` 后的步被 `TM.run_of_halted` 吸收——本次两条都是取精确值再 `≤`，没用到 padding）。

与旧机比：旧机 `T = 2|W| + 2|x| + 3`（`writeTM_run`）——**新机非空输入也是
`2|x| + 2|W| + 3`，一模一样**；只有空输入多 2 步（旧机 `2|W|+3`，新机 `2|W|+5`，
因为空输入时哨兵仍要走「seed → 见空白 → 左行 → 抹哨兵」四步，旧机只需「擦 1 步 + 回 1 步」）。

## 4. 第 4 条：资格定理（**成了**）

```lean
theorem writeTM_can_be_finite (W : List Bool) :
  ∃ (K : ℕ) (N : TM (Fin K) (Option Bool)),
    K = 2 * W.length + 6 ∧
    ∀ x, ∃ T, T ≤ 2|W| + 2|x| + 5 ∧
      PaddedTape (exitTape W) (tap (N.run T (N.init x))) ∧
      (N.run T (N.init x)).state = N.accept
```

`N = writeTMF W`，`K = 2|W|+6`。三条一起给：**带形（只差远端空白）+ 步数界 + 已接受**，
正是「同一任务、`Fin K`、`K` 只依赖码」的完整说法。

## 5. 证明结构（四条相轨迹，供后续复用）

| 名字 | 内容 |
|---|---|
| `eraseF_trace` | 吃 `pre`：`run |pre| ⟨eraseR, L, hdOf (pre++rest), tlOf …⟩ = ⟨eraseR, 0^|pre| ++ L, hdOf rest, tlOf rest⟩` |
| `backF_trace` | `run i ⟨backR, 0^i ++ L, none, R⟩ = ⟨backR, L, none, 0^i ++ R⟩`（**无计数器**，`i` 只是「已经铺好的空白格数」）|
| `fwdF_trace` | `run i ⟨fwd ⟨0⟩, L, none, 0^q⟩ = ⟨fwd ⟨i⟩, 0^i ++ L, none, 0^(q-i)⟩`（`i < |W|`）|
| `wR_trace` | `run k ⟨wR ⟨j⟩, 0^qL, none, R⟩ = ⟨wR ⟨j+k⟩, 0^(qL-k), none, ((W.reverse.drop j).take k).reverse.map some ++ R⟩`（`j+k ≤ |W|`）|
| `pre_run_cons` / `pre_run_nil` | 相 0′–2′ 合成：到 `fwd ⟨0⟩` 起手格，右文 `0^|x|` / `0^1` |
| `tail_run` | 相 3′–4′ 合成（`2|W|+1` 步）|
| `step_wR_acc_final` | 相 4′ 最后一步的「已化简形态」（`W.map some ++ 0^A` → `⟨acc, [none], hdOf W, W.tail ++ 0^A⟩`）|

`wR` 相的符号是从 `W.reverse.drop j` **现读**的（`headD false`），状态里不存字——
这就是为什么它只需要 `Fin (|W|+1)`，也回应了 `FiniteState.writeTM_writeR_reach`
「`writeR` 只以 `W.reverse.drop k` 出现」的观察：新版把这件事**做进状态类型**。

## 6. 对整链的影响（下一步）

* 把 `encInputTM m tab` 换成 `writeTMF (encWord m tab)`：`K = 2|encWord m tab| + 6`，
  只依赖 `m`、`tab`（码），不依赖 `n`。步数界同一形状（`2|W| + 2|x| + 5`），
  `writeTM_space` 那条（`≤ |W| + |x| + 2`）本文件**没证**（任务没要求）——
  带形轨迹里左/右长度都是显式的，补起来是机械的（`tail_run` 终点的 `space` 直接算）。
* 本文件**不碰** `UnaryPrinter.lean`：旧机与它的全部下游引理原样可用；
  需要过闸的地方换成 `writeTMF` 即可。
