# L35 · 有限状态一元打印机：空间界 + 精确步数 + 接链

**文件**：`PvsNP/UnaryPrinterFin2.lean`（新文件，不改任何已存在 `.lean`）
**依赖**：`PvsNP.UnaryPrinterFin`（L33，`StF` / `mkTM` / `writeTMF`）+ `PvsNP.UnaryPrinter`（旧机，出口/`encWord`）
**gate**：`lake env lean PvsNP/UnaryPrinterFin2.lean` → **EXIT=0**，零 sorry / 零 admit
**公理**：`propext` / `Classical.choice` / `Quot.sound`（仅此三条，见文件尾 `#print axioms`）

---

## 0. 这一轮补齐了什么

L33 交了 `writeTMF W : TM (Fin (2|W|+6)) (Option Bool)` 与出口带形，但自己标了两件没做：

1. **空间界**没证（`OracleP` 成员 / `hspace` 要用）；
2. `encInputTM` 还没换成有限状态版，接链（`ChainFront`）没落地。

本轮四件全成：空间界、`encInputTMF`、空间、`ChainFront` + 整链接受判定。

## 1. `K` 的显式表达式

```
encWord m tab = encM m ++ tab ++ 0^m,        encM m = 1^m ++ [false]
|encWord m tab| = (m+1) + |tab| + m = 2m + 1 + |tab|          (encWord_length)
K = 2|encWord m tab| + 6 = 4m + 2|tab| + 8                     (encInputTMF_card)
```

* `encInputTMF m tab : TM (StFin (encWord m tab).length) (Option Bool)`，其中
  `StFin n := Fin (2n + 6)`，即状态集就是 `Fin K`，**只依赖 `m`、`tab`（码），与 `|x|` 无关**。
* 定义：`encInputTMF m tab := writeTMF (encWord m tab)`（`noncomputable abbrev`）。

## 2. 精确步数（`firstTime`）

| 输入 | 首次接受时刻 | 出口 `Q` |
|---|---|---|
| `x = b :: bs` | `2|W| + 2|x| + 3` | `|x| + 1 - |W|` |
| `x = []` | `2|W| + 5` | `2 - |W|` |

* `firstTime W x` / `padQ W x` 把这两支写成函数（`match x with`）。
* 注意：L33 的 `mkTM_run` 只给「存在 `T ≤ 2|W|+2|x|+5`」；本轮给出**精确值**
  （`mkTM_run_first_nil` / `mkTM_run_first_cons` / `writeTMF_run_first`），因为
  `ChainFront` 的 `p x`（交接前不停机）必须**正好**是首次接受时刻——
  `2|W|+2|x|+5` 对非空输入会多走 2 步，那 2 步状态已是 `acc`，会破坏 `≠ accept`。

## 3. 空间界（第 1、3 条，成了）

```
writeTMF_space W x : ∀ j ≤ 2|W| + 2|x| + 5, (writeTMF W).run j ((writeTMF W).init x).space
                     ≤ |W| + |x| + 2
encInputTMF_space m tab x : ∀ i ≤ firstTime (encWord m tab) x,
                     space ≤ |encWord m tab| + |x| + 2
```

* **与旧机同一条界** `|W| + |x| + 2`（L18 `writeTM_space` 一模一样），没有多一格。
* 证明走 `init_run_space_le_of_final`（单带 TM 带长单调 ⇒ 只看终点）：
  终点账 `exit_space_le` 用**精确** `Q = padQ`：`space = 1 + 1 + (|W|-1 + padQ) ≤ |W|+|x|+2`。
  若用 L33 的宽松 `Q ≤ |x|+2` 只能得 `+3`；精确 `Q` 才拿到 `+2`。

## 4. 第 2、4 条（成了）

* `encInputTMF_run`：出口带形**逐字**照 `UnaryPrinter.encInputTM_run`：
  `(encInputTMF m tab).run (firstTime W x) (init x) = ⟨accept, [none], hdOf W, W.tail.map some ++ 0^Q⟩`。
* `encInputTMF_padded`：对 `exitTape (encWord m tab)` 只差远端空白。
* `encInputTMF_noHalt`：首次接受前不停机（先证 `mkTM_noHalt_cons` / `_nil`，
  经 `TM.reindex` 搬到 `Fin K`）。
* `encInputTMF_seq_run`：与任意枚举机 `N` 的复合，步数 `firstTime + 1 + s`（相加）；
  `certChainTMF B m tab := encInputTMF m tab ▸ certEnumTM B`（`certEnumTM = EnumLoop.loopTM`），
  `certChainTMF_run` 是它的直接实例。
* `unaryPrinterFin_ready`：`ChainFront B l (fun _ => m) (fun _ => True) (encInputTMF m tab)
  (fun x => firstTime (encWord m tab) x)` —— 状态集 `Fin K` **有限**。
* `unaryPrinterFin_chain_accept_iff`：把上面喂进 D1 的 `chainFront_accept_iff`，
  结论与 `UnaryPrinter.unaryPrinter_chain_accept_iff` **逐字相同**：
  `(∃ T, (打印 ▸ 整链).run T (init x) 到接受) ↔ (∃ t s, |s| = m ∧ B 拒绝 s)`。

## 5. 旧机全部下游引理仍可用：过闸处换谁

`UnaryPrinter.lean` **一个字没动**，旧机及其全部引理原样在。要让状态集变有限，
只需在「过闸」处做下面这些替换（其余下游引理、陈述形状都不变）：

| 旧（`UnaryPrinter`） | 新（`UnaryPrinterFin2`） | 说明 |
|---|---|---|
| `writeTM W`（`TM St`，`St` 无限）| `writeTMF W`（`TM (Fin (2|W|+6))`）| 状态集换成 `Fin K` |
| `writeTM_run` | `writeTMF_run`（L33）/ `writeTMF_run_first`（本文件，精确 `T`、`Q`）| 出口带形逐字同形 |
| `writeTM_padded` | `writeTMF_padded`（本文件，`W ≠ []`）| 「只差远端空白」同一条 |
| `writeTM_space` | `writeTMF_space`（本文件）| **同一条** `≤ |W|+|x|+2` |
| `writeTM_noHalt` | `writeTMF_noHalt_first`（本文件）| 只到 `firstTime`（精确）|
| `encInputTM m tab` | `encInputTMF m tab` | `K = 2|encWord m tab|+6` |
| `encSteps m tab n`（= `2|W|+2n+3`）| `firstTime (encWord m tab) x` | 非空同值，空输入多 2 步 |
| `encInputTM_run` | `encInputTMF_run` | 出口同形（`Q = padQ`）|
| `encInputTM_padded` | `encInputTMF_padded` | 同形 |
| `encInputTM_space` | `encInputTMF_space` | 同界 `≤ |encWord|+|x|+2` |
| `encInputTM_seq_run` | `encInputTMF_seq_run` / `certChainTMF_run` | 步数 `firstTime+1+s` |
| `unaryPrinter_ready`（`ChainFront`）| `unaryPrinterFin_ready` | `P` 换成 `encInputTMF`，`p` 换 `firstTime` |
| `unaryPrinter_chain_accept_iff` | `unaryPrinterFin_chain_accept_iff` | 陈述**逐字**相同 |

具体受影响的两个下游文件（本轮不改，只登记）：

* `PvsNP/SliceFamilyAssembly.lean`
  - `sliceChainTM := (UnaryPrinter.encInputTM m tab).seq (chainTM B l.length)`
    （状态 `UnaryPrinter.St ⊕ …`，§38/§293 已指出 `St` 因 `writeR (r : List Bool)` 而无限）
    → 换 `(UnaryPrinterFin2.encInputTMF m tab).seq (chainTM B l.length)`，
    状态 `Fin (2|encWord|+6) ⊕ …`，**有限**。
  - 它引用的 `UnaryPrinter.unaryPrinter_chain_accept_iff` → `unaryPrinterFin_chain_accept_iff`
    （调用处参数不用改）。
  - 于是 G-K「把 `TM (St ⊕ …) → OTM (Fin k)`」这一步变成纯 `Fin` 重贴标签，不再卡在无限状态集。
* `PvsNP/EvalPolyTM.lean`（§473/§503）：把 `mOf = fun _ => m` 换成机器算出的 `m` 时，
  前端接口的实例同样换 `encInputTMF`（`p x = firstTime …`），出口带形不变。

## 6. 证明结构（复用点，给后续）

| 名字 | 内容 |
|---|---|
| `midF_erase` | 相 1′ 中段（`1+j` 步，`j ≤ |bs|`）|
| `midF_back` / `midF_back_last` | 相 2′ 中段 / 最后一格 |
| `midF_fwd` | 相 3′ 中段（`i < |W|`）|
| `midF_wR_base` / `midF_wR` | 相 4′ 起点 / 中段（`k < |W|+1`）|
| `mkTM_noHalt_cons` / `_nil` | 两分支的「首次接受前不停机」，靠上面四相中段 `simp` 掉状态 |
| `exit_space_le` | 终点占格账（用精确 `padQ`）|

坑：`∀ i ≤ n, body` 里的匿名假设 `omega` **看不到**，所以 `midF_fwd` / `midF_wR`
把 `i < |W|` / `k < |W|+1` 提成**具名**参数；连续 `rw` 时 `run 1` 要为 `step`、
`0^i ++ []` 要先 `List.append_nil` 归一，否则模式匹配不过。
