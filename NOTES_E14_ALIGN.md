# E14 · `2W` 索引对齐（整趟最后一条几何）

文件：`PvsNP/Whole2Align.lean`（`namespace PvsNP.Whole2`，没改任何已存在的 `.lean`）
验证：`lake env lean PvsNP/Whole2Align.lean` 全绿；零 sorry/admit；公理只有
`propext` / `Quot.sound` / `Classical.choice`。

## 0. 问题

E13 的 `whole2_run` 绿了，但留两条接缝前提：

* `hsplit : hdrRight W v h t = Lg ++ b :: R`，`hLg : Lg.length = 2 * W`
* `hrest : reemitStr W mb ++ (b :: R) = brInRight W mb kb a A J y R6s`

E13 推过一遍发现 `2W` 落在「第二个剩余格子的 tail 中间」。本文件把它算死。

## 1. 算出来的东西（`hdrRight_drop_twoW`）

记 `H = (if h then (encHeadW W v).tail else (encCellW W v).tail)`（长 `W-1`），
`t = p :: q :: t2`，每格长 `W`：

```
hdrRight W v h t = H ++ cell p ++ cell q ++ encCellsW W t2
2W               = (W-1) + W + 1
⇒ drop (2W) (hdrRight) = (cell q).tail ++ encCellsW W t2
```

即 **`2W` 比「第二格开头」多一个符号**，落在第二格 tail 的第一个符号上。
总偏移 ≡ `-1 (mod W)`（hdrRight 长 `(W-1) + W·|t|`）。

`decide` 对账（`W=4, v=1, h=false, t=[(2,false),(0,false)]`）：

* `hdrRight = o z w | o o o z | o z w w`（11 个符号）
* `take 8 = [o,z,w,o,o,o,z,o]`（头段 3 + 第二格 4 + 第三格首符 1）
* `drop 8 = [z,w,w] = (encCellW 4 0).tail` —— **头是 `z`，不是 `o`**

## 2. `hsplit` 是编码的推论（`hdrRight_split_twoW`）

`∃ Lg b R, hdrRight = Lg ++ b :: R ∧ |Lg| = 2W ∧ b::R = (cell q).tail ++ encCellsW W t2`。
不需要任何前提（只要 `v+2≤W`、`p.1+2≤W`、`q.1+2≤W`、`2≤W`）。
所以 E13 的 `hsplit` 可以**消去**：`whole2_run_data` 就是 `whole2_run` 套这条。

## 3. `hrest` **不是**编码的推论（`hrest_false_q0`，证死）

`brInRight = reemitStr ++ (encCellsW W A ++ (encCellW W a ++ …))`（`brInRight_eq`），
桥入口侧 `2W` 之后的头符号**永远是 `o`**（每格首符都是 `o`，`encCellsW_cell_headD`）。
而数据侧：第二格是 `(0,false)` 时 `drop (2W)` 的头是 `z`（`encCellW_zero_tail`）。
`z ≠ o`，所以

```
reemitStr W mb ++ ((encCellW W 0).tail ++ encCellsW W t2) ≠ brInRight …     （任何 A/a/kb/J/y/R6s）
```

**结论：`hrest` 是布局的垫片条件（跟 `BridgeFull.hJ` 同性质），不是 `encCellsW` 结构的推论。**
留成假设是诚实口径；但它应该被显式认成「数据/布局条件」。

算术上还要求长度同余：数据侧余长 ≡ `W-1 (mod W)`，
桥侧余长 = `W(nA+3) + kn + 3 + |R6s|`（用 `hJ`）→ 需 `kn+3+|R6s| ≡ W-1 (mod W)`。

## 4. 入口口径（为什么改成「按 2W 分好」的口径不是回避）

`relayR = fillW (2W+1) (o :: reemitStr) ▸ leftBy (2W+1)`，`fillW` 是**无条件覆写**：
它只看「前面 `2W` 个符号有多长」，不看内容。字面证明：

`relayR_entry_irrel`：`Lg`、`Lg'` 长都是 `2W` ⇒
`relayR.run (4W+3) ⟨0, X, o, Lg ++ b::R⟩ = relayR.run (4W+3) ⟨0, X, o, Lg' ++ b::R⟩`
（两边都 `rw [relayR_run]` 到同一个正规形）。

所以整趟 `whole2_run` 的行为**只取决于** `|Lg|`、`b`、`R` —— 把「右文已按 `2W` 切开」
写进入口形状是**等价变换**（不是少证一步），而且更诚实：它把真正的剩余条件（`hrest`，
数据侧一个符号的对齐）单独亮出来。

## 5. 交付物

| 名字 | 内容 |
|---|---|
| `cellW_len` / `cellW_tail_len` / `hdrLeft_tail_length` / `cellW_cons` | 格子长度与「首符恒 `o`」 |
| `encCellsW_two` | `encCellsW` 两格展开 |
| `hdrRight_drop_twoW` | ★ `2W` 对齐 = 第二格 tail ++ 其余 |
| `hdrRight_split_twoW` | ★ `hsplit` 是编码推论（长 2W，内容算出） |
| `encCellW_zero_tail` / `encCellsW_cell_headD` / `brInRight_eq` | 证死的三块积木 |
| `hrest_false_q0` | ★ `hrest` 在 `q=(0,false)` 数据上必假 |
| `relayR_entry_irrel` | ★ 入口口径等价性（前 `2W` 内容无关） |
| `whole2_run_data` | ★ `hsplit` 消去，只剩具体对齐下的 `hrest` |

## 6. 还剩什么（精确）

1. **`hrest` 的数据条件要在布局层落实**：物理带上「头格之后」的第一格必须让
   `2W` 窗正好落在整格边界 —— 即布局需要一个符号的垫片（跟 `hJ` 一样是长度账）。
   现在它是一条显式前提，语义是「`(cell q).tail ++ encCellsW W t2` 恰好等于桥入口右文」。
2. 若要彻底关掉：两条路（选一条）
   * **改布局**：`PolyLayout` 里在头格与第一数据格之间留一格垫片（或让头格算 `W` 长），
     把偏移从 `-1` 补成 `0`；然后 `hrest` 变成可证的布局引理。
   * **改机器**：让 `relayR` 写 `2W+1` 个右文符号（多覆写一格），把第二格首符也吃掉 ——
     但要重接 `relayL`/`sixWrite` 的入口图，代价大。
3. 本文件已把 `hsplit` 从前提变成定理，`whole2_run` 现在只需要一条数据侧前提。
