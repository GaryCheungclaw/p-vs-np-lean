# E15 · 布局垫片：`2W` 的 `-1` 补成 `0`

文件：`PvsNP/Whole2Shim.lean`（`namespace PvsNP.Whole2`；没改任何已存在的 `.lean`）
验证：`lake env lean PvsNP/Whole2Shim.lean` 全绿；零 sorry/admit；公理只有
`propext` / `Quot.sound`（`#print axioms` 见文件尾，加 `Classical.choice` 也没用到）。

## 0. 这一步在干什么

E14 算死了一件事：`hdrRight` 头段长 `W-1`，`readHdr` 又吃掉了 head 格的首符，
所以 `2W` 落在**第二格 tail 的头部**（偏移 `-1 (mod W)`）。于是 `hrest` 要求
数据侧 `z` = 桥入口侧 `o` —— 必假（`hrest_false_q0`）。

E14 §6 给了两条路。这条取**改布局（便宜的那条）**：在 head 格之后补**一个符号垫片**。

```
padHead W v h     := (if h then (encHeadW W v).tail else (encCellW W v).tail) ++ [o]   -- 长 W
hdrRightP W v h t := padHead W v h ++ encCellsW W t                                    -- 长 W + W|t|
```

物理含义：head 格的那个标记符号 `o` 之后多留一格（垫片 `o`）。head 格于是占
`1 + W` 个符号，`2W` 窗相对格子表整体右移一格，偏移从 `-1` 变成 `0`。

## 1. 对齐成了（算术）

| 引理 | 内容 |
|---|---|
| `padHead_length` | `|padHead| = W` |
| `pad_align` | ★ `|padHead| + W + 1 = 2W + 1`：`relayR` 写 `2W+1` 格 = 垫片（W）+ 第一数据格（W）+ **下一格首符**（`o`，本来就该是 `o`，复写无害） |
| `hdrRightP_length` | `|hdrRightP| = W + W·|t|` |
| `hdrRightP_drop_twoW` | ★ `drop (2W) (hdrRightP … (p::q::t2)) = encCellsW W (q :: t2)` —— **整格**，不再切进 tail |
| `hdrRightP_drop_headD` | ★ 数据侧 `2W` 之后头符号 = `o`（E14 的 `z` 障碍消失） |
| `hdrRightP_split_twoW` | ★ `hsplit` 垫片版：`Lg` 长 `2W`、`b = o`、`b::R = encCellsW W (q::t2)` |

`decide`（`W=4, v=1, h=false, t=[(2,false),(0,false)]`）：
`hdrRightP = o z w o | o o o z | o z w w`（12 个符号），`drop 8 = o z w w = encCellsW 4 [(0,false)]`
—— 头是 `o`，E14 的 `drop 8 = z w w` 变成历史。

## 2. `hrest` 从「死条件」变成「纯格子表等式」

```
hrest（垫片版）:   reemitStr W mb ++ encCellsW W (qc::t2) = brInRight W mb kb a A J y R6s
```

`brInRight_eq` 把右边拆成 `reemitStr ++ 格子区 ++ 尾`，`reemitStr` 两侧可**左消去**
（`List.append_cancel_left`），剩下

```
encCellsW W (qc :: t2) = encCellsW W A ++ (encCellW W a ++ (encHeadW W kb ++ (tSeg kb ++ (J ++ y::R6s))))
```

即**数据格子表 = 桥入口格子表**。这是「`A`/`a`/`J`/`y`/`R6s` 就是带子上的那些格子」
的数据条件（跟 `hJ` 同性质），**不再是布局矛盾**：

* `hrest_padded_iff` —— ★ 上述等价（两向都证了）；
* `hrest_padded_of_cells` —— ★ 只要头前格子表就是桥入口那一串，`hrest` 是 `rfl` 级
  （`(brInRight_eq …).symm`）。

## 3. 下游形状变没变（步数账）

垫片**只动 `readHdr` 的出口右文**，不动任何机器的状态空间/步数：

* `relayR` 仍写 `2W+1` 格、走 `4W+3` 步 —— 因为 `|padHead| + W + 1 = 2W+1`（`pad_align`），
  多出的那一格正好复写第二格首符 `o`（值不变）；
* `relayL` / `sixWrite` 的入口**形状不变**（它们只看见 `relayR` 的出口 = `reemitStr ++ (b::R)`）；
* 左文完全不变：`navR` 的出口左文只依赖 `(encCellW W q).tail`（`navR_run` 的 `Xs`），与右文无关。

所以 `whole2Steps` **不变**，`whole2_run` 的结论里**只有入口右文的形状变**
（多了 `o :: padHead` 那一格），终态表达式不变。

**已落盘**：`run_from_hdr` / `whole2_run_aligned`（§5），见下。
`whole2_run` 的语句把入口写死成 `(encCellW W q).tail ++ s :: encCellsW W ((v,h)::t)`，
垫片入口是 `(encCellW W q).tail ++ s :: o :: (padHead W v h ++ encCellsW W t)`，
两者只差 `encCellsW ((v,h)::t)` 的 `o ::` 之后的 **`[o]` 一格**。
需要一条 **`navR` 级别的重放**（不是 `readHdr_run`，因为后者把 `hdrRight` 写死了）：

```
navR_run ((encCellW W q).tail) (encCellW_tail_ne_s W q) (s::L) o o Hd      -- Hd := padHead ++ cells
  : navR.run (W+1) ⟨0, s::L, o, (encCellW W q).tail ++ s :: o :: Hd⟩
      = ⟨1, s :: ((encCellW W q).tail.reverse ++ o :: s :: L), o, Hd⟩
```

`navR_run` 对右文 `R` 是**任意**的（只要求 `Xs` 里没有 `s`），所以这一步是现成的；
之后 `relayR`/`relayL`/`sixWrite` 的全部推理与 `whole2_run` **逐字相同**（只把
`hdrRight` 换成 `Hd`、`hsplit` 换成 `hdrRightP_split_twoW` 的产物、`hrest` 换成
`hrest_padded_*`）。⇒ `whole2_run_aligned` 是「同一份证明换一个出口右文」，
零新数学，只是一段 `navR_run` 接线；因时间/预算本轮未落盘。

## 5. `whole2_run_aligned`（已绿）

* `run_from_hdr`：一般出口右文 `Hd`，入口 `(encCellW W q).tail ++ s :: o :: Hd`；
  证明 = 段 1 换 `navR_run`（右文任意）+ 段 2–4 逐字复制 `whole2_run`。终态与
  `whole2_run` 一字不差，步数 `whole2Steps` 不变（垫片不花步数）。
* `whole2_run_aligned` = `run_from_hdr` 套 `hdrRightP_split_twoW`（`Lg` 长 `2W`、`b = o`）
  + `hrest_padded_iff.mpr`（只要给「数据整格表 = 桥入口格子表」）。
* `#print axioms`：`run_from_hdr`、`whole2_run_aligned` 都只 `propext / Quot.sound /
  Classical.choice`。

## 4. 还剩什么（精确）

1. ~~`whole2_run_aligned`~~ 已做（§5）。
2. 把垫片写进 `PolyLayout` 的布局定义（E15 只在列表层给了 `padHead`/`hdrRightP`，
   下游 `sixWrite`/`bridgeSteps` 的输入侧生成器还没跟着插这一格）。
3. `hrest_padded_iff` 右端那条数据等式，在下游应由「`A`、`a` 就是带子上的格子」
   直接 `rfl` 给出（`hrest_padded_of_cells` 已备好）。
