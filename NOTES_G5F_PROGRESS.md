# G5f（g5f_261127）：表段读取机 `tabTM`（`encNats` 串 → 计数块）

## 交付（新文件 `PvsNP/TabTM.lean`，零 sorry，公理只 propext/Quot.sound）

1. **形态**：`segs tbl`（输入 `o^v z` 串）、`blocks tbl`（输出 `hw^v z` 串）、
   `pile tbl L`（停机左带，`foldl` 往外堆）、`tabSteps tbl = tbl.sum + tbl.length`（精确步数）。
2. **机器**：`tabδ` + `tabTM N`（`start = 2*N`，`accept = reject = 0`，`blank = hz`）。
   状态 `2c` = 还剩 `c` 段：读 `o` → 写 `hw` 右移留在 `2c`；非 `o`（段尾）→ 原样写回右移，
   转 `2(c-1)`。`N` 只进 `start`，转移函数与 `N` 无关，所以主循环对任意 `M` 证一遍
   （`run_gen`，带 `hacc/hrej/hbl/hδo/hδz` 五条假设）。
3. **主循环**：`run_gen` 对 `tbl` 归纳，单段用 `HeadTM4.scanGenAll`（`μ = hw`，`σ = hz`，
   `j = v` 含 `v = 0` 的空段），步数拼 `tabSteps (v::vs) = (v+1) + tabSteps vs`。
4. **主规格** `tabTM_spec (tbl) (rest)`：输入 `map inpB (encNats tbl) ++ rest`，
   `tabSteps tbl` 步后停在状态 `0`、左带 `pile tbl []`、读头在 `rest` 首格。
5. **解码**：`decNats E`（`decW` 连读 `E` 段）+ `decNats_blocks` + `tabTM_decodes`
   （`rest` 非空）/ `tabTM_decode_nil`（空尾 = `[hz]`，与 `tapeBits_nil` 同惯例）。
6. **对齐引理**：`map_inpB_unary`（`map inpB (unary v) = o^v z`）、`map_inpB_encNats`
   （`map inpB (encNats tbl) = segs tbl`）；`pile_rev`：`(pile tbl L).reverse = L.reverse ++ blocks tbl`。

## 一处必须说清的口径（不是缺陷，是编码事实）

`unary 0 = [false]` ⇒ `encNats [0] = [false]`，与 `encNats [] = []` 在带子上**不可区分**
（`hz` 既是段终止符又是空白）。所以「读到空白为止」在没有段数时**不可判定** ——
和 `CodeBits.parseNs` 必须带 `E` 是同一件事。本机把「剩余段数」编进状态（`2c`），
`tabTM n` 就是「还剩 n 段」的那台；解码同样带 `E`。调用的地方传 `tbl.length` 即可。

## 工具/预算
- 5 轮工具调用写完 + 3 轮修编译（`lake env lean` 单跑，只看前几条 error）。
- `bash tools/gate.sh`：全绿（3358 jobs；563 条定理审计干净；文档 224 文件 OK）。
- 无语义改动既有文件：`PvsNP.lean` / `Audit.lean` 只追加。
