# G5a 进度（2026-11-27 12:2x）—— 两块都完成，gate 全绿

## 交付
- ✅ **第 1 块**：`PvsNP/ParseSeg.lean`（`segTM`，一段一元 → 工作格 `x^(n+1) z`，减哨兵 = `Lookup.decU`）
- ✅ **第 2 块**：`PvsNP/ParseQueryTM.lean`（commit `22e9162`）

## 第 2 块实际形态（与开工前计划的差异，重要）
1. **状态机 `PQ = scan1 | scan2 | done`**（`pqTM`）：
   - `δ scan1 o = (scan1, x, right)`；`δ scan1 z = (scan2, z, right)`（**右移跨过分隔符**）
   - `δ scan2 o = (scan2, x, right)`；`δ scan2 z = (done, z, stay)`
2. **规格（实际）**：`pq_spec`
   ```
   run (i+S+2) (cf .scan1 [] (x^i-o … )) -- 输入带子 o^i z o^S z rest
     = cf .done (x^S ++ z :: x^i) (z :: rest)
   ```
   注意：**最近读头的是「第二段的计数器」`x^S`**，写成 `x^S ++ z :: x^i`，
   不是开工前笔记里写的 `x^(S+1) ++ z :: x^(i+1)`。步数是 `i+S+2`（不是 `i+S+4`）。
3. `cf q L t`：把「读头之后（含读头）的带子」写成列表，`t=[]` 视作读空白 `z`。
   这是把「段尾落在纸上 / 落在带外」两种情形统一的关键；4 个 case（i,S 各是否为 0）
   都靠它收口，不需要 `List.head`/`tailD` 那套。
4. **走带主引理泛化**：`seg_run (q) (hq : q = scan1 ∨ q = scan2)` —— 与 `ParseSeg.scan_run_list`
   同构（`run (l.length+1)`、段内全 `o`、终态同状态停在 `z`），但没有去改 `ParseSeg`（新文件自备）。
   另加 `rep_append`：`replicate (n+1) x ++ x :: L = replicate (n+2) x ++ L`。
5. **解码**：`decode2`（两次 `decX`）；`decode2_spec`、`pq_decodes`（= `parseQuery (tableQuery i S x)`，
   计数对 `(i, S)` 一致）、`pq_decodes_tape`（机器实跑带子解码）。
   **本形态不需要减哨兵**：`unaryBits n = true^n ++ [false]` 恰有 `n` 个 `true`（`encU` 的 `n+1` 才要减）。
6. 公理：`propext` / `Quot.sound`（无 `Classical.choice`），零 sorry。Audit.lean 已追加 4 条。

## gate
`bash tools/gate.sh` → 全绿：构建 3349 jobs / **518 条定理**（原 511）/ 公理白名单 / 文档核对 218 files OK。

## 下一步（G5b 候选）
- 把 `pqTM` 接进 `tableOracle` 的模拟链：需要一个「读查询串（两段）→ 跑 `d_i`」的组合机器，
  起点就是 `pq_spec_on_input`（输入 = `tableQuery i S x`）+ `parseQuery_length`。
- 若要严格空间口径，`pqTM` 的工作格只 grow 到 `|w|`，可直接套 `SpaceMono2`/`SliceStrict` 的既有引理。
