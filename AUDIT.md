
## 2026-11-29 · P31 第十八棒 A

* 新文件 `PvsNP/WallHeadH.lean`（17 定理：`wh1_scan` 引用 `walkHit`、`wh1_dec_hz_aux`/`wh1_dec_ho_aux`、
  `wh1_run`、`wh1_tapeStr`、`wh1_noWrite`、`simRegion_to_wall` 引用 `retWalk`、3 条 `decide` 实例）。
* 新文件 `PvsNP/RoundLoopFull.lean`（6 定理：`retLeg`、`mswapRet_run`、`swapRig_run`、`roundLoop_run` 等）。
* `#print axioms`：两文件全部只落 `propext / Classical.choice / Quot.sound`，**无 `sorryAx`**。
* `lake build`：3490 jobs 全绿（起点 3485）。`PvsNP.lean` 追加两行 import。
* 未做（如实）：停表义务仍以假设收口；per-round 区域编码未接。
