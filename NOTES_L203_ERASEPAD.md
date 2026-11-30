# L203 · 抹模板引理抬到「尾空白」版

文件：`PvsNP/MulVarErasePad.lean`（新文件，未改任何已存在 `.lean`）
判据：**EXIT=0，零 sorry / 零 admit**，公理全部 ⊆ `{propext, Quot.sound}`（`#print axioms` 见文件尾）。

## 交了什麼（Task 1 + 后段前置件）

| 定理 | 内容 |
|---|---|
| `rep_succ` / `rep_add` | 定向量词版 `replicate` 引理（`rw` 只命中指定指数，避免全局误触——这是本文件反复踩的坑） |
| `phase1_gen`…`phase4_zero_gen` | 四相逐个抬到尾长参数 `d`：入口尾 `hz^{d+1}`，各相出口尾一起加 `d` |
| **`mvErase_run_gen`** | 入口 `hw^m ++ hx :: hw^b ++ hz^c`（**`c ≥ 1`**），`mvEraseSteps m b` 步后出口 `hw^m ++ hz^{b+c+1}`。`c = 1` 精确退化为 `MulVarErase.mvErase_run` |
| **`erase_state_ne_four_gen`** | 尾版「沿途状态 ≠ `4+b`」：`k < mvEraseSteps` 内状态 ≠ `4+b`（后段 `hhalt` 的核心） |
| **`mvEraseFin_run_gen`** | `mvEraseFin b` 尾版整条 run：落到 `4+b`（= `mvEraseFin.accept`）= 后段 `hacc` |
| **`mvEraseFin_halted_end_gen`** | 出口真的停机（Station.exit 要的那条） |
| **`mvEraseFin_noHalt_gen`** | `mvEraseSteps` 内不停机 = 后段 `hhalt` |

⇒ **后段 `station_blockSimFin_p` 的全部前提（`hN`/`hstart`/`hhalt`/`hacc`）已就绪。**
唯一还差 `hland`（`blockSim_run_full` 直接给）+ `hout`（`PaddedTape` 自反）。

## 尾长参数的精确账（重要，纠正 L199 NOTES 的 off-by-one）

L199 NOTES 里写的出口 `hz^{b+2} ++ hz^{c-1}` 在 `c` 的定义下**对不上**。正确账：

* 入口尾 `hz^c`（`c ≥ 1`）⇒ 出口尾 `hz^{b+c+1}`。
  * `c = 1` ⇒ `hz^{b+2}` ✓（复刻原 `mvErase_run`）。
* 内部相位用 `d = c - 1`（入口 `hz^{d+1}`，出口 `hz^{b+d+2}`），主定理再换回。

**对齐用法**：后段入口右尾是 `hz^{jF+1}`，故 **`c := jF + 1`**，出口尾 = `hz^{b+jF+2}`；
`m := valR …`，`P' := hz^{blankR-1} ++ L0 ++ hz^{iF}`（前段出口左带首个 `hz` 当 `hz :: P'`）。

## 还没交的：`mulPolyPolyEraseFin_station` / `mulVarPoly_final`（卡在哪，下一步怎么接）

**没卡在抹模板了**（尾版全绿）。卡点只剩**前后带子对齐**这一处纯机械活：

1. 前段 `Station`（`blockSimFin (hornerPolyTM (c::c') b)`）要建：用 `station_blockSimFin_p`，
   `cIn n := cfS (HSt.running … mulEntry) L (hw^a ++ hx :: hw^b ++ [hz])`、`N n := runLenR …`、
   `hhalt` 用 `MulVarPolyStationFix.hornerPoly_noHalt`、`hacc` 用 `hornerPoly_lands_accept`、
   `hland` / `hout` 用 `blockSim_run_full`（`iF`/`jF` 由 `Classical.choice` 取）。
2. 后段 `Station`（`blockSimFin (mvEraseFin b)`）：`station_blockSimFin_p` + 本文件四条
   `*_gen` 直接填 `hhalt`/`hacc`；`cIn` 需按第 2 节的 `c := jF+1` 式对齐。
3. `Mid` 取 `fun n => tap (bz (padCfg (cIn_back n) (N_back n) (N_back n)))`；
   **前段 `Out` 必须逐点等于它**——即前段 `hout` 要给 `PaddedTape (Mid n) ⟨前段实际出口⟩`。
   这是唯一需要非平凡算术的地方：前段实际出口带 `jF` 个 `encBlk hz` 补白块（`some false×4 ≠ none`，
   `PaddedTape` 的 `none` 加宽吃不掉），所以 `Mid n` 的右尾必须**显式含** `hz^{jF n + 1}`，
   而 `cIn_back` 正是按这个形状取的 ⇒ 对齐可证，但要把 `iF`/`jF` 从 `blockSim_run_full` 的 ∃ 里取出并
   与 `cIn_back` 的形参对上。
4. 接 `MulVarPolySeam.mulPolyPolyErase_station_of_segments`（或直接 `mulPoly_station_block`），
   步数 `p n + 1 + q n`；`mulVarPoly_final` 再补「四次步数界 + 出口带形」。

**结论**：本文件把「抹模板」这半边彻底做完（尾版四相 + 状态/停机/不停机全齐），
剩下的全是 `station_blockSimFin_p` 的两次实例化 + 一处 `PaddedTape` 对齐，不再是抹模板的缺口。

## 备注

* 依赖 `MulVarPolyStationFix.olean` 需先 `lake env lean -o .lake/build/lib/lean/PvsNP/MulVarPolyStationFix.olean PvsNP/MulVarPolyStationFix.lean` 编出（本次已生成）。
* gate：`export PATH="$HOME/.elan/bin:$PATH"; nice -n 10 lake env lean PvsNP/MulVarErasePad.lean`。
