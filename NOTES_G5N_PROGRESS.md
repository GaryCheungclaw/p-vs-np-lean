# G5N fetch3 组装 — 交付与缺口（2026-11-27 19:2x）

## 交付（`PvsNP/Fetch3.lean`，179 行，零 sorry）

* `fetch3_run_partial`：`skipDynTM` 跳 `q` 项（`1 ≤ q ≤ |tbl|`）的成品形态（`skipDynTM_run` 的直引）。
* **`fetch3_run`（主定理）**：跳完整表（`q = |tbl|`、`1 ≤ |tbl|`），读头落到表区右邻的三块项
  `hw^a z hw^b z hw^c z`，`read3TM` 把三块 `hw` 改写成 `o`。
  - 输入：`⟨1, hw^(n-1) ++ hctr :: L0, hw, segs tbl ++ hwEntry a b c ++ rest⟩`
  - 输出：`cfH 3 (out3 a b c ((segs tbl).reverse ++ hx^n ++ hctr :: L0)) rest`
  - 步数：`skipDynSteps n tbl + read3Steps a b c`（= `3n+1+sum(tbl)` + `(a+1)+(b+1)+(c+1)`）
* `fetch3_tape`：整条带子（左→右）版本。
* `arith_stage` / `arith_stage_count`：arith 段成品复述（`mulTM_spec` / `mulCount`）。
* `fetch3TM`（`TM.seq` 版，`skipDyn ▸ read3`）定义 + 空白符/步数表达式。
* 两条 `decide` 实例（`tbl=[0]`，含一条真改写 `hw→o` 的 6 步读出）。

## 缺口（下一轮必须知道）

1. **没有 arith 段机器**：任务卡写的「算 `idx = q*m+g`」的机器仓库里不存在。
   `ArithTM.lean` 只有 `mulTM a`（`a` 段 `o^b z` → 左带 `a*b` 格计数块，块间/前端带 `hz`）。
   它的左带 **不是** `skipDynTM` 入口要的 `hw^(q-1) ++ hctr :: L0`：缺 `hctr` 左墙、且块间多 `hz`。
   ∴ arith → skipDyn 还缺一台「摊平成 `hw^q` + 立 `hctr` 墙」的适配机（应在 `patch` 那一轮一起做）。
2. **表项格式不统一**：`skipDynTM` 的表项是单块 `o^v z`（`SkipTM.segs`），`read3TM` 要三块
   `hw^a z hw^b z hw^c z`。所以只有 `q = |tbl|`（跳完整表、读头落在表区右邻的流）时两者
   入口形态才严格重合——这就是主定理取 `q = |tbl|` 的原因。若要在表内任意项上读三块，
   需要把表项编码改成三块（或先跑一台「三块 → 单块」的降维机）。
3. `TM.seq` 版比串联口径多 1 步交带（`seq_step_accept` 的 `stay`）；主定理用串联口径，
   步数正好是两段闭式之和。

## 门禁

`bash tools/gate.sh`：构建绿（3366 jobs）、公理 618 条全在白名单、文档核对通过。
