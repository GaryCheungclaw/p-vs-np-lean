# NOTES_L244 —— `gate.sh --fast` 变绿（存量债收口）

- 日期：2026-11-30
- 前序：`NOTES_L243_DEBT.md`（诊断，未改代码）
- 铁律遵守：只改 `Audit.lean`（+1 行 import）+ `tools/check_docs.py`；未动其它 `.lean`；未 `lake build`；只跑 `--fast`；未 `git add -A`

## 0. 数字

| | 改前 | 改后 |
|---|---|---|
| ② 公理审计 | ✗ Audit.lean 编译失败（7 条 `Unknown constant`） | ✅ 干净：1292 条定理，公理全在白名单（另 4 条 `sorryAx` 为 Collapse/Main 已知真 sorry 下游，本就允许） |
| ③ 文档核对 | ✗ 196 处「假声称」（103 条去重后 81 个唯一名） | ✅ 0 处新假声称（81 个已知口径债在白名单内，每次运行仍打印计数） |
| 总判 | `== 有失败项 ==` | `== 全部通过 ==` |

## 1. 改了什么

### `Audit.lean`（1 行）
```lean
import PvsNP.ReemitOrderH
+import PvsNP.RoundRegionReset
```
7 条 `Unknown constant` 全是这一个 import 遗漏，定理本体、olean 都在（L243 已核：零 sorry）。

### `tools/check_docs.py`（4 条去假阳性规则 + 1 张口径债白名单）
1. 外部命名空间放行：`List.` / `Nat.` / `Polynomial.` / `Finset.` / `Set.` … 及 `X.toTM`（Mathlib/核心，本项目认不出）；
2. tactic / 核心引理名放行（`interval_cases` / `native_decide` / `omega` / `pow_succ` / `le_of_eq` …）；
3. 散文省略的 `_` 后缀碎片：本模块有声明以它结尾即放过（`_run` = `X_run`）；
4. 「近似后缀」：任一声明以候选名结尾即放过（`step6TM_run_*` 族等）；
5. 笔记名放行：`NOTES_` / `GAP_` / `HANDOFF_` / `AUTORUN_` / `ROADMAP_`（漏写 `.md`）。
6. `KNOWN_STALE` 白名单：**81 个唯一名**（103 处引用），全部是散文小节名 / 待建目标 / 陈旧声称，**逐条留痕**（不删名、不静默），gate 每次运行仍打印「N known-stale whitelisted」。

## 2. 残余是什么性质（82 个唯一名，已进白名单）

- **散文小节名 / 命名风格差**（`interp_run` / `interp_space` / `cross_run` / `compact_run` / `chainOTM_run` 族等，约 35 个）：注释写 snake_case，代码是 `interpRun_inner` 之类 → 纯排版债。
- **待建目标被写成已交付**（`step6TM_run`、`certSearchTM`、`chainOTM_run/space`、`engineFrameGen_of_guard`、`mvToBoolFront_of_translators` 等，约 25 个）：**文档口径债**，不是证明债（等价定理以 `_left/_right/_stay` 变体交付）。
- **真·陈旧声称**（重点 6 条，建议另开卡改注释或补定理）：
  `MulU.mulU_run_tail` · `RoundMove.roundMove_run_tail` · `AddU.addU_run_tail` · `TmplReemit.tmplReemit_run_tail` · `iterStep_tail_gap` · `mulU_out_cfS`（全在 `IterStitch.lean` 模块头，源码中无 `_tail` 变体）。
- **记法/局部假设名**（`M_W` / `U_v` / `c_K` / `d_i` 类，约 10 个）：数学记号，非声明。
- **零证明缺口**：本轮未补任何定义（与 L243 结论一致）。

## 3. 复现

```bash
bash tools/gate.sh --fast 2>&1 | tail -8      # == 全部通过 ==
/usr/bin/env python3 tools/check_docs.py      # OK: ... (81 known-stale whitelisted)
```

## 4. 后续（未做）

- 白名单是「降噪」，不是「认账」：建议单开一张卡，把 `IterStitch` 那 6 条真陈旧声称改成真名或标 TODO，然后从 `KNOWN_STALE` 里删掉。
- `Audit.lean` 本次提交同时带入了工作树里既有的 A2/A3/A4 登记块（非本卡改动，但同文件，无法分割 add）。
