# L245 · `hnd` 无条件化（`ins` 相全程 `ph = ins ∧ s.ph = run`）

新文件：`PvsNP/MvFrontEncTwoPass.lean`（不改任何已存在 `.lean`）。零 `sorry`/`admit`，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（实测：`propext, Quot.sound`）。
Gate：`lake env lean PvsNP/MvFrontEncTwoPass.lean` → EXIT=0。

## 1. 交付（本卡第一批）

| # | 名字 | 内容 |
|---|---|---|
| 1 | `exStep_ex_run_ph` | `ex` 相前 4 步 `ph = StPh.ex`（逐相：`rd`/`w1`/`w2`/`w3`） |
| 2 | **`exStep_ins_run_ph`** | `ins` 相 `j ≤ |R|+1+3` **全程** `ph = StPh.ins ∧ s.ph = ShPh.run`（L242 §3 点名的加强归纳） |
| 3 | `exStep_run5_shape` | `exStepTM` 跑满 5 步（4 `ex` + 1 切换）落在 `ins` 相入口形状，左带 `L' = ιc3::ιc2::ιc1::ιc0::L` |
| 4 | **`exStep_run_ne_done`** | 整段 `4+1+(|R|+1+3)` 步内 `ph ≠ StPh.done`（`hnd` 的无条件版） |
| 5 | `exStep_run_ne_done'` | 上一项的 `<` 版、直接落在 `expandOneTM` 上（与 L242 `hnd` 逐字对接） |
| 6 | **`expandOneDone_run'`** | L242 `expandOneDone_run` 去掉 `hnd` 假设的版本（`S+3` 步闭式不变） |

关键观察（`exStep_ins_run_ph`）：`ins` 相每一步只做「延迟线右移 + 写最老格」，
`s.ph` 仅在**延迟线全空且当前格空白**时翻 `done`（`exStep_ins_flush_done`）；
`|R|+1+3` 步的收尾恰好停在「延迟线全空、头空白、`s.ph = run`」之前，
故全程 `ph = ins`。L242 的 `expandOne_run` 出口即此形状。

## 2. 未做（诚实口径）

1. **单符号 `Station` 三字段实例**（`blank_none`/`exit`/`safe`）：`blank_none`（`expandOneDone_blank`）
   与 `exit`（`expandOneDone_run'`）已就绪；`safe` 需要 `S+3` 步内的完整轨迹（含收尾 3 步：
   `ins → flush(ins,done) → ph=done(e.a=c≠⊥) → accept`），本卡时间盒内未完成。
2. **两趟栈机外层胶水**（第一趟搬上左栈、第二趟物理反序写回 4 格块）未做。
