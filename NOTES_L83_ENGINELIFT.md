# L83 · `step6` 缺口 (a)：`deltaEngine6` 的锚世界 lift

**状态**：绿（`lake env lean PvsNP/UniversalEngineLift.lean` → EXIT=0，仅 `if_neg` 弃用 warning）。
新文件 `PvsNP/UniversalEngineLift.lean`（317 行），未改任何已存在 `.lean`。

## 交付

| 定理 | 内容 |
|---|---|
| `cfgSym_move_gen` | 通用 `move` 与 `cfgSym` 交换（任意字母表、任意 `f`） |
| `mapTM_step_proj` | `cfgSym g ((mapTM f g M).step c) = M.step (cfgSym g c)`，**任意带子**，只要 `g ∘ f = id` |
| `mapTM_run_proj` | 同上，`run n`（归纳，任意步数） |
| **`deltaEngine6_run_proj`** | `proj6 ((deltaEngine6 U w).run n c) = (deltaEngineTM U w).run n (proj6 c)`，**零前提**、任意 `n`、任意 `c : Cfg (DSt k) Sym6` |
| `deltaEngine6_run_proj_seven` | `n = 7w+3` 特例 |
| `cntAnch` + `cntAnch_*` | 锚（`mkA`/`mkB`）计数与 append/cons/置换引理 |
| `CntAnch_step_eq` / `CntAnch_run_eq` | 锚守恒的**符号级**判据（只看 `.head`） |
| `deltaEngine6_CntAnch_run_eq` | 引擎 `7w+3` 步实例：头不进锚 ⇒ 锚数不变 |

## 关键点（给下一棒）

1. **投影同态不需要任何窗口判据**。`proj6 = cfgSym dec6`，锚经 `dec6` 落到 `none`，
   与空白不可区分，所以控制流逐字等于 `deltaEngineTM`。前提只有 `dec6_f6`（已有）。
   这与 L74 `copySpan6n_run_proj` 是同一手法，区别：那里是 `copySpan6n` 专用 `δ` 证明，
   这里是**通用 `mapTM`** 版本（`mapTM δ` 的写回值是 `f (base δ).2.1`）。
2. **「状态不写锚」是定理不是假设**：`mapTM` 的写入恒为 `f6` 的像
   （`deltaEngine6_delta_snd`, `rfl`），`f6` 的像不含 `mkA`/`mkB`（`f6_ne_mkA/mkB`）。
   所以窗口判据只剩 **「执行期间头从不踩在锚上」**：
   `∀ i < n, (run i c).head ≠ mkA ∧ ≠ mkB` —— 只读 `.head`，**没有任何下标簿记**。
3. **`7w+3` 步数完全保留**：`deltaEngine6_run_proj_seven` 就用 `7*w+3`，
   直接与 `deltaEngine6_run`/`deltaEngine6_steps`（L68）对齐，无需重算。
4. 缺口 (b)：投影只丢了锚的**位置**信息，重建真实落点需要「锚在哪儿」的簿记
   （参数化移位段）；缺口 (c)：头停在表项之后的空白上（`deltaEngine6_tape`），需要摆头段。
   本文件不碰这两件。

## 与任务卡的差异（诚实记录）

- 任务卡假设要「状态不写锚」作前提；实际可**证**（见上第 2 条），故未写成假设。
- `mapTM` 在 `open PvsNP.UnivFinS6` 之外被 mathlib 的同名符号（`Retract` 版）遮蔽，
  文件里一律写全 `PvsNP.UnivFinS6.mapTM`。**下一棒注意**。
