# L46 / 通用机第 6 段：`run_T` + `SimSpecAt` 落地（出口规格 + 诚实障碍）

> 文件：`PvsNP/UniversalFinS7.lean`（250 行，**EXIT=0**，零 sorry / 零 admit / 零新 axiom）
> 不改任何已存在 `.lean`；`S1–S6` + `UniversalSim` 原样复用。
> 本文件严格按实情分层——**没有把「布局级」写成「机器级」，也没有把「非有限状态」写成「有限状态」**。

## §0 出口判词（先给结论）

| 任务条目 | 状态 | 说明 / 名字 |
|---|---|---|
| 1. `simStepTM4`：机器级一步 | ⚠️ **只 `dir = stay` 成**；全 `dir` **证否**（见 §5） | `simStepTM4` `simStepTM4_run_tape`（布局回正）`simStepTM4_next_stay` `simStepTM4_decode_stay` |
| 2. `run_T`：`T` 步归纳 | ✅ **布局级全 `dir` 成**；机器级 `T` 步未接（依赖第 1 条全 `dir`） | `run_T` `run_T_layOfCfg` |
| 3. `SimSpecAt` 实例 | ✅ **非有限状态版填了**（`SimSt`）；❌ 有限状态版 `UniversalSpaceSimFin` 仍开放 | `simSpecAt_trivial` `simSpecAt_exists` |
| 4. 步数 / 空间 / `d` 下界 | ✅ 显式：`d ≥ 5w+1`（`d_lower_bound`）；每步 `5w(2d+1)`；见 §6 | `simStepTM4_states` `d_lower_bound` |
| 5. 本 NOTES | ✅ | 本文件 |

**一句话**：布局级（纯函数 `layStep`）的全 `dir` 一步与 `T` 步归纳都成；机器级全 `dir` 一步
被 4 符号 + 定宽绝对下标解码卡住，缺**布局内第二处边界标记 = 第五符号**；`SimSpecAt` 的
非有限状态版成（这本来就成，`UniversalSim` 已有），有限状态版（真正的 UTM）仍差第 1 条全 `dir`。

## §1 规范布局 API（成）

- `layOfCfg w d dir c`：把 `c : Cfg (Fin k) (Fin 3)` 编码成 `layOf` 布局（入口块/目标块都写
  `c` 的状态、头符号，左右带取 `e3` 像，方向字段留 `dir`——`decLay` 不看它）。
- `decLay4_layOfCfg`：`mk4` 前锚下解码 = `cfgSym e3 c`
  （条件：`st + 1 < w`、`sym + 1 < w`、`dir + 1 < w`、`|left| + 1 < w`、`|right| + 1 < w`、`5w+1 ≤ d`）。
- `layStep_eq_layOfCfg`：**`layStep` 的输出逐字 = 「下一配置」的规范布局**（全 `dir`，`rfl`）。
  这是「布局自动回正」的**纯函数版**——`layStep` 输出就是下一配置的 `layOf`。

## §2 机器级一步（`dir = stay`）+ 布局回正（成）

机器名 `simStepTM4 d := copySpan4 d`，步数 `simStepSteps4 w d := 5·roundSteps w d`，状态数 `3d+5`。

- `copySpan4_run_tape`：`copySpan4` 跑满五趟后，**带子逐字 = 落盘布局** `(layOf …).map f3`
  （由 `mapTM_run` + `tapeOf_cfgSym` + `lay_run` 拼出）。
- `simStepTM4_run_tape`：从「起始格局」`startCfg4 w d e l r`（入口块编码 `e`、目标区留空）
  跑 `simStepSteps4 w d` 步后，带子逐字 = `(layOf w d e (l.map e3) (r.map e3)).map f3`。
  **这是真机器 `run` 的逐字结论**，不是只解码相等——「布局回正」的胶水在这里。
- `simStepTM4_next_stay`：`dir = stay` 时它逐字 = `(layStep …).map f3`（接上纯函数 `layStep`）。
- `simStepTM4_decode_stay`：`dir = stay` 时其解码 = `stepByEntry`（落盘；等价 S6 `simStepTape4_machine`）。

> 诚实边界：上面四条**全部带 `hdir : dirOfCode (entryOf U q a).dir = Dir.stay`**。非 `stay`
> 时 `layStep ≠ layOf e (l,r)`（左右带要变长移位），`copySpan4` 单独做不到——见 §5。

## §3 `run_T`（布局级，全 `dir` 成）

- `run_succ_eq`：`U.run (T+1) c = U.step (U.run T c)`（`run_add T 1` + `run 1 = step`）。
- `run_T`：对任意 `T`（只要 `U` 在第 `T` 步不停机），**第 `T` 步的布局级一步**（纯函数 `layStep`）解码
  = `U.run (T+1)` 的配置。证明只是把 `simStepTape4_step`（**全 `dir`**）在 `c := U.run T c₀` 上实例化。
- `run_T_layOfCfg`：同一条定理的规范布局写法（`layStep` 输出 = 下一配置的 `layOf`）。

**分界**：`run_T` 的左端是纯函数 `layStep` 的 `T` 次迭代语义，不是「同一台机器 `run` `T` 步」。
真正机器级 `T` 步需要「第 1 条全 `dir`」（§5），本文件**不声称**已成。

## §4 `SimSpecAt` 落地

- `simSpecAt_trivial : SimSpecAt SimSt (simTM upspaceOracleC)`
  ——`∀ w, (∃ t, run 到接受态) ↔ upspaceOracleC w = true`（逐字照 `UniversalSim.SimSpecAt` 定义）。
  这台是 `UniversalSim` 里「状态里带内存」的复现机（`Q = SimSt` **无限状态**，`δ` 非可计算也可）。
- `simSpecAt_exists : ∃ Q [DecidableEq Q], ∃ U, @SimSpecAt Q _ U`：存在式。
- **诚实的否定**：`UniversalSpaceSimFin`（`Q = Fin K`，真正的有限状态 UTM）**本文件不给**。
  它需要的正是「机器级全 `dir` 一步 + 机器级 `T` 步迭代」，被 §5 的障碍卡住。

## §5 诚实障碍：全 `dir` 的**机器级**一步需要第五符号

`shiftLeft_run`（S6）要求被移块被**两处** `mk4` 夹住：`[mk4] block [mk4] rest`（右扫停在右标记、
左搬停在左标记，两处终止判据都是符号）。而：

1. `layOf_map_f3_no_mk4`：`layOf` 布局的 `f3` 像里**一个 `mk4` 都没有**（`mk4` 只作解码时外接的前锚，
   `decLay4` 的 `seek` 找的是带子最左那个外接标记）；
2. 要在这套**定宽绝对下标**解码（`decLay`，S5b：状态块在 `d`、`|R|` 块在 `d+5w`、`R` 在 `d+6w`……）
   里**插入**块边界标记，就会把 `decLay` 读的所有绝对下标整体平移；
3. 等价于改 `decLay`（**已存在文件，禁改**）= 重定义布局 = **再加一个字母表符号（第五符号）**
   当「布局内第二处边界锚」。

所以：**4 符号 + 现有定宽解码下，`dir ≠ stay` 的机器级一步做不到**，缺的是第五符号
（`NOTES_L22_S6.md` §5 已记：3 符号连一处边界都不够；4 符号够一处；两处必须 5 符号 + 重定义布局）。
`layStep_map_f3_no_mk4` 把「布局内无 `mk4`」这条结构事实形式化，作为障碍的机器可检查证据。

> 这不是工程量问题，也不是我没写；是**表示层结构缺口**。任何「不改 `decLay`、不加第五符号」的
> 方案都绕不过（要么布局内无标记 → `shiftTM` 无从停；要么插入标记 → 绝对下标全平移到 `decLay` 之外）。

## §6 步数 / 空间（诚实账，含对任务估计的更正）

- **每步步数**：`simStepSteps4 w d = 5·roundSteps w d = 5·w·(2d+1)` = **`O(w·d)`**（不是 `O(w+d)`）。
- **`T` 步总步数**：`O(T·w·d)`；取 `d = O(w)`（`d ≥ 5w+1` 的最小选择）⇒ **`O(T·w²)`**，仍多项式。
- **状态数**：`simStepTM4_states d : card (Fin (3d+5)) = 3d+5` = `O(d)` = `O(w)`（`d = O(w)`）。
- **空间**（格数口径）：布局长 `O(w·(|R|+|L|) + d)`，`d = O(w)` ⇒ `O(w·S + w)`，`S` = 被模拟机左右带总长。
- **`d` 的显式下界**：`d_lower_bound : 5w+1 ≤ d ⇒ w < d`。本文件所有一步/`T` 步定理都只需 `d ≥ 5w+1`
  （布局间隙装得下 `d − 5w` 个空格的距离），不随 `T` 变化（`shift` 不动标记 ⇒ 间隙不变）。

> 更正：任务里写的「步数/空间 `O(T·(w+d))`」偏小；按 `roundSteps = w(2d+1)` 的闭式，每步是 `O(w·d)`，
> `T` 步是 `O(T·w·d)`。若坚持 `O(T(w+d))` 需要一套更省的「不逐格复制」方案，本仓库现有原语给不到。

## §7 本段相对前 5 段的增量

1. **规范布局 API** `layOfCfg` + `decLay4_layOfCfg`（下一段可直接用「配置 ↔ 布局」双向）。
2. **机器级一步 + 布局回正**（`stay`）：带子**逐字** = 落盘布局（`copySpan4_run_tape` / `simStepTM4_run_tape`），
   为「第二步能接着做」提供真机器依据（不是只解码相等）。
3. **`run_T` 布局级全 `dir`**（`run_succ_eq` 拆步 + `simStepTape4_step` 实例化）。
4. **障碍形式化**：`layOf_map_f3_no_mk4` / `layStep_map_f3_no_mk4` —— 布局内无 `mk4`，故 `shiftTM`
   缺第二处终止判据；补齐需第五符号 + 重定义 `decLay`（禁改）。

判据：零 sorry / 零 admit / 零新 axiom（公理 ⊆ `{propext, Classical.choice, Quot.sound}`）；
不改任何已存在 `.lean`；`PvsNP/UniversalFinS7.lean` EXIT=0。
