# L31b · 有限状态资格判定（一页纸）

判据口径（`OracleP` 入口）：状态集**有限**，大小 `K` 允依赖**码**（`coeffs`/`tab`/`m`/`l`），
**不许依赖输入长度 `n = |x|`**。机检文件：`PvsNP/FiniteState.lean`（commit `ccef754`，EXIT=0，零 sorry，
公理只 `propext`/`Classical.choice`/`Quot.sound`）。

## 0. 结论表

| 条目 | 判定 | 依据（机检） | 救法代价 |
|---|---|---|---|
| `UnaryPrinter.writeTM` | **不合格，能救** | `writeTM_needs_input_length` | **~200–300 行**，不换字母表 |
| `EvalPolyTM.evalPolyTM` | **不合格，能救但更贵** | `roundMove_machine_dep` + `roundMove_needs_c_states` + 定义面 | **~350–500 行**（只改一相） |
| 「K 与 n 无关的 `Fin K` 机算不出 `q.eval n`」| **假命题，不存在** | 反例是标准构造 | — |
| 整条链要不要换设计 | **不用换**（语义全对），换**控制表示** | — | 见 §4 |

## 1. 判定 A：`UnaryPrinter`（`writeTM W`）——不合格，能救

**病灶（机检）**：`St.erase k` 里 `k` 是「已擦格数」，第 `j` 步正好 `erase j`，
所以 `erase k` 对**所有** `k ≤ |x|` 可达（`writeTM_erase_reach`），且两两不同
（`St.erase_inj`）。取 `x = 0^K`：状态集含 `erase 0 … erase K` ⇒ **K ≥ |x|+1**，依赖 n
（`writeTM_needs_input_length`）。`back k` 同理（从 `|x|` 数下来）。

**好消息（机检）**：`writeR` 不用动。它只以 `W.reverse.drop k`（`k ≤ |W|`）出现
（`writeTM_writeR_reach`，即 `mid_writeR` 的正面），而 `W = encWord m tab` 是**码**的函数
⇒ `writeR` 这一腿 K = `|W|+1`，合法。`fwd k` 也只在 `k < |W|` 上跑，合法。

**救法（不换 `Option Bool` 字母表）**：擦除/回程两相不需要计数，只需要**停止条件**：

1. 相 1′：起点写哨兵（`some true` 或 `some false`，二者都在字母表里），右移一格；
   单状态 `eraseR`：读到非空 → 改空白、右移；读到空 → 停（这就是原 `wdelta` 的 `.erase k, none` 分支，
   本来就有）。
2. 相 2′：单状态 `backR` 左行，直到读到哨兵（相 1′ 之后哨兵是**唯一**的非空符号）。
3. 相 3′/4′：`W ≠ []` 时先抹掉哨兵再按 `Fin |W|` 态（或继续用 `writeR` 后缀形）向右写 `W`。

状态集 = `{start, eraseR, backR, fwd(i<|W|), writeR(W.reverse.drop k), acc, rej}` ⇒
`K = |W| + O(1)`，纯码依赖。步数 `T = 2|x| + 2|W| + 4`（比现在的 `+3` 多 1，无所谓）。

**代价**：新写一台 `TM (Fin (|W|+5))` 机 + 重证四条相轨迹（`erase_trace`/`back_trace`/
`fwd_trace`/`writeR_trace` 的对应物），约 **200–300 行**；现有证明 80% 可照抄
（结构完全同构，只是 `k` 从「计数」变成「走过的距离」）。

## 2. 判定 B：`evalPolyTM`——不合格（两处），能救但只改一相

**硬伤 1（定义面）**：`evalPolyTM (coeffs : List ℕ) (n : ℕ) : TM (ℕ × ℕ) ΓH`
——**机器自己带 `n` 参数**。这正是任务里说的作弊形态，一眼可判，不需定理。

**硬伤 2（状态面，机检）**：`phasesOf n (c :: c' :: rest) = phMul :: phMove c :: phAdd ::
phReemit n :: …`（`EvalPolyTM.lean:1067`），而 `phReemit n := phMove n := ⟨roundMove n, …⟩`。
`roundMove n` 的发射相把「还差几格」**编码成状态号** `10, …, 10+n`，
全部可达（`roundMove_needs_c_states`：第 `j` 步状态 `= 10+j`）⇒ 状态数 `= n+3`，依赖 n；
并且 `roundMove n ≠ roundMove n'`（`roundMove_machine_dep`，在同一个内态 `10+n` 上 `δ` 一个是
`hz,left`、一个是 `hw,right`）。`serialTM` 的内态逐字搬运（`serialTM` 的 `δ` 只在
`s.2 = P.out` 时换相，否则 `((s.1, r.1), …)`），所以复合机的内态也就带 `n`。

**其余各相全是常数表（已核对源码）**：`mulU` 可达态 ≈18 个（0–13,20,21,30,9,99）、
`addU` 3 个、`decU = trTM` 5 个（0,1,2,4,5）、`reheadM` 1 个、`cap` 不加态。
相位索引 ≤ `|phasesOf| = 4|coeffs|+1`，码依赖 ⇒ 合法。

**救法**：只重写 `phReemit` 一相——把「吐 `n` 格 `hw`」改成「从带上已有的 `hw^n` 模板块**拷贝**」，
单状态 + 走位（桶式拷贝，`O(n·m)` 步，仍是 poly）。然后：
(a) `phasesOf` 去掉 `n` 参数（`phReemit : Phase`）；
(b) `serialTM` 的 `ℕ × ℕ` 用 `FiniteState.fin_form_of_fintype` 重标定（K = `|phases| × 常数`，
本文件已备好这台工具，2 行）；
(c) `phases_chain` 的步数账重算（新相步数变了，空间账仍是 poly）。

**代价**：新相 `~250–350 行` + 重算 `hornerSteps`/`phases_chain` 的 `~100–150 行`。
**注意**：这不是「重标定」能解决的——`roundMove_machine_dep` 明确说不同 `n` 是**不同的机器**，
所以必须改机器本体（但只改一相）。

## 3. 为什么没有「障碍定理」（重要，别写错）

任务里设想的「任何 `K` 与 `n` 无关的 `Fin K` 机器都算不出 `q.eval n`」**是假的**，
本文件不证（也证不出）。理由：状态数从来不是计算能力的瓶颈——
一台**常数状态**的 TM 完全可以算 `q.eval n`：计数器放在带子上（一元/二进制），
走位 + 改写，标准做法。真正受限的是「有限状态 + 空间 S ⇒ 步数 ≤ 配置数」
（`SpaceSim.configCount k m S = k·(S+1)·(m+1)^S + 1`），而这条对本链**无害**：
链的空间账本来就是 poly 的，输出 `hw^{q.eval n}` 本身就得占那么多格。

⇒ 所以本轮的产出是**两条「不合格」判定 + 一条「能救」的施工图**，不是障碍定理。
如果后续有人想要障碍定理，正确的形状是**带空间约束**的版本（`S` 亚线性时才可能卡住），
那与现在的目标（poly 空间）无关。

## 4. 整条链要不要换设计

**不用换语义设计**（`writeTM_run` / `evalPolyTM_run` 都对），只换**控制表示**：

1. `UnaryPrinter`：擦/回两相去计数（§1 的哨兵版），K = `|W| + O(1)`。
2. `EvalPolyTM`：`phReemit` 换成带内拷贝机，`phasesOf` 去 `n`，`serialTM` 走
   `fin_form_of_fintype` 落到 `Fin K`。
3. 两条都做完，`OracleP` 成员资格这一关就过了；语义定理（`writeTM_run` 等）可以用
   `TM.reindex_run` 原样搬（`Reindex.lean` 已绿）。

## 5. 未机检的一步（如实）

`evalPolyTM` 复合机层面的「状态 `(3, 10+n)` 可达」需要把 `roundMove` 的中间轨迹经
`phase_run`/`emb` 搬进 `serialTM`，再喂上游相（`phaseRun_mul` 等）的出口带形。桥接引理是
**两行**：

```lean
theorem serialTM_snd_of_phase_run (ph) (i) (hi : i < ph.length) (t) (X) (h) :
    ((serialTM ph).run t (emb i X)).state.2 = ((phaseAt ph i).M.run t X).state := by
  rw [phase_run ph i hi t X h]; rfl
```

缺的只是「上游带形 = `cfH 10 L []`」这一步见证（`roundIn`/`mulOut` 形）；本轮没做，
因为它不影响判定（判定已由 `roundMove_machine_dep` + `phasesOf` 的定义面钉死）。
也说明：`PvsNP/EvalPolyTM.olean` 是 **11-28 的旧货**（源码 `b007433` 之后改过），
`lake env lean` 读旧 olean 会报 `unknown identifier PvsNP.EvalPolyChain.*`；
本文件因此**不 import** `EvalPolyTM`（避免旧 olean 污染），判定改用 `RoundMove` + 定义面完成。
