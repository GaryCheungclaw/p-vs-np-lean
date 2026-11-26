# T7 · 枚举循环机 `loopTM`（2026-11-26）

文件：`PvsNP/EnumLoop.lean`（683 行）· 分支 `t7_261126` · 探针 `scratch/probe_enumloop.lean`

## 一、零件清单（用到的、都已存在）

| 零件 | 在哪 | 用途 |
|---|---|---|
| `Count.inc` / `Count.incN` | `CountFix` / `CountRun` | 候选自增（位串，最低位在表头） |
| `Count.pack` / `pack_append` / `pack_replicate` | `CountRun` | 位串 ↔ `Option Bool` 带子 |
| `Count.inc_true_split` / `Count.inc_length` / `Count.incN_length` | `CountRun` | 进位分解、长度保持 |
| `Count.enum_candidates` / `Count.b2n_inj` / `Count.b2n_true` | `CountBits` | 第 k 个候选存在且唯一 |
| `Count.count_all` / `count_at` | `CountAll` | 同款计数机的旧结论（本文件另证，形状不同） |
| `TM.run_add` / `TM.run_succ`（`Seq`） | `TuringMachine` / `Seq` | 拼段 |
| `TM.not_halted_run_le` | `RunSafe` | 终点不停机 ⇒ 前面都不停机 |

本文件新造：`homeT` / `homeAt`（「在家」形状）、`loopTM`、`loop_round`、`loop_overflow`、
`not_halted_run_add`、`loop_head_run(_reject)`、`loop_round_full(_reject / _overflow)`、
`loop_head_nonhalt(_reject)`、`loop_round_nonhalt`、`loop_overflow_prehalt`、
`loop_overflow_nonhalt(_gen)`、`loop_rounds`、`loop_after_k`、`loop_found`、`loop_none`。

> 与 `NOTES_T7_loop.md` 的关系：那份设计把 T7 拆成「`tryOne` 机 + 清工作区 + 计数器」三层，
> 机器叫 `enumLoopTM`；本文件只做**机器层**，内层机以「状态级接口」直接拼进来
> （`hacc` 三条：步数 ≤ b、出口形状、出口前不停机），不另造 `tryOne` 机。别名
> `enumLoopTM := loopTM` 已留好，后续把那三层接上时不必改名。

## 二、接线方案（一段话）

状态空间取和类型 `Qb ⊕ Fin 6`：左半边原样跑内层机 `B`，右半边是 `Count.countTM` 的三态
计数器（0 找边界 / 1 自增 / 3 自增完成），只改两个出口——**状态 0 读到空白时不再回状态 1，
而是交回内层机起点 `Sum.inl B.start`**（一轮结束）；**状态 1 读到空白时不再进 4（接受），
而是进 2（本机拒绝）**（候选试完）。内层机那两个停机态被改写成交接：接受 → `inr 1`（开始
自增），拒绝 → `inr 4`（本机接受）。于是「内层机跑一个候选」= 一段与 `B` 逐步同步的 run
（`loop_run_inl`，需要 `B.blank = none`），「自增」= `Count` 那套左扫 + 进位 + 回最低位
（`loop_round`），两段用 `TM.run_add` 拼成一轮（`loop_round_full`），再对 `incN` 做归纳
得到 `k` 轮（`loop_rounds`）。安全（全程不停机）用两条：段内终点不停机 + `not_halted_run_add`
把不相邻的段拼起来；停止态只可能出现在最后一步。

## 三、定理与步数账（数字都指回定理）

| 定理 | 说什么 | 步数 |
|---|---|---|
| `loopTM` | 枚举循环机，空白 `none` | — |
| `loop_run_inl` | 内层机没停时与 `B` 逐步同步（`hblank : B.blank = none`） | 同 `B` |
| `loop_step_accept` / `loop_step_reject` | 两个交接：进 `inr 1` / `inr 4` | 1 |
| `loop_round` | 从「在家」自增一轮，回内层机起点 | ≤ `2m+6` |
| `loop_overflow` | 全 1 溢出，落本机拒绝态 | `m+1` |
| `loop_round_full` | 内层机 `t` 步接受 + 交接 + 自增 = 一轮 | `t+1+2m+6` |
| `loop_rounds` | `k` 轮；终点形状 + **全程不停机** | ≤ `k(b+2m+7)` |
| `loop_after_k` | 走到第 `k` 个候选（`k < 2^m`），带 `b2n s = k` | ≤ `k(b+2m+7)` |
| `loop_found` | 第 `k₀` 个候选上内层机拒绝 ⇒ 本机接受，带着那个候选 | ≤ `k₀(b+2m+7)+b+1` |
| `loop_none` | `2^m` 个候选全接受 ⇒ 计数器溢出、本机拒绝 | ≤ `(2^m-1)(b+2m+7)+b+1+(m+1)` |

三个主定理都带 `∀ i < K, ¬halted (run i …)`（safe 版）。

## 四、`#eval` 实测（`scratch/probe_enumloop.lean`）

玩具内层机：`Bacc`（1 步接受）/ `Brej`（1 步拒绝），状态 `Fin 3`。

| 场景 | 实测 |
|---|---|
| `Brej`、m=2 | 2 步 → `C4 | _ ⟨0⟩ 0`（本机接受，计数器那几格就是候选 `00`）|
| `Brej`、m=0 | 2 步 → `C4 | _ ⟨_⟩` |
| `Bacc`、m=1 | 9 步 `C1 | 0_ ⟨_⟩`（溢出前一刻），10 步 `C2 | 0_ ⟨_⟩`（拒绝）|
| `Bacc`、m=2 | 24 步 `C1 | 00_ ⟨_⟩`，25 步 `C2 | 00_ ⟨_⟩` |

`loop_none` 在 m=2、b=1 时给的上界是 41 步，真跑 25 步（差值来自上界按每轮最坏 `2m+6` 算）。
编译期还核了 `run 25` 的 `state`/`left`（`rfl`）。

## 五、剩余缺口（T7 还没做完的部分）

1. **反向**：`state = accept ⇒ ∃ 某一轮内层机拒绝`（现在只有「找到 ⇒ 接受」）。要证得靠
   确定性/「第一次进 `inr 4` 之前所有轮都在 `inl`/`inr 1`」的良基论证——本文件给的安全引理
   已经覆盖「到终点前不停机」，但还没有「停在 4 只能来自 reject 分支」的不可逆性引理。
2. **接真内层机**：还没把 `Interp` 里那台「试一个候选」的机器接到 `loopTM` 上（接口是
   `hacc`：每候选 `∃ t ≤ b` 接受 + 出口形状 + 出口前不停机；接线时还要把它的
   `TM.init` 形状与本文件的 `homeAt` 对齐）。
3. **输入编码**：本文件的「输入形状」是 `homeAt (Sum.inl B.start) (replicate m false)`
   （计数器归零、头在最低位），还没接到 `TM.init x` 那种「输入串直接上班」的形状。
4. **多项式包装**：步数已是 `(2^m)·(b+2m+7)` 形状，但还没包成项目里的时间界格式（T9 用）。
