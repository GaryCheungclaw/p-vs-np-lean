# S6 布局：循环 + 步钟

> 2026-11-28。阶段 S6 的第一块：**与几何无关的循环骨架** `loopWrap`。

## 1. 交付了什么（`PvsNP/LoopWrap.lean`，约 350 行）

| 件 | 内容 |
|---|---|
| `loopWrap R C` | 状态空间 `Q ⊕ CQ`：左半边跑回合机 `R`，右半边跑步钟机 `C` |
| 约定 | `R.accept` → 交接给 `C.start`（1 步）；`C.accept` = 「还要继续」→ 回 `R.start`（1 步）；`C.reject` = 「停」→ 整机停机（`accept = reject = inr C.reject`） |
| 单步 | `step_upL` / `step_upR`（未停机时照抄）、`step_accept`（交接）、`step_continue`（回起点） |
| 多步 | `run_upL` / `run_upR`（左/右半边就是原机器） |
| 一轮 | `run_round_continue`（`m+1+k+1` 步，回到 `inl R.start`）、`run_round_stop`（`m+1+k` 步，停在 `inr C.reject`） |
| 多轮 | `stepSum`（避开 `Finset` 的求和）、`run_iterate`（每轮 `n i` 步 ⇒ `T` 轮 `stepSum n T` 步） |
| 实测 | 玩具 `toyR`/`toyC` 三条 `decide`（3 步到「继续」、4 步回起点、7 步停机） |

公理：`propext` / `Quot.sound`（`run_iterate` 只 `propext`）。零 sorry。

## 2. 用的时候要带的两个前提（不是装饰）

1. **`R.blank = C.blank`**（`hbl`）：两半共用同一条带子，空白必须同一个符号。缺了它 `step_upR` 在越界那步就证不出来（实测卡在 `R.blank = C.blank`）。
2. **`C.accept ≠ C.reject`**（`hne`）：否则「继续」那格本身已是停机态，循环根本转不起来。`step_continue` 靠它。

## 3. 怎么接实际的 `decCtr`

`C := decCtr`（`Fin 10`，`accept = 0` 继续、`reject = 1` 停）恰好满足约定；实例化时：
* 每轮 `m i` 用 `applyTM` / `setStateTM` 那一段的步数闭式；
* 每轮 `k i` 用 `decCtr_spec`（继续）与「判空」那条（停）；
* 摆带子义务：步钟 `hw^(Q-i)` 在回合机不碰的区域，回合机不得改它。

## 4. 边界

* 本文件**不**碰具体几何：步钟在哪一段、回合机几台串起来，都是实例化文件的事。
* `loopWrap` 没有重入保护：如果回合机自己跑回 `R.accept` 而不经过 `C`，那是 `R` 的责任（`run_upL` 的 `hsafe` 前提会拦）。
