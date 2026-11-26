# T7 · 甲路线交接：`EnumLoopBlanks.lean`（接口重述到 `homeBlanks · tail`）

分支 `t7_261126`。新模块 `PvsNP/EnumLoopBlanks.lean`，`PvsNP.lean` 已加 import。
**`EnumLoop.lean` / `EnumInner.lean` 一字未动**（`git diff b10586a -- 这两个文件` 为空）。

## 接口

- 入口 / 出口都是 `EnumInner.homeBlanks q bs tail` = 「在家」+ 右边 `tail` 格**真实存在**的空白。
- `tail` 每条定理显式参数；真验证器 `Bpar` 取 **`tail = 1`**（`Bpar_cleanHaltsPTB`）。
- 内层机接口束 `CleanHaltsPTB B m b tail`：每候选 `b` 步内干净停机（接受或拒绝）且带子回到
  同一 `tail`。它是「接受/拒绝都行」的**诚实**接口，不是 `InnerOK` 那种「必须全接受」。

## 新增定理（全部零 sorry、零新 axiom）

| 定理 | 内容 |
|---|---|
| `loop_overflow_step_b` | **语义核心**：状态 1 带着最后的 `1` 读到一格实际空白，仍写 `0`、落拒绝态，尾随空白剩 `tail-1` |
| `loop_overflow_chain_b` / `loop_overflow_prehalt_b` | 溢出/溢出前一刻的主链（带尾随空白） |
| `loop_roundPT` | 一轮自增（非全 1）：`homeBlanks (inr 1) bs tail → homeBlanks (inl start) s tail`，`≤ 2|bs|+6` |
| `loop_roundsPT` | `k` 轮，上界 `k*(b+2m+7)`，全程不停机，空白格数不变 |
| `loop_walkPT` | 「走 `k` 轮：要么回到第 `k` 个候选、要么早就接受」 |
| `loop_some_reject_acceptsPT` | 某候选被拒 ⇒ 本机接受（带步数界） |
| `loop_nonePT` | `m ≥ 1` 且全接受 ⇒ 溢出、本机拒绝，终点 `right = replicate (tail-1) none` |
| `loop_nonePT_zero` | `m = 0` 那一支（形状不同：`right = replicate tail none`），单列 |
| `loop_accepts_onlyPT` | 本机接受 ⇒ 存在被拒候选（反向，靠 `revInvPT`） |
| `loop_decidesPT` | **判定定理**：(∃K,s 接受) ⟺ (∃k<2^m 被拒候选)，两端都在 `homeBlanks` 形上，`m ≥ 1` |
| `Bpar_run_blanksOne_full` / `Bpar_safe_blanksOne` / `Bpar_cleanHaltsPTB` | 真 `Bpar` 落在接口上：扫描到的那格空白是真实格子，行为不变；`2m+2` 步 |
| `loop_accepts_of_Bpar_reject` | `Bpar` 在候选 `s` 上拒绝 ⇒ 枚举循环接受（接口束全部落地，无假设） |

实测（`scratch/probe_enumloop_blanks.lean`，真 `Bpar`，`tail=1`）见模块 §10 注释。

## 三个要交代的账

1. **`loop_found` 没有重述，因为它在旧文件里是空定理**：`hacc`（所有候选都被接受）与
   `hbody`（`s₀` 被拒绝）合起来矛盾。甲路线改用诚实的 `loop_walkPT` /
   `loop_some_reject_acceptsPT` / `loop_decidesPT`（接受/拒绝都行的接口），内容不减、
   假设自洽。旧文件的 `loop_found` / `loop_found_poly` 建议下一件按同一思路换掉。
2. **入口差一格**：本文件所有主定理的起点是 `homeBlanks · · tail`，即候选区右边要多一格
   物理空白；旧的是 `homeAt`（右端「带子到头」）。T9 装配时要么在输入编码末尾留一格空白
   再进 `loopTM`，要么补一条 `homeAt → homeBlanks · 1` 的转接（后者不成立，见
   `homeBlanks_one_ne_homeAt`）—— 只能前者。**这一步没做**。
3. **`tail ≥ 2` 没证**（`Bpar` 只证到 `tail = 1`）；`loop_decidesPT` 限 `m ≥ 1`
   （`m = 0` 的「拒绝」侧有 `loop_nonePT_zero`，等价式没写）。
