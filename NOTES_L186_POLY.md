# L186 · 一般系数表 Horner（`hornerPolyTM`）

**文件**：`PvsNP/MulVarHornerPoly.lean`（新，不改任何已存在 `.lean`）
**判据**：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`（实测 `poly_step_eq`、`poly_delta_eq` 只依赖 `[propext, Quot.sound]`）。

## 已交付

1. **`hornerPolyTM (cs : List ℕ) b : TM HSt ΓH`** —— 一般系数表 Horner 单机。
   - 状态复用 L177 的 `HSt`（`running r inner`，`r` = 还剩几轮）；**不把整张表塞进状态空间**。
   - `start = running cs.length mulEntry`，`accept = running 0 (Sum.inr 0)`，`reject = bad`，`blank = hz`。
   - `δ` 在乘法相按**剩余轮数**查表：本轮系数 `c_k = cs.getD (cs.length - r) 0`（下标 `k = cs.length - r`）；
     复制相 / 切换 / 终态与 `hornerTM` **逐字相同**（与 `c` 无关）。

2. **`poly_delta_eq`（换 `c` 桥 · δ 层）**——核心。
   在状态 `running r inner` 上，若 `c = cs.getD (cs.length - r) 0`，则
   `(hornerPolyTM cs b).δ (running r inner) g = (hornerTM b c K').δ (running r inner) g`，对**任意 `K'`**。
   证法：`subst` 系数对齐后逐项 `cases`（`inner`/`ms`/`q`）化归同一表达式。

3. **`poly_step_eq`（换 `c` 桥 · step 层）**——「换 `c` 不改状态形状」。
   同前提：`(hornerPolyTM cs b).step ⟨running r inner, l, g, R⟩ = (hornerTM b c K').step ⟨…⟩`。
   证法：`halted` 只依赖 `accept/reject`（两机相同）与状态（相同）→ 相等；
   未停机分支 `move` 只依赖 `blank`（两机 `hz`）+ `δ`（`poly_delta_eq`）。
   辅助 `move_eq`：两机 `move` 逐字相同（只差 `blank`）。

## 卡点 / 下一步（未做）

- **`hornerPoly_run`（多项式值落点）尚缺**。数值定义好办（`polyAcc b a cs`，`a ↦ a*b+c_k` 逐项）；
  真正卡在**拼接**：`round_run` 是给 `hornerTM`（固定 `c`）证的，要复用到 `hornerPolyTM` 必须把
  「整轮里 `r` 恒为 `r0`、故每步 `c` 都等于 `c_{r0}`」这条**轨迹不变式**证出来。
  但该不变式与「复制相 `q=0` 恰在末尾出现」同强度——恰恰是 `round_run` 本身的内容，
  无法免费用 `run_eq_of_step_eq` 直接搬运（会循环）。
- **可行路径（下一卡）**：镜像 `round_run` 的子引理（`hstep_mul`/`run_mul`/`run_dup`/`round_run`
  的 poly 版），经 `poly_step_eq` 把每步换成 horner 版再套已证 `hstep_*`；`mulRound_run_uncond`、
  `dupT_spec_cfS`、`mulRound_noHalt` 这些 Horner 本体**全部复用**（不重证）。再对 `cs` 归纳串轮。
- 本轮按任务允许的 fallback 停在「机器 + 换 `c` 桥引理」。
