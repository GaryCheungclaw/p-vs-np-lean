# T33 · 「停在 reject 态」的判定器：造出来了；但 `InnerOK` 的带子回位在本模型里做不到（精确 no-go）

**仓库** frontier/p-vs-np-lean（HEAD 起点 `f57125d`）
**新文件** `PvsNP/RejectDecider.lean`（≈500 行，**零 sorry / 零 admit**，`lake env lean` 单文件 EXIT=0）
**公理** 全部定理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`，实测输出见下）

---

## 1. 结论一览（四问四答）

| 问 | 答 |
|---|---|
| `rejectTM` 造没造出 | ✅ 造出：`abbrev rejectTM (v) := UniversalSim.simTM v`（状态 `⟨buf, phase, acc⟩`，两种答案都停在明确态，**不死循环**，`|s|+1` 步必停） |
| `rejectTM_hS` 成没成 | ✅ **状态层成立**：`rejectTM_hS_states : (∃t, 状态 = reject) ↔ OtmAccept j s`（取 `v = rejectOracle j`，即 `¬OtmAccept` 的 Bool 版）——从 **`homeAt` 入口** 也成立，不需要 `init` 形状 |
| `rejectTM_innerOK` 成没成 | ❌ **不可能**（这是本棒的真正结论）：`InnerOK.clean` 要带子**逐字回 `homeAt`**，而读输入末端的机器**永远回不去**；已证成精确 no-go |
| 显式实例（`hsem_of_device_init` + 这台机） | ❌ 由上一条不可能；但把缺口压成了一条**可判真假的外部命题**（见 §3） |

---

## 2. 正面：判定器（§1–§2）

关键工具是一条**一般 TM 引理**（新）：

* `step_core_eq` / `run_core_eq`：**永不左移**的机器，`(state, head, right)` 轨迹与起点左侧带子**无关**。
* 推论 `run_home_state_eq`：`homeAt`（左边多一格空白）与 `init`（左边空）的状态轨迹逐字相同。

于是 `simTM` 全部既有定理（`universalSpaceSim_run` / `run_rdCfg_*`）搬到 `homeAt` 入口：

* `rejectTM_verdict_state`：跑满 `|s|+1` 步状态 = `⟨[], true, v s⟩`；
* `rejectTM_accept_home`：`∃t, 状态 = accept ⇔ v s = true`；
* `rejectTM_reject_home`：`∃t, 状态 = reject ⇔ v s = false`；
* `rejectTM_halts_home`：`∃t` 两出口之一（**永远有限步停机**）；
* `rejectTM_hS_states`：取 `v := rejectOracle j`（`OtmAccept j s` 取假时给 `false`）
  ⇒ `(∃t, 状态 = reject) ↔ OtmAccept j s`，**正是 `hS` 要的 ⇔ 形状**。

> 即：T31 说的「真缺口不是可计算性、而是带子回位」被**从正面钉死**——
> 「停在 reject」这一半**完全没问题**，`hS` 的状态层一句话就够。

---

## 3. 反面：`hS` + `InnerOK` 的精确 no-go（§3，本棒核心）

思路（全部形式化）：

1. `width_const_of_home_reach`（`UniversalSim.width_eq_of_home_reach` 的推广：出口状态 `q` 任意）：
   从 `homeAt start s` 到 `homeAt q s`（逐字）的轨迹上，`Cfg.width = |left|+|right|` **恒为 `max 1 |s|`**
   ⇒ 一格新格都不能踩（`step_width_ge` 单调 + 终点宽度）。
2. `step_width_succ`：`right = []` 还右移 ⇒ 宽度**恰 +1**。
3. `Ext`（「延长影子」关系：状态/头/左侧相同，右侧多 `extra`）+ `Ext_step`（除「右端右移」外保持）。
4. `ext_invariant`：短跑（输入 `s`）在 `T` 步内宽度守恒 ⇒ 短跑与长跑（`s ++ e`）**逐时刻** `Ext`。
5. `run_ext_shadow`：短跑 `t` 步**逐字**回 `homeAt q s` ⇒ 长跑同样 `t` 步**逐字**回 `homeAt q (s ++ e)`。
6. **`hS_forces_ext_invariance`**：`B` 在长度 `m`（界 `bb`）、`m'`（界 `bb'`）上 `InnerOK`，且满足 `hS`，
   `s ≠ []` 且 `|s| = m`、`|s++e| = m'`
   ⇒ **`OtmAccept j s ↔ OtmAccept j (s ++ e)`**。
7. 推论 **`hS_forces_prefix_determined`**：`InnerOK`（所有长度）+ `hS` ⇒
   **`OtmAccept j` 在长度 ≥ 1 时只由首符号决定**。
8. 判定形态 **`no_machine_of_not_ext_invariant`**：若某个非空 `s` 上 `¬(OtmAccept j s ↔ OtmAccept j (s++e))`，
   则**不存在**同时满足 `InnerOK` + `hS` 的机器 ⇒ 对该 `j`，`hsem_of_device_init` 的正向装配**不可能闭合**。

### 这条 no-go 的含义（老实说）

* 它**不是**说「P≠NP 或 hsem 假」；它说 **`DeviceLayer` 这条路的要求自相矛盾**：
  内层机既要「逐字回 `homeAt`」（环语义 `loopTM` 的硬需求），又要「读完整输入」（`OtmAccept` 一般依赖全部位）。
  这两条在本 TM 模型（不擦写的 zipper，宽度只增）里**互斥**——T30 的宽度守恒律在这里变成硬障碍。
* 因此下一步**不该**再找「更聪明的内层机」，而要在语义层选一边：
  * **(A) 放松回路语义**：把 `CleanHaltsB` 的「逐字回 `homeAt`」换成「只要求状态回位 + 带子允许右端多一格空白」，
    然后**重证** `loopTM` 的轮次引理（`loop_rounds` 一族，工作量最大，但语义最诚实）；
  * **(B) 换 oracle 口径**：只在「`OtmAccept j` 对延长不变（= 只依赖首符号）」的 `j` 上做——与 `enumDecider`
    的枚举语义冲突，需要在 oracle 定义层动手术（可形式化：`hS_forces_prefix_determined` 就是判据）；
  * **(C) 声明该 `j` 分支为空**：给出显式 `j` 使 `OtmAccept j ≡ False`（`enumDecider j` 是 `Classical.choose`，
    不可算，本仓库无法实例化具体 `j`）。
* 我的判断：**(A) 是唯一能把 `hsem` 真正做完的路**，(B)(C) 都绕不开「`DeviceLayer` 用 `homeAt` 串环」这个表示层事实。

---

## 4. 公理审计（实测，`lake env lean PvsNP/RejectDecider.lean`）

```
step_core_eq / run_core_eq / run_home_state_eq / step_width_succ /
rejectTM_verdict_state / rejectTM_halts_home : [propext]
Ext_step : [propext]
width_const_of_home_reach / ext_invariant / run_ext_shadow /
rejectTM_accept_home / rejectTM_reject_home / rejectTM_hS_states /
hS_forces_ext_invariance / hS_forces_prefix_determined /
no_machine_of_not_ext_invariant : [propext, Classical.choice, Quot.sound]
```
（`Classical.choice` 来自 `OtmAccept` 本身经 `enumDecider = Classical.choose`。）

## 5. 复现命令

```bash
cd projects/frontier/p-vs-np-lean
lake env lean PvsNP/RejectDecider.lean > /tmp/t33.log 2>&1; echo EXIT=$?   # EXIT=0
```
（如缺 `HsemInit.olean`：`lake env lean -o .lake/build/lib/lean/PvsNP/HsemInit.olean PvsNP/HsemInit.lean`，约 10s。）

## 6. 没做什么 / 留给下一棒

* 没有 `sorry`、没有新公理、没有改任何已存在 `.lean`（`HSemAssembly`/`HsemInit` 只读）。
* 没做 (A) 的回路语义手术（工作量：`loop_rounds` 一族 + `CleanHalts` 定义层，估计 1–2 个会话）。
* `rejectTM` 的带子回不了家可以再补一条「宽度爆炸」的定量定理（`width = |s|+1 > max 1 |s|`），
  但这已被 `width_const_of_home_reach` 的否定用法覆盖，非必需。
