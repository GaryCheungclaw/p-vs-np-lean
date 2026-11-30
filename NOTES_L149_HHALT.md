# L149 · 通用 `hhalt` 框架 + 消掉 `MulVarUEnc` 的 `hhalt`

**结论先说**：`hhalt` **消掉了**，而且是零前提、零 sorry。`PvsNP/MulVarHalt.lean`
（203 行，`lake env lean` **EXIT=0**，公理 ⊆ `{propext, Classical.choice, Quot.sound}`）。

关键发现：**不需要那 150–250 行的相位归纳**。L45 的 `MulUHsafe.mulU_hsafe`
（264 行、已绿）证的正是这条 `hhalt`，因为它的 `entry` 和 `MulVarUEnc.startCfg`
**定义上逐字相同**（`startCfg_eq_entry := rfl`）。所以 L149 的真活是「框架 + 接线」。

---

## 1. 交付（`PvsNP/MulVarHalt.lean`）

| 定理 | 内容 | 状态 |
|---|---|---|
| `no_halt_of_inv` | **框架 A**：不变量集 `P` 初值成立 + 对 `step` 封闭 + `P` 里无停机态 ⇒ `∀ j<n, ¬halted` | ✅ 零公理 |
| `no_halt_of_phase_inv` | **框架 A'**：A 的相位划分接口 `P = Qsh ∘ ph`，逐相给不变量 | ✅ 零公理 |
| `no_halt_of_endpoint` | **框架 B（终点法）**：「第 `N-1` 步没停机」⇒ 前 `N` 步都不停 | ✅ |
| `startCfg_eq_entry` | `MulUEnc.startCfg a b L = MulUHsafe.entry a b L`（`rfl`） | ✅ |
| `mulU_hhalt` | **`MulVarUEnc` 的那条 `hhalt`，零前提** | ✅ |
| `mulU_NoHalt` | 同上的 `∀ j<n` 形状（便于对接仓库相位账） | ✅ |
| `mulU_onBlocks_run'` | **无条件版**块带模拟（`hhalt` 已内消） | ✅ |
| `mulU_onBlocks_run_dec'` | 无条件版解码 | ✅ |
| `spin / spin_noHalt` | 自旋机实例，证框架 A/A' **非空洞**（`decide` 级核对） | ✅ |

## 2. 三条框架，用途不同（复用条件）

### A `no_halt_of_inv`（严格不变量集）
```lean
theorem no_halt_of_inv (M : TM Q ΓH) (c : Cfg Q ΓH) (n : ℕ)
    (P : Cfg Q ΓH → Prop) (h0 : P c)
    (hstep : ∀ cfg, P cfg → P (M.step cfg))
    (hterm : ∀ cfg, P cfg → ¬ M.halted cfg) : ∀ j, j < n → ¬ M.halted (M.run j c)
```
**复用要提供**：一个**对 `step` 严格封闭**且**不含 `accept/reject`** 的集合 `P`。

### A' `no_halt_of_phase_inv`（相位划分接口）
```lean
theorem no_halt_of_phase_inv (M) (c) (n) (ph : Cfg → ι) (Qsh : ι → Cfg → Prop)
    (h0 : Qsh (ph c) c) (hstep : ∀ cfg, Qsh (ph cfg) cfg → Qsh (ph (step cfg)) (step cfg))
    (hterm : ∀ cfg, Qsh (ph cfg) cfg → ¬ M.halted cfg)
```
**复用要提供**：(1) `ph` 相位函数；(2) 每相形状/状态集 `Qsh i`；(3) `Qsh` 对 `step`
封闭；(4) 每相都排除 `accept/reject`。等价于 A，只是「按相位给 `P`」。

### B `no_halt_of_endpoint`（终点法）——**会停机的机器唯一可用**
```lean
theorem no_halt_of_endpoint (M) (c) (N) (hN : 1 ≤ N)
    (h : ¬ M.halted (M.run (N - 1) c)) : ∀ j, j < N → ¬ M.halted (M.run j c)
```
**复用要提供**：只要一条「**第 `N-1` 步的状态 ≠ accept ∧ ≠ reject**」。
`addU` / `mulRound` 用 B 时，只需各自 `_run` 证明里**倒数第二步的纯状态**（照 L45 的
`finalize_pred` / `zero_a_pred` / `zero_b_pred` 抄 `rw` 链末尾即可，不碰带子形状）。
等价于 L45 的 `no_halt_upto` / `RoundMachine.noHaltG_of_run_not_halted`。

## 3. 为什么 `mulU` 只能用 B，不能用 A/A'

`mulU` 三条分支的**最后一步都确实进 `9`**：`13 → 9`（一般）、`30 → 9`（`a=0`）、
`21 → 9`（`b=0`）。所以「不含终止态」的集合在末步必被 `δ` 打穿——**严格封闭集不存在**。
因此 A/A' 对会停机的机器**原理上**只能证到「停机步之前」，而那正是 B。

⇒ 对 `addU` / `mulRound` 这类**会停机**的机器：**别做相位封闭**，直接走 B。
只有当机器**永不**停机（如交叉验证的自旋段、或 `_run` 只给终点的中间机）才用 A/A'。

## 4. `hhalt` 消除链条

```
MulUHsafe.mulU_hsafe a b L            -- ∀ j<mulSteps, ¬halted (run j (entry a b L))
  + startCfg_eq_entry (rfl)           -- startCfg = entry
= mulU_hhalt a b L                    -- ∀ j<mulSteps, ¬halted (run j (startCfg a b L))
  + MulVarUEnc.mulU_onBlocks_run …    -- 原定理（带 hhalt）
= mulU_onBlocks_run' a b L            -- 无 hhalt
```
`mulU_hsafe` 自身是「终点法」：三条纯状态引理（`finalize_pred=13` / `zero_a_pred=30` /
`zero_b_pred=21`）+ `no_halt_upto`。**中间相 `phase0/loop_aux/finalize` 完全没碰**。

## 5. 复现

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/MulVarHalt.lean           # EXIT=0
lake env lean -o .lake/build/lib/lean/PvsNP/MulVarHalt.olean PvsNP/MulVarHalt.lean
```
公理核对（`#print axioms`）：`mulU_hhalt / _onBlocks_run' / _dec'` =
`[propext, Classical.choice, Quot.sound]`；`no_halt_of_inv / _phase_inv` = **无公理**。
