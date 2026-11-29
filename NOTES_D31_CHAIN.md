# NOTES D31：`singleTM2` 拼装地基（switch 步 + 有界 hsafe）

验证：`export PATH=$HOME/.elan/bin:$PATH; lake env lean PvsNP/SingleChain.lean` → **EXIT=0**
（只有 mathlib 本地改动提示 + `if_false` deprecation 警告）。
`#print axioms`（`switch_step` / `switch_step_mulU` / `switch_step_rm2` / `hsafe_all_false` /
`run_shift2_upto` / `run_upto_mulU`）：全部 ⊆ `[propext, Quot.sound, Classical.choice]`。
零 sorry / 零 admit；**未改任何已有 `.lean`**（只新增 `PvsNP/SingleChain.lean` + 本文 + audit）。

## 1. 通用 switch 步（8 条相接的公共骨架）

```lean
switch_step (n c q q') (l a r) (hq : q ≠ 70+c+n) (hδ : singleδ2 n c q a = (q', a, Dir.stay)) :
  (singleTM2 n c).step ⟨q, l, a, r⟩ = ⟨q', l, a, r⟩
```

一次 `TM.step` 展开 + `¬halted`（由 `hq` 得，停机态 `accept = reject = 70+c+n`）+ `Dir.stay`
的 `move` 就是不动带子。六条实例直接吃 `SingleFix` 的 `switch_*`：

| 实例 | `q → q'` | 依赖 |
|---|---|---|
| `switch_step_mulU` | `9 → 40` | `switch_mulU2` |
| `switch_step_rm1` | `32 → 43+c` | `switch_rm1_2` |
| `switch_step_rm1_rej` | `33 → 70+c+n`（停机） | `switch_rm1_rej2` |
| `switch_step_addU` | `52+c → 62+c` | `switch_addU2` |
| `switch_step_rm2` | `54+c → 65+c+n` | `switch_rm2_2`（要 `hc/hn`） |
| `switch_step_rm2_rej` | `55+c → 70+c+n`（停机） | `switch_rm2_rej2` |

⇒ 拼装 `singleTM2_run` 时每条相接都只值「1 步」，形式统一。

## 2. 🔴 D30 的无条件 `hsafe` 是**不成立的**（机器检查）

D30 `run_shift2` / 五条实例的前提是 `hsafe : ∀ j, …state ≠ M.accept`。这一条对任何
「`k` 步后进 accept」的相**必然为假**：`mulU_run` 的出口状态就是 `accept = 9`。

```lean
theorem hsafe_all_false :
  ¬ ∀ j, (mulU.run j (cfH 0 [] [hx,hz])).state < 31 ∧ … ≠ accept ∧ … ≠ reject
```

证法：取 `j = mulSteps 0 0`，`mulU_run_0_0` 给出状态 `9 = accept`，与 `≠ accept` 冲突。
⇒ **D30 的 `run_shift2_mulU … （hsafe : ∀ j）` 前件不可满足，那四条实例是空转**（它们仍真，但没法用）。
下一棒必须改用有界版。

## 3. 有界 `hsafe` 版：`run_shift2_upto`

`hsafe : ∀ j, j ≤ k → …`（只到目标步数 `k`，`k` 之后允许进 accept）。证明照抄
`run_shift2` 的归纳，只把 `hsafe 0` / `hsafe 1` / `hsafe (j+1)` 各补一个 `≤ k` 证据
（`omega`）。模板实例 `run_upto_mulU`（`k` 步、偏移 0、块 `[0,31)`）已给。

接相时取 `k = mulSteps a b`，`hsafe` 只需覆盖 `0..mulSteps`（真，因为 `mulSteps` 是首次到
accept 的步数——**这仍需证**，见 §4）。

## 4. 剩下什么（按优先级，给下一棒）

1. **`hsafe_mulU`（有界，真命题）**：`∀ j, j ≤ mulSteps a b → (mulU.run j c₀).state < 31 ∧ ≠ 9`。
   难点：`j = mulSteps` 时状态**正是** `9`，所以要么取 `j < mulSteps`（渐近版），
   要么改成 `∀ j ≤ k → state ≠ reject ∧ (state = 9 → j = k)`。推荐**前者**：`j < k` 时
   `≠ 9`（真），`run_shift2_upto` 的 hsafe 用到的是 `j ≤ k` 且 `step_shift2` 在 `j=k` 处
   要求 `q ≠ accept` —— 那一步刚好在 accept，所以 `run_shift2_upto` 也要改成
   `hsafe : ∀ j, j < k → …` + 单独一条 `step_shift2` 在 `j=k`（此时 `q = accept`，走 switch）。
   **这是本文件暴露的接口问题：拼装正确的形是「run 到 k-1 + 最后一步走 switch」**，
   `run_shift2_upto` 已够用（取 `k` 为 `mulSteps - 1`）。
2. `crossR`（镜像桥机）——D30 §4 推荐 (B)，本棒未动。入口逐字 = rm2 出口
   `⟨0, hz :: P', hw, hw^(an-1) ++ hx :: (hw^c ++ [hz])⟩`，出口 `left` 带 `hw^c`。
3. `singleTM2_run` 的 8 段串接：现在每条相接 1 步（§1）、每相 run 用 `run_shift2_upto`，
   缺的只是 hsafe 的 4 条有界版 + `crossR_run`。

## 5. 踩坑

1. `(singleTM2 n c).δ q a` 在目标是**结构投影** `(singleTM2 n c).6 q a`（不是 `.δ`），
   `rw [show … = singleδ2 …]` 找不到模式 ⇒ 用 `show (singleTM2 n c).move (singleδ2 n c q a).1 l … = _` 先 `change`。
2. `(cfH 9 [hz] [hz]).state = MulU.mulU.accept`：`rw [mulU_run_0_0]` 后 `rfl` **不够**
   （`mulU.accept` 投影不归约）⇒ 加 `simp [MulU.mulU, cfH]`。
3. `if_false` / `if_pos` 已 deprecated（警告，不影响 green）。
