# NOTES D35：`mulU_hsafe` + `addU_hsafe` 全绿（停机冻结省掉全部带子形状不变量）

验证：
```
export PATH=$HOME/.elan/bin:$PATH
lake env lean PvsNP/MulUHsafe.lean  → EXIT=0
lake env lean PvsNP/AddUHsafe.lean  → EXIT=0
```
零 sorry / 零 admit；`#print axioms`：

| 定理 | 公理 |
|---|---|
| `MulUHsafe.mulU_hsafe` | `[propext, Classical.choice, Quot.sound]`（= 允许集）|
| `MulUHsafe.no_halt_upto` | `[propext]` |
| `MulUHsafe.finalize_pred` / `zero_a_pred` / `zero_b_pred` | `[propext, Quot.sound]` |
| `AddUHsafe.addU_hsafe` / `phaseB_pred` | `[propext, Quot.sound]` |

未改任何已存在 `.lean`。新文件：`PvsNP/MulUHsafe.lean`、`PvsNP/AddUHsafe.lean`。
顺手给这两个新文件 `-o` 了 olean（`PvsNP/MulUHsafe.olean`、`PvsNP/AddUHsafe.olean`）。

## 1. 核心发现：D34 的「带子形状不变量」整条不需要

**停机冻结**：`TM.step` 在停机配置上是恒等（`TuringMachine.lean` 的 `step_of_halted`），
于是停机后配置冻结（`run_of_halted`）。推论（`MulUHsafe.no_halt_upto`，机器无关，12 行）：

> 若 `(M.run n c).state ∉ {accept, reject}`，则 **∀ j ≤ n**，`¬ M.halted (M.run j c)`。

（证明：若某个 `j ≤ n` 已停机，`run n c = run (n-j) (run j c) = run j c`，
端点状态就是停机态，矛盾。）

所以 `hsafe` **只要拿到最后一格之前的一个非停机状态**，前面整条链就全免单。
`mulU` 的三个出口最后一步分别是 `13 --hz--> 9`、`30 --hz--> 9`、`21 --ho--> 9`；
`addU` 的出口最后一步是 `2 --hz--> 9`。于是只需「**只谈状态**」的倒数第二步引理：

| 引理 | 内容 |
|---|---|
| `finalize_pred a b L` | `(run (finSteps a b - 1) (S a b b L)).state = 13` |
| `zero_a_pred b L` | `(run (b+1) (cfH 0 L (hx :: hw^b ++ [hz]))).state = 30` |
| `zero_b_pred a L` | `(run (zeroBSteps a - 1) (S a 0 0 L)).state = 21` |
| `AddUHsafe.phaseB_pred s L` | `(run (s+1) (cfH 1 (hw^s ++ hz :: L) [hz])).state = 2` |

`finalize_pred` / `zero_*_pred` 就是把 `finalize` / `zero_a` / `zero_b` 的 `rw` 链
**抄到倒数第二步**：`phase0` / `loop_aux` / `inner_*` / `reset_*` 全部原样调用，完全不用碰；
末尾只要 `(cfH q _ _).state = q` 的 `rfl`，**不做任何带子形状规约**。

## 2. 成了什么

`PvsNP/MulUHsafe.lean`

* `entry a b L`：`cfH 0 L (hw^a ++ [hx] ++ hw^b ++ [hz])`（与 `mulU_run` 同款入口）。
* `no_halt_upto`：机器无关的停机冻结推论（上面那条）。
* `zero_a_pred` / `zero_b_pred` / `finalize_pred`：三条倒数第二步状态引理。
* **`mulU_hsafe`**：`∀ j < mulSteps a b, ¬ halted (run j (entry a b L))`。
  三分支（`a = 0` / `a ≥ 1 ∧ b = 0` / 一般）各是「`run_add` 拼到 `N-1` + `no_halt_upto`
  + 两句 `omega`」。

`PvsNP/AddUHsafe.lean`

* `phaseB_pred`：相 B 的倒数第二步状态 `2`。
* **`addU_hsafe`**：`∀ j < addSteps p q, ¬ halted (run j (cfH 0 L (hw^p ++ [hx] ++ hw^q ++ [hz])))`。
  只分 `p = 0` / `p ≥ 1` 两支（`q = 0` 自动落进 `p = 0` 支，`phaseB_pred` 对 `s = 0` 也成立）。
  **D34 估的 60–80 行退化分支体力活 → 实际 ~45 行。**

## 3. 踩坑（本轮新增）

1. **`run_add` 只认字面加法**：`rw [TM.run_add (m := k)]` 要求目标里是 `run (k + n) ...`；
   若目标已是 `run k ...`（因为分解里最后一块没有 `+1` 尾巴），**别拆**，直接把步数变量喂给
   `walkR_rep` / `walkR_rep_map` / `walkL_gen'` / `walkL_hz`（它们的 `n` 是显式参数，能直接对上）。
2. **`rw` 不会展 `def`**：`entry a b L` 不自动展开，`rw [phase0 ...]` 匹配不上；
   先 `simp only [entry]`。（`TuringMachine.lean` 里的 `cfH` 是 `def`，`rfl` 级 defeq 但 `rw` 不认。）
3. **`replicate (n+1) x` 与 `x :: replicate n x` 虽然 rfl 级相等，`rw` 也不认**：
   对 `walkL_gen'` 这类模式匹配要显式 `rw [List.replicate_succ, List.cons_append]` 先把形状摆正
   （原 `finalize` 里就有这两句，抄的时候别省）。
4. **`omega` 不认同 `a*b` 与 `b*a`**：`finSteps_eq` 给的是 `2*(a*b)`，而要证的分解里有
   `b*a - 1`；先 `have hc : a * b = b * a := Nat.mul_comm a b` 再 `rw`，否则 omega 报
   「possible counterexample」。
5. **`S a b (0+b)`**：`loop_aux a b 0` 在 `j := b` 给的是 `S a b (0+b) L`，`0+b` 不是 rfl 的 `b`
   （`Nat.add` 对第二参数递归），收尾加 `simp only [Nat.zero_add]`（simp 会钻到 `S` 的参数里去重写）。
6. `if_neg` / `if_pos` 已被弃用（警告，不影响编译）；新名 `ite_eq_right` / `ite_eq_left`。

## 4. 还剩什么

* `singleTM2_run` 的 `hsafe` 半边（D34 §3.3 口径坑仍适用：`run_shift2_upto` 的 `hsafe` 含末态，
  给 `k = N-1` 再补最后一步）。**现在可以直接套 `no_halt_upto` 的思路**：只要能拿到
  `run (N-1) ...` 的状态非停机态，就不必逐段配形状。
* 若下游还要「`halted` 在 `N` 步才第一次成立」这类「首次停机」结论，`no_halt_upto` 正好是
  孪生件（`∀ j ≤ N-1 不停` + 第 `N` 步进 accept）。
