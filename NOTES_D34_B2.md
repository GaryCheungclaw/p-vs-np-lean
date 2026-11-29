# NOTES D34(B2)：`roundMove` 的 `rm_hsafe` 全绿

验证：`export PATH=$HOME/.elan/bin:$PATH; lake env lean PvsNP/SingleBounded2.lean` → **EXIT=0**
（零 sorry / 零 admit；`#print axioms rm_hsafe` = `[propext, Classical.choice, Quot.sound]` ⊆ 允许集；
未改任何已存在 `.lean`）。

新文件 `PvsNP/SingleBounded2.lean`（import `PvsNP.CrossR` + `PvsNP.MulU` + `PvsNP.RoundMove`；
**不 import `SingleBounded`**——它的 `.olean` 从未构建过，只有源文件验证过；本轮把要用的
`not_halted_of_ne` 在本文件重写了一份 4 行同款，免得依赖缺失的 olean）。

## 1. 成了什么

| 件 | 内容 |
|---|---|
| `move_state` | `(M.move s l a r d).state = s`（`cases d`；`left` 分 `l`、`right` 分 `r`，**注意 `Dir` 构造子顺序是 left/right/stay**） |
| `step_state_of_not_halted` | 未停机 → `(M.step c).state = (M.δ c.state c.head).1` |
| `run_state_ne` | δ 永不输出 accept/reject + 起点非停机态 ⟹ `run j c` 状态恒非停机态（对 j 归纳） |
| `run_not_halted_of_δ` | 推论：**任意** j 全程不 halted |
| `rmδ_snd_ne_accept/reject` + `rm_delta_ne_*` | `rmδ` 全域输出状态 ∉ {1,2}（`split_ifs <;> simp_all <;> omega` 一把梭） |
| **`rm_hsafe`** | `roundMove c` 从 `cfH 9 (hz::P') (hw^m ++ [hz])` 出发，**任意** j 步未停机 —— rm1/rm2 一次覆盖 |

**为什么这么便宜**：`rmδ` 的兜底是 `(0, g, Dir.stay)`（不是 accept），所有分支的输出状态
只有 `9 / 10..10+c / 11+c / 0`。所以「意外符号」不会导致停机，**带子形状完全不必要**。
（`mulU` 恰好相反：兜底 `(9, g, stay)`，所以它必须锁形状——这是 D33 定性，本轮验证了。）

## 2. 对 `mulU_hsafe` 的新情报（省下一半活）

`mulU` 的 δ **同样永不输出 99**（`accept = 9`，`reject = 99`，所有分支输出是 9 或工作态）。
所以 `run_state_ne` 的 reject 半边直接免费；但 accept 半边不行（兜底 → 9）。实用推论：

* 需要证的只剩 `∀ j < N, (run j c).state ≠ 9`；
* 一旦有了它，`¬ halted` 由 `not_halted_of_ne` 直接收（reject 半边用 `hδr` 机器无关引理）。

## 3. 还差什么（精确）

### 3.1 `mulU_hsafe`（数小时级，未开工）
需要：把 `walkR_state` **泛化成机器无关版**（`M.step_right` 同款，配 `d*_hw/d*_hx/...` 逐条 δ 等式），
然后按 `mulU_run` 的分段账逐段配「状态 ∈ 好集 ∧ 带子形状」不变量：
* `phase0`（`a+2`）：状态 1 走 `hs`/`hw`（两符号同转移，一条 walk 引理搞定）→ 1 步 `hx` → 2；
* 循环（`loopChain`）：`pre_walk` / `inner_step`（每 j 一段 `innerSteps`）/ `reset_step` 三件都得配
  状态伴随引理，这是大头（内层状态 4/5/6/7/8 的带子形状来自 `E a b k j` 的定义，直接抄）；
* `finalize`（`finSteps`）：状态 8/10/11/12/13 与 `d*_other` 兜底到 9 的风险点；
* 退化 `a=0`（`zero_a`: 状态 30 走 `hw` 到空白）/ `b=0`（`zeroBSteps`: 状态 20 全改 `hz`）。
### 3.2 `addU_hsafe` 退化 `p=0`/`q=0`（~60–80 行体力活，未做）
### 3.3 `singleTM2_run`（被 3.1 阻塞）
口径坑（D33 已记）：`run_shift2_upto` 的 `hsafe` 含末态（`j ≤ k`），实际要给 `k = N-1`，
再单独补最后一步 `step_shift2`；`hsafe_add` 就是在 `N-1` 上加那 1 步用的。

## 4. 踩坑（本轮新增）
1. `M.step c` 的 `let (s,a,d) := M.δ ...` 在 `obtain ⟨s,b,d⟩ := M.δ q a` 之后**仍要 `show`**
   才能对上（let 的 zeta 归约不在 `rfl` 里自动发生，因为 goal 里是 `match` 形式）。
2. `Dir` 构造子顺序 `left | right | stay`（不是 stay 先）——`cases d <;> rfl` 的 bullet 会错位。
3. `decide` 对 `(roundMove c).accept` 报 "Expected type must not contain free variables"：
   先 `show (9:ℕ) ≠ 1` 把 δ-可归约的投影化成字面量，再 `decide`。
4. `rw [TM.run]` 找不到 `run (j+1)`：用 `TM.run_add (m := j) (n := 1)`（`run 1 = step` 是 rfl）。
5. 想 import `SingleBounded` 会炸（无 olean）——要么先给它 `-o` 一个 olean，要么本文件重写 4 行。
