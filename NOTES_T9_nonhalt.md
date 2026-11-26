# T9 剥段机收尾：`strip_nonhalt` + 复合机（2026-11-26 晚）

## 目标
`stripTM` 本体已绿。缺：

1. `strip_nonhalt : ∀ j < K, (stripTM.run j c₀).state ≠ accept ∧ ≠ reject`，`K = (m+1) + (l.sum + l.length)`
2. 复合机 `(stripTM T).seq (closeTM B)`（`TM.seq` 只要求同 Γ = Option Bool，状态类型各自独立 → 直接能拼）
3. `#eval` m=1 / m=2

## 关键观察（机器是「单向读头」）
`stripTM` 的所有转移都是 `(·, none, Dir.right)`：每步写空白、右移一格。
于是 `left.length = 步数`、头在第 j 格（0-indexed）。状态只由已读位串决定：

* 计数段：`1^m 0` 的 m 个 true 期间状态恒 `fidx 2`；读那个 `false` 后进 `fidx 5`；
* 表段：`fidx (5+j)`，j = 表段里已读到的 `false` 个数（= 已完成的段数）；
* 最后一个段的 `false` 落在第 `K-1` 格，读它（第 K 步）才进 `fidx 0 = accept`。

所以 j < K 时状态值 ∈ {2} ∪ [5, 5+T-1]，全部 ≥ 2 → ≠ 0 (accept)、≠ 1 (reject)。

## 证明骨架
* `strip_scan_prefix`：扫一段一元时的前缀形状（状态恒 q，左文 = none^i，头在 next true）
* `strip_count_state`：计数段 j ≤ m 状态 = fidx 2
* `strip_segs_nonhalt`：表段前缀 i < sum+length 时 state.val ≥ 2（对段表归纳，镜像 `strip_segs_run`）
* 拼起来：`TM.run_add` 拆 m+1 步 + 余下

## 复合机
`stripCloseTM B T := (stripTM T).seq (closeTM B)`，状态类型 `Fin (T+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))`。
seq 的桥 = `stripTM` 到 accept 后原地把带子交给 `closeTM B.start`；带子是「左侧多 K 格真空白」，
所以接缝判定用 `padded_run_state`（已有）。

## ✅ 结果（2026-11-26 晚，全绿）

**实际用的 nonhalt 论证比原计划短得多**（不需要 `state.val ≥ 2` 的逐段归纳）：

* `move_left_le` / `step_left_le` / `run_left_le`：任意机器 `(run i c).left.length ≤ c.left.length + i`
  （**无**不停机前提：停机时一步不走，`+0 ≤ +1`）；
* `strip_nonhalt`：若第 `j < K` 步落 accept/reject ⇒ 冻住 ⇒ 第 `K` 步左文长度 ≤ `j`，
  但 §5 算出第 `K` 步左文恰好 `K` 格空白 ⇒ 矛盾。

复合机 API（全部零 sorry / 只 propext+Classical.choice+Quot.sound）：

* `stripClose_run_K`：K 步后 `⟨Sum.inl (fidx 0), none^K, some c, pack cs⟩`
* `stripClose_run`：`K+1+N` 步 = 「closeTM 从理想入口跑 N 步」包 `Sum.inr`
* `stripClose_run_state` / `stripClose_accepts` / `stripClose_rejects`：判定搬运
* `stripClose_safe`（j < K）/ `stripClose_safe_le`（j ≤ K）
* `seq_run_inr_any`：seq 右半段同步**不需要**不停机前提（后段停机后两边都冻住）

`#eval`（`stripCloseTM demoB`，`demoB` = 原地接受的最简内层机）：

* m=1, `l=[1]`, 候选 `[true]`：K+1=5 步 → `(Sum.inr (Sum.inl 0), 4, some true, [])`
* m=2, `l=[1,0]`, 候选 `[false,true]`：K+1=8 步 → `(Sum.inr (Sum.inl 0), 6, some false, [some true])`
  （`Sum.inr (Sum.inl 0)` = `closeTM` 的 `start` = 补空白机入口）

gate：`lake build` 3303 jobs 绿；审计 198 条全在白名单；docs 178 文件 OK。
