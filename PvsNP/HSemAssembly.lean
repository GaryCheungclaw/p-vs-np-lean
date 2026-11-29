import PvsNP.SelfRefSem
import PvsNP.ChainWire

/-!
# T15 · `hsem` 骨架装配：链 → 枚举环 → 接受，唯一缺口钉成一条 `Prop`

`SelfRefSem.hsem_of_loop_layer` 把 `hsem` 归成**三条义务**：

1. `hdev`：设备接受 ⟺ `LoopSem B (q.eval |x|)`（机器层接线）；
2. `hbnd`：`∀ m, ∃ b, InnerOK B m b`（内层机每候选干净停机有界）；
3. `hflip`：内层机拒绝 ⟺ 内层 OTM 接受（符号/答案翻转）。

本文件逐条对账（§1 表），并把能拼的**全拼上**：

| 件 | 来源 | 状态 |
|---|---|---|
| 链 A/B 两段落点（`1^n → 0^m`，`m = n+2(t+1)`，步数多项式）| `ChainWire.chain_run` | ✅ 引 |
| 链落点 ⭢ 枚举环起点（**0 步**，纯状态重贴，带子不动）| `seam_chain_loop`（本文件，新）| ✅ 证 |
| 枚举环有界判定：`LoopBudget` 步时 `state = accept ↔ LoopSem` | `loop_state_at_budget`（本文件，新）| ✅ 证 |
| 同轨迹机器的 `run` 相等（设备 = 「前缀 + 环」的拼接工具）| `run_eq_of_step_eq`（本文件，新）| ✅ 证 |
| `hdev` ⟸ 设备层 `DeviceLayer`（前缀 + 逐点一致 + 时间账）| `hdev_of_device_layer`（本文件，新）| ✅ 证 |
| `hbnd` ⟸ `DeviceLayer` 里的 `bb` | `hsem_of_device`（本文件）| ✅ 证 |
| **`DeviceLayer` 本身**（一台机器 `x ↦ 环起点 0^{q.eval|x|}` 且其后按环走）| — | ❌ **唯一缺口** |

`hsem` 本体：`hsem_of_device`（下面）证出 —— **在 `DeviceLayer` + `hflip` 两条假设下 `HSem` 成立**。
缺口被钉成 `DeviceLayer`（可验收的 `Prop`，含三小件，见 §4 末注释）；
另两条**链的硬限制**给了形式化反例：链只能造 `m = n + 2(t+1)`（严格大于、同奇偶），
所以 `q = X`（`m = n`）与 `q = X + 1`（`m = n+1`）**链造不出来**（§3 证死）。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace HSemAssembly

open TM
open Polynomial
open PvsNP.CandZone

/-! ## 1. 三条义务对账（文字表，见文件头）+ 两个通用小件

`hsem_of_loop_layer` 的 `hdev` 是「设备跑满 `T x` 步后的状态 = accept ⟺ `LoopSem`」。
要把这台设备想成「前缀段 + 枚举环」，需要两件通用工具：

* `run_succ_eq_step`：`run (n+1) c = step (run n c)`（`TM.run` 的另一种递归式）；
* `run_eq_of_step_eq`：若两台机器从同一格局出发**每一步的 `step` 都相等**，则 `run` 相等。
  这是「一台机器的 δ 分阶段拼起来」的标准引理。 -/

/-- `run (n+1) c = step (run n c)`（`TM.run` 自带的是 `run (n+1) c = run n (step c)`）。 -/
theorem run_succ_eq_step {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (n : ℕ) (c : Cfg Q Γ), M.run (n + 1) c = M.step (M.run n c)
  | 0, c => rfl
  | n + 1, c => by
    show M.run (n + 1) (M.step c) = M.step (M.run (n + 1) c)
    rw [run_succ_eq_step M n (M.step c)]
    rfl

/-- **同轨迹 `run` 相等**：从 `c` 出发每一步 `step` 都相等的两台机器，跑 `b` 步结果相同。 -/
theorem run_eq_of_step_eq {Q Γ : Type} [DecidableEq Q] (M N : TM Q Γ) (c : Cfg Q Γ)
    (h : ∀ j, M.step (M.run j c) = N.step (N.run j c)) :
    ∀ b, M.run b c = N.run b c
  | 0 => rfl
  | b + 1 => by
    rw [run_succ_eq_step M b c, run_succ_eq_step N b c,
      run_eq_of_step_eq M N c h b]
    have hb := h b
    rw [run_eq_of_step_eq M N c h b] at hb
    exact hb

/-! ## 2. 链 ⭢ 枚举环的接缝（0 步，纯状态重贴）

`ChainWire.chain_run` 的第三段告诉我们：B 段落点带子 + 状态重贴 = `homeAt (Sum.inl (Sum.inl q)) 0^m`。
这里把它**接到枚举环的起点**上：枚举环 `loopTM B`（`B : TM Qb`）的起点是 `Sum.inl B.start`，
而链的落点状态是 `Sum.inl (Sum.inl q)`（`q : Q`，`Qb = Q ⊕ WS` 即「B 段机的状态空间」）。
两者要相等，只需 **`B.start = Sum.inl q`** —— 这就是接线对 `B` 的唯一约束（一句话）。

下面的引理**连这个约束都不需要**：它只做「`homeT` 的带子与状态无关」这一步
（`EnumLoop.homeT_state`），也就是接缝真正的内容是**带子不动、只换状态**。 -/
theorem seam_chain_loop {Q : Type} [DecidableEq Q] (B : TM (Q ⊕ WS) (Option Bool))
    (q : Q) (m : ℕ) :
    (⟨(EnumLoop.loopTM B).start,
        (EnumLoop.homeAt (Sum.inl (Sum.inl q)) (List.replicate m false) :
          Cfg ((Q ⊕ WS) ⊕ Fin 6) (Option Bool)).left,
        (EnumLoop.homeAt (Sum.inl (Sum.inl q)) (List.replicate m false) :
          Cfg ((Q ⊕ WS) ⊕ Fin 6) (Option Bool)).head,
        (EnumLoop.homeAt (Sum.inl (Sum.inl q)) (List.replicate m false) :
          Cfg ((Q ⊕ WS) ⊕ Fin 6) (Option Bool)).right⟩ :
        Cfg ((Q ⊕ WS) ⊕ Fin 6) (Option Bool))
      = EnumLoop.homeAt (EnumLoop.loopTM B).start (List.replicate m false) := by
  simpa [EnumLoop.homeAt_def] using
    (EnumLoop.homeT_state (Q := (Q ⊕ WS) ⊕ Fin 6) (Sum.inl (Sum.inl q))
      ((EnumLoop.loopTM B).start) (PvsNP.Count.pack (List.replicate m false)))

/-! ## 3. 链的两条硬限制（形式化反例：`q = X`、`q = X + 1` 链造不出）

链 B 段的输出长度**只能是** `m = n + 2(t+1)`：严格大于 `n`、且与 `n` 同奇偶。
所以「链能造 `q`」= `∀ n, ∃ t, q.eval n = n + 2(t+1)`（下面 `ChainFits`）。
`q = X`（`eval n = n`）与 `q = X + 1` 都不满足。 -/

/-- 链造出的 `m` 严格大于 `n`。 -/
theorem chain_m_gt (n t : ℕ) : n < n + 2 * (t + 1) := by omega

/-- 链造出的 `m` 不可能是 `n + 1`（差是正偶数）。 -/
theorem chain_m_ne_succ (n t : ℕ) : n + 2 * (t + 1) ≠ n + 1 := by omega

/-- 「链能实现这个 `q`」：每个 `n` 都取到 `m = q.eval n` 的链式形状。 -/
def ChainFits (q : ℕ[X]) : Prop := ∀ n : ℕ, ∃ t : ℕ, q.eval n = n + 2 * (t + 1)

/-- **反例 A**：`q = X`（`m = n`）链造不出。 -/
theorem chainFits_X_false : ¬ ChainFits (Polynomial.X : ℕ[X]) := by
  intro h
  obtain ⟨t, ht⟩ := h 0
  have h0 : (Polynomial.X : ℕ[X]).eval 0 = 0 := by simp
  rw [h0] at ht
  omega

/-- **反例 B**：`q = X + 1`（`m = n + 1`）链造不出。 -/
theorem chainFits_X_add_one_false : ¬ ChainFits ((Polynomial.X + 1 : ℕ[X])) := by
  intro h
  obtain ⟨t, ht⟩ := h 0
  have h0 : ((Polynomial.X + 1 : ℕ[X])).eval 0 = 1 := by simp
  rw [h0] at ht
  omega

/-! ## 4. 枚举环的有界判定（`LoopBudget` 步时 `state = accept ↔ LoopSem`）

`loop_decides` 只给「接受 ⟺ 存在被拒候选」的**存在式**，没有统一时间界。
`hdev` 要的是「跑满 `T x` 步后的状态」，所以需要**一条带界的判定式**：
在 `LoopBudget b m` 步（`b` = 每候选步数）时，机器要么停在接受（`LoopSem` 真），
要么停在拒绝（`LoopSem` 假）—— 两边都由 `loop_some_reject_accepts` / `loop_none`
给出更小的界，再用「停机后 `run` 不动」（`TM.run_of_halted`）拉到同一个界。 -/

/-- 枚举环的时间预算：走完 `2^m - 1` 轮，再留一轮交接 + 计数器溢出 `m+1`。 -/
def LoopBudget (b m : ℕ) : ℕ := (2 ^ m - 1) * (b + 2 * m + 7) + b + 1 + (m + 1)

/-- **有界判定**：内层机接口下，跑满 `LoopBudget b m` 步后 `state = accept` ⟺ `LoopSem`。 -/
theorem loop_state_at_budget {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    {m b : ℕ} (h : EnumLoop.InnerOK B m b) :
    (((EnumLoop.loopTM B).run (LoopBudget b m)
        (EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false))).state
      = (EnumLoop.loopTM B).accept)
    ↔ SelfRefSem.LoopSem B m := by
  by_cases hL : SelfRefSem.LoopSem B m
  · -- `LoopSem` 真：某一轮接受，之后停机不动
    obtain ⟨k, t, s, hk, hinc, hbody⟩ := (EnumLoop.loop_decides B h).1 hL
    have hlen : s.length = m := by
      have := Count.incN_length k (List.replicate m false) s hinc
      simpa using this
    obtain ⟨t', ht', hrej, hsafe⟩ := EnumLoop.clean_reject_of_run_reject h hlen hbody
    obtain ⟨K₁, s', hK₁, hrun₁⟩ := EnumLoop.loop_some_reject_accepts B h hinc ht' hrej hsafe
    have hk' : k ≤ 2 ^ m - 1 := by
      have hp : 0 < 2 ^ m := pow_pos (by decide) m
      omega
    have hK₁' : K₁ ≤ LoopBudget b m := by
      have hX : k * (b + 2 * m + 7) ≤ (2 ^ m - 1) * (b + 2 * m + 7) :=
        Nat.mul_le_mul_right _ hk'
      simp only [LoopBudget]
      omega
    have hhalt : (EnumLoop.loopTM B).halted
        ((EnumLoop.loopTM B).run K₁
          (EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false))) := by
      rw [hrun₁]
      exact Or.inl (by rw [EnumLoop.homeAt_state_self, EnumLoop.loopTM_accept])
    refine iff_of_true ?_ hL
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK₁'
    rw [hd, TM.run_add, TM.run_of_halted _ hhalt, hrun₁,
      EnumLoop.homeAt_state_self, EnumLoop.loopTM_accept]
  · -- `LoopSem` 假：所有候选都接受 → 计数器溢出拒绝
    have hno : ¬ ∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
        Count.incN k (List.replicate m false) = some s ∧
        B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s := by
      intro hx
      exact hL ((EnumLoop.loop_decides B h).2 hx)
    have haccA : ∀ (bs : List Bool), bs.length = m →
        ∃ t, t ≤ b ∧ B.run t (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.accept bs ∧
          ∀ i < t, (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.accept ∧
                    (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.reject := by
      intro bs hblen
      obtain ⟨t, ht, hdisj, hsafe⟩ := h.clean bs hblen
      rcases hdisj with hac | hre
      · exact ⟨t, ht, hac, hsafe⟩
      · exfalso
        obtain ⟨k, hk, hinc⟩ := SelfRefSem.incN_complete hblen
        exact hno ⟨k, t, bs, hk, hinc, hre⟩
    obtain ⟨K₀, hK₀, hrun₀, -⟩ := EnumLoop.loop_none B h.blank b m haccA
    have hhalt₀ : (EnumLoop.loopTM B).halted
        ((EnumLoop.loopTM B).run K₀
          (EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false))) := by
      rw [hrun₀]
      exact Or.inr rfl
    have hend : ((EnumLoop.loopTM B).run (LoopBudget b m)
        (EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false))).state
        = (Sum.inr 2 : Qb ⊕ Fin 6) := by
      unfold LoopBudget
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK₀
      rw [hd, TM.run_add, TM.run_of_halted _ hhalt₀, hrun₀]
    refine iff_of_false ?_ hL
    intro hst
    rw [hend] at hst
    rw [EnumLoop.loopTM_accept] at hst
    exact absurd hst (by simp)

/-! ## 5. 设备层（唯一缺口）与 `hdev`

`DeviceLayer` 就是「一台机器 `M` 把三段拼起来」的全部可验收内容。注意一个**类型事实**：
`hsem` 的 `M : TM (Fin k) (Fin K)`（状态/字母表都是 `Fin _`），而枚举环的格局活
`Cfg (Qb ⊕ Fin 6) (Option Bool)` —— 两者**不可能逐字相等**。所以设备层必须带**编码关系**
`sim : Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop`（这就是仓库里
`CfgCodec` 家族干的事）：

* `bb`：内层机的每候选界（同时给出 `hbnd`）；
* 前缀 `Tp`（多项式 `tp`）跑完，`M` 的格局 `sim` 到**枚举环起点** `homeAt (loopTM B).start 0^{q.eval|x|}`；
* 之后每个时刻 `j`，`M` 的格局 `sim` 到 `loopTM B` 的第 `j` 步格局（轨迹同步）；
* `sim` 保持接受：`c.state = M.accept ↔ c'.state = loopTM.accept`；
* 总时间 `T x = Tp x + LoopBudget (bb m) m`（`m = q.eval |x|`）。

**它为什么是缺口**（三小件，都是机器构造，不是语义）：
(a) 内容无关前缀：`x`（任意位）→ 链入口 `⟨Sum.inr (g (t+1)), [none], some true, pack 1^{n-1}⟩`，
即「擦掉 `x`、写 `1^n`」—— 现有零件里没有这台机（`ShiftOne` 只吃 `1^n`，`Materialize.padTM`
只加不算）；
(b) 数值拟合：链只给 `m = n+2(t+1)`（§3 已证死 `q = X`、`X+1` 不可能）；
(c) δ 分阶段：`M` 在 zone 段按 `ZoneCtl2.zδ2`、在环段按 `loopTM.δ`（约 80 行的通用「分段机」构造 + 投影引理）。 -/
def DeviceLayer {k K : ℕ} (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (q : ℕ[X]) (bb : ℕ → ℕ) : Prop :=
  (∀ m : ℕ, EnumLoop.InnerOK B m (bb m)) ∧
    ∃ (Tp : List Bool → ℕ) (tp : ℕ[X])
      (sim : Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop),
      (∀ x : List Bool, Tp x ≤ tp.eval x.length) ∧
      (∀ x : List Bool, sim (M.run (Tp x) (M.init x))
          (EnumLoop.homeAt (EnumLoop.loopTM B).start
            (List.replicate (q.eval x.length) false))) ∧
      (∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
          ((EnumLoop.loopTM B).run j
            (EnumLoop.homeAt (EnumLoop.loopTM B).start
              (List.replicate (q.eval x.length) false)))) ∧
      (∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), sim c c' →
          (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM B).accept)) ∧
      (∀ x : List Bool, T x = Tp x + LoopBudget (bb (q.eval x.length)) (q.eval x.length))

/-- **`hdev` 由设备层给出**：编码同步 + 有界环判定 ⇒ 设备接受 ⟺ `LoopSem`。 -/
theorem hdev_of_device_layer {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (bb : ℕ → ℕ) (hD : DeviceLayer M T B q bb) :
    ∀ x : List Bool,
      ((M.run (T x) (M.init x)).state = M.accept) ↔ SelfRefSem.LoopSem B (q.eval x.length) := by
  obtain ⟨hInner, Tp, tp, sim, -, hpre, hsim, hacc, hT⟩ := hD
  intro x
  rw [hT x]
  exact (hacc _ _ (hsim x (LoopBudget (bb (q.eval x.length)) (q.eval x.length)))).trans
    (loop_state_at_budget B (hInner (q.eval x.length)))

/-! ## 6. 装配完毕：`hsem`（在设备层 + 符号翻转两条假设下） -/

/-- **`hsem` 装配定理**：链（`ChainWire`，引）+ 环（`LoopSem` 有界判定，§4 证）
+ 符号翻转（`hflip`）⇒ `HSem`。

机器层唯一缺口 = `DeviceLayer`（§5）；语义层唯一前提 = `hflip`（内层机 = 证书判定器的符号翻转）。 -/
theorem hsem_of_device {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (bb : ℕ → ℕ)
    (hflip : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ SelfRefSem.OtmAccept j s))
    (hD : DeviceLayer M T B q bb) :
    SelfRefSem.HSem j q M T := by
  exact SelfRefSem.hsem_of_loop_layer M T B
    (hdev_of_device_layer M T B bb hD)
    (fun m => ⟨bb m, hD.1 m⟩) hflip

/-- **推论（经枚举语义）**：`DeviceLayer` + `hflip` ⇒ 设备接受 ⟺ 存在长度 `q.eval|x|` 的
内层 OTM 接受证书 —— 即 `SelfRefSem.EnumSem`，与 `hsem` 逐字等价（`hsem_iff_enumSem`）。 -/
theorem enumSem_of_device {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (bb : ℕ → ℕ)
    (hflip : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ SelfRefSem.OtmAccept j s))
    (hD : DeviceLayer M T B q bb) :
    SelfRefSem.EnumSem j q M T :=
  (SelfRefSem.hsem_iff_enumSem j q M T).1 (hsem_of_device M T B bb hflip hD)

end HSemAssembly
end PvsNP

/-! ## 7. 公理审计 -/
#print axioms PvsNP.HSemAssembly.run_succ_eq_step
#print axioms PvsNP.HSemAssembly.run_eq_of_step_eq
#print axioms PvsNP.HSemAssembly.seam_chain_loop
#print axioms PvsNP.HSemAssembly.chainFits_X_false
#print axioms PvsNP.HSemAssembly.chainFits_X_add_one_false
#print axioms PvsNP.HSemAssembly.loop_state_at_budget
#print axioms PvsNP.HSemAssembly.hdev_of_device_layer
#print axioms PvsNP.HSemAssembly.hsem_of_device
#print axioms PvsNP.HSemAssembly.enumSem_of_device
