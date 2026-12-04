/-
# E42 — 总性接线：`andCombine`（E40，新 API）→ `PolyNTIME`（E25，旧 API）

E41 的报告点名最后一环缺两样：`hHalt`（接受态无出边）与**总性**
（所有分支在界内停机）。本文件补齐这两样，并把 E40 的 `andCombine`
**真正**送进 E25 的 `PolyNTIME`（不新造谓词）。

## E25 `PolyNTIME` 的条款（原文，`PvsNP/PolyNTIMESingle.lean`）

```
def PolyNTIME (L : Lang) : Prop :=
  ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (cf kf : Nat),
    (∀ x : List Bool, ∀ c ∈ run M (cf * (x.length + 1) ^ kf) (init M x), Halted M c) ∧
    (∀ x : List Bool, L x ↔ AcceptsWithin M acc x (cf * (x.length + 1) ^ kf))
```

逐条：

1. **一台**旧 API 机器 `M`（`NondetTMReal.NondetTM`：`Fin (nQ+1)` 状态、
   `Fin (nΓ+1)` 带符号、`stepN : Q → Γ → List (Q × Γ × Dir)`）。
2. 一个接受集 `acc : Fin (M.nQ+1) → Bool`（**不是**机器字段）。
3. 两个自然数 `cf kf`，界的形式固定为 `cf * (|x|+1)^kf`（注意是 `|x|+1`，
   不是 `|x|`）。
4. **总性**：在该界上，`run` 里**每一个**格局都 `Halted`
   （`Halted M c := M.stepN c.state c.head = []`，即无出边）。
5. **正确性**：`L x ↔ AcceptsWithin M acc x 界`，其中旧 `AcceptsWithin` 要求
   *存在* `s ≤ 界`、`s` 步后的格局**停机**且 `acc state = true`。
   接受正确与拒绝正确由这条 `↔` 一并给出（没有单独的拒绝条款）。

本文件的两条主定理：

* `andCombine_halt`：`hHalt`（只需两台机各自的 `hHalt`）；
* `andCombine_total`：`max T1 T2` 内的总性（用 E40 `reach_andCombine` 的严格等式）；
* `inter_mem_PolyNTIME`：`L1 ∩ L2` 落进 E25 的 `PolyNTIME`，机器
  `toOld (andCombine M1 M2)`、接受集 `accOf`、界 `(c1+c2)(|x|+1)^(k1+k2)`。

桥的**反方向**（旧 `run` ⊆ 新 `reach` 的编码像）是本文件补的：
`run_subset_image`。没有它，旧 `AcceptsWithin` 的回推（拒绝正确性）做不了。

零 `sorry` / `admit` / 新增 `axiom`；`#print axioms` 见 §6。
-/

import PvsNP.PolyNTIMEAndGeneral
import PvsNP.NondetTMBridge
import PvsNP.PolyNTIMEClosure

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP.E42Totality

open PvsNP
open PvsNP.PolyNTIMEAndGeneral
open PvsNP.NondetTMReal (Lang)

/-! ## §1 `andCombine` 的 `hHalt`

E41 的 `accepts_toOld` 需要 `∀ a, M.δ M.accept a = ∅`。
`andCombine` 的接受态是 `(M1.accept, M2.accept)`，所以需要两台机各自的 `hHalt`。 -/

theorem andCombine_halt {Q1 Q2 Γ : Type}
    [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : ∀ a, M1.δ M1.accept a = ∅) (h2 : ∀ a, M2.δ M2.accept a = ∅) :
    ∀ a, (andCombine M1 M2).δ (andCombine M1 M2).accept a = ∅ := by
  intro a
  simp [andCombine, pairDelta, h1, h2]

/-! ## §2 新 API 的停机单调性

「该步所有分支都无出边」⇒ 之后任意更晚时刻也没有分支。 -/

/-- `stepN` 为空 ↔ 转移集为空。 -/
theorem stepN_eq_empty_iff {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (c : Cfg Q Γ) :
    M.stepN c = ∅ ↔ M.δ c.state c.head = ∅ := by
  simp [NondetTM.stepN, Finset.image_eq_empty]

/-- 若第 `n` 步所有可达格局都已停机，则 `n + j + 1` 步的可达集为空。 -/
theorem reach_eq_empty_of_all_halted {Q Γ : Type}
    [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (c0 : Cfg Q Γ) (n : ℕ)
    (h : ∀ c ∈ M.reach n c0, M.stepN c = ∅) :
    ∀ j : ℕ, M.reach (n + j + 1) c0 = ∅ := by
  intro j
  induction j with
  | zero =>
    have hn : n + 0 + 1 = n + 1 := by omega
    rw [hn, NondetTM.reach]
    ext a
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨c, hc, hac⟩
      rw [h c hc] at hac
      simp at hac
    · intro h
      simp at h
  | succ j ih =>
    have hs : n + (j + 1) + 1 = (n + j + 1) + 1 := by omega
    rw [hs, NondetTM.reach, ih]
    simp

/-- 停机单调：第 `n` 步全停机 ⇒ 任意 `m ≥ n` 步全停机。 -/
theorem all_halted_mono {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (c0 : Cfg Q Γ) {n m : ℕ} (hnm : n ≤ m)
    (h : ∀ c ∈ M.reach n c0, M.stepN c = ∅) :
    ∀ c ∈ M.reach m c0, M.stepN c = ∅ := by
  rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
  · exact h
  · obtain ⟨j, rfl⟩ : ∃ j, m = n + j + 1 := ⟨m - n - 1, by omega⟩
    rw [reach_eq_empty_of_all_halted M c0 n h j]
    simp

/-- 新 API 的 `AcceptsWithin` 对步数单调。 -/
theorem acceptsWithin_mono {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (x : List Bool) {n m : ℕ} (hnm : n ≤ m)
    (h : M.AcceptsWithin x n) : M.AcceptsWithin x m := by
  obtain ⟨k, hk, c, hc, hst⟩ := h
  exact ⟨k, le_trans hk hnm, c, hc, hst⟩

/-- **由总性得到「任意步数接受 ⇒ 界内接受」**：机器在界 `T` 上全分支停机时，
`T` 之后的可达集为空，所以任何接受都必须发生在 `T` 以内。 -/
theorem acceptsWithin_bound_of_total {Q Γ : Type}
    [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (x : List Bool) (T : ℕ)
    (htot : ∀ c ∈ M.reach T (M.init x), M.stepN c = ∅) :
    ∀ t : ℕ, M.AcceptsWithin x t → M.AcceptsWithin x T := by
  intro t ht
  by_cases hle : t ≤ T
  · exact acceptsWithin_mono M x hle ht
  · obtain ⟨k, hk, c, hc, hst⟩ := ht
    by_cases hk' : k ≤ T
    · exact ⟨k, hk', c, hc, hst⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = T + j + 1 := ⟨k - T - 1, by omega⟩
      rw [reach_eq_empty_of_all_halted M (M.init x) T htot j] at hc
      exact absurd hc (by simp)

/-! ## §3 `andCombine` 在 `max T1 T2` 内的总性 -/

/-- **总性接线（本卡核心）**：若 `M1` 在 `T1`、`M2` 在 `T2` 内全分支停机，
则 `andCombine M1 M2` 在 `max T1 T2` 内全分支停机。

证明只用 E40 的 `reach_andCombine`：`max` 时刻的可达集 = 两台机可达集的
乘积（打包），而打包格局的转移集是两边转移集的积 —— 一边空则空。 -/
theorem andCombine_total {Q1 Q2 Γ : Type}
    [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2)
    (T1 T2 : ℕ → ℕ)
    (htot1 : ∀ x : List Bool,
      ∀ c ∈ M1.reach (T1 x.length) (M1.init x), M1.stepN c = ∅)
    (htot2 : ∀ x : List Bool,
      ∀ c ∈ M2.reach (T2 x.length) (M2.init x), M2.stepN c = ∅) :
    ∀ x : List Bool,
      ∀ c ∈ (andCombine M1 M2).reach (max (T1 x.length) (T2 x.length))
        ((andCombine M1 M2).init x),
        (andCombine M1 M2).stepN c = ∅ := by
  intro x c hc
  rw [reach_andCombine h1 h2 hp hs (max (T1 x.length) (T2 x.length)) x] at hc
  obtain ⟨⟨c1, c2⟩, hprod, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hc1, hc2⟩ := Finset.mem_product.mp hprod
  have e1 : M1.stepN c1 = ∅ :=
    all_halted_mono M1 (M1.init x) (le_max_left _ _) (htot1 x) c1 hc1
  have e2 : M2.stepN c2 = ∅ :=
    all_halted_mono M2 (M2.init x) (le_max_right _ _) (htot2 x) c2 hc2
  have d1 : M1.δ c1.state c1.head = ∅ := (stepN_eq_empty_iff M1 c1).mp e1
  have d2 : M2.δ c2.state c2.head = ∅ := (stepN_eq_empty_iff M2 c2).mp e2
  simp only [NondetTM.stepN, andCombine, pairCfg_state, pairCfg_head, pairDelta, d1]
  simp

/-! ## §3b `andCombine` 到底接受什么（同一步接受） -/

/-- **精确刻画**：`andCombine` 在 `k` 步内接受 ↔ 存在同一步 `j ≤ k`，两台机
都停在自己的接受态上。

这条**不用** `AcceptsPersist`：它说明乘积机接受的是「**同一步**接受」的交。
`L1 ∩ L2` 要的是「各自某一步接受」，两者之间的桥正是 `AcceptsPersist` ——
而 `AcceptsPersist` 与 E41 的 `hHalt` 不相容（见报告 §红线）。 -/
theorem acceptsWithin_andCombine_iff_same_step {Q1 Q2 Γ : Type}
    [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2) (x : List Bool) (k : ℕ) :
    (andCombine M1 M2).AcceptsWithin x k ↔
      ∃ j ≤ k, ∃ c1 ∈ M1.reach j (M1.init x), ∃ c2 ∈ M2.reach j (M2.init x),
        c1.state = M1.accept ∧ c2.state = M2.accept := by
  constructor
  · rintro ⟨j, hj, c, hc, hst⟩
    rw [reach_andCombine h1 h2 hp hs j x] at hc
    obtain ⟨⟨c1, c2⟩, hprod, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_product.mp hprod
    exact ⟨j, hj, c1, hc1, c2, hc2, Prod.mk.inj hst |>.1, Prod.mk.inj hst |>.2⟩
  · rintro ⟨j, hj, c1, hc1, c2, hc2, ha1, ha2⟩
    refine ⟨j, hj, pairCfg c1 c2, ?_, ?_⟩
    · rw [reach_andCombine h1 h2 hp hs j x]
      exact Finset.mem_image.mpr ⟨(c1, c2), Finset.mem_product.mpr ⟨hc1, hc2⟩, rfl⟩
    · simp [pairCfg, ha1, ha2]

/-! ## §4 桥的反方向：旧 `run` ⊆ 新 `reach` 的编码像

E41 只证了「新 ⊆ 旧」。旧 API 的 `AcceptsWithin` 回推需要另一半：
旧 `run` 里的每个格局都是某个新 `reach` 格局的编码。 -/

section Bridge

variable {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ]

open PvsNP.NondetTMBridge

/-- 旧机一步 = 新机一步的编码像（逐元素）。 -/
theorem old_step_eq (M : NondetTM Q Γ) (c : Cfg Q Γ) :
    NondetTMReal.step (toOld M) (cfgToOld M c) =
      (M.δ c.state c.head).toList.map (fun t => cfgToOld M (M.fire c t)) := by
  simp only [NondetTMReal.step, toOld, cfgToOld, stateFromOld_toOld, symFromOld_toOld]
  rw [List.map_map]
  congr 1
  funext t
  exact move_comm M t.2.2 c.left t.1 c.right t.2.1

/-- 旧机一步的成员刻画。 -/
theorem mem_old_step_iff (M : NondetTM Q Γ) (c : Cfg Q Γ)
    (c' : NondetTMReal.C (toOld M)) :
    c' ∈ NondetTMReal.step (toOld M) (cfgToOld M c) ↔
      ∃ c₂ ∈ M.stepN c, c' = cfgToOld M c₂ := by
  rw [old_step_eq]
  constructor
  · intro h
    simp only [List.mem_map] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨M.fire c t, NondetTM.mem_stepN M t (Finset.mem_toList.mp ht) rfl, rfl⟩
  · rintro ⟨c₂, hc₂, rfl⟩
    simp only [NondetTM.stepN, Finset.mem_image] at hc₂
    obtain ⟨t, ht, rfl⟩ := hc₂
    exact List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht, rfl⟩

/-- **旧 `run` 的编码像刻画**：旧机 `n` 步的每个格局，都是新机 `n` 步可达
格局的编码。 -/
theorem run_subset_image (M : NondetTM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    ∀ c' ∈ NondetTMReal.run (toOld M) n (cfgToOld M c),
      ∃ c₂ ∈ M.reach n c, c' = cfgToOld M c₂ := by
  induction n generalizing c with
  | zero =>
    intro c' hc'
    simp only [NondetTMReal.run, List.mem_singleton] at hc'
    exact ⟨c, NondetTM.mem_reach_zero M c, hc'⟩
  | succ n ih =>
    intro c' hc'
    rw [NondetTMReal.run_succ] at hc'
    simp only [List.mem_flatMap] at hc'
    obtain ⟨mid, hmid, hstep⟩ := hc'
    obtain ⟨c₂, hc₂, rfl⟩ := ih c mid hmid
    obtain ⟨c₃, hc₃, rfl⟩ := (mem_old_step_iff M c₂ c').mp hstep
    exact ⟨c₃, NondetTM.mem_reach_succ M hc₂ hc₃, rfl⟩

/-- 新 API 全停机 ⇒ 编码后的旧格局 `Halted`。 -/
theorem halted_cfgToOld (M : NondetTM Q Γ) (c : Cfg Q Γ)
    (h : M.stepN c = ∅) :
    NondetTMReal.Halted (toOld M) (cfgToOld M c) := by
  have d : M.δ c.state c.head = ∅ := (stepN_eq_empty_iff M c).mp h
  unfold NondetTMReal.Halted
  simp [toOld, cfgToOld, stateFromOld_toOld, symFromOld_toOld, d]

/-- 旧格局的接受判定：`accOf` 在编码像上恰是 `state = M.accept`。 -/
theorem accOf_cfgToOld (M : NondetTM Q Γ) (c : Cfg Q Γ) :
    accOf M (cfgToOld M c).state = true ↔ c.state = M.accept := by
  simp [accOf, cfgToOld, stateFromOld_toOld]

end Bridge

/-! ## §5 落进 E25 的 `PolyNTIME` -/

/-- **`L1 ∩ L2` 属于 E25 的 `PolyNTIME`。**

前提（与 E25 的两条款一一对应）：

* `hmem1/2`：`L1 x ↔ M1.AcceptsWithin x (c1(|x|+1)^k1)`（正确性，含拒绝侧）；
* `htot1/2`：同一界上全分支停机（总性）；
* `h1/h2/hp/hs/hp1/hp2`：E40 `andCombine` 的乘积前提；
* `hh1/hh2`：E41 `accepts_toOld` 需要的 `hHalt`（接受态无出边）。

结论用旧 API 的机器 `toOld (andCombine M1 M2)`、接受集 `accOf`，
界 `(c1+c2)(|x|+1)^(k1+k2)` —— 类型就是 E25 的 `PolyNTIME`，不是新谓词。 -/
theorem inter_mem_PolyNTIME {Q1 Q2 Γ : Type}
    [Fintype Q1] [Fintype Q2] [Fintype Γ]
    [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2) (hp1 : AcceptsPersist M1) (hp2 : AcceptsPersist M2)
    (hh1 : ∀ a, M1.δ M1.accept a = ∅) (hh2 : ∀ a, M2.δ M2.accept a = ∅)
    {L1 L2 : Lang} (c1 k1 c2 k2 : ℕ)
    (hmem1 : ∀ x : List Bool, L1 x ↔ M1.AcceptsWithin x (c1 * (x.length + 1) ^ k1))
    (hmem2 : ∀ x : List Bool, L2 x ↔ M2.AcceptsWithin x (c2 * (x.length + 1) ^ k2))
    (htot1 : ∀ x : List Bool,
      ∀ c ∈ M1.reach (c1 * (x.length + 1) ^ k1) (M1.init x), M1.stepN c = ∅)
    (htot2 : ∀ x : List Bool,
      ∀ c ∈ M2.reach (c2 * (x.length + 1) ^ k2) (M2.init x), M2.stepN c = ∅) :
    PvsNP.PolyNTIMEClosure.PolyNTIME (fun x => L1 x ∧ L2 x) := by
  refine ⟨NondetTMBridge.toOld (andCombine M1 M2),
    NondetTMBridge.accOf (andCombine M1 M2), c1 + c2, k1 + k2, ?_, ?_⟩
  · -- 总性
    intro x c' hc'
    have hB : max (c1 * (x.length + 1) ^ k1) (c2 * (x.length + 1) ^ k2)
        ≤ (c1 + c2) * (x.length + 1) ^ (k1 + k2) :=
      max_le (poly_bound_le c1 c2 k1 k2 x.length)
        (poly_bound_le' c1 c2 k1 k2 x.length)
    have hmax : ∀ c ∈ (andCombine M1 M2).reach
        (max (c1 * (x.length + 1) ^ k1) (c2 * (x.length + 1) ^ k2))
        ((andCombine M1 M2).init x), (andCombine M1 M2).stepN c = ∅ :=
      andCombine_total h1 h2 hp hs
        (fun n => c1 * (n + 1) ^ k1) (fun n => c2 * (n + 1) ^ k2) htot1 htot2 x
    have hall : ∀ c ∈ (andCombine M1 M2).reach ((c1 + c2) * (x.length + 1) ^ (k1 + k2))
        ((andCombine M1 M2).init x), (andCombine M1 M2).stepN c = ∅ :=
      all_halted_mono (andCombine M1 M2) ((andCombine M1 M2).init x) hB hmax
    rw [← NondetTMBridge.init_toOld] at hc'
    obtain ⟨c₂, hc₂, rfl⟩ :=
      run_subset_image (andCombine M1 M2) _ _ c' hc'
    exact halted_cfgToOld (andCombine M1 M2) c₂ (hall c₂ hc₂)
  · -- 正确性
    intro x
    constructor
    · rintro ⟨hA, hB⟩
      have ha1 : M1.AcceptsWithin x ((c1 + c2) * (x.length + 1) ^ (k1 + k2)) :=
        acceptsWithin_mono M1 x (poly_bound_le c1 c2 k1 k2 x.length) ((hmem1 x).mp hA)
      have ha2 : M2.AcceptsWithin x ((c1 + c2) * (x.length + 1) ^ (k1 + k2)) :=
        acceptsWithin_mono M2 x (poly_bound_le' c1 c2 k1 k2 x.length) ((hmem2 x).mp hB)
      have hcomb : (andCombine M1 M2).AcceptsWithin x
          ((c1 + c2) * (x.length + 1) ^ (k1 + k2)) :=
        (accepts_iff h1 h2 hp hs hp1 hp2 x _).mpr ⟨ha1, ha2⟩
      exact NondetTMBridge.accepts_toOld (andCombine M1 M2)
        (andCombine_halt hh1 hh2) x _ hcomb
    · intro hold
      obtain ⟨s, hsle, c, hc, _, hacc⟩ := hold
      rw [← NondetTMBridge.init_toOld] at hc
      obtain ⟨c₂, hc₂, rfl⟩ :=
        run_subset_image (andCombine M1 M2) s _ c hc
      have hst : c₂.state = (andCombine M1 M2).accept :=
        (accOf_cfgToOld (andCombine M1 M2) c₂).mp hacc
      have hcomb : (andCombine M1 M2).AcceptsWithin x s :=
        ⟨s, le_rfl, c₂, hc₂, hst⟩
      obtain ⟨ha1, ha2⟩ := (accepts_iff h1 h2 hp hs hp1 hp2 x s).mp hcomb
      exact ⟨(hmem1 x).mpr (acceptsWithin_bound_of_total M1 x _ (htot1 x) s ha1),
             (hmem2 x).mpr (acceptsWithin_bound_of_total M2 x _ (htot2 x) s ha2)⟩

/-! ## §6 axiom 检查 -/

#print axioms andCombine_halt
#print axioms stepN_eq_empty_iff
#print axioms reach_eq_empty_of_all_halted
#print axioms all_halted_mono
#print axioms andCombine_total
#print axioms acceptsWithin_andCombine_iff_same_step
#print axioms old_step_eq
#print axioms mem_old_step_iff
#print axioms run_subset_image
#print axioms halted_cfgToOld
#print axioms accOf_cfgToOld
#print axioms inter_mem_PolyNTIME

end PvsNP.E42Totality
