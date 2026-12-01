import PvsNP.SpaceSim
import PvsNP.UniversalSpaceSim
import PvsNP.SpaceBoundTM

/-!
# S2-N77 · 语义桥：`acceptsInSpace` 与 `mkTM` 跑 `t` 步

`InlineCertSearch` 拼装时左边用语义定义 `acceptsInSpace`、右边用机器 `mkTM` + `run`。
本文件把两侧接上，**不改任何已存在 `.lean`**。

## §1 `acceptsInSpace_iff_run` —— **这条不是 `rfl`**

`acceptsInSpace M x s` 的真实定义是

    acceptsInSpace M x s = M.acceptsInSpaceBound x s (configCount k m s)
    TM.acceptsInSpaceBound x S T = match M.runInSpace S T (M.init x) with
      | none => false
      | some c => decide (c.state = M.accept)

所以它不是「跑 `t` 步」而是一台**带空间闸门的**模拟器（越界返回 `none`）。
要把它翻成 `∃ t, run t 进接受态 ∧ 全程空间 ≤ s`，需要 `runInSpace` 的两条性质：

* `exists_run_of_runInSpace`（前进）：`runInSpace` 给 `some c'` ⇒ 存在 `t ≤ T`，`c' = run t` 且全程 ≤ S；
* `TM.runInSpace_eq_run`（仓库已有，反向）：全程 ≤ S ⇒ `runInSpace S T c = some (run T c)`；
* 加上 `space_bound_of_accept`：进了接受态就停了，后面的空间不再涨（`run` 恒定）。

因此 §1 **有内容**：它是「带闸门的模拟器」与「无闸门的 `run`」的等价性，不是定义翻写。

## §2 `mkTM_accepts_iff_code`

`mkTM` 是从 `MachineCode` 解出来的机器。把 §1 里的 `run` 通过
`project ∘ run = run ∘ project`（`project_run`）落到 `SimCfg` 上，
于是「`mkTM` 接受」⟺「模拟器 `SimCfg` 跑到接受、且格数 ≤ s」。

## §3 `space_mono`

`Cfg.space` 沿运行单调不降（`space_le_step_space`），故 `t ≤ t'` ⇒ 空间 ≤。

判据：零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PvsNP

open UniversalSpaceSim

/-! ## §0 `runInSpace` 的两条改写 -/

/-- **`runInSpace` 给 `some` ⇒ 它真的就是某一步的 `run`，且全程装得下。**

`runInSpace` 只在「空间超了」时返回 `none`；返回 `some c'` 说明递归路径上每一步都 `≤ S`，
且 `c'` 是某步 `run t c`（`t ≤ T`）。 -/
theorem exists_run_of_runInSpace {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (S : ℕ) :
    ∀ (T : ℕ) (c c' : Cfg Q Γ), M.runInSpace S T c = some c' →
      ∃ t ≤ T, c' = M.run t c ∧ ∀ i ≤ t, (M.run i c).space ≤ S := by
  intro T
  induction T with
  | zero =>
    intro c c' h
    rw [show M.runInSpace S 0 c = (if c.space ≤ S then some c else none) from rfl] at h
    split_ifs at h with hs
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · simpa [TM.run] using h.symm
      · intro i hi
        have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0
        simpa [TM.run] using hs
  | succ T ih =>
    intro c c' h
    rw [show M.runInSpace S (T + 1) c
          = (if c.space ≤ S then
              (if M.halted c then some c else M.runInSpace S T (M.step c))
             else none) from rfl] at h
    split_ifs at h with hs hh
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · simpa [TM.run] using h.symm
      · intro i hi
        have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0
        simpa [TM.run] using hs
    · obtain ⟨t, htT, hceq, hsp⟩ := ih (M.step c) c' h
      refine ⟨t + 1, Nat.succ_le_succ htT, ?_, ?_⟩
      · simpa [TM.run] using hceq
      · intro i hi
        cases i with
        | zero => simpa [TM.run] using hs
        | succ j =>
          have hj : j ≤ t := Nat.succ_le_succ_iff.mp hi
          simpa [TM.run] using hsp j hj

/-- **进了接受态之后 `run` 恒定**（接受态是停机态，`run_of_halted` + `run_add`）。 -/
theorem run_eq_of_accept {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ} {t : ℕ}
    (hacc : (M.run t c).state = M.accept) :
    ∀ i : ℕ, t ≤ i → M.run i c = M.run t c := by
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [TM.run_add]
  exact TM.run_of_halted M (Or.inl hacc) k

/-- **接受后空间不再涨**：全程到 `t` 都 `≤ S`、且 `t` 步进接受 ⇒ 之后任何一步也 `≤ S`。
（不需要 `t ≤ T`：`i > t` 时 `run i = run t`。） -/
theorem space_bound_of_accept {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ}
    {S t : ℕ} (hacc : (M.run t c).state = M.accept)
    (hsp : ∀ i ≤ t, (M.run i c).space ≤ S) :
    ∀ i, (M.run i c).space ≤ S := by
  intro i
  by_cases hit : i ≤ t
  · exact hsp i hit
  · rw [run_eq_of_accept M hacc i (Nat.le_of_not_le hit)]
    exact hsp t le_rfl

/-! ## §1 语义 = 跑 `t` 步 -/

/-- `acceptsInSpaceBound` 为 `true` ⟺ 「`runInSpace` 停在某配置且该配置是接受态」。 -/
theorem acceptsInSpaceBound_eq_true_iff {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (x : List Bool) (S T : ℕ) :
    M.acceptsInSpaceBound x S T = true ↔
      ∃ c', M.runInSpace S T (M.init x) = some c' ∧ c'.state = M.accept := by
  unfold TM.acceptsInSpaceBound
  cases h : M.runInSpace S T (M.init x) with
  | none => simp
  | some c => simp

/-- **§1 主定理**：`acceptsInSpace M x s = true` ⟺ 存在 `t ≤ configCount`，
跑 `t` 步进接受态，且 `0..t` 全程空间 `≤ s`。

（**不是 `rfl`**：左边是带空间闸门的 `runInSpace`，右边是无闸门的 `run`，见文件头说明。） -/
theorem acceptsInSpace_iff_run {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (s : ℕ) :
    acceptsInSpace M x s = true ↔
      ∃ t ≤ configCount k m s, (M.run t (M.init x)).state = M.accept ∧
        ∀ i ≤ t, (M.run i (M.init x)).space ≤ s := by
  unfold acceptsInSpace
  rw [acceptsInSpaceBound_eq_true_iff]
  constructor
  · rintro ⟨c', hri, hst⟩
    obtain ⟨t, htT, rfl, hsp⟩ :=
      exists_run_of_runInSpace M s (configCount k m s) (M.init x) c' hri
    exact ⟨t, htT, hst, hsp⟩
  · rintro ⟨t, htT, hacc, hsp⟩
    have hspT := space_bound_of_accept M hacc hsp
    refine ⟨M.run (configCount k m s) (M.init x),
      TM.runInSpace_eq_run M s (configCount k m s) (M.init x) (fun i _ => hspT i), ?_⟩
    rw [run_eq_of_accept M hacc (configCount k m s) htT]
    exact hacc

/-! ## §2 编码机器接上：`mkTM` 的 `run` = 模拟器 `project ∘ run` -/

namespace UniversalSpaceSim.MachineCode

variable (c : MachineCode)

/-- 投影不改变带子长度：`Cfg.space (project g) = SimCfg.cellsUsed g`。 -/
theorem project_space (hk : 0 < c.k) (hm : 0 < c.m) (g : SimCfg) :
    (c.project hk hm g).space = g.cellsUsed := by
  obtain ⟨st, l, hd, r⟩ := g
  simp [MachineCode.project, Cfg.space, SimCfg.cellsUsed]

/-- **核心**：`project` 与「跑 `t` 步」交换 —— 模拟器跑 `t` 步的投影 = 投影后跑 `t` 步。 -/
theorem project_run (hk : 0 < c.k) (hm : 0 < c.m) :
    ∀ (t : ℕ) (g : SimCfg),
      c.project hk hm (c.run t g) = (c.mkTM hk hm).run t (c.project hk hm g) := by
  intro t
  induction t with
  | zero =>
    intro g
    show c.project hk hm g = c.project hk hm g
    rfl
  | succ t ih =>
    intro g
    show c.project hk hm (c.run t (c.simStep g))
        = (c.mkTM hk hm).run (t + 1) (c.project hk hm g)
    rw [ih (c.simStep g), c.project_simStep hk hm g]
    rfl

/-- **§2 主定理**：解码出来的机器 `mkTM` 接受 `x`（空间 `≤ s`）
⟺ 模拟器 `SimCfg` 从 `raw (init x)` 跑 `t ≤ configCount` 步进接受态、且全程格数 `≤ s`。 -/
theorem mkTM_accepts_iff_code (hk : 0 < c.k) (hm : 0 < c.m)
    (x : List Bool) (s : ℕ) :
    acceptsInSpace (c.mkTM hk hm) x s = true ↔
      ∃ t ≤ configCount c.k c.m s,
        (c.run t (c.raw ((c.mkTM hk hm).init x))).state % c.k = c.accept % c.k ∧
        ∀ i ≤ t, SimCfg.cellsUsed (c.run i (c.raw ((c.mkTM hk hm).init x))) ≤ s := by
  rw [acceptsInSpace_iff_run]
  constructor
  · rintro ⟨t, htT, hacc, hsp⟩
    refine ⟨t, htT, ?_, ?_⟩
    · have hp := c.project_run hk hm t (c.raw ((c.mkTM hk hm).init x))
      rw [c.project_raw hk hm ((c.mkTM hk hm).init x)] at hp
      have hst : (c.project hk hm (c.run t (c.raw ((c.mkTM hk hm).init x)))).state
          = (c.mkTM hk hm).accept := by rw [hp]; exact hacc
      have hv := congrArg Fin.val hst
      simpa [MachineCode.project, MachineCode.mkTM] using hv
    · intro i hi
      have hp := c.project_run hk hm i (c.raw ((c.mkTM hk hm).init x))
      rw [c.project_raw hk hm ((c.mkTM hk hm).init x)] at hp
      rw [← c.project_space hk hm (c.run i (c.raw ((c.mkTM hk hm).init x))), hp]
      exact hsp i hi
  · rintro ⟨t, htT, hmod, hcells⟩
    refine ⟨t, htT, ?_, ?_⟩
    · have hp := c.project_run hk hm t (c.raw ((c.mkTM hk hm).init x))
      rw [c.project_raw hk hm ((c.mkTM hk hm).init x)] at hp
      rw [← hp]
      apply Fin.ext
      simpa [MachineCode.project, MachineCode.mkTM] using hmod
    · intro i hi
      have hp := c.project_run hk hm i (c.raw ((c.mkTM hk hm).init x))
      rw [c.project_raw hk hm ((c.mkTM hk hm).init x)] at hp
      rw [← hp, c.project_space hk hm (c.run i (c.raw ((c.mkTM hk hm).init x)))]
      exact hcells i hi

end UniversalSpaceSim.MachineCode

/-! ## §3 空间单调（拼装要用） -/

/-- **§3 主定理**：`Cfg.space` 沿运行单调不降 ⇒ `t ≤ t'` 时空间 `≤`。 -/
theorem space_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    ∀ t t' : ℕ, t ≤ t' → (M.run t c).space ≤ (M.run t' c).space := by
  intro t t' h
  induction t' with
  | zero =>
    have ht : t = 0 := Nat.le_zero.mp h
    subst ht
    exact le_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_refl _
    · have htn : t ≤ n := Nat.lt_succ_iff.mp hlt
      have h1 : (M.run t c).space ≤ (M.run n c).space := ih htn
      have h2 : (M.run n c).space ≤ (M.run (n + 1) c).space := by
        rw [show (M.run (n + 1) c).space = (M.step (M.run n c)).space by
          rw [TM.run_add]; rfl]
        exact space_le_step_space M (M.run n c)
      exact le_trans h1 h2

/-! ## 公理账 -/

#print axioms acceptsInSpace_iff_run
#print axioms UniversalSpaceSim.MachineCode.mkTM_accepts_iff_code
#print axioms space_mono

end PvsNP
