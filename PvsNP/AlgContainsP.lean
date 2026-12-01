import PvsNP.BridgeClosed
import PvsNP.CountedChainFin
import PvsNP.SliceFamilyFin
import PvsNP.AlgClasses

/-!
# S2-N45 · `P ⊆ AlgP`：不问 oracle 的机器，换什么 oracle 都一样

这条把「代数化世界至少包含原来的 P」钉死。分三块：

* **§1 `orun_irrelevant_of_no_ask`**：运行在 `t` 步内从不进 `ask` 态 ⇒ oracle 是 `A` 还是 `B`
  完全无关。**对步数归纳、用状态自证**，不依赖 `asked` 为空那种不好给的前提。
* **§2 永不问的包装**：复用 `SliceFamilyFin.otmOfTM`（纯 `TM` → `OTM (Q ⊕ Fin 1)`，
  `ask` 是新鲜点 `Sum.inr 0`，全部转移只在 `Sum.inl` 上跑，于是永远到不了问态），
  并证明它「确实永不问」+ 保持判定（`otmOfTM_ODecidesInTime`）。
* **§3 `P_subset_AlgP`**：任意有限 `Q Γ` 的 `P` 机器 → `finMachine` 变成 `Fin k / Fin m`
  → `otmOfTM` 包成不问 oracle 的 `OTM` → `sumFinEquiv` 把 `Fin k ⊕ Fin 1` 收成 `Fin (k+1)`
  → `ODecidesInTime.reindex` 搬过去。oracle 用什么都行，所以 `algOracleBit p nbits m f`
  照样算得出来。

零 `sorry` / `admit` / 新 `axiom`。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 不问 oracle ⇒ oracle 无关（真的状态归纳） -/

section Irrelevant

variable {Q Γ : Type} [DecidableEq Q]

/-- `orun` 的一步展开（定义级，`rfl`）。 -/
theorem orun_succ (M : OTM Q Γ) (O : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ) :
    M.orun O (t + 1) c = M.orun O t (M.ostep O c) := rfl

/-- 若一条运行在 `t` 步内**从不进入 `ask` 状态**，那么 oracle 是 `A` 还是 `B` 完全无关。

证明对 `t` 归纳：`ostep` 里唯一的 oracle 依赖项是 `if c.cfg.state = M.ask` 那一支，
被前提否掉后 `ostep A c = ostep B c`（非停机时两边都退化成 `plain`），于是两边同步。 -/
theorem orun_irrelevant_of_no_ask (M : OTM Q Γ) (A B : List Bool → Bool) (t : ℕ)
    (c : OCfg Q Γ) (h : ∀ n ≤ t, (M.orun A n c).cfg.state ≠ M.ask) :
    M.orun A t c = M.orun B t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have hc : c.cfg.state ≠ M.ask := h 0 (Nat.zero_le (t + 1))
    have hstep : M.ostep A c = M.ostep B c := by
      rw [OTM.ostep, OTM.ostep]
      by_cases hh : M.toTM.halted c.cfg
      · rw [if_pos hh, if_pos hh]
      · rw [if_neg hh, if_neg hh, if_neg hc, if_neg hc]
    rw [orun_succ, orun_succ]
    have ih' := ih (M.ostep A c) (fun n hn => h (n + 1) (Nat.succ_le_succ hn))
    rw [ih', hstep]

end Irrelevant

/-! ## §2 把纯 `TM` 包成永不问的 `OTM`

构造本身**复用现成的** `SliceFamilyFin.otmOfTM`（`Q ⊕ Fin 1`，`ask = Sum.inr 0`，
正常转移只在 `Sum.inl q`、`Sum.inr _` 上自环，`wr` 恒 `none`）——不重造转移表。
这里补两件本卡真正需要的：它**确实永不问**（§1 前提的来源），以及**判定不变**。 -/

/-- 包装机的状态永远是 `Sum.inl`，因此永远不是问态 `Sum.inr 0`。 -/
theorem otmOfTM_never_ask {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (A : List Bool → Bool)
    (x : List Bool) (t : ℕ) :
    ((SliceFamilyFin.otmOfTM M).orun A t ((SliceFamilyFin.otmOfTM M).oinit x)).cfg.state
      ≠ (SliceFamilyFin.otmOfTM M).ask := by
  rw [SliceFamilyFin.otmOfTM_oinit, SliceFamilyFin.otmOfTM_orun]
  exact Sum.inl_ne_inr

/-- **§1 + §2 合流**：包装机在两个任意 oracle 下的 `orun` 逐字相同。
（§1 的前提由 §2 的构造真正保证，不是外加假设。） -/
theorem otmOfTM_orun_irrelevant {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (A B : List Bool → Bool) (t : ℕ) (x : List Bool) :
    (SliceFamilyFin.otmOfTM M).orun A t ((SliceFamilyFin.otmOfTM M).oinit x)
      = (SliceFamilyFin.otmOfTM M).orun B t ((SliceFamilyFin.otmOfTM M).oinit x) :=
  orun_irrelevant_of_no_ask _ A B t _ (fun n _ => otmOfTM_never_ask M A x n)

/-- 包装机保持在 `Sum.inl` 半边的配置（`orun` 的显式形状）。 -/
def liftCfg {Q Γ : Type} (c : Cfg Q Γ) : Cfg (Q ⊕ Fin 1) Γ :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 包装不改变判定：`ODecidesInTime` 原样搬运（oracle 随便取）。 -/
theorem otmOfTM_ODecidesInTime {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (A : List Bool → Bool) (L : Language) (T : ℕ → ℕ) (h : DecidesInTime M L T) :
    ODecidesInTime (SliceFamilyFin.otmOfTM M) A L T := by
  intro x
  have hrun : (SliceFamilyFin.otmOfTM M).orun A (T x.length)
      ((SliceFamilyFin.otmOfTM M).oinit x)
      = ⟨liftCfg (M.run (T x.length) (M.init x)), []⟩ := by
    rw [SliceFamilyFin.otmOfTM_oinit]
    exact SliceFamilyFin.otmOfTM_orun M A (T x.length) (M.init x)
  constructor
  · show (SliceFamilyFin.otmOfTM M).toTM.halted
      ((SliceFamilyFin.otmOfTM M).orun A (T x.length) ((SliceFamilyFin.otmOfTM M).oinit x)).cfg
    rw [hrun]
    exact (SliceFamilyFin.otmOfTM_halted_iff M _ _ _ _).2 (h x).1
  · show ((SliceFamilyFin.otmOfTM M).orun A (T x.length)
      ((SliceFamilyFin.otmOfTM M).oinit x)).cfg.state = (SliceFamilyFin.otmOfTM M).accept ↔ x ∈ L
    rw [hrun]
    show (Sum.inl (M.run (T x.length) (M.init x)).state) = Sum.inl M.accept ↔ x ∈ L
    rw [Sum.inl.injEq]
    exact (h x).2

/-! ## §3 `P ⊆ AlgP` -/

/-- **`P ⊆ AlgP`**：不用 oracle 就能算的语言，在代数化世界里照样算得出来。

链条：`P` 的机器（任意有限 `Q Γ`）→ `finMachine`（`Fin k / Fin m`）→
`otmOfTM`（不问 oracle 的 `OTM (Fin k ⊕ Fin 1)`）→ `sumFinEquiv`（`Fin (k+1)`）→
`ODecidesInTime.reindex`。oracle 取 `algOracleBit p nbits m f` 也不影响结论。 -/
theorem P_subset_AlgP (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) :
    P ⊆ AlgP p nbits m f := by
  rintro L ⟨Q, Γ, hQf, hQd, hΓf, M, hpoly⟩
  letI := hQf
  letI := hQd
  letI := hΓf
  obtain ⟨q, hq⟩ := hpoly
  let M' : TM (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) := BridgeClosed.finMachine M
  have hM' : DecidesInTime M' L (fun n => q.eval n) :=
    BridgeClosed.decidesInTime_finMachine M L (fun n => q.eval n) hq
  let M'' : OTM (Fin (Fintype.card Q) ⊕ Fin 1) (Fin (Fintype.card Γ)) :=
    SliceFamilyFin.otmOfTM M'
  have hM'' : ODecidesInTime M'' (algOracleBit p nbits m f) L (fun n => q.eval n) :=
    otmOfTM_ODecidesInTime M' (algOracleBit p nbits m f) L (fun n => q.eval n) hM'
  refine ⟨Fintype.card Q + 1, Fintype.card Γ,
    M''.reindex (sumFinEquiv (Fintype.card Q) 1), q, ?_⟩
  exact ODecidesInTime.reindex (sumFinEquiv (Fintype.card Q) 1) M'' _ L _ hM''

#print axioms PvsNP.orun_irrelevant_of_no_ask
#print axioms PvsNP.otmOfTM_never_ask
#print axioms PvsNP.otmOfTM_orun_irrelevant
#print axioms PvsNP.otmOfTM_ODecidesInTime
#print axioms PvsNP.P_subset_AlgP

end PvsNP
