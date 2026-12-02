import PvsNP.ScanLoopCounted

/-!
# L7cj · 表机 reject 之后真停机

交接卡：`CARD_L7cj_表机真停机.md`。基线 `10e7326`。

## 先答：原来就停

`ScanTableV3.scanTableV3` 的 `reject := Sum.inr 0`、`accept := Sum.inr 1`
（**两个不同**的终结标签），且 `TM.step` 在停机态恒等（`step_inr` 已有）。
所以 `scanLoopDone_counted` 的末态 `(Sum.inr 0, ⟨m⟩)`：

* 基状态 `Sum.inr 0` 就是 `reject` ⇒ **`TM.halted` 成立**（`halted_reject`）；
* 计数在 `m*(N+1)` 步后已封顶 `⟨m⟩`，`lift` 的 `cap` 加不动（`cap_m`），
  所以带计数构型是**整体不动点**（`lift_fixed` / `runC_fixed`）——
  再跑任意步也不变。

结论：**不需要终结相位，也不修正步数**。`m*(N+1)` 与 `m*(N+1)+1` 的同构型
（`scan_reject_step_stable`），「+1」只是不动点自环。与读机 `Read3Accept`
不同：读机的病是 `accept = accQf`（三槽恒 0 的状态），本机 `reject` 是真标签。

判据：零 `sorry` / `admit` / 新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ScanHalt

open PvsNP.TapeV3 PvsNP.ScanTableV3 PvsNP.ScanLoopCounted

/-! ## 1. `reject` 是真停机态 -/

/-- `reject` 就是 `Sum.inr 0` ⇒ 停机。 -/
theorem halted_reject (k m : ℕ) (l r : List Γ) (g : Γ) :
    (scanTableV3 k m).halted ⟨Sum.inr 0, l, g, r⟩ :=
  Or.inr rfl

/-- 接受 ≠ 拒绝（`StepV2Decide.accept_ne_reject` 的对应物）。 -/
theorem accept_ne_reject (k m : ℕ) :
    (scanTableV3 k m).accept ≠ (scanTableV3 k m).reject := by
  simp [scanTableV3]

/-- 停机态一步恒等（转引已有 `step_inr`）。 -/
theorem step_reject (k m : ℕ) (l r : List Γ) (g : Γ) :
    (scanTableV3 k m).step ⟨Sum.inr 0, l, g, r⟩ = ⟨Sum.inr 0, l, g, r⟩ :=
  step_inr (k := k) (m := m) 0 g l r

/-- `m > 0` 时入口就是 `scanQ k m 0`。 -/
theorem startSt_eq_scanQ (k m : ℕ) (hm : 0 < m) :
    startSt k m = scanQ k m 0 := by
  rw [startSt, ite_eq_right (by
    show ¬ (m = 0)
    exact Nat.pos_iff_ne_zero.mp hm)]
  rfl

/-! ## 2. 带计数机：封顶后 `lift` 是不动点（通用） -/

section Generic

variable {Q₀ Γ₀ : Type}

/-- 基机在 `c` 上恒等 ⇒ 计数封顶时 `lift` 在 `(c, m)` 上恒等。 -/
theorem lift_fixed (m : ℕ) (f : Cfg Q₀ Γ₀ → Cfg Q₀ Γ₀) (c : Cfg Q₀ Γ₀)
    (h : f c = c) :
    Counted.lift m f (Counted.inj m c ⟨m, Nat.lt_succ_self m⟩)
      = Counted.inj m c ⟨m, Nat.lt_succ_self m⟩ := by
  have hcap : Counted.cap m ⟨m, Nat.lt_succ_self m⟩ 1 = ⟨m, Nat.lt_succ_self m⟩ := by
    apply Fin.ext
    show min ((m : ℕ) + 1) m = m
    exact Nat.min_eq_right (Nat.le_add_right m 1)
  simp [Counted.lift, Counted.inj, h, hcap]

/-- `lift` 的不动点上，`runC` 任意步恒等。 -/
theorem runC_fixed (m : ℕ) (f : Cfg Q₀ Γ₀ → Cfg Q₀ Γ₀) (c : Cfg (Counted.CSt Q₀ m) Γ₀)
    (h : Counted.lift m f c = c) : ∀ n : ℕ, Counted.runC m f n c = c
  | 0 => rfl
  | n + 1 => by
    show Counted.runC m f n (Counted.lift m f c) = c
    rw [h]
    exact runC_fixed m f c h n

/-- `runC` 分段可加。 -/
theorem runC_add (m : ℕ) (f : Cfg Q₀ Γ₀ → Cfg Q₀ Γ₀) (a b : ℕ)
    (c : Cfg (Counted.CSt Q₀ m) Γ₀) :
    Counted.runC m f (a + b) c = Counted.runC m f b (Counted.runC m f a c) := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (Counted.lift m f c)

end Generic

/-! ## 3. `m*(N+1)` 步后的完整构型（不只是状态） -/

/-- **完整末构型**：带计数机走 `m*(N+1)` 步 ⇒ `(reject, ⟨m⟩)`，带面照旧推进 `m*N` 格。 -/
theorem scan_reject_config (k m : ℕ) (hm : 0 < m)
    (l : List Γ) (a : Γ) (r : List Γ)
    (hlen : m * N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    Counted.runC m (scanTableV3 k m).step (m * (N k + 1))
        (Counted.inj m (⟨scanQ k m 0, l, a, r⟩ : Cfg (Q k m) Γ) ⟨0, Nat.succ_pos m⟩)
      = Counted.inj m
          (⟨Sum.inr 0, ((a :: r).take (m * N k)).reverse ++ l,
            ((a :: r).drop (m * N k)).headD none,
            ((a :: r).drop (m * N k)).tail⟩ : Cfg (Q k m) Γ)
          ⟨m, Nat.lt_succ_self m⟩ := by
  rw [Counted.runC_inj, Counted.baseRun_eq_run]
  rw [← startSt_eq_scanQ k m hm]
  rw [scanTable_reject_full k m (by omega) l a r hlen hgood]
  congr 1
  apply Fin.ext
  show min (0 + m * (N k + 1)) m = m
  exact Nat.min_eq_right (by
    have := Nat.le_mul_of_pos_right m (Nat.succ_pos (N k))
    simpa using this)

/-- 基机 `m*(N+1)` 步后真停（`TM.halted` 成立）。 -/
theorem scan_reject_halted (k m : ℕ) (hm : 0 < m)
    (l : List Γ) (a : Γ) (r : List Γ)
    (hlen : m * N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (scanTableV3 k m).halted
      ((scanTableV3 k m).run (m * (N k + 1)) ⟨scanQ k m 0, l, a, r⟩) := by
  rw [← startSt_eq_scanQ k m hm, scanTable_reject_full k m (by omega) l a r hlen hgood]
  exact Or.inr rfl

/-! ## 4. 带计数末态：整体不动点（+1 步也不变） -/

/-- 表机「reject 到底」判定：计数封顶 `⟨m⟩` 且基状态 `Sum.inr 0`。 -/
def CountedReject (k m : ℕ) (c : Cfg (Counted.CSt (Q k m) m) Γ) : Prop :=
  c.state = (Sum.inr 0, ⟨m, Nat.lt_succ_self m⟩)

/-- 末态是 `CountedReject`（也是 `TM.halted` 的带计数版本）。 -/
theorem scan_reject_counted (k m : ℕ) (hm : 0 < m)
    (l : List Γ) (a : Γ) (r : List Γ)
    (hlen : m * N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    CountedReject k m
      (Counted.runC m (scanTableV3 k m).step (m * (N k + 1))
        (Counted.inj m (⟨scanQ k m 0, l, a, r⟩ : Cfg (Q k m) Γ) ⟨0, Nat.succ_pos m⟩)) := by
  unfold CountedReject
  rw [scan_reject_config k m hm l a r hlen hgood]
  rfl

/-- **真停机（带计数）**：`m*(N+1)` 步后是 `lift` 不动点，再跑任意 `n` 步同构型。
所以「`m*(N+1)+1` 步」与「`m*(N+1)` 步」**完全相同**——不需要终结相位。 -/
theorem scan_reject_step_stable (k m : ℕ) (hm : 0 < m)
    (l : List Γ) (a : Γ) (r : List Γ)
    (hlen : m * N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) (n : ℕ) :
    Counted.runC m (scanTableV3 k m).step (m * (N k + 1) + n)
        (Counted.inj m (⟨scanQ k m 0, l, a, r⟩ : Cfg (Q k m) Γ) ⟨0, Nat.succ_pos m⟩)
      = Counted.runC m (scanTableV3 k m).step (m * (N k + 1))
        (Counted.inj m (⟨scanQ k m 0, l, a, r⟩ : Cfg (Q k m) Γ) ⟨0, Nat.succ_pos m⟩) := by
  rw [runC_add, scan_reject_config k m hm l a r hlen hgood]
  exact runC_fixed m (scanTableV3 k m).step _
    (lift_fixed m (scanTableV3 k m).step _ (step_reject k m _ _ _)) n

/-- `m*(N+1)+1` 步这一特例：与 `m*(N+1)` 步逐字相同。 -/
theorem scan_reject_plus_one (k m : ℕ) (hm : 0 < m)
    (l : List Γ) (a : Γ) (r : List Γ)
    (hlen : m * N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    Counted.runC m (scanTableV3 k m).step (m * (N k + 1) + 1)
        (Counted.inj m (⟨scanQ k m 0, l, a, r⟩ : Cfg (Q k m) Γ) ⟨0, Nat.succ_pos m⟩)
      = Counted.runC m (scanTableV3 k m).step (m * (N k + 1))
        (Counted.inj m (⟨scanQ k m 0, l, a, r⟩ : Cfg (Q k m) Γ) ⟨0, Nat.succ_pos m⟩) :=
  scan_reject_step_stable k m hm l a r hlen hgood 1

end ScanHalt
end PvsNP

/-! ## 公理体检 -/

#print axioms PvsNP.ScanHalt.halted_reject
#print axioms PvsNP.ScanHalt.lift_fixed
#print axioms PvsNP.ScanHalt.runC_fixed
#print axioms PvsNP.ScanHalt.scan_reject_config
#print axioms PvsNP.ScanHalt.scan_reject_halted
#print axioms PvsNP.ScanHalt.scan_reject_counted
#print axioms PvsNP.ScanHalt.scan_reject_step_stable
