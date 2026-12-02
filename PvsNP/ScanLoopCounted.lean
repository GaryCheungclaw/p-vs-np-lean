import PvsNP.ScanLoopDone
import PvsNP.RoundFullMissA

/-!
# L7bt · 把轮次计数并进状态：`round_step` 不再恒等

交接卡：`CARD_L7bt_计数进状态.md`。上一线（`bc53770`）诚实结论：
`IsRoundExit` 不含计数、且含 `haltS`（`haltS` 是 `step` 的不动点），
所以「出口再跑一轮」是**恒等映射**——真但退化。

本文件把计数器**并进状态**：`CSt Q m = Q × Fin (m+1)`（有限上界 `m`，不用 `ℕ`）。
`runC` 每走一步就把计数 `+1`（封顶 `m`）。于是：

* `lift_ne_self` / `round_step_counted_ne`：计数未满时，一步**真的改变状态**
  （证明 `step (c,i) ≠ (c,i)`）——这是本卡存在的理由；
* `roundFull_miss_q_counted` / `_a_counted`：上一线两条出口定理**原封不动**注入计数
  （不重证整段）；
* `scanLoopDone_counted`：`m` 轮后计数归 `m` 且 reject。

判据：零 `sorry` / `admit` / 新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ScanLoopCounted

/-! ## 0. 通用「计数包装」：任意单步机 → 带计数单步机 -/

namespace Counted

variable {Q Γ : Type}

/-- 带计数状态：基状态 × 计数（上界 `m`，即 `Fin (m+1)`）。状态有限。 -/
abbrev CSt (Q : Type) (m : ℕ) : Type := Q × Fin (m + 1)

/-- 计数封顶加法：`min (i+n) m`。 -/
def cap (m : ℕ) (i : Fin (m + 1)) (n : ℕ) : Fin (m + 1) :=
  ⟨min ((i : ℕ) + n) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

@[simp] theorem cap_zero (m : ℕ) (i : Fin (m + 1)) : cap m i 0 = i := by
  apply Fin.ext
  show min ((i : ℕ) + 0) m = (i : ℕ)
  rw [Nat.add_zero, Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]

/-- 封顶加法可组合。 -/
theorem cap_add (m : ℕ) (i : Fin (m + 1)) (a b : ℕ) :
    cap m (cap m i a) b = cap m i (a + b) := by
  apply Fin.ext
  simp only [cap, Fin.val_mk]
  by_cases h : (i : ℕ) + a ≤ m
  · rw [Nat.min_eq_left h]
    congr 1
    omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- 计数满 `m`。 -/
theorem cap_m (m : ℕ) (i : Fin (m + 1)) : cap m i m = ⟨m, Nat.lt_succ_self m⟩ := by
  apply Fin.ext
  simp only [cap, Fin.val_mk]
  exact Nat.min_eq_right (Nat.le_add_left m (i : ℕ))

/-- 把基配置插进带计数配置（状态换成 `(state, i)`，带面一字不动）。 -/
def inj (m : ℕ) (c : Cfg Q Γ) (i : Fin (m + 1)) : Cfg (CSt Q m) Γ :=
  ⟨(c.state, i), c.left, c.head, c.right⟩

/-- 带计数单步：基单步 + 计数 `+1`（封顶）。**基机停机也照加**——计数不依赖停机。 -/
def lift (m : ℕ) (f : Cfg Q Γ → Cfg Q Γ) (c : Cfg (CSt Q m) Γ) : Cfg (CSt Q m) Γ :=
  let s := f ⟨c.state.1, c.left, c.head, c.right⟩
  ⟨(s.state, cap m c.state.2 1), s.left, s.head, s.right⟩

theorem lift_inj (m : ℕ) (f : Cfg Q Γ → Cfg Q Γ) (c : Cfg Q Γ) (i : Fin (m + 1)) :
    lift m f (inj m c i) = inj m (f c) (cap m i 1) := by
  simp [lift, inj]

/-- 基机 `n` 步（与 `TM.run` 同一递归式，`TM` 版只是它取 `step`）。 -/
def baseRun (f : Cfg Q Γ → Cfg Q Γ) : ℕ → Cfg Q Γ → Cfg Q Γ
  | 0, c => c
  | n + 1, c => baseRun f n (f c)

/-- 带计数跑 `n` 步。 -/
def runC (m : ℕ) (f : Cfg Q Γ → Cfg Q Γ) : ℕ → Cfg (CSt Q m) Γ → Cfg (CSt Q m) Γ
  | 0, c => c
  | n + 1, c => runC m f n (lift m f c)

theorem baseRun_eq_run (M : TM Q Γ) [DecidableEq Q] (n : ℕ) (c : Cfg Q Γ) :
    baseRun M.step n c = M.run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (M.step c)

/-- **计数注入引理**：带计数机跑 `n` 步 = 基机跑 `n` 步 + 计数 `+n`（封顶）。 -/
theorem runC_inj (m : ℕ) (f : Cfg Q Γ → Cfg Q Γ) (n : ℕ) (c : Cfg Q Γ) (i : Fin (m + 1)) :
    runC m f n (inj m c i) = inj m (baseRun f n c) (cap m i n) := by
  induction n generalizing c i with
  | zero => simp [runC, baseRun, cap_zero]
  | succ n ih =>
      rw [show runC m f (n + 1) (inj m c i) = runC m f n (lift m f (inj m c i)) from rfl,
        lift_inj, ih, cap_add]
      have hb : baseRun f (n + 1) c = baseRun f n (f c) := rfl
      have hc : cap m i (1 + n) = cap m i (n + 1) := by
        apply Fin.ext
        simp only [cap, Fin.val_mk]
        omega
      rw [hb, hc]

/-- **非恒等**：计数未满（`i < m`）时，一步把 `(c,i)` 变成 `(c,i+1)`，不是自己。
这条即使基机停机（基步恒等）也成立——状态确实变了。 -/
theorem lift_ne_self (m : ℕ) (f : Cfg Q Γ → Cfg Q Γ) (c : Cfg Q Γ) (i : Fin (m + 1))
    (hi : (i : ℕ) < m) :
    lift m f (inj m c i) ≠ inj m c i := by
  intro h
  have h2 : cap m i 1 = i := by
    simpa [lift, inj] using congrArg (fun x : Cfg (CSt Q m) Γ => x.state.2) h
  have hv : ((cap m i 1 : Fin (m + 1)) : ℕ) = (i : ℕ) := congrArg Fin.val h2
  simp only [cap, Fin.val_mk] at hv
  rw [Nat.min_eq_left (by omega)] at hv
  omega

end Counted

/-! ## 1. 归一机出口带计数（直接注入上一线定理） -/

namespace Rewind

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.ScanMatchV3 PvsNP.SeqTM
open PvsNP.RewindNormalize PvsNP.RoundFull

/-- 第一块不符：归一机出口（`k+1` 步）带计数。基定理 `roundFull_miss_q` 原封不动。 -/
theorem roundFull_miss_q_counted (m k q q' a : ℕ) (hq : q < 2 ^ k) (hq' : q' < 2 ^ k)
    (ha : a < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : q' ≠ q)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k q' a).tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) (hk : 1 ≤ k) :
    Counted.runC m rewindNormTM.step (k + 1)
        (Counted.inj m (enterNorm ((roundTM k q a hkey).run (wN k + 1 + (k + 2))
          (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))))
          ⟨0, Nat.succ_pos m⟩)
      = Counted.inj m
          ⟨haltS, [], some V3Sym.sep,
            (MatchScanTM.bitsHi k a).tail.reverse
              ++ (MatchScanTM.headOpt (MatchScanTM.bitsHi k a)
                  :: (some V3Sym.sep :: ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep])))⟩
          (Counted.cap m ⟨0, Nat.succ_pos m⟩ (k + 1)) := by
  rw [Counted.runC_inj, Counted.baseRun_eq_run,
    roundFull_miss_q k q q' a hq hq' ha hkey hne l a0 r hlen hgood hleft hhead hright hk]

/-- 第二块不符：归一机出口（`2` 步）带计数。基定理 `roundFull_miss_a` 原封不动。 -/
theorem roundFull_miss_a_counted (m k q a a' : ℕ) (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : a' ≠ a)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k q a').tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) :
    Counted.runC m rewindNormTM.step 2
        (Counted.inj m (enterNorm ((roundTM k q a hkey).run (wN k + 1 + (2 * k + 3))
          (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))))
          ⟨0, Nat.succ_pos m⟩)
      = Counted.inj m
          ⟨haltS, none :: [], some V3Sym.sep,
            (bits k a').map MatchScanTM.bitSym
              ++ (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep]))⟩
          (Counted.cap m ⟨0, Nat.succ_pos m⟩ 2) := by
  rw [Counted.runC_inj, Counted.baseRun_eq_run,
    roundFull_miss_a k q a a' hq ha ha' hkey hne l a0 r hlen hgood hleft hhead hright]

/-! ## 2. 第 3 条：`round_step_counted` 非恒等 -/

/-- **`round_step_counted`**：出口态 `c`、计数 `i < m` 时，再走一步**改变状态**（非恒等）。
证明靠计数器：`(c,i) ↦ (c,i+1)`，`i ≠ i+1`。基机停机也照变。 -/
theorem round_step_counted_ne (m : ℕ) (c : Cfg NSt RG) (_h : IsRoundExit c)
    (i : Fin (m + 1)) (hi : (i : ℕ) < m) :
    Counted.lift m rewindNormTM.step (Counted.inj m c i) ≠ Counted.inj m c i :=
  Counted.lift_ne_self m rewindNormTM.step c i hi

/-- 计数步之后基状态仍 `IsRoundExit`（一步 / `n` 步都给）。 -/
theorem round_step_counted_exit (m : ℕ) (c : Cfg NSt RG) (h : IsRoundExit c)
    (i : Fin (m + 1)) (n : ℕ) :
    IsRoundExit (rewindNormTM.run n c) ∧
      Counted.runC m rewindNormTM.step n (Counted.inj m c i)
        = Counted.inj m (rewindNormTM.run n c) (Counted.cap m i n) :=
  ⟨ScanLoopDone.round_step_n c h n, by
    rw [Counted.runC_inj, Counted.baseRun_eq_run]⟩

end Rewind

/-! ## 3. 第 4 条：`m` 轮后计数归 `m` 且 reject -/

namespace Table

open PvsNP.ScanTableV3 PvsNP.ScanMatchV3

/-- **`scanLoopDone_counted`**：表机 `m*(N+1)` 步全不符 ⇒ 状态 `(reject, m)`——
计数**归满 `m`** 且仍是 `reject`。基定理 `scanLoopDone` 原封不动注入。 -/
theorem scanLoopDone_counted (k m : ℕ) (hm : 0 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * ScanTableV3.N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (Counted.runC m (ScanTableV3.scanTableV3 k m).step (m * (ScanTableV3.N k + 1))
        (Counted.inj m ⟨ScanTableV3.scanQ k m 0, l, a, r⟩ ⟨0, Nat.succ_pos m⟩)).state
      = (Sum.inr 0, ⟨m, Nat.lt_succ_self m⟩) := by
  have h := ScanLoopDone.scanLoopDone k m hm l a r hlen hgood
  unfold ScanLoopDone.TableReject at h
  rw [Counted.runC_inj, Counted.baseRun_eq_run]
  simp only [Counted.inj]
  rw [h]
  have hle : m ≤ 0 + m * (ScanTableV3.N k + 1) := by
    have := Nat.le_mul_of_pos_right m (Nat.succ_pos (ScanTableV3.N k))
    simpa using this
  refine Prod.ext rfl (Fin.ext ?_)
  show min (0 + m * (ScanTableV3.N k + 1)) m = m
  exact Nat.min_eq_right hle

end Table

end ScanLoopCounted
end PvsNP

/-! ## 公理体检 -/

#print axioms PvsNP.ScanLoopCounted.Counted.lift_ne_self
#print axioms PvsNP.ScanLoopCounted.Counted.runC_inj
#print axioms PvsNP.ScanLoopCounted.Rewind.round_step_counted_ne
#print axioms PvsNP.ScanLoopCounted.Rewind.roundFull_miss_q_counted
#print axioms PvsNP.ScanLoopCounted.Table.scanLoopDone_counted
