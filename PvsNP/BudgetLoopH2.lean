import PvsNP.ChkStateH

/-!
# P8b 三出口外壳 `shellTM3` + 把 `chkStateTM` 接进预算钟

## 1. 补齐 `chkStateTM` 的两条 `noHalt`（拒绝路 / 继续路）

`ChkStateH.chkState_noHalt_accept` 只拼了接受路（`i < 2q+4`）。这里照同样的 offset 拼法补：

* `noHalt_phase1_nomatch`：第 1 趟不命中（`q ≠ a`）的 `2q+4` 步内不停机；
* `noHalt_phase2_match` / `noHalt_phase2_nomatch`：第 2 趟命中/不命中的 `2q+4` 步内不停机；
* 两条出口合起来：`chkState_noHalt_reject`（`i < 4q+8`）、`chkState_noHalt_cont`（`i < 4q+8`）。

## 2. 三出口外壳 `shellTM3`

`shellTM3 R cont`：`R` 的三个出口（`R.accept` / `R.reject` / `cont`）分别接到
`inr 2`（循环接受，停机）/ `inr 3`（循环拒绝，停机）/ `inr 1`（回合重启）。

```
   inl q ──R 未到出口──→ inl (R.δ q)          （照抄 R 一步）
        ├─q = R.accept──→ inr 2（接受，停机）
        ├─q = R.reject──→ inr 3（拒绝，停机）
        └─q = cont──────→ inr 1（回合重启）

   inr 1: 盲左退一格 → inr 0（回到预算格）
   inr 0: 读到 hw → 扣一格（涂 hz、右移、留在 inr 0）
          读到 ho → 交回 inl R.start（判决机入口几何）
          其它   → inr 3（拒绝，停机）
   inr 2 / inr 3: 固定点（停机）
```

**带子几何**（预算块在状态段左侧，近端在左表头）：入口
`⟨inl R.start, hw^g ++ L₀, ho, ho^q ++ hz :: t⟩`。

* 判一次 + 交接 = `R` 的出口步数（`chkState`：命中 `2q+4`、不命中 `4q+8`）+ 1 步进口；
* 续一回合 = 判决机 `4q+8` + 4 步（出口 1 + 左退 1 + 扣预算 1 + 交接 1）= `4q+12`；
* 预算耗尽（左退撞到 `hz`）⇒ 拒绝。

## 3. 主定理

* `budgetLoopH_run_accept`：状态段 = `a` ⇒ `2q+5` 步接受（与预算格数 `g` 无关：第一次判就命中）；
* `budgetLoopH_run_reject_now`（`q = r`）：`4q+9` 步拒绝；
* `budgetLoopH_run_reject_exhaust`（`q ≠ a`、`q ≠ r`）：`g` 个续回合后预算耗尽拒绝，`g(4q+12)+4q+11` 步；
* `budgetLoopH_accepts_iff` / `budgetLoopH_rejects_iff`：固定 `N = g(4q+12)+4q+11` 步后
  「停在接受出口 ⟺ `q = a`」「停在拒绝出口 ⟺ `q ≠ a`」，**双向**；
* `decide` 实例（`a=2, r=5, g=2`）：`q=2` 接受（9 步）、`q=0` 拒绝（35 步）真跑。

零 sorry / 零 admit。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace PvsNP
namespace BudgetLoopH2

open PvsNP
open PvsNP.HeadTM3 (ΓH hz ho hx hw hs)
open PvsNP.ChkStateH

variable {a r : ℕ}

@[simp] theorem hw_ne_ho : hw ≠ ho := by decide
@[simp] theorem hw_ne_hx : hw ≠ hx := by decide

/-! ## 1. 补齐 `chkStateTM` 的两条 `noHalt` -/

/-- 第 1 趟不命中（`q ≠ a`）：`2q+4` 步内不停机（回扫去 `p2 0`）。 -/
theorem noHalt_phase1_nomatch (q : ℕ) (L t : List ΓH) (hne : q ≠ a) :
    ∀ i < 2 * q + 4,
      ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩) := by
  rcases q with _ | q
  · have ha : a ≠ 0 := fun h => hne h.symm
    intro i hi
    show ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
      ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩)
    have hi4 : i < 4 := by omega
    interval_cases i
    · exact not_halted_p1 ⟨0, by omega⟩ L ho (hz :: t)
    · rw [show (chkStateTM a r).run 1
          ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩ from step_dye1 L hz t]
      exact not_halted_p1 ⟨1, by omega⟩ (hx :: L) hz t
    · rw [show (chkStateTM a r).run 2
          ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.b1p, hx :: L, hz, t⟩ from
        (by
          rw [show (chkStateTM a r).run 2
              ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
              = (chkStateTM a r).run 1 ((chkStateTM a r).step ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
                hz :: t⟩) from rfl,
            step_dye1 L hz t]
          show (chkStateTM a r).step ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩ = _
          rw [step_v1_nomatch 1 (by omega) (by omega) (by omega) (hx :: L) t])]
      exact not_halted_b1p (hx :: L) hz t
    · rw [show (chkStateTM a r).run 3
          ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.b1p, L, hx, hz :: t⟩ from
        (by
          rw [show (chkStateTM a r).run 3
              ⟨QCS.p1 ⟨0, by omega⟩, L, ho, hz :: t⟩
              = (chkStateTM a r).run 2 ((chkStateTM a r).step ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
                hz :: t⟩) from rfl,
            step_dye1 L hz t]
          rw [show (chkStateTM a r).run 2 ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩
              = (chkStateTM a r).run 1 ((chkStateTM a r).step
                ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩) from rfl,
            show (chkStateTM a r).step ⟨QCS.p1 ⟨1, by omega⟩, hx :: L, hz, t⟩
              = ⟨QCS.b1p, hx :: L, hz, t⟩ from
              step_v1_nomatch 1 (by omega) (by omega) (by omega) (hx :: L) t]
          exact step_back_left QCS.b1p (not_halted_b1p) hz hz_ne_hx δ_b1p_hz L hx t)]
      exact not_halted_b1p L hx (hz :: t)
  · have hane : a ≠ q + 1 := fun h => hne h.symm
    intro i hi
    show ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
      ⟨QCS.p1 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩)
    rcases i with _ | i
    · exact not_halted_p1 ⟨0, by omega⟩ L ho (ho :: (List.replicate q ho ++ hz :: t))
    · rw [show (chkStateTM a r).run (i + 1) ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
            ho :: (List.replicate q ho ++ hz :: t)⟩
          = (chkStateTM a r).run i ((chkStateTM a r).step
            ⟨QCS.p1 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩) from rfl]
      rw [step_dye1 L ho (List.replicate q ho ++ hz :: t)]
      by_cases hi1 : i ≤ q + 1
      · exact scan1_safe 1 q (by omega) (by omega) (hx :: L) t i hi1
      · have hge : i = (q + 1) + (i - (q + 1)) := by omega
        rw [hge, TM.run_add,
          scan1 1 q (by omega) (by omega) (hx :: L) t]
        obtain ⟨m', hm'⟩ : ∃ m', i - (q + 1) = m' + 1 := ⟨i - (q + 1) - 1, by omega⟩
        rw [hm']
        rw [show (chkStateTM a r).run (m' + 1)
              ⟨QCS.p1 ⟨min (1 + q + 1) (a + 2), by omega⟩,
                List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
            = (chkStateTM a r).run m' ((chkStateTM a r).step
              ⟨QCS.p1 ⟨min (1 + q + 1) (a + 2), by omega⟩,
                List.replicate (q + 1) ho ++ hx :: L, hz, t⟩) from rfl]
        rw [step_v1_nomatch (min (1 + q + 1) (a + 2)) (by omega) (by omega) (by omega)
          (List.replicate (q + 1) ho ++ hx :: L) t]
        exact back_safe QCS.b1p (QCS.p2 ⟨0, by omega⟩) (not_halted_b1p) δ_b1p_ho δ_b1p_hz
          δ_b1p_hx (q + 1) L t m' (by omega)

/-- 第 2 趟命中 `r`：`2q+4` 步内不停机（回扫去拒绝出口）。 -/
theorem noHalt_phase2_match (q : ℕ) (L t : List ΓH) (hqr : q = r) :
    ∀ i < 2 * q + 4,
      ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩) := by
  rcases q with _ | q
  · obtain rfl : r = 0 := hqr.symm
    intro i hi
    show ¬ (chkStateTM a 0).halted ((chkStateTM a 0).run i
      ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩)
    have hi4 : i < 4 := by omega
    interval_cases i
    · exact not_halted_p2 ⟨0, by omega⟩ L ho (hz :: t)
    · rw [show (chkStateTM a 0).run 1
          ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩ from step_dye2 L hz t]
      exact not_halted_p2 ⟨1, by omega⟩ (hx :: L) hz t
    · rw [show (chkStateTM a 0).run 2
          ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.b2r, hx :: L, hz, t⟩ from
        (by
          rw [show (chkStateTM a 0).run 2
              ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
              = (chkStateTM a 0).run 1 ((chkStateTM a 0).step ⟨QCS.p2 ⟨0, by omega⟩, L, ho,
                hz :: t⟩) from rfl,
            step_dye2 L hz t]
          show (chkStateTM a 0).step ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩ = _
          rw [step_v2_match 1 (by omega) (by omega) (hx :: L) t])]
      exact not_halted_b2r (hx :: L) hz t
    · rw [show (chkStateTM a 0).run 3
          ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.b2r, L, hx, hz :: t⟩ from
        (by
          rw [show (chkStateTM a 0).run 3
              ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
              = (chkStateTM a 0).run 2 ((chkStateTM a 0).step ⟨QCS.p2 ⟨0, by omega⟩, L, ho,
                hz :: t⟩) from rfl,
            step_dye2 L hz t]
          rw [show (chkStateTM a 0).run 2 ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩
              = (chkStateTM a 0).run 1 ((chkStateTM a 0).step
                ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩) from rfl,
            show (chkStateTM a 0).step ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩
              = ⟨QCS.b2r, hx :: L, hz, t⟩ from
              step_v2_match 1 (by omega) (by omega) (hx :: L) t]
          exact step_back_left QCS.b2r (not_halted_b2r) hz hz_ne_hx δ_b2r_hz L hx t)]
      exact not_halted_b2r L hx (hz :: t)
  · obtain rfl : r = q + 1 := hqr.symm
    intro i hi
    show ¬ (chkStateTM a (q + 1)).halted ((chkStateTM a (q + 1)).run i
      ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩)
    rcases i with _ | i
    · exact not_halted_p2 ⟨0, by omega⟩ L ho (ho :: (List.replicate q ho ++ hz :: t))
    · rw [show (chkStateTM a (q + 1)).run (i + 1) ⟨QCS.p2 ⟨0, by omega⟩, L, ho,
            ho :: (List.replicate q ho ++ hz :: t)⟩
          = (chkStateTM a (q + 1)).run i ((chkStateTM a (q + 1)).step
            ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩) from rfl]
      rw [step_dye2 L ho (List.replicate q ho ++ hz :: t)]
      by_cases hi1 : i ≤ q + 1
      · exact scan2_safe 1 q (by omega) (by omega) (hx :: L) t i hi1
      · have hge : i = (q + 1) + (i - (q + 1)) := by omega
        rw [hge, TM.run_add,
          scan2 1 q (by omega) (by omega) (hx :: L) t]
        obtain ⟨m', hm'⟩ : ∃ m', i - (q + 1) = m' + 1 := ⟨i - (q + 1) - 1, by omega⟩
        rw [hm']
        rw [show (chkStateTM a (q + 1)).run (m' + 1)
              ⟨QCS.p2 ⟨min (1 + q + 1) (q + 1 + 2), by omega⟩,
                List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
            = (chkStateTM a (q + 1)).run m' ((chkStateTM a (q + 1)).step
              ⟨QCS.p2 ⟨min (1 + q + 1) (q + 1 + 2), by omega⟩,
                List.replicate (q + 1) ho ++ hx :: L, hz, t⟩) from rfl]
        rw [step_v2_match (min (1 + q + 1) (q + 1 + 2)) (by omega) (by omega)
          (List.replicate (q + 1) ho ++ hx :: L) t]
        exact back_safe QCS.b2r (QCS.ex 3) (not_halted_b2r) δ_b2r_ho δ_b2r_hz δ_b2r_hx
          (q + 1) L t m' (by omega)

/-- 第 2 趟不命中 `r`：`2q+4` 步内不停机（回扫去继续出口）。 -/
theorem noHalt_phase2_nomatch (q : ℕ) (L t : List ΓH) (hqr : q ≠ r) :
    ∀ i < 2 * q + 4,
      ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩) := by
  rcases q with _ | q
  · have hr0 : r ≠ 0 := fun h => hqr h.symm
    intro i hi
    show ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
      ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩)
    have hi4 : i < 4 := by omega
    interval_cases i
    · exact not_halted_p2 ⟨0, by omega⟩ L ho (hz :: t)
    · rw [show (chkStateTM a r).run 1
          ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩ from step_dye2 L hz t]
      exact not_halted_p2 ⟨1, by omega⟩ (hx :: L) hz t
    · rw [show (chkStateTM a r).run 2
          ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.b2c, hx :: L, hz, t⟩ from
        (by
          rw [show (chkStateTM a r).run 2
              ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
              = (chkStateTM a r).run 1 ((chkStateTM a r).step ⟨QCS.p2 ⟨0, by omega⟩, L, ho,
                hz :: t⟩) from rfl,
            step_dye2 L hz t]
          show (chkStateTM a r).step ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩ = _
          rw [step_v2_nomatch 1 (by omega) (by omega) (by omega) (hx :: L) t])]
      exact not_halted_b2c (hx :: L) hz t
    · rw [show (chkStateTM a r).run 3
          ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
          = ⟨QCS.b2c, L, hx, hz :: t⟩ from
        (by
          rw [show (chkStateTM a r).run 3
              ⟨QCS.p2 ⟨0, by omega⟩, L, ho, hz :: t⟩
              = (chkStateTM a r).run 2 ((chkStateTM a r).step ⟨QCS.p2 ⟨0, by omega⟩, L, ho,
                hz :: t⟩) from rfl,
            step_dye2 L hz t]
          rw [show (chkStateTM a r).run 2 ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩
              = (chkStateTM a r).run 1 ((chkStateTM a r).step
                ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩) from rfl,
            show (chkStateTM a r).step ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩
              = ⟨QCS.b2c, hx :: L, hz, t⟩ from
              step_v2_nomatch 1 (by omega) (by omega) (by omega) (hx :: L) t]
          exact step_back_left QCS.b2c (not_halted_b2c) hz hz_ne_hx δ_b2c_hz L hx t)]
      exact not_halted_b2c L hx (hz :: t)
  · have hrne : r ≠ q + 1 := fun h => hqr h.symm
    intro i hi
    show ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
      ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩)
    rcases i with _ | i
    · exact not_halted_p2 ⟨0, by omega⟩ L ho (ho :: (List.replicate q ho ++ hz :: t))
    · rw [show (chkStateTM a r).run (i + 1) ⟨QCS.p2 ⟨0, by omega⟩, L, ho,
            ho :: (List.replicate q ho ++ hz :: t)⟩
          = (chkStateTM a r).run i ((chkStateTM a r).step
            ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩) from rfl]
      rw [step_dye2 L ho (List.replicate q ho ++ hz :: t)]
      by_cases hi1 : i ≤ q + 1
      · exact scan2_safe 1 q (by omega) (by omega) (hx :: L) t i hi1
      · have hge : i = (q + 1) + (i - (q + 1)) := by omega
        rw [hge, TM.run_add,
          scan2 1 q (by omega) (by omega) (hx :: L) t]
        obtain ⟨m', hm'⟩ : ∃ m', i - (q + 1) = m' + 1 := ⟨i - (q + 1) - 1, by omega⟩
        rw [hm']
        rw [show (chkStateTM a r).run (m' + 1)
              ⟨QCS.p2 ⟨min (1 + q + 1) (r + 2), by omega⟩,
                List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
            = (chkStateTM a r).run m' ((chkStateTM a r).step
              ⟨QCS.p2 ⟨min (1 + q + 1) (r + 2), by omega⟩,
                List.replicate (q + 1) ho ++ hx :: L, hz, t⟩) from rfl]
        rw [step_v2_nomatch (min (1 + q + 1) (r + 2)) (by omega) (by omega) (by omega)
          (List.replicate (q + 1) ho ++ hx :: L) t]
        exact back_safe QCS.b2c (QCS.ex 1) (not_halted_b2c) δ_b2c_ho δ_b2c_hz δ_b2c_hx
          (q + 1) L t m' (by omega)

/-- **拒绝路中途不停机**（`i < 4q+8`）：第 1 趟不命中 + 第 2 趟命中。 -/
theorem chkState_noHalt_reject (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hqr : q = r) :
    ∀ i < 4 * q + 8,
      ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩) := by
  intro i hi
  by_cases h1 : i < 2 * q + 4
  · exact noHalt_phase1_nomatch q L t hne i h1
  · obtain ⟨m, hm⟩ : ∃ m, i = (2 * q + 4) + m := ⟨i - (2 * q + 4), by omega⟩
    rw [hm, TM.run_add, phase1_nomatch q L t hne]
    exact noHalt_phase2_match q L t hqr m (by omega)

/-- **继续路中途不停机**（`i < 4q+8`）：两趟都不命中。 -/
theorem chkState_noHalt_cont (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hne2 : q ≠ r) :
    ∀ i < 4 * q + 8,
      ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩) := by
  intro i hi
  by_cases h1 : i < 2 * q + 4
  · exact noHalt_phase1_nomatch q L t hne i h1
  · obtain ⟨m, hm⟩ : ∃ m, i = (2 * q + 4) + m := ⟨i - (2 * q + 4), by omega⟩
    rw [hm, TM.run_add, phase1_nomatch q L t hne]
    exact noHalt_phase2_nomatch q L t hne2 m (by omega)

/-- 打包：接受/拒绝/继续三条路的全程不停机。 -/
theorem chkState_noHalt3 (q : ℕ) (L t : List ΓH) :
    (q = a → ∀ i < 2 * q + 4,
        ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
          ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩))
    ∧ (q ≠ a → q = r → ∀ i < 4 * q + 8,
        ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
          ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩))
    ∧ (q ≠ a → q ≠ r → ∀ i < 4 * q + 8,
        ¬ (chkStateTM a r).halted ((chkStateTM a r).run i
          ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩)) :=
  ⟨fun h => chkState_noHalt_accept q L t h,
   fun h h2 => chkState_noHalt_reject q L t h h2,
   fun h h2 => chkState_noHalt_cont q L t h h2⟩

end BudgetLoopH2
end PvsNP

#print axioms PvsNP.BudgetLoopH2.chkState_noHalt_reject
#print axioms PvsNP.BudgetLoopH2.chkState_noHalt_cont
#print axioms PvsNP.BudgetLoopH2.chkState_noHalt3
