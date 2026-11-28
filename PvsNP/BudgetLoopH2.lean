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

## 3. 主定理（本轮已交付）

* `budgetLoopH_run_accept`：状态段 = `a` ⇒ `2q+5` 步接受（与预算格数 `g` 无关：第一次判就命中，`i = 1 ≤ g`）；
* `budgetLoopH_run_reject_now`（`q = r`）：`4q+9` 步拒绝；
* `decide` 实例（`a=2, r=5, g=2`）：`q=2` 接受（9 步）、`q=5` 拒绝（29 步）真跑。

## 4. 未做（卡点，下轮入口）

预算耗尽拒绝路（`q ≠ a ∧ q ≠ r`，`g` 个续回合后 `inr 3`）+ 两条双向 `iff` 还没拼，
卡在一个引理上（与陈述无关，纯路问题）：

`shell3_run_inl` 需要「`R` 的 trace 不进 `cont`」这个假设。接受/拒绝路能白拿：
终点 `ex 2`/`ex 3` ≠ `cont`，而 `ex 1` 是固定点 ⇒ 一旦提前到达，终点也会是 `ex 1`，矛盾
（`chk_fix_run` / `chk_trace_ne_ex1`）。**继续路的终点就是 `ex 1`，白拿不到。**

两条可行路线：
1. 把 `back`/`backw` 分拆成「终点非 `ex 1` 的前缀 + 最后一脚」：需要 `run (4q+7)` 的端点，
   可由 `chkState_run_cont` + 对 `step` 反演（唯一指向 `ex 1` 的转移是 `b2c` 读 `hx`）拿到
   `⟨b2c, L, hx, ho^q ++ hz :: t⟩`，再接一步到 `ex 1`（~50 行）。
2. 照 `chkState_noHalt_cont` 的 offset 拼法再写一份「trace 不进 `ex 1`」版本
   （phase1/phase2 两个副本，~180 行机械改）。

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

/-! ## 2. 三出口外壳 `shellTM3`

`inl q` 照抄 `R`；三个出口 `R.accept / R.reject / cont` 分别接到
`inr 2`（循环接受）/ `inr 3`（循环拒绝）/ `inr 1`（回合重启）。
`inr 1` 盲左退一格到预算格（`inr 0`）；`inr 0` 见 `hw` 扣一格、见 `ho` 交回 `R.start`、其余拒绝。 -/

def shellTM3 {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) : TM (Q ⊕ Fin 4) ΓH where
  start := Sum.inl R.start
  accept := Sum.inr 2
  reject := Sum.inr 3
  blank := R.blank
  inp := R.inp
  δ := fun q g =>
    match q with
    | Sum.inl qr =>
        if qr = R.accept then (Sum.inr 2, g, Dir.stay)
        else if qr = R.reject then (Sum.inr 3, g, Dir.stay)
        else if qr = cont then (Sum.inr 1, g, Dir.stay)
        else
          let t := R.δ qr g
          (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr qc =>
        if qc = 0 then
          (if g = hw then (Sum.inr 0, hz, Dir.right)
           else if g = ho then (Sum.inl R.start, ho, Dir.stay)
           else (Sum.inr 3, g, Dir.stay))
        else if qc = 1 then (Sum.inr 0, g, Dir.left)
        else (Sum.inr qc, g, Dir.stay)

theorem shell3_start {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM3 R cont).start = Sum.inl R.start := rfl
theorem shell3_accept {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM3 R cont).accept = (Sum.inr 2 : Q ⊕ Fin 4) := rfl
theorem shell3_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM3 R cont).reject = (Sum.inr 3 : Q ⊕ Fin 4) := rfl
theorem shell3_blank {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM3 R cont).blank = R.blank := rfl
theorem shell3_accept_ne_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM3 R cont).accept ≠ (shellTM3 R cont).reject := by
  rw [shell3_accept, shell3_reject]
  exact fun h => absurd (Sum.inr.inj h) (by decide)

/-- 外壳在左半边照抄 `R` 的 `move`（同一空白）。 -/
theorem shell3_move {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (s : Q)
    (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (shellTM3 R cont).move (Sum.inl s) l a r d
      = ⟨Sum.inl (R.move s l a r d).state, (R.move s l a r d).left,
          (R.move s l a r d).head, (R.move s l a r d).right⟩ := by
  cases d <;> cases l <;> cases r <;> rfl

theorem shell3_not_halted_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (q : Q)
    (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ (shellTM3 R cont).halted ⟨Sum.inl q, l, a, r⟩ := by
  show ¬ (Sum.inl q = (Sum.inr 2 : Q ⊕ Fin 4) ∨ Sum.inl q = Sum.inr 3)
  simp

theorem shell3_not_halted_inr {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (qc : Fin 4) (l : List ΓH) (a : ΓH) (r : List ΓH) (h2 : qc ≠ 2) (h3 : qc ≠ 3) :
    ¬ (shellTM3 R cont).halted ⟨Sum.inr qc, l, a, r⟩ := by
  show ¬ (Sum.inr qc = (Sum.inr 2 : Q ⊕ Fin 4) ∨ Sum.inr qc = Sum.inr 3)
  simp [h2, h3]

theorem shell3_δ_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (q : Q) (g : ΓH)
    (hacc : q ≠ R.accept) (hrej : q ≠ R.reject) (hcont : q ≠ cont) :
    (shellTM3 R cont).δ (Sum.inl q) g
      = (Sum.inl (R.δ q g).1, (R.δ q g).2.1, (R.δ q g).2.2) := by
  simp [shellTM3, hacc, hrej, hcont]

theorem shell3_δ_accept {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hne : R.accept ≠ R.reject) (hne2 : R.accept ≠ cont) (g : ΓH) :
    (shellTM3 R cont).δ (Sum.inl R.accept) g = (Sum.inr 2, g, Dir.stay) := by
  simp [shellTM3, hne, hne2]

theorem shell3_δ_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hne : R.reject ≠ R.accept) (hne2 : R.reject ≠ cont) (g : ΓH) :
    (shellTM3 R cont).δ (Sum.inl R.reject) g = (Sum.inr 3, g, Dir.stay) := by
  simp [shellTM3, hne, hne2]

theorem shell3_δ_cont {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hacc : cont ≠ R.accept) (hrej : cont ≠ R.reject) (g : ΓH) :
    (shellTM3 R cont).δ (Sum.inl cont) g = (Sum.inr 1, g, Dir.stay) := by
  simp [shellTM3, hacc, hrej]

theorem shell3_δ_budget_hw {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM3 R cont).δ (Sum.inr 0) hw = (Sum.inr 0, hz, Dir.right) := by
  simp [shellTM3]

theorem shell3_δ_budget_ho {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM3 R cont).δ (Sum.inr 0) ho = (Sum.inl R.start, ho, Dir.stay) := by
  simp [shellTM3, ho, hw]

theorem shell3_δ_budget_other {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (x : ΓH)
    (hx : x ≠ hw) (hxo : x ≠ ho) :
    (shellTM3 R cont).δ (Sum.inr 0) x = (Sum.inr 3, x, Dir.stay) := by
  simp [shellTM3, hx, hxo]

theorem shell3_δ_restart {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (g : ΓH) :
    (shellTM3 R cont).δ (Sum.inr 1) g = (Sum.inr 0, g, Dir.left) := by
  simp [shellTM3]

/-- `R` 未到出口：外壳一步 = `R` 一步（左半边）。 -/
theorem shell3_step_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (c : Cfg Q ΓH)
    (hacc : c.state ≠ R.accept) (hrej : c.state ≠ R.reject) (hcont : c.state ≠ cont) :
    (shellTM3 R cont).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (R.step c).state, (R.step c).left, (R.step c).head, (R.step c).right⟩ := by
  rcases hδ : R.δ c.state c.head with ⟨s, a, d⟩
  have hnh : ¬ R.halted c := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hR : R.step c = R.move s c.left a c.right d := by
    unfold TM.step
    rw [if_neg hnh, hδ]
  have hS : (shellTM3 R cont).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = (shellTM3 R cont).move (Sum.inl s) c.left a c.right d := by
    unfold TM.step
    rw [if_neg (shell3_not_halted_inl R cont c.state c.left c.head c.right),
      shell3_δ_inl R cont c.state c.head hacc hrej hcont, hδ]
  rw [hR, hS, shell3_move]

/-- `R` 停在 `accept`：外壳一步进循环接受 `inr 2`（停机）。 -/
theorem shell3_step_accept {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hne : R.accept ≠ R.reject) (hne2 : R.accept ≠ cont) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM3 R cont).step ⟨Sum.inl R.accept, l, a, r⟩ = ⟨Sum.inr 2, l, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell3_not_halted_inl R cont R.accept l a r),
    shell3_δ_accept R cont hne hne2 a]
  simp [TM.move]

/-- `R` 停在 `reject`：外壳一步进循环拒绝 `inr 3`（停机）。 -/
theorem shell3_step_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hne : R.reject ≠ R.accept) (hne2 : R.reject ≠ cont) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM3 R cont).step ⟨Sum.inl R.reject, l, a, r⟩ = ⟨Sum.inr 3, l, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell3_not_halted_inl R cont R.reject l a r),
    shell3_δ_reject R cont hne hne2 a]
  simp [TM.move]

/-- `R` 停在 `cont`：外壳一步进回合重启 `inr 1`（带子不动）。 -/
theorem shell3_step_cont {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hacc : cont ≠ R.accept) (hrej : cont ≠ R.reject) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM3 R cont).step ⟨Sum.inl cont, l, a, r⟩ = ⟨Sum.inr 1, l, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell3_not_halted_inl R cont cont l a r),
    shell3_δ_cont R cont hacc hrej a]
  simp [TM.move]

/-- 预算格见 `hw`：扣一格（涂 `hz`）、右移。 -/
theorem shell3_step_budget_hw {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (L : List ΓH) (a : ΓH) (r : List ΓH) :
    (shellTM3 R cont).step ⟨Sum.inr 0, L, hw, a :: r⟩ = ⟨Sum.inr 0, hz :: L, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell3_not_halted_inr R cont 0 L hw (a :: r) (by decide) (by decide)),
    shell3_δ_budget_hw R cont]
  simp [TM.move]

/-- 预算格位置见 `ho`：交回 `R.start`（判决机入口几何）。 -/
theorem shell3_step_budget_ho {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (L : List ΓH) (r : List ΓH) :
    (shellTM3 R cont).step ⟨Sum.inr 0, L, ho, r⟩ = ⟨Sum.inl R.start, L, ho, r⟩ := by
  unfold TM.step
  rw [if_neg (shell3_not_halted_inr R cont 0 L ho r (by decide) (by decide)),
    shell3_δ_budget_ho R cont]
  simp [TM.move]

/-- 预算耗尽（既非 `hw` 也非 `ho`）：循环拒绝 `inr 3`（停机）。 -/
theorem shell3_step_budget_other {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (L : List ΓH) (x : ΓH) (r : List ΓH) (hx : x ≠ hw) (hxo : x ≠ ho) :
    (shellTM3 R cont).step ⟨Sum.inr 0, L, x, r⟩ = ⟨Sum.inr 3, L, x, r⟩ := by
  unfold TM.step
  rw [if_neg (shell3_not_halted_inr R cont 0 L x r (by decide) (by decide)),
    shell3_δ_budget_other R cont x hx hxo]
  simp [TM.move]

/-- 回合重启：盲左退一格（回到预算格）。 -/
theorem shell3_step_restart {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (shellTM3 R cont).step ⟨Sum.inr 1, l, a, r⟩
      = (shellTM3 R cont).move (Sum.inr 0) l a r Dir.left := by
  unfold TM.step
  rw [if_neg (shell3_not_halted_inr R cont 1 l a r (by decide) (by decide)),
    shell3_δ_restart R cont a]

theorem shell3_step_restart_nil {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (a : ΓH) (r : List ΓH) :
    (shellTM3 R cont).step ⟨Sum.inr 1, [], a, r⟩ = ⟨Sum.inr 0, [], R.blank, a :: r⟩ := by
  rw [shell3_step_restart]; rfl

theorem shell3_step_restart_cons {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (b : ΓH) (l' : List ΓH) (a : ΓH) (r : List ΓH) :
    (shellTM3 R cont).step ⟨Sum.inr 1, b :: l', a, r⟩ = ⟨Sum.inr 0, l', b, a :: r⟩ := by
  rw [shell3_step_restart]; rfl

/-- **左半边 n 步 = `R` 的 n 步**：要求 `R` 途中不停机、且控制态不是出口 `cont`。 -/
theorem shell3_run_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    ∀ (n : ℕ) (c : Cfg Q ΓH),
      (∀ i < n, ¬ R.halted (R.run i c) ∧ (R.run i c).state ≠ cont) →
      (shellTM3 R cont).run n ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (R.run n c).state, (R.run n c).left, (R.run n c).head,
            (R.run n c).right⟩ := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hc
    show (shellTM3 R cont).run n ((shellTM3 R cont).step
      ⟨Sum.inl c.state, c.left, c.head, c.right⟩) = _
    rw [shell3_step_inl R cont c
      (hacc := fun h => (hc 0 (by omega)).1 (Or.inl h))
      (hrej := fun h => (hc 0 (by omega)).1 (Or.inr h))
      (hcont := fun h => (hc 0 (by omega)).2 h)]
    exact ih (R.step c) (fun i hi => ⟨fun h => (hc (i + 1) (by omega)).1 h,
      fun h => (hc (i + 1) (by omega)).2 h⟩)

/-! ## 3. 接起来：`budgetLoopH = shellTM3 (chkStateTM a r)`

带子几何：`⟨inl (p1 0), hw^g ++ L₀, ho, ho^q ++ hz :: t⟩`（预算格在状态段左侧）。 -/

def budgetLoopH (a r : ℕ) : TM (QCS a r ⊕ Fin 4) ΓH :=
  shellTM3 (chkStateTM a r) (QCS.ex 1)

theorem blh_start (a r : ℕ) :
    (budgetLoopH a r).start = (Sum.inl (QCS.p1 ⟨0, by omega⟩) : QCS a r ⊕ Fin 4) := rfl
theorem blh_accept (a r : ℕ) :
    (budgetLoopH a r).accept = (Sum.inr 2 : QCS a r ⊕ Fin 4) := rfl
theorem blh_reject (a r : ℕ) :
    (budgetLoopH a r).reject = (Sum.inr 3 : QCS a r ⊕ Fin 4) := rfl
theorem blh_blank (a r : ℕ) : (budgetLoopH a r).blank = hz := rfl

/-- `QCS.ex` 注入：不同出口编号不同控制态。 -/
theorem qcs_ex_ne {i j : Fin 4} (h : i ≠ j) : (QCS.ex i : QCS a r) ≠ QCS.ex j :=
  fun hh => h (QCS.ex.inj hh)

/-- `ex 1`（继续出口）不是停机态。 -/
theorem chk_not_halted_ex1 (l : List ΓH) (x : ΓH) (rr : List ΓH) :
    ¬ (chkStateTM a r).halted ⟨QCS.ex 1, l, x, rr⟩ := by
  rw [chk_halted_iff]
  rintro (h | h)
  · exact qcs_ex_ne (by decide) h
  · exact qcs_ex_ne (by decide) h

/-- `ex 1` 是 `chkStateTM` 的固定点（继续出口在带子上不动）。 -/
theorem chk_step_ex1 (l : List ΓH) (x : ΓH) (rr : List ΓH) :
    (chkStateTM a r).step ⟨QCS.ex 1, l, x, rr⟩ = ⟨QCS.ex 1, l, x, rr⟩ := by
  unfold TM.step
  rw [if_neg (chk_not_halted_ex1 l x rr)]
  have hδ : (chkStateTM a r).δ (QCS.ex 1) x = (QCS.ex 1, x, Dir.stay) := by
    simp [chkStateTM, δCS]
  rw [hδ]
  simp [TM.move]

theorem chk_run_ex1_const (m : ℕ) (l : List ΓH) (x : ΓH) (rr : List ΓH) :
    (chkStateTM a r).run m ⟨QCS.ex 1, l, x, rr⟩ = ⟨QCS.ex 1, l, x, rr⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (chkStateTM a r).run m ((chkStateTM a r).step ⟨QCS.ex 1, l, x, rr⟩) = _
    rw [chk_step_ex1, ih]

/-- 一旦跑到 `ex 1`，之后永远不变（固定点）。 -/
theorem chk_fix_run {i n : ℕ} (c : Cfg (QCS a r) ΓH) (hi : i ≤ n)
    (h : ((chkStateTM a r).run i c).state = QCS.ex 1) :
    (chkStateTM a r).run n c = (chkStateTM a r).run i c := by
  have hn : n = i + (n - i) := by omega
  rw [hn, TM.run_add]
  rcases hc : (chkStateTM a r).run i c with ⟨s, l, x, rr⟩
  rw [hc] at h
  have hs : s = QCS.ex 1 := h
  subst hs
  exact chk_run_ex1_const (n - i) l x rr

/-- **trace 不进继续出口**：终点状态不是 `ex 1` ⇒ 途中也没有一步是 `ex 1`。 -/
theorem chk_trace_ne_ex1 {n : ℕ} {c : Cfg (QCS a r) ΓH} {s : QCS a r} {l : List ΓH}
    {x : ΓH} {rr : List ΓH} (hfin : (chkStateTM a r).run n c = ⟨s, l, x, rr⟩)
    (hs : s ≠ QCS.ex 1) : ∀ i < n, ((chkStateTM a r).run i c).state ≠ QCS.ex 1 := by
  intro i hi h
  have hfix := chk_fix_run c (le_of_lt hi) h
  rw [hfin] at hfix
  exact hs ((congrArg Cfg.state hfix).trans h)

/-- **判决机一趟过外壳**（接受路，`2q+4` 步）。 -/
theorem blh_run_chk_accept (q : ℕ) (L t : List ΓH) (hqa : q = a) :
    (budgetLoopH a r).run (2 * q + 4)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.ex 2), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  have hfin := chkState_run_accept (a := a) (r := r) q L t hqa
  have htr : ∀ i < 2 * q + 4,
      ((chkStateTM a r).run i ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
        List.replicate q ho ++ hz :: t⟩).state ≠ QCS.ex 1 :=
    chk_trace_ne_ex1 hfin (qcs_ex_ne (by decide))
  show (shellTM3 (chkStateTM a r) (QCS.ex 1)).run (2 * q + 4)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩ = _
  rw [shell3_run_inl (chkStateTM a r) (QCS.ex 1) (2 * q + 4) _
    (fun i hi => ⟨chkState_noHalt_accept q L t hqa i hi, htr i hi⟩), hfin]

/-- **判决机一趟过外壳**（拒绝路，`4q+8` 步）。 -/
theorem blh_run_chk_reject (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hqr : q = r) :
    (budgetLoopH a r).run (4 * q + 8)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.ex 3), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  have hfin := chkState_run_reject (a := a) (r := r) q L t hne hqr
  have htr : ∀ i < 4 * q + 8,
      ((chkStateTM a r).run i ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
        List.replicate q ho ++ hz :: t⟩).state ≠ QCS.ex 1 :=
    chk_trace_ne_ex1 hfin (qcs_ex_ne (by decide))
  show (shellTM3 (chkStateTM a r) (QCS.ex 1)).run (4 * q + 8)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩ = _
  rw [shell3_run_inl (chkStateTM a r) (QCS.ex 1) (4 * q + 8) _
    (fun i hi => ⟨chkState_noHalt_reject q L t hne hqr i hi, htr i hi⟩), hfin]

/-- 接受出口步：`inl ex 2 → inr 2`。 -/
theorem blh_step_exit_accept (l : List ΓH) (x : ΓH) (rr : List ΓH) :
    (budgetLoopH a r).step ⟨Sum.inl (QCS.ex 2), l, x, rr⟩ = ⟨Sum.inr 2, l, x, rr⟩ :=
  shell3_step_accept (chkStateTM a r) (QCS.ex 1) chk_accept_ne_reject
    (qcs_ex_ne (by decide)) l x rr

/-- 拒绝出口步：`inl ex 3 → inr 3`。 -/
theorem blh_step_exit_reject (l : List ΓH) (x : ΓH) (rr : List ΓH) :
    (budgetLoopH a r).step ⟨Sum.inl (QCS.ex 3), l, x, rr⟩ = ⟨Sum.inr 3, l, x, rr⟩ :=
  shell3_step_reject (chkStateTM a r) (QCS.ex 1) (qcs_ex_ne (by decide))
    (qcs_ex_ne (by decide)) l x rr

/-- **接受路主定理**：第 1 步状态段就是 `a`（`g ≥ 1`）⇒ `2q+5` 步停在接受出口。

步数与预算格数 `g` 无关（第一次判就命中；`i = 1 ≤ g`）。 -/

步数与预算格数 `g` 无关（第一次判就命中；`i = 1 ≤ g`）。 -/
theorem budgetLoopH_run_accept (g q : ℕ) (_hg : 1 ≤ g) (hqa : q = a) (L0 t : List ΓH) :
    (budgetLoopH a r).run (2 * q + 5)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ L0, ho,
        List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inr 2, List.replicate g hw ++ L0, ho, List.replicate q ho ++ hz :: t⟩ := by
  rw [show 2 * q + 5 = (2 * q + 4) + 1 from by ring, TM.run_add,
    blh_run_chk_accept q (List.replicate g hw ++ L0) t hqa]
  show (budgetLoopH a r).step ⟨Sum.inl (QCS.ex 2), List.replicate g hw ++ L0, ho,
    List.replicate q ho ++ hz :: t⟩ = _
  exact blh_step_exit_accept _ _ _

/-- **拒绝路主定理（第一趟就判死）**：`q = r` 且 `q ≠ a` ⇒ `4q+9` 步停在拒绝出口。 -/
theorem budgetLoopH_run_reject_now (g q : ℕ) (hne : q ≠ a) (hqr : q = r) (L0 t : List ΓH) :
    (budgetLoopH a r).run (4 * q + 9)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ L0, ho,
        List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inr 3, List.replicate g hw ++ L0, ho, List.replicate q ho ++ hz :: t⟩ := by
  rw [show 4 * q + 9 = (4 * q + 8) + 1 from by ring, TM.run_add,
    blh_run_chk_reject q (List.replicate g hw ++ L0) t hne hqr]
  show (budgetLoopH a r).step ⟨Sum.inl (QCS.ex 3), List.replicate g hw ++ L0, ho,
    List.replicate q ho ++ hz :: t⟩ = _
  exact blh_step_exit_reject _ _ _

/-! ### `decide` 实例（`a = 2, r = 5, g = 2`）：接受与拒绝各一条真跑 -/

/-- 接受：状态段 `q = 2 = a`（`ho ho ho hz`），9 步 → `inr 2`。 -/
theorem blh_accept_demo :
    (budgetLoopH 2 5).run 9
      ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hw, hw], ho, [ho, ho, hz]⟩
      = ⟨Sum.inr 2, [hw, hw], ho, [ho, ho, hz]⟩ := by decide

/-- 拒绝：状态段 `q = 5 = r`（`ho^6 hz`），29 步 → `inr 3`。 -/
theorem blh_reject_demo :
    (budgetLoopH 2 5).run 29
      ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hw, hw], ho,
        [ho, ho, ho, ho, ho, hz]⟩
      = ⟨Sum.inr 3, [hw, hw], ho, [ho, ho, ho, ho, ho, hz]⟩ := by decide

end BudgetLoopH2
end PvsNP

#print axioms PvsNP.BudgetLoopH2.budgetLoopH_run_accept
#print axioms PvsNP.BudgetLoopH2.budgetLoopH_run_reject_now
#print axioms PvsNP.BudgetLoopH2.blh_accept_demo
#print axioms PvsNP.BudgetLoopH2.blh_reject_demo
#print axioms PvsNP.BudgetLoopH2.chkState_noHalt_reject
#print axioms PvsNP.BudgetLoopH2.chkState_noHalt_cont
#print axioms PvsNP.BudgetLoopH2.chkState_noHalt3
