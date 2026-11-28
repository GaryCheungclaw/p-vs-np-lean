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

## 4. P8c 补齐（路线 1：把回扫拆成「前缀 + 最后一脚」）

`shell3_run_inl` 要「`R` 的 trace 不进 `cont`（= `ex 1`）」。接受/拒绝路白拿得到
（终点 `ex 2`/`ex 3` ≠ `cont`，`ex 1` 是固定点 ⇒ `chk_trace_ne_ex1`）；
**继续路的终点就是 `ex 1`**，于是把 `back`/`backw` 各拆一份前缀版：

* `backw_pre` / `back_pre`：`j+1` 步只走到 `hx` 上（控制态还是 `src`），最后一脚才进 `dst`；
* `phase2_nomatch_pre`（`2q+3` 步，终点 `b2c` 读 `hx`）、`chkState_run_cont_pre`
  （`4q+7` 步，同样终点）⇒ 前缀终点 `b2c ≠ ex 1`，`chk_trace_ne_ex1` 就够用了；
* `blh_run_chk_cont_pre` / `blh_run_chk_cont`（`4q+7` / `4q+8` 步过外壳）。

## 5. 一个继续回合（`4q+12`）与预算耗尽拒绝（`8q+23`）

* `blh_round_cont`：`inl p1 0`（预算 `hw^g`，`g ≥ 1`）→ 判一趟 `4q+8` + 出口/退格/扣格/交接 4
  = `4q+12` 步，回到入口几何、预算块近端变 `hz`；
* `blh_run_reject_exhaust`：`q ≠ a ∧ q ≠ r` ⇒ 一个继续回合 + 第二趟判（`4q+8`）+ 退格撞到
  已消耗的 `hz` ⇒ `inr 3`，合计 `8q+23` 步。

⚠️ **几何事实（照实写）**：扣格是「涂 `hz` + 右移」，所以一个回合后预算块近端就是 `hz`，
重启退一格必撞它 ⇒ 这个外壳对任意 `g ≥ 1` 都是「1 个继续回合后耗尽」。预算块再往左的
`hw^(g-1)` 够不着（要走回去得加走位状态，`Fin 4` 里没有空位）。要真正的 `g` 回合预算罐，
得把 `inr` 段扩到 `Fin 6`（左走 `hz` 态 / 右回态）；本轮不做，只把「真行为」证死。

## 6. 双向 `iff`（不弱化）

* `budgetLoopH_accepts_iff`：`(∃ n, 跑到接受) ↔ q = a`；
* `budgetLoopH_rejects_iff`：`(∃ n, 跑到拒绝) ↔ q ≠ a`；
* 关键：`blh_run_halted_const`（停机态是固定点）+ `blh_state_ne_accept_of_run_reject` /
  `blh_state_ne_reject_of_run_accept`（bootstrap：最终停在 `inr 3`/`inr 2` ⇔ 全程不经过另一个）。

## 7. `decide` 实例（`a = 2, r = 5, g = 3`）

`blh_accept_g3_demo`（9）、`blh_reject_now_g3_demo`（29）、`blh_exhaust_g3_demo`（47）真跑。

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

/-! ## 4. 路线 1：`back` / `backw` 的前缀版（终点非 `ex 1`）

`shell3_run_inl` 要求「`R` 的 trace 不进 `cont`（= `ex 1`）」。继续路的终点就是 `ex 1`，
白拿不到；于是把 `back` / `backw` 拆成「`j+1` 步走到 `hx` 上（控制态仍是 `src`）」+「最后一脚
进 `ex 1`」。前缀终点是 `b2c`（≠ `ex 1`），正好让 `chk_trace_ne_ex1` 派上用场。 -/

theorem qcs_b2c_ne_ex1 : (QCS.b2c : QCS a r) ≠ QCS.ex 1 := by intro h; cases h
theorem qcs_b2c_ne_ex2 : (QCS.b2c : QCS a r) ≠ QCS.ex 2 := by intro h; cases h
theorem qcs_b2c_ne_ex3 : (QCS.b2c : QCS a r) ≠ QCS.ex 3 := by intro h; cases h

/-- 回扫前缀（头在 `ho` 一侧）：`j+1` 步走到 `hx` 上，**还没**交出去。 -/
theorem backw_pre (src dst : QCS a r)
    (hnh : ∀ (L : List ΓH) (hd : ΓH) (tl : List ΓH),
      ¬ (chkStateTM a r).halted ⟨src, L, hd, tl⟩)
    (hho : (chkStateTM a r).δ src ho = (src, ho, Dir.left))
    (_hhx : (chkStateTM a r).δ src hx = (dst, ho, Dir.stay)) :
    ∀ (j : ℕ) (L u : List ΓH),
      (chkStateTM a r).run (j + 1) ⟨src, List.replicate j ho ++ hx :: L, ho, u⟩
        = ⟨src, L, hx, List.replicate (j + 1) ho ++ u⟩ := by
  intro j
  induction j with
  | zero =>
    intro L u
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append]
    exact step_back_left src hnh ho ho_ne_hx hho L hx u
  | succ j ih =>
    intro L u
    have hstep : (chkStateTM a r).step ⟨src, ho :: (List.replicate j ho ++ hx :: L), ho, u⟩
        = ⟨src, List.replicate j ho ++ hx :: L, ho, ho :: u⟩ :=
      step_back_left src hnh ho ho_ne_hx hho (List.replicate j ho ++ hx :: L) ho u
    rw [show List.replicate (j + 1) ho ++ hx :: L
        = ho :: (List.replicate j ho ++ hx :: L) from by rw [List.replicate_succ]; rfl]
    show (chkStateTM a r).run (j + 1) ((chkStateTM a r).step
      ⟨src, ho :: (List.replicate j ho ++ hx :: L), ho, u⟩) = _
    rw [hstep, ih L (ho :: u), rep_cons_gen ho (j + 1) u]

/-- 回扫前缀（头在 `hz` 一侧）：`j+1` 步走到 `hx` 上，**还没**交出去。 -/
theorem back_pre (src dst : QCS a r)
    (hnh : ∀ (L : List ΓH) (hd : ΓH) (tl : List ΓH),
      ¬ (chkStateTM a r).halted ⟨src, L, hd, tl⟩)
    (hho : (chkStateTM a r).δ src ho = (src, ho, Dir.left))
    (hhz : (chkStateTM a r).δ src hz = (src, hz, Dir.left))
    (hhx : (chkStateTM a r).δ src hx = (dst, ho, Dir.stay)) (j : ℕ) (L t : List ΓH) :
    (chkStateTM a r).run (j + 1) ⟨src, List.replicate j ho ++ hx :: L, hz, t⟩
      = ⟨src, L, hx, List.replicate j ho ++ hz :: t⟩ := by
  rcases j with _ | j
  · simp only [List.replicate_zero, List.nil_append]
    exact step_back_left src hnh hz hz_ne_hx hhz L hx t
  · have hstep : (chkStateTM a r).step ⟨src, ho :: (List.replicate j ho ++ hx :: L), hz, t⟩
        = ⟨src, List.replicate j ho ++ hx :: L, ho, hz :: t⟩ :=
      step_back_left src hnh hz hz_ne_hx hhz (List.replicate j ho ++ hx :: L) ho t
    rw [show List.replicate (j + 1) ho ++ hx :: L
        = ho :: (List.replicate j ho ++ hx :: L) from by rw [List.replicate_succ]; rfl]
    show (chkStateTM a r).run (j + 1) ((chkStateTM a r).step
      ⟨src, ho :: (List.replicate j ho ++ hx :: L), hz, t⟩) = _
    rw [hstep, backw_pre src dst hnh hho hhx j L (hz :: t)]

/-- 第 2 趟不命中 `r` 的**前缀**：`2q+3` 步走到 `b2c` 读 `hx`（差最后一脚进 `ex 1`）。 -/
theorem phase2_nomatch_pre (q : ℕ) (L t : List ΓH) (hqr : q ≠ r) :
    (chkStateTM a r).run (2 * q + 3)
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩ := by
  rcases q with _ | q
  · have hr0 : r ≠ 0 := fun h => hqr h.symm
    have h1 : (chkStateTM a r).run 1
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, List.replicate 0 ho ++ hz :: t⟩
        = ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩ := step_dye2 L hz t
    have h2 : (chkStateTM a r).run 1 ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, hz, t⟩
        = ⟨QCS.b2c, hx :: L, hz, t⟩ :=
      step_v2_nomatch 1 (by omega) (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM a r).run 1 ⟨QCS.b2c, hx :: L, hz, t⟩
        = ⟨QCS.b2c, L, hx, hz :: t⟩ :=
      step_back_left QCS.b2c not_halted_b2c hz hz_ne_hx δ_b2c_hz L hx t
    rw [show 2 * 0 + 3 = 1 + (1 + 1) from by ring]
    rw [TM.run_add (m := 1) (n := 1 + 1), TM.run_add (m := 1) (n := 1), h1, h2, h3]
    rfl
  · have hrne : r ≠ q + 1 := fun h => hqr h.symm
    have h1 : (chkStateTM a r).run 1
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
        = ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩ :=
      step_dye2 L ho (List.replicate q ho ++ hz :: t)
    have h2 : (chkStateTM a r).run (q + 1)
        ⟨QCS.p2 ⟨1, by omega⟩, hx :: L, ho, List.replicate q ho ++ hz :: t⟩
        = ⟨QCS.p2 ⟨min (1 + q + 1) (r + 2), by omega⟩,
            List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      scan2 1 q (by omega) (by omega) (hx :: L) t
    have h3 : (chkStateTM a r).run 1
        ⟨QCS.p2 ⟨min (1 + q + 1) (r + 2), by omega⟩,
          List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.b2c, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩ :=
      step_v2_nomatch (min (1 + q + 1) (r + 2)) (by omega) (by omega) (by omega)
        (List.replicate (q + 1) ho ++ hx :: L) t
    have h4 : (chkStateTM a r).run (q + 1 + 1)
        ⟨QCS.b2c, List.replicate (q + 1) ho ++ hx :: L, hz, t⟩
        = ⟨QCS.b2c, L, hx, List.replicate (q + 1) ho ++ hz :: t⟩ :=
      back_pre QCS.b2c (QCS.ex 1) not_halted_b2c δ_b2c_ho δ_b2c_hz δ_b2c_hx (q + 1) L t
    show (chkStateTM a r).run (2 * (q + 1) + 3)
        ⟨QCS.p2 ⟨0, by omega⟩, L, ho, ho :: (List.replicate q ho ++ hz :: t)⟩
      = ⟨QCS.b2c, L, hx, List.replicate (q + 1) ho ++ hz :: t⟩
    rw [show 2 * (q + 1) + 3 = 1 + ((q + 1) + (1 + (q + 1 + 1))) from by ring]
    rw [TM.run_add (m := 1) (n := (q + 1) + (1 + (q + 1 + 1))),
      TM.run_add (m := q + 1) (n := 1 + (q + 1 + 1)),
      TM.run_add (m := 1) (n := q + 1 + 1), h1, h2, h3, h4]

/-- **继续路前缀**：`4q+7` 步走到 `b2c` 读 `hx`（终点非 `ex 1`）。 -/
theorem chkState_run_cont_pre (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hne2 : q ≠ r) :
    (chkStateTM a r).run (4 * q + 7)
        ⟨QCS.p1 ⟨0, by omega⟩, L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩ := by
  rw [show 4 * q + 7 = (2 * q + 4) + (2 * q + 3) from by ring, TM.run_add,
    phase1_nomatch q L t hne, phase2_nomatch_pre q L t hne2]

/-- **判决机一趟过外壳**（继续路前缀，`4q+7` 步；trace 不进 `ex 1` 白拿得到）。 -/
theorem blh_run_chk_cont_pre (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hne2 : q ≠ r) :
    (budgetLoopH a r).run (4 * q + 7)
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩ := by
  have hfin := chkState_run_cont_pre (a := a) (r := r) q L t hne hne2
  have htr : ∀ i < 4 * q + 7,
      ((chkStateTM a r).run i ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
        List.replicate q ho ++ hz :: t⟩).state ≠ QCS.ex 1 :=
    chk_trace_ne_ex1 hfin (qcs_b2c_ne_ex1)
  show (shellTM3 (chkStateTM a r) (QCS.ex 1)).run (4 * q + 7)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩ = _
  rw [shell3_run_inl (chkStateTM a r) (QCS.ex 1) (4 * q + 7) _
    (fun i hi => ⟨chkState_noHalt_cont q L t hne hne2 i (by omega), htr i hi⟩), hfin]

/-- **判决机一趟过外壳**（继续路，`4q+8` 步，终点 `inl ex 1`）。 -/
theorem blh_run_chk_cont (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hne2 : q ≠ r) :
    (budgetLoopH a r).run (4 * q + 8)
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.ex 1), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  have hpre := blh_run_chk_cont_pre (a := a) (r := r) q L t hne hne2
  have hstep : (chkStateTM a r).step ⟨QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.ex 1, L, ho, List.replicate q ho ++ hz :: t⟩ :=
    step_back_hx QCS.b2c (QCS.ex 1) not_halted_b2c δ_b2c_hx L
      (List.replicate q ho ++ hz :: t)
  rw [show 4 * q + 8 = (4 * q + 7) + 1 from by ring, TM.run_add, hpre]
  show (shellTM3 (chkStateTM a r) (QCS.ex 1)).step
      ⟨Sum.inl QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩
    = ⟨Sum.inl (QCS.ex 1), L, ho, List.replicate q ho ++ hz :: t⟩
  rw [shell3_step_inl (chkStateTM a r) (QCS.ex 1)
      ⟨QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩
      (fun h => qcs_b2c_ne_ex2 h) (fun h => qcs_b2c_ne_ex3 h)
      (fun h => qcs_b2c_ne_ex1 h), hstep]

/-! ## 5. 外壳的 бюджет 单步件（都写成 `budgetLoopH` 的形） -/

/-- 继续出口 → 回合重启 `inr 1`。 -/
theorem blh_step_ex1_cont (l : List ΓH) (x : ΓH) (rr : List ΓH) :
    (budgetLoopH a r).step ⟨Sum.inl (QCS.ex 1), l, x, rr⟩ = ⟨Sum.inr 1, l, x, rr⟩ :=
  shell3_step_cont (chkStateTM a r) (QCS.ex 1) (qcs_ex_ne (by decide)) (qcs_ex_ne (by decide))
    l x rr

/-- 重启退格撞 `hw`：扣一格的前半（头落到 `hw` 上）。 -/
theorem blh_step_restart_hw (L' : List ΓH) (x : ΓH) (rr : List ΓH) :
    (budgetLoopH a r).step ⟨Sum.inr 1, hw :: L', x, rr⟩ = ⟨Sum.inr 0, L', hw, x :: rr⟩ :=
  shell3_step_restart_cons (chkStateTM a r) (QCS.ex 1) hw L' x rr

/-- 重启退格撞 `hz`（已消耗格）。 -/
theorem blh_step_restart_hz (L' : List ΓH) (x : ΓH) (rr : List ΓH) :
    (budgetLoopH a r).step ⟨Sum.inr 1, hz :: L', x, rr⟩ = ⟨Sum.inr 0, L', hz, x :: rr⟩ :=
  shell3_step_restart_cons (chkStateTM a r) (QCS.ex 1) hz L' x rr

/-- 扣一格：涂 `hz`、右移。 -/
theorem blh_step_consume_hw (L' : List ΓH) (x : ΓH) (rr : List ΓH) :
    (budgetLoopH a r).step ⟨Sum.inr 0, L', hw, x :: rr⟩ = ⟨Sum.inr 0, hz :: L', x, rr⟩ :=
  shell3_step_budget_hw (chkStateTM a r) (QCS.ex 1) L' x rr

/-- 交回判决机入口。 -/
theorem blh_step_handoff (L' : List ΓH) (rr : List ΓH) :
    (budgetLoopH a r).step ⟨Sum.inr 0, L', ho, rr⟩
      = ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L', ho, rr⟩ :=
  shell3_step_budget_ho (chkStateTM a r) (QCS.ex 1) L' rr

/-- 预算耗尽：预算格见 `hz`（既非 `hw` 也非 `ho`）⇒ 循环拒绝（停机）。 -/
theorem blh_step_exhaust_hz (L' : List ΓH) (rr : List ΓH) :
    (budgetLoopH a r).step ⟨Sum.inr 0, L', hz, rr⟩ = ⟨Sum.inr 3, L', hz, rr⟩ :=
  shell3_step_budget_other (chkStateTM a r) (QCS.ex 1) L' hz rr
    (by decide) (by decide)

/-! ## 6. 继续回合（`4q+12` 步）与预算耗尽拒绝（`8q+23` 步） -/

/-- **一个继续回合**：`inl p1 0`（预算 `hw^g`）→ 判一趟（`4q+8`）+ 出口/退格/扣格/交接（4）
= `4q+12` 步，回到同样的入口几何，预算块近端变 `hz`。 -/
theorem blh_round_cont (g q : ℕ) (hg : 1 ≤ g) (hne : q ≠ a) (hne2 : q ≠ r)
    (L0 t : List ΓH) :
    (budgetLoopH a r).run (4 * q + 12)
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), hz :: (List.replicate (g - 1) hw ++ L0), ho,
          List.replicate q ho ++ hz :: t⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hsplit : List.replicate (n + 1) hw ++ L0 = hw :: (List.replicate n hw ++ L0) := by
    rw [List.replicate_succ]; rfl
  have h1 := blh_run_chk_cont (a := a) (r := r) q (List.replicate (n + 1) hw ++ L0) t hne hne2
  rw [show 4 * q + 12 = (4 * q + 8) + (1 + (1 + (1 + 1))) from by ring,
    TM.run_add (m := 4 * q + 8) (n := 1 + (1 + (1 + 1))),
    TM.run_add (m := 1) (n := 1 + (1 + 1)),
    TM.run_add (m := 1) (n := 1 + 1),
    TM.run_add (m := 1) (n := 1), h1]
  show (budgetLoopH a r).step ((budgetLoopH a r).step ((budgetLoopH a r).step
      ((budgetLoopH a r).step ⟨Sum.inl (QCS.ex 1), List.replicate (n + 1) hw ++ L0, ho,
        List.replicate q ho ++ hz :: t⟩))) = _
  rw [blh_step_ex1_cont, hsplit, blh_step_restart_hw, blh_step_consume_hw, blh_step_handoff]
  rfl

/-- **预算耗尽拒绝路**：`q ≠ a` 且 `q ≠ r` ⇒ 一个继续回合（`4q+12`）后再判一趟
（`4q+8`）、退格撞到已消耗的 `hz` ⇒ 拒绝；合计 `8q+23` 步。 -/
theorem blh_run_reject_exhaust (g q : ℕ) (hg : 1 ≤ g) (hne : q ≠ a) (hne2 : q ≠ r)
    (L0 t : List ΓH) :
    (budgetLoopH a r).run (8 * q + 23)
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inr 3, List.replicate (g - 1) hw ++ L0, hz,
          ho :: (List.replicate q ho ++ hz :: t)⟩ := by
  have h1 := blh_round_cont (a := a) (r := r) g q hg hne hne2 L0 t
  have h2 := blh_run_chk_cont (a := a) (r := r) q
    (hz :: (List.replicate (g - 1) hw ++ L0)) t hne hne2
  rw [show 8 * q + 23 = (4 * q + 12) + (4 * q + 11) from by ring, TM.run_add, h1,
    show 4 * q + 11 = (4 * q + 8) + (1 + (1 + 1)) from by ring,
    TM.run_add (m := 4 * q + 8) (n := 1 + (1 + 1)),
    TM.run_add (m := 1) (n := 1 + 1),
    TM.run_add (m := 1) (n := 1), h2]
  show (budgetLoopH a r).step ((budgetLoopH a r).step ((budgetLoopH a r).step
      ⟨Sum.inl (QCS.ex 1), hz :: (List.replicate (g - 1) hw ++ L0), ho,
        List.replicate q ho ++ hz :: t⟩)) = _
  rw [blh_step_ex1_cont, blh_step_restart_hz, blh_step_exhaust_hz]

/-! ## 7. 双向 `iff`

停机态是固定点 ⇒ 「跑到过接受」与「最终会停在拒绝」互斥（bootstrap 论证）。 -/

/-- `inr 2` 与 `inr 3`（`Fin 4`）不等。 -/
theorem inr_two_ne_inr_three : (Sum.inr 2 : QCS a r ⊕ Fin 4) ≠ Sum.inr 3 := by
  intro h
  exact absurd (Sum.inr.inj h) (by decide)

/-- `inr 3` 与 `inr 2` 不等。 -/
theorem inr_three_ne_inr_two : (Sum.inr 3 : QCS a r ⊕ Fin 4) ≠ Sum.inr 2 := by
  intro h
  exact absurd (Sum.inr.inj h) (by decide)

/-- 停机配置是固定点：之后任意步都不变。 -/
theorem blh_run_halted_const {c : Cfg (QCS a r ⊕ Fin 4) ΓH}
    (h : (budgetLoopH a r).halted c) : ∀ k : ℕ, (budgetLoopH a r).run k c = c := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show (budgetLoopH a r).run k ((budgetLoopH a r).step c) = c
    rw [TM.step_of_halted (budgetLoopH a r) h]
    exact ih

/-- 最终停在 `inr 3` ⇒ 全程从不经过 `inr 2`（循环接受）。 -/
theorem blh_state_ne_accept_of_run_reject {c : Cfg (QCS a r ⊕ Fin 4) ΓH} {t0 : ℕ}
    {l₀ : List ΓH} {x₀ : ΓH} {rr₀ : List ΓH}
    (hfin : (budgetLoopH a r).run t0 c = ⟨Sum.inr 3, l₀, x₀, rr₀⟩) :
    ∀ n, ((budgetLoopH a r).run n c).state ≠ (Sum.inr 2 : QCS a r ⊕ Fin 4) := by
  intro n hn
  have hfinhalt : (budgetLoopH a r).halted ((budgetLoopH a r).run t0 c) := by
    rw [hfin]; exact Or.inr rfl
  by_cases hle : n ≤ t0
  · have hh : (budgetLoopH a r).halted ((budgetLoopH a r).run n c) := Or.inl hn
    have heq : (budgetLoopH a r).run t0 c = (budgetLoopH a r).run n c := by
      rw [show t0 = n + (t0 - n) from by omega, TM.run_add]
      exact blh_run_halted_const hh (t0 - n)
    have h3 : ((budgetLoopH a r).run n c).state = (Sum.inr 3 : QCS a r ⊕ Fin 4) := by
      rw [← heq, hfin]
    exact inr_two_ne_inr_three (hn.symm.trans h3)
  · have heq : (budgetLoopH a r).run n c = (budgetLoopH a r).run t0 c := by
      rw [show n = t0 + (n - t0) from by omega, TM.run_add]
      exact blh_run_halted_const hfinhalt (n - t0)
    have h3 : ((budgetLoopH a r).run n c).state = (Sum.inr 3 : QCS a r ⊕ Fin 4) := by
      rw [heq, hfin]
    exact inr_two_ne_inr_three (hn.symm.trans h3)

/-- 最终停在 `inr 2` ⇒ 全程从不经过 `inr 3`（循环拒绝）。 -/
theorem blh_state_ne_reject_of_run_accept {c : Cfg (QCS a r ⊕ Fin 4) ΓH} {t0 : ℕ}
    {l₀ : List ΓH} {x₀ : ΓH} {rr₀ : List ΓH}
    (hfin : (budgetLoopH a r).run t0 c = ⟨Sum.inr 2, l₀, x₀, rr₀⟩) :
    ∀ n, ((budgetLoopH a r).run n c).state ≠ (Sum.inr 3 : QCS a r ⊕ Fin 4) := by
  intro n hn
  have hfinhalt : (budgetLoopH a r).halted ((budgetLoopH a r).run t0 c) := by
    rw [hfin]; exact Or.inl rfl
  by_cases hle : n ≤ t0
  · have hh : (budgetLoopH a r).halted ((budgetLoopH a r).run n c) := Or.inr hn
    have heq : (budgetLoopH a r).run t0 c = (budgetLoopH a r).run n c := by
      rw [show t0 = n + (t0 - n) from by omega, TM.run_add]
      exact blh_run_halted_const hh (t0 - n)
    have h3 : ((budgetLoopH a r).run n c).state = (Sum.inr 2 : QCS a r ⊕ Fin 4) := by
      rw [← heq, hfin]
    exact inr_three_ne_inr_two (hn.symm.trans h3)
  · have heq : (budgetLoopH a r).run n c = (budgetLoopH a r).run t0 c := by
      rw [show n = t0 + (n - t0) from by omega, TM.run_add]
      exact blh_run_halted_const hfinhalt (n - t0)
    have h3 : ((budgetLoopH a r).run n c).state = (Sum.inr 2 : QCS a r ⊕ Fin 4) := by
      rw [heq, hfin]
    exact inr_three_ne_inr_two (hn.symm.trans h3)

/-- **接受 ⟺ 状态段 = `a`**（双向，不弱化）。 -/
theorem budgetLoopH_accepts_iff (g q : ℕ) (hg : 1 ≤ g) (L0 t : List ΓH) :
    (∃ n, ((budgetLoopH a r).run n
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ L0, ho,
          List.replicate q ho ++ hz :: t⟩).state = (Sum.inr 2 : QCS a r ⊕ Fin 4))
      ↔ q = a := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra hne
    by_cases hqr : q = r
    · exact blh_state_ne_accept_of_run_reject
        (budgetLoopH_run_reject_now g q hne hqr L0 t) n hn
    · exact blh_state_ne_accept_of_run_reject
        (blh_run_reject_exhaust g q hg hne hqr L0 t) n hn
  · intro hqa
    exact ⟨2 * q + 5, by rw [budgetLoopH_run_accept g q hg hqa L0 t]⟩

/-- **拒绝 ⟺ 状态段 ≠ `a`**（双向，不弱化）。 -/
theorem budgetLoopH_rejects_iff (g q : ℕ) (hg : 1 ≤ g) (L0 t : List ΓH) :
    (∃ n, ((budgetLoopH a r).run n
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ L0, ho,
          List.replicate q ho ++ hz :: t⟩).state = (Sum.inr 3 : QCS a r ⊕ Fin 4))
      ↔ q ≠ a := by
  constructor
  · rintro ⟨n, hn⟩ hqa
    exact blh_state_ne_reject_of_run_accept
      (budgetLoopH_run_accept g q hg hqa L0 t) n hn
  · intro hne
    by_cases hqr : q = r
    · exact ⟨4 * q + 9, by rw [budgetLoopH_run_reject_now g q hne hqr L0 t]⟩
    · exact ⟨8 * q + 23, by rw [blh_run_reject_exhaust g q hg hne hqr L0 t]⟩

/-! ### `decide` 实例（`a = 2, r = 5, g = 3`）：接受 / 首趟拒绝 / 预算耗尽拒绝 -/

/-- 接受（`g = 3`，`q = 2 = a`）：9 步 → `inr 2`。 -/
theorem blh_accept_g3_demo :
    (budgetLoopH 2 5).run 9
      ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hw, hw, hw], ho, [ho, ho, hz]⟩
      = ⟨Sum.inr 2, [hw, hw, hw], ho, [ho, ho, hz]⟩ := by decide

/-- 首趟拒绝（`g = 3`，`q = 5 = r`）：29 步 → `inr 3`。 -/
theorem blh_reject_now_g3_demo :
    (budgetLoopH 2 5).run 29
      ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hw, hw, hw], ho,
        [ho, ho, ho, ho, ho, hz]⟩
      = ⟨Sum.inr 3, [hw, hw, hw], ho, [ho, ho, ho, ho, ho, hz]⟩ := by decide

/-- **预算耗尽拒绝**（`g = 3`，`q = 3 ≠ a, ≠ r`）：`8·3+23 = 47` 步 → `inr 3`。 -/
theorem blh_exhaust_g3_demo :
    (budgetLoopH 2 5).run 47
      ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hw, hw, hw], ho, [ho, ho, ho, hz]⟩
      = ⟨Sum.inr 3, [hw, hw], hz, ho :: [ho, ho, ho, hz]⟩ := by decide

end BudgetLoopH2
end PvsNP

#print axioms PvsNP.BudgetLoopH2.budgetLoopH_run_accept
#print axioms PvsNP.BudgetLoopH2.budgetLoopH_run_reject_now
#print axioms PvsNP.BudgetLoopH2.blh_accept_demo
#print axioms PvsNP.BudgetLoopH2.blh_reject_demo
#print axioms PvsNP.BudgetLoopH2.chkState_noHalt_reject
#print axioms PvsNP.BudgetLoopH2.chkState_noHalt_cont
#print axioms PvsNP.BudgetLoopH2.chkState_noHalt3
#print axioms PvsNP.BudgetLoopH2.back_pre
#print axioms PvsNP.BudgetLoopH2.chkState_run_cont_pre
#print axioms PvsNP.BudgetLoopH2.blh_run_chk_cont
#print axioms PvsNP.BudgetLoopH2.blh_round_cont
#print axioms PvsNP.BudgetLoopH2.blh_run_reject_exhaust
#print axioms PvsNP.BudgetLoopH2.budgetLoopH_accepts_iff
#print axioms PvsNP.BudgetLoopH2.budgetLoopH_rejects_iff
#print axioms PvsNP.BudgetLoopH2.blh_accept_g3_demo
#print axioms PvsNP.BudgetLoopH2.blh_reject_now_g3_demo
#print axioms PvsNP.BudgetLoopH2.blh_exhaust_g3_demo
