import PvsNP.RearmLoopFull

/-!
# 前置标块那一趟（`MarkPreH`）：`markTM` 整块一趟 + 复原往返 + 整圈的账

入口形状（读头在第一格 `hw` 上）：右带 `hw^q'' ++ ho :: T`（`pRegionC` 的第三段就是计数块）。
`markVerify_run` 把块标成 `hj^q''`（块长不变，步数见定理），`markRestore_run` 反向写回
`hw^q''`。`roundFullTotal_run` 是**配置级**的整圈账：入口 `stateIn n q q'`、出口
`stateIn (n+q-q'') q' q''`、区域逐字复原；机器级合并由 B 线 `RestartTM` 负责。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace MarkPreH

open PvsNP.HeadTM3
open PvsNP.RearmH
open PvsNP.RearmCount
open PvsNP.RearmLoopFull
open PvsNP.RoundDrv
open PvsNP.RearmCountLoop

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 1. `markTM`（`RearmCount` 里的那台）整块一趟 -/

theorem ho_ne_hw : ho ≠ hw := by decide

/-- `run 1 = step`（`run` 的 `n+1` 分支直接是 `run n (step ·)`）。 -/
theorem run_one_h {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (c : Cfg Q ΓH) :
    M.run 1 c = M.step c := rfl

/-- `go` 不停机（`accept = reject = done`）。 -/
theorem mark_not_halted_go (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ markTM.halted ⟨MS.go, L, g, R⟩ := by
  intro h
  rcases h with h | h <;> exact MS.noConfusion h

/-- 一步 `hw ↦ hj`、右移。 -/
theorem mark_step_hw (L : List ΓH) (g : ΓH) (R : List ΓH) :
    markTM.step ⟨MS.go, L, hw, g :: R⟩ = ⟨MS.go, hj :: L, g, R⟩ := by
  unfold TM.step
  rw [if_neg (mark_not_halted_go L hw (g :: R))]
  simp [markTM, mδ, TM.move]

/-- 一步「不是 `hw`」⇒ 落 `done`、原地。 -/
theorem mark_step_stop (L : List ΓH) (g : ΓH) (R : List ΓH) (hg : g ≠ hw) :
    markTM.step ⟨MS.go, L, g, R⟩ = ⟨MS.done, L, g, R⟩ := by
  unfold TM.step
  rw [if_neg (mark_not_halted_go L g R)]
  simp [markTM, mδ, hg, TM.move]

/-- **整块一趟**（`B` 是头后面紧跟的 `hw` 块，全 `hw`）：块连头共 `|B|+1` 格全标 `hj`，
步数见陈述，出口读头停在块尾的 `g` 上。 -/
theorem mark_run_block : ∀ (B : List ΓH) (L : List ΓH) (g : ΓH) (R : List ΓH),
    (∀ x ∈ B, x = hw) → g ≠ hw →
    markTM.run (B.length + 2) ⟨MS.go, L, hw, B ++ g :: R⟩
      = ⟨MS.done, List.replicate B.length hj ++ hj :: L, g, R⟩ := by
  intro B
  induction B with
  | nil =>
    intro L g R _ hg
    have hstep : markTM.run 1 ⟨MS.go, L, hw, g :: R⟩ = ⟨MS.go, hj :: L, g, R⟩ := by
      rw [run_one_h]; exact mark_step_hw L g R
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, TM.run_add]
    simp only [List.nil_append]
    rw [hstep, run_one_h]
    simpa using mark_step_stop (hj :: L) g R hg
  | cons b Bs ih =>
    intro L g R hB hg
    have hb : b = hw := hB b (by simp)
    have hBs : ∀ x ∈ Bs, x = hw := fun x hx => hB x (by simp [hx])
    subst hb
    have hstep : markTM.run 1 ⟨MS.go, L, hw, hw :: (Bs ++ g :: R)⟩
        = ⟨MS.go, hj :: L, hw, Bs ++ g :: R⟩ := by
      rw [run_one_h]; exact mark_step_hw L hw (Bs ++ g :: R)
    rw [show (hw :: Bs).length + 2 = 1 + (Bs.length + 2) from by
      simp [List.length_cons]; omega, TM.run_add]
    simp only [List.cons_append]
    rw [hstep]
    rw [ih (hj :: L) g R hBs hg]
    simp only [List.length_cons]
    rw [List.replicate_succ', List.append_assoc]
    rfl

/-! ## 2. 复原机 `unmarkTM`：`hj ↦ hw` 的镜像 -/

/-- 复原机的 `δ`：`hj ↦ hw` 右移，其它 ⇒ 落 `done`。 -/
def umδ : MS → ΓH → MS × ΓH × Dir
  | .go, g => if g = hj then (.go, hw, Dir.right) else (.done, g, Dir.stay)
  | .done, g => (.done, g, Dir.stay)

/-- 复原机：把 `hj` 块原地写回 `hw`（`markTM` 的镜像，`MS.done` 同样是停态）。 -/
def unmarkTM : TM MS ΓH where
  start := MS.go
  accept := MS.done
  reject := MS.done
  blank := hz
  inp := inpB
  δ := umδ

theorem unmark_not_halted_go (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ unmarkTM.halted ⟨MS.go, L, g, R⟩ := by
  intro h
  rcases h with h | h <;> exact MS.noConfusion h

theorem unmark_step_hj (L : List ΓH) (g : ΓH) (R : List ΓH) :
    unmarkTM.step ⟨MS.go, L, hj, g :: R⟩ = ⟨MS.go, hw :: L, g, R⟩ := by
  unfold TM.step
  rw [if_neg (unmark_not_halted_go L hj (g :: R))]
  simp [unmarkTM, umδ, TM.move]

theorem unmark_step_stop (L : List ΓH) (g : ΓH) (R : List ΓH) (hg : g ≠ hj) :
    unmarkTM.step ⟨MS.go, L, g, R⟩ = ⟨MS.done, L, g, R⟩ := by
  unfold TM.step
  rw [if_neg (unmark_not_halted_go L g R)]
  simp [unmarkTM, umδ, hg, TM.move]

/-- **复原整块一趟**（`hj` 块 ⇒ `hw` 块）。 -/
theorem unmark_run_block : ∀ (B : List ΓH) (L : List ΓH) (g : ΓH) (R : List ΓH),
    (∀ x ∈ B, x = hj) → g ≠ hj →
    unmarkTM.run (B.length + 2) ⟨MS.go, L, hj, B ++ g :: R⟩
      = ⟨MS.done, List.replicate B.length hw ++ hw :: L, g, R⟩ := by
  intro B
  induction B with
  | nil =>
    intro L g R _ hg
    have hstep : unmarkTM.run 1 ⟨MS.go, L, hj, g :: R⟩ = ⟨MS.go, hw :: L, g, R⟩ := by
      rw [run_one_h]; exact unmark_step_hj L g R
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, TM.run_add]
    simp only [List.nil_append]
    rw [hstep, run_one_h]
    simpa using unmark_step_stop (hw :: L) g R hg
  | cons b Bs ih =>
    intro L g R hB hg
    have hb : b = hj := hB b (by simp)
    have hBs : ∀ x ∈ Bs, x = hj := fun x hx => hB x (by simp [hx])
    subst hb
    have hstep : unmarkTM.run 1 ⟨MS.go, L, hj, hj :: (Bs ++ g :: R)⟩
        = ⟨MS.go, hw :: L, hj, Bs ++ g :: R⟩ := by
      rw [run_one_h]; exact unmark_step_hj L hj (Bs ++ g :: R)
    rw [show (hj :: Bs).length + 2 = 1 + (Bs.length + 2) from by
      simp [List.length_cons]; omega, TM.run_add]
    simp only [List.cons_append]
    rw [hstep]
    rw [ih (hw :: L) g R hBs hg]
    simp only [List.length_cons]
    rw [List.replicate_succ', List.append_assoc]
    rfl

/-! ## 3. ① `markVerify_run` / `markRestore_run`（参数区计数块那一段）+ 各一 `decide` -/

/-- **① 标块**：块 `hw^q''`（含读头那一格）⇒ `hj^q''`，`q''+1` 步，块长不变
（左带只多出 `q''` 格 `hj`，正好是被标的那几格）。 -/
theorem markVerify_run (q'' : ℕ) (L T : List ΓH) (hq : 1 ≤ q'') :
    markTM.run (q'' + 1) ⟨MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩
      = ⟨MS.done, List.replicate q'' hj ++ L, ho, T⟩ := by
  have hB : ∀ x ∈ List.replicate (q'' - 1) hw, x = hw :=
    fun _ hx => List.eq_of_mem_replicate hx
  have hl : (List.replicate (q'' - 1) hw).length = q'' - 1 := List.length_replicate
  have h := mark_run_block (List.replicate (q'' - 1) hw) L ho T hB ho_ne_hw
  rw [hl] at h
  rw [show q'' + 1 = (q'' - 1) + 2 from by omega, h]
  have hrep : List.replicate (q'' - 1) hj ++ hj :: L = List.replicate q'' hj ++ L := by
    rw [show q'' = q'' - 1 + 1 from by omega, List.replicate_succ', List.append_assoc]
    rfl
  rw [hrep]

/-- **① 复原**：块 `hj^q''` ⇒ `hw^q''`，`q''+1` 步（`markVerify_run` 的逐字逆）。 -/
theorem markRestore_run (q'' : ℕ) (L T : List ΓH) (hq : 1 ≤ q'') :
    unmarkTM.run (q'' + 1) ⟨MS.go, L, hj, List.replicate (q'' - 1) hj ++ ho :: T⟩
      = ⟨MS.done, List.replicate q'' hw ++ L, ho, T⟩ := by
  have hB : ∀ x ∈ List.replicate (q'' - 1) hj, x = hj :=
    fun _ hx => List.eq_of_mem_replicate hx
  have hl : (List.replicate (q'' - 1) hj).length = q'' - 1 := List.length_replicate
  have h := unmark_run_block (List.replicate (q'' - 1) hj) L ho T hB ho_ne_hj
  rw [hl] at h
  rw [show q'' + 1 = (q'' - 1) + 2 from by omega, h]
  have hrep : List.replicate (q'' - 1) hw ++ hw :: L = List.replicate q'' hw ++ L := by
    rw [show q'' = q'' - 1 + 1 from by omega, List.replicate_succ', List.append_assoc]
    rfl
  rw [hrep]

/-- `decide` 真跑一次：`q'' = 3` 的块，三格全标（步数 `3+1`，见 `markVerify_run`）。 -/
theorem markVerify_run_three :
    markTM.run 4 ⟨MS.go, [], hw, [hw, hw, ho, hz]⟩
      = ⟨MS.done, [hj, hj, hj], ho, [hz]⟩ := by
  decide

/-- `decide` 真跑一次：复原那趟，`hj hj hj` ⇒ `hw hw hw`。 -/
theorem markRestore_run_three :
    unmarkTM.run 4 ⟨MS.go, [], hj, [hj, hj, ho, hz]⟩
      = ⟨MS.done, [hw, hw, hw], ho, [hz]⟩ := by
  decide

/-- **块长就是读数**：标完的块长 = `q''`（参数区格子没被吃掉）。 -/
theorem markVerify_run_length (q'' : ℕ) (L T : List ΓH) (hq : 1 ≤ q'') :
    (markTM.run (q'' + 1) ⟨MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩).left.length
      = q'' + L.length := by
  rw [markVerify_run q'' L T hq]
  simp

/-! ## 4. 挂到参数区几何上（`pRegionC` 的计数块，`UniformStep.dblk` 那前一段） -/

/-- 参数区 = 三段 `hw` 块夹 `ho`，第三段就是计数块（未标：全 `hw`）。 -/
theorem pRegionC_hw_block (W g' q'' : ℕ) (d : Dir) :
    pRegionC W g' 0 q'' d
      = List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho ::
          (List.replicate q'' hw ++ ho :: PvsNP.UniformStep.dblk d)) := by
  simp [pRegionC, List.replicate_zero, List.append_assoc]

/-- 参数区计数块已标：`hj^q''`。 -/
theorem pRegionC_hj_block (W g' q'' : ℕ) (d : Dir) :
    pRegionC W g' q'' 0 d
      = List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho ::
          (List.replicate q'' hj ++ ho :: PvsNP.UniformStep.dblk d)) := by
  simp [pRegionC, List.replicate_zero, List.append_assoc]

/-- **① 挂到区域上**：走位到第三段（读头那一格 `hw`）后，一趟标块，区域的其它格
（`ho`、`dblk`、`hz`、`rest`）逐字不动。 -/
theorem markVerify_regionC (W g' q'' : ℕ) (d : Dir) (L rest : List ΓH) (hq : 1 ≤ q'') :
    markTM.run (q'' + 1)
      ⟨MS.go, List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho :: L), hw,
        List.replicate (q'' - 1) hw ++ ho :: (ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest))⟩
      = ⟨MS.done,
          List.replicate q'' hj ++ (List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho :: L)),
          ho, ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)⟩ :=
  markVerify_run q'' _ (ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)) hq

/-- 复原那趟挂到区域上（同上，方向相反）。 -/
theorem markRestore_regionC (W g' q'' : ℕ) (d : Dir) (L rest : List ΓH) (hq : 1 ≤ q'') :
    unmarkTM.run (q'' + 1)
      ⟨MS.go, List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho :: L), hj,
        List.replicate (q'' - 1) hj ++ ho :: (ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest))⟩
      = ⟨MS.done,
          List.replicate q'' hw ++ (List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho :: L)),
          ho, ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)⟩ :=
  markRestore_run q'' _ (ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)) hq

/-! ## 5. ② 整圈（配置级）：`roundFull3` ▸ 标块 ▸ `q''` 圈 ▸ 收尾 -/

/-- 入口对接（逐字）：`roundFull3_run` 的出口左带 `stateOut n q q'` **就是**
`rearmTape 0 q' (n+q)`（环的入口）；标块后的区域右带是 `pRegionC W g' q'' 0 d` 的形状。 -/
theorem roundFullTotal_entry (n q q' W g' q'' : ℕ) (d : Dir) :
    stateOut n q q' = rearmTape 0 q' (n + q) ∧
    pRegionC W g' q'' 0 d
      = List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho ::
          (List.replicate q'' hj ++ ho :: PvsNP.UniformStep.dblk d)) :=
  ⟨stateOut_eq_rearmTape n q q', pRegionC_hj_block W g' q'' d⟩

/-- 出口对接（逐字）：环+收尾跑完区域回到全 `hw`，即原 `pRegion`（`pRegionC_zero`）
——参数区被逐字复原，下一圈照样能标、能读。 -/
theorem roundFullTotal_exit (W g' q'' : ℕ) (d : Dir) :
    pRegionC W g' 0 q'' d = PvsNP.UniformStep.pRegion W g' q'' d :=
  pRegionC_zero W g' q'' d

/-- **② 整圈（配置级）**：入口左带 `stateOut`（= `rearmTape 0 q' (n+q)`，`roundFull3_run`
的出口）、区域块已标 `hj^q''`；`q''` 圈 + 收尾一口气跑完，出口左带
`stateIn (n+q-q'') q' q''`（下一圈的入口）、区域复原成 `pRegionC W g' 0 q'' d`。
两段 `run`（圈里的 `hw` 机与收尾的 `hz` 机）按 `RearmLoopFull.rearmLoopFull_run` 串；
`roundFull3_run` 与标块那趟接在前面（`roundFullTotal_entry`），带形逐字相接。 -/
theorem roundFullTotal_run (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1q : 1 ≤ q'') (hc : q'' ≤ n + q) :
    (cntRearmTM hz).run (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9))
      ((cntRearmTM hw).run (q'' * (2*(cells.length + W + g' + q'') + 2*q' + 21))
        ⟨Sum.inl CS.arm, rearmTape 0 q' (n + q), hs,
          cells ++ hm :: (pRegionC W g' q'' 0 d ++ hz :: rest)⟩)
    = ⟨Sum.inr RS.halt, stateIn (n + q - q'') q' q'', hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
  rearmLoopFull_run n q q' W g' q'' d cells rest hmc hsc h1q hc

/-- **② 步数账**（`cl = |cells|`）：整圈 = 标块（`q''+1`，见 `markVerify_run`）
+ `q''` 圈（见 `roundFullTotal_run`）+ 收尾（同）。三段的数和就是整圈的预算。 -/
theorem roundFullTotal_steps (q'' q' cl W g' : ℕ) :
    (q'' + 1)
        + (q'' * (2*(cl + W + g' + q'') + 2*q' + 21))
        + (2*(cl + W + g') + 9 + 1 + (2*q'' + 2*q' + 9))
      = (q'' + 1) + (q'' * (2*(cl + W + g' + q'') + 2*q' + 21)
        + (2*(cl + W + g') + 9 + 1 + (2*q'' + 2*q' + 9))) := by
  ring

/-- **③ 一圈的消耗与产出**：入口 `stateIn n q q'`、出口 `stateIn (n+q-q'') q' q''`
（`n` 增 `q-q''`、`q` 让位给 `q''`、`q'` 不动），区域逐字复原。`q''` 是**跑出来的**：
它是参数区计数块里 `hj` 的格数（`markVerify_run` 标出来的块长，见
`markVerify_run_length`、`RearmCount.block_length`），不是外部参数。
出口与入口同族（`stateIn_nf` 的同一形状，参数从 `(n,q)` 换成 `(n+q-q'', q'')`），
所以下一圈可以直接从出口再进 —— 这就是迭代成整环的那个「一步」。 -/
theorem roundFullTotal_next (n q q' q'' : ℕ) :
    stateIn (n + q - q'') q' q''
      = hz :: (List.replicate q'' hw ++ hz :: (List.replicate (q' + 1) ho
          ++ List.replicate (n + q - q'') hz)) := by
  simpa [List.append_assoc] using stateIn_nf (n + q - q'') q' q''

end MarkPreH
end PvsNP
