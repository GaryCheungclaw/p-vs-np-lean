import PvsNP.StepB

/-!
# T3 · 缺件 E 的消解：阶段 9▸10▸11 **不需要** `slotOut` 排布

`NOTES_T3_link_plan.md` §6 把「缺件 E」记成「格区布局二 → 布局一（`s o^k` → `slotOut`）」，
预估要一台「原地重排」机（150–250 行）。本文件证明**这台机不需要存在**：

`bridge3`（`GapBridge3.bridge3_run`）出口左文是 `s` 分隔的三摞
`b3Triple k₁ k₂ k₃ L = s :: o^(k₃+1) ++ (s :: o^(k₂+1) ++ (s :: o^(k₁+1) ++ L))`，
`stepB` 的中段（`sB4` = 阶段 9 ▸ 10 ▸ 11）入口左文是 `slotOut` 三摞。
差别只在**这三摞的内部**（`slotOut` 每摞多一个 `x` 标记和一段 `w` 填充）。

关键事实（`tail3_run`，左文 `L0` **全称量化**）：阶段 9（`moveRight`）、阶段 10（`copyRun`）、
阶段 11（`backToSep`）三台机**从不读携带左文的内部**——`moveRight` / `copyRun` 的左文参数是任意的，
`backToSep` 只在其入口拆出的 `A'' ++ b :: s :: L` 上工作，而那个 `s` 是 `copyRun` **自己新造**的
状态格分隔符。所以三摞是 `slotOut` 形还是 `s o^k` 形，对这三台机的 run 等式**毫无影响**。

判据：零 sorry、零新 axiom；`#eval` 实测见 `scratch/probe_slotfree.lean`。
-/

namespace PvsNP
namespace StepB

open PvsNP Lookup

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 64

/-! ## 1. 尾机：阶段 9▸10▸11（不含 7/8，左文留成变量） -/

/-- 阶段 9▸10▸11：`moveRight ▸ copyRun ▸ backToSep`。 -/
def tail3 : TM ((Fin 4 ⊕ Fin 10) ⊕ Fin 3) ΓL :=
  (StepMove.moveRight.seq StepWrite.copyRun).seq StepBack.backToSep

theorem tail3_start : tail3.start = Sum.inl (Sum.inl (0 : Fin 4)) := rfl
theorem tail3_accept : tail3.accept = Sum.inr (1 : Fin 3) := rfl
theorem tail3_reject : tail3.reject = Sum.inr (2 : Fin 3) := rfl

/-- 步数：`moveRight` 的 + 交接 + `copyRun` 的 + 交接 + `backToSep` 的（形状见各定理）。 -/
def tail3steps (npad u pad2 kk : ℕ) : ℕ :=
  (npad + u + 3) + 1 + Carry.csteps kk pad2 + 1 + (kk + 3)

/-! ## 2. 主定理：左文任意 -/

/-- **`tail3_run`**：阶段 9▸10▸11 的 run 等式，携带左文 `L0` **任意**。

入口：头压在格区游标 `x` 上，右文是阶段 9 的入口格（本格填充 `w^npad o^(u+1)`，下一格外是
`w^pad2 s` 目标格 + 源段 `encU kk`）。出口：新状态写进格区（`slotOut kk pad2` 形），
头回到锚点 `s` 右边一格（`o`），携带左文原样留在最左边（远端），前面多出 `s` 分隔与
`(w^npad o^(u+1)).reverse ++ z` 那一段。

这就是「缺件 E 不需要」的定量陈述。 -/
theorem tail3_run (npad u pad2 kk : ℕ) (L0 R : List ΓL) (h4 : kk + 2 ≤ pad2) :
    tail3.run (tail3steps npad u pad2 kk)
        ⟨Sum.inl (Sum.inl (0 : Fin 4)), L0, x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
            (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩
      = ⟨Sum.inr (1 : Fin 3),
          s :: (List.replicate (pad2 - (kk + 1)) w ++
            (x :: (List.replicate (kk + 1) o ++
              ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L0)))),
          o, List.replicate kk o ++ z :: R⟩
    ∧ ∀ i < tail3steps npad u pad2 kk,
        (tail3.run i ⟨Sum.inl (Sum.inl (0 : Fin 4)), L0, x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
            (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state ≠ tail3.accept
        ∧ (tail3.run i ⟨Sum.inl (Sum.inl (0 : Fin 4)), L0, x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
            (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state
            ≠ tail3.reject := by
  set left4 : List ΓL :=
    (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L0 with hleft4
  have hmv : StepMove.moveRight.run (npad + u + 3)
      ⟨(0 : Fin 4), L0, x,
        List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
          (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩
      = ⟨2, left4, x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩ := by
    simpa [hleft4] using
      StepMove.moveRight_run npad u L0
        (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))
  have hmvs : ∀ i < npad + u + 3,
      (StepMove.moveRight.run i ⟨(0 : Fin 4), L0, x,
        List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
          (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state
          ≠ StepMove.moveRight.accept
      ∧ (StepMove.moveRight.run i ⟨(0 : Fin 4), L0, x,
        List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
          (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state
          ≠ StepMove.moveRight.reject := by
    intro i hi
    have h := PhaseSafe.moveRight_run_state npad u L0
      (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)) i (by omega)
    simpa [StepMove.moveRight] using h
  have hcp := Carry.copyRun_slot kk pad2 left4 R h4
  have hcps : ∀ i < Carry.csteps kk pad2,
      (StepWrite.copyRun.run i ⟨(0 : Fin 10), left4,
        x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩).state
          ≠ StepWrite.copyRun.accept
      ∧ (StepWrite.copyRun.run i ⟨(0 : Fin 10), left4,
        x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩).state
          ≠ StepWrite.copyRun.reject := by
    intro i hi
    have h := Carry.copyRun_slot_state kk pad2 left4 R h4 i hi
    simpa [StepWrite.copyRun] using h
  -- 阶段 9▸10
  have h45 := Search5Run.seq_round StepMove.moveRight StepWrite.copyRun rfl
    ⟨(0 : Fin 4), L0, x,
      List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
        (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩
    (npad + u + 3)
    ⟨(2 : Fin 4), left4, x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩
    (by simpa [hleft4] using hmv) (by simpa [hleft4] using hmvs) rfl (Carry.csteps kk pad2)
    ⟨(8 : Fin 10), Carry.slotOut kk pad2 left4, z, R⟩ hcp hcps
  -- 阶段 11
  set L5 : List ΓL := List.replicate (pad2 - (kk + 1)) w ++
      (x :: (List.replicate (kk + 1) o ++ left4)) with hL5
  have hAs : ∀ c ∈ List.replicate kk o, c ≠ s := by
    intro c hc
    have hc' : c = o := (List.mem_replicate.mp hc).2
    subst hc'
    exact (by decide : o ≠ s)
  have hbs : StepBack.backToSep.run (kk + 3)
      ⟨(0 : Fin 3), Carry.slotOut kk pad2 left4, z, R⟩
      = ⟨1, s :: L5, o, List.replicate kk o ++ z :: R⟩ := by
    rw [slotOut_split]
    have h := StepBack.backToSep_run (List.replicate kk o) o L5 R z hAs
      (by decide : z ≠ s) (by decide : o ≠ s)
    simpa [List.reverse_replicate] using h
  have hbss : ∀ i < kk + 3,
      (StepBack.backToSep.run i
        ⟨(0 : Fin 3), Carry.slotOut kk pad2 left4, z, R⟩).state
          ≠ StepBack.backToSep.accept
      ∧ (StepBack.backToSep.run i
        ⟨(0 : Fin 3), Carry.slotOut kk pad2 left4, z, R⟩).state
          ≠ StepBack.backToSep.reject := by
    intro i hi
    have h := BackSafe.backToSep_run_state (List.replicate kk o) o L5 R z hAs
      (by decide : z ≠ s) (by decide : o ≠ s) i
      (by simp only [List.length_replicate]; omega)
    simpa [StepBack.backToSep, slotOut_split] using h
  have h := Search5Run.seq_round (StepMove.moveRight.seq StepWrite.copyRun)
    StepBack.backToSep rfl
    ⟨Sum.inl (0 : Fin 4), L0, x,
      List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
        (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩
    (npad + u + 3 + 1 + Carry.csteps kk pad2)
    ⟨Sum.inr (8 : Fin 10), Carry.slotOut kk pad2 left4, z, R⟩
    h45.1 h45.2 rfl (kk + 3)
    ⟨(1 : Fin 3), s :: L5, o, List.replicate kk o ++ z :: R⟩ hbs hbss
  refine ⟨?_, ?_⟩
  · simpa [tail3, tail3steps, hleft4, hL5, List.append_assoc] using h.1
  · intro i hi
    have hi' : i < (npad + u + 3 + 1 + Carry.csteps kk pad2) + 1 + (kk + 3) := by
      simpa [tail3steps] using hi
    exact h.2 i hi'

/-! ## 3. `bridge3` 出口的三摞：原样喂进尾机 -/

/-- `bridge3`（`GapBridge3.bridge3_run`）出口的左文三摞：`s` 分隔、**无** `x` 标记、**无** `w` 填充。 -/
def b3Triple (k1 k2 k3 : ℕ) (L : List ΓL) : List ΓL :=
  s :: (List.replicate (k3 + 1) o ++ (s :: (List.replicate (k2 + 1) o ++
    (s :: (List.replicate (k1 + 1) o ++ L)))))

/-- **`tail3_run_b3`**：相位 9▸10▸11 直接接受 `bridge3` 的三摞（`b3Triple`），无需任何重排。

句子与 `tail3_run` 逐字相同，只是把 `L0` 取成 `b3Triple k₁ k₂ k₃ L`——即
`GapBridge3.bridge3_run` 出口左文。**这就是缺件 E 的消解**：`bridge3` 的出口左文直接可作
阶段 9 的入口左文。 -/
theorem tail3_run_b3 (k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h4 : kk + 2 ≤ pad2) :
    tail3.run (tail3steps npad u pad2 kk)
        ⟨Sum.inl (Sum.inl (0 : Fin 4)), b3Triple k1 k2 k3 L, x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
            (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩
      = ⟨Sum.inr (1 : Fin 3),
          s :: (List.replicate (pad2 - (kk + 1)) w ++
            (x :: (List.replicate (kk + 1) o ++
              ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z ::
                b3Triple k1 k2 k3 L)))),
          o, List.replicate kk o ++ z :: R⟩
    ∧ ∀ i < tail3steps npad u pad2 kk,
        (tail3.run i ⟨Sum.inl (Sum.inl (0 : Fin 4)), b3Triple k1 k2 k3 L, x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
            (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state ≠ tail3.accept
        ∧ (tail3.run i ⟨Sum.inl (Sum.inl (0 : Fin 4)), b3Triple k1 k2 k3 L, x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
            (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state
            ≠ tail3.reject :=
  tail3_run npad u pad2 kk (b3Triple k1 k2 k3 L) R h4

/-- **`tail3_run_b3_safe`**：上条的「全程不停机」那一半（外层 `seq` 的 side condition）。 -/
theorem tail3_run_b3_safe (k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h4 : kk + 2 ≤ pad2) (i : ℕ) (hi : i < tail3steps npad u pad2 kk) :
    (tail3.run i ⟨Sum.inl (Sum.inl (0 : Fin 4)), b3Triple k1 k2 k3 L, x,
      List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
        (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state ≠ tail3.accept
    ∧ (tail3.run i ⟨Sum.inl (Sum.inl (0 : Fin 4)), b3Triple k1 k2 k3 L, x,
      List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
        (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state
        ≠ tail3.reject :=
  (tail3_run_b3 k1 k2 k3 npad u pad2 kk L R h4).2 i hi

/-! ## 4. 一致性：把 `L0` 取回 `slotOut` 三摞，尾机出口与 `stepBOut` **逐字相同**

这条不是新结论，是**核对**：说明 `tail3_run` 是把 `stepB` 尾段（`sB4`▸`sB5`▸`stepB`）
去掉前段 7/8 后的**精确推广**——同一个机器、同一个出口，只是左文从「`slotOut` 三摞」
放宽成「任意 `L0`」。这样才敢说「`slotOut` 排布不是必要的」，而不是「换了台机」。 -/
theorem tail3_run_slotOut (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h4 : kk + 2 ≤ pad2) :
    tail3.run (tail3steps npad u pad2 kk)
        ⟨Sum.inl (Sum.inl (0 : Fin 4)),
          Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (L1 k L))), x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
            (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩
      = ⟨Sum.inr (1 : Fin 3),
          (stepBOut k pad1 k1 k2 k3 npad u pad2 kk L R).left, o,
          (stepBOut k pad1 k1 k2 k3 npad u pad2 kk L R).right⟩ := by
  have h := (tail3_run npad u pad2 kk
    (Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (L1 k L))))
    R h4).1
  simpa [stepBOut, L1, List.append_assoc] using h

/-! ## 5. `#eval` 小实例（真跑一遍，逐格核对） -/

open PvsNP.GapBridge3

/-- 尾机步数（`npad=1, u=0, pad2=3, kk=0`）：`moveRight` + 交接 + `copyRun` + 交接 + `backToSep`。 -/
example : tail3steps 1 0 3 0 = 4 + 1 + 25 + 1 + 3 := by decide

/-- **真跑**：左文取 `bridge3` 三摞（`k₁=k₂=k₃=0`、`L=[]`），尾机落点逐格对上 `tail3_run_b3`。 -/
example : tail3.run (tail3steps 1 0 3 0)
    ⟨Sum.inl (Sum.inl (0 : Fin 4)), b3Triple 0 0 0 [], x,
      List.replicate 1 w ++ List.replicate 1 o ++ z ::
        (List.replicate 3 w ++ s :: (Lookup.encU 0 ++ []))⟩
    = ⟨Sum.inr (1 : Fin 3),
        s :: (List.replicate (3 - (0 + 1)) w ++
          (x :: (List.replicate (0 + 1) o ++
            ((List.replicate 1 w ++ List.replicate 1 o).reverse ++ z ::
              b3Triple 0 0 0 [])))),
        o, List.replicate 0 o ++ z :: []⟩ := by
  decide

/-- **真跑**：左文取一条**完全不像** `slotOut` 的串，出口照样逐字符合 `tail3_run`（`L0` 任意）。 -/
example : tail3.run (tail3steps 1 0 3 0)
    ⟨Sum.inl (Sum.inl (0 : Fin 4)), [o, o, s, w, x, s], x,
      List.replicate 1 w ++ List.replicate 1 o ++ z ::
        (List.replicate 3 w ++ s :: (Lookup.encU 0 ++ []))⟩
    = ⟨Sum.inr (1 : Fin 3),
        s :: (List.replicate (3 - (0 + 1)) w ++
          (x :: (List.replicate (0 + 1) o ++
            ((List.replicate 1 w ++ List.replicate 1 o).reverse ++ z ::
              [o, o, s, w, x, s])))),
        o, List.replicate 0 o ++ z :: []⟩ := by
  decide

end StepB
end PvsNP

#print axioms PvsNP.StepB.tail3_run
#print axioms PvsNP.StepB.tail3_run_b3
#print axioms PvsNP.StepB.tail3_run_slotOut
