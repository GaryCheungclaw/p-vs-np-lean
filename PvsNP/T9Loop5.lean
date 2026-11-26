import PvsNP.T9Loop4

/-!
# T9 · 总装第五批：`mmInGen` —— 状态格 / 镜像格**解耦**

## 为什么要有这一批

第四批（`PvsNP/T9Loop4.lean`）把「一轮」做成了复合机 `roundTM = mirrorWrite ▸ seekSlot`，
但留下一条**硬边界**（`round_closed_iff` 不是修辞，是真结论）：

* `mirrorWrite` 的入口定理（`T9B2.mmIn` / `T9B2.mm_run`）**只有一个 `m`**：
  状态格与镜像格被绑成同值。
* 而一轮跑完，镜像格变成新状态 `m'`、状态格还是老的 `m`。
* 于是「下一轮能不能原样喂进去」⟺ `m = m'`：**状态真变了就接不上**。

本文件把入口一般化成 `mmInGen W q mir src`：状态格 `q`、镜像格 `mir`、源段 `src`
三个**独立**参数。于是：

| 交付 | 名字 |
|---|---|
| 解耦入口 / 出口 / 步数 | `mmInGen` / `mmOutGen` / `mmStepsGen` |
| 走完整条 `markMirror`（run + 步数账 + 全程不停机） | `mmGen_run` / `mmGen_safe` |
| 刷新机整条链（`markMirror ▸ slotWriteS`，解耦） | `mwGen_run` |
| 一轮的真不变量（**无** `m = m'` 前提） | `roundGenInv` / `roundGen_run` |
| 下一轮接得上（**无条件**） | `roundGen_feeds_next` |
| `k = 3` 真跑 + 步数账 | `roundGen3_run` / `roundGen3_steps_bound` |

**旧定理一条不动**：`T9B2.mmIn` / `T9B2.mm_run` 仍在原处，但已被 `mmInGen` **取代**
（`mmInGen_self` 说它是 `q = mir = m` 的特例）；`T9C.round_closed_iff` 仍在原处，
但它描述的**边界已解除**（`roundGen_feeds_next`：解耦后接得上不需要那条条件；
`roundGen_needs_decoupling`：不改参数时带子确实变，所以解耦是必需的）。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9D

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep slotWriteS swsSteps slotWriteS_run slotWriteS_run_state eraseSlot)
open PvsNP.T9B2 (markMirror markMirror_accept markMirror_reject mmSteps mmIn mmOut mm_run
  mm_walk0 mm_walk1 mm_step_z0_g eq_of_mem_replicate rep_succ_cons mirrorWrite mwSteps
  mirrorWrite_seam seekSlot seekSlot_accept seekSlot_reject skSteps skIn skOut sk_run
  skIn_unfold sk_two01 sk_from_s12 skF_o skF_z skF_w scRest mCell mCell_len mCell_map)
open PvsNP.T9C (QMW roundTM roundTM_start roundTM_accept roundSteps roundSuf roundMid
  roundInv round_cursor_home round_src_untouched mwOut swOut encU_cons mw_run round_run
  round_tape_idem round_closed_iff mm_safe sk_safe encCellW_inj)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-! ## 1. 解耦入口 / 出口 / 步数

入口带子（头在状态格第一个 `o` 上）：

`s │ L₀ │ ⟨o⟩ o^q z w^(W-q-2) │ s │ o^(mir+1) z w^(W-mir-2) │ s │ o^(src+1) z │ R`

三段独立：**状态格 `q`**、**镜像格 `mir`**、**源段 `src`**。
旧 `mmIn W m m'` 就是 `q = mir = m`、`src = m'` 的情形（`mmInGen_self`）。
-/

/-- 解耦入口：状态格 `q`、镜像格 `mir`、源段 `src` 三个独立参数。 -/
def mmInGen (W q mir src : ℕ) (L R : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(0 : Fin 4), s :: L, o,
    List.replicate q o ++ z :: (List.replicate (W - (q + 2)) w ++ s ::
      (List.replicate (mir + 1) o ++ z :: (List.replicate (W - (mir + 2)) w ++ s ::
        (Lookup.encU src ++ R))))⟩

/-- 解耦出口：镜像格的 `z` 已涂成 `x`，头站在 `x` 上，左边是走过的两格（反序）。 -/
def mmOutGen (W q mir src : ℕ) (L R : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(2 : Fin 4), List.replicate (mir + 1) o ++ s :: (List.replicate (W - (q + 2)) w ++
      z :: (List.replicate (q + 1) o ++ s :: L)), x,
    List.replicate (W - (mir + 2)) w ++ s :: (Lookup.encU src ++ R)⟩

/-- 步数：**只依赖镜像格 `mir`**（状态格那段的长度被填充长度抵消）。 -/
def mmStepsGen (W mir : ℕ) : ℕ := W + mir + 3

/-! ## 2. 实测（先量形状，再写定理） -/

-- `W = 6, q = 1, mir = 2, src = 3`：`mmStepsGen 6 2 = 11` 步。
#eval (let c := markMirror.run (mmStepsGen 6 2) (mmInGen 6 1 2 3 [] [])
  (c.left, c.head, c.right, repr c.state))

-- `W = 6, q = 4, mir = 0, src = 1`（状态格比镜像格长很多）：`mmStepsGen 6 0 = 9` 步。
#eval (let c := markMirror.run (mmStepsGen 6 0) (mmInGen 6 4 0 1 [w] [y])
  (c.left, c.head, c.right, repr c.state))

-- 填充为 0 的一支：`W = 3, q = 1, mir = 1`，`mmStepsGen 3 1 = 7` 步。
#eval (let c := markMirror.run (mmStepsGen 3 1) (mmInGen 3 1 1 2 [] [])
  (c.left, c.head, c.right, repr c.state))

/-! ## 3. `mmGen_run`：走完整条 `markMirror`

拆成两段引理（每段都与具体参数无关）：

* `mmGen_phaseA`：`0` 相数过状态格 `o^(q+1)`，头落到状态格的 `z`；
* `mmGen_phaseB'`：从状态格的 `z` 出发，`1` 相走填充 + `s` + 镜像格 `o^(mir+1)`，
  涂 `x`，同时给出「倒数第二步还在 `1` 相」（安全证明要用）。

两段拼起来 `(q+1) + (W-(q+2)) + mir + 4 = W + mir + 3 = mmStepsGen W mir`。 -/

/-- **`0` 相段**：状态格 `o^(q+1)` 数完，头落在状态格的 `z` 上（`q+1` 步）。 -/
theorem mmGen_phaseA (q : ℕ) (L Y : List ΓL) :
    markMirror.run (q + 1) ⟨(0 : Fin 4), s :: L, o, List.replicate q o ++ z :: Y⟩
      = ⟨(0 : Fin 4), List.replicate (q + 1) o ++ s :: L, z, Y⟩ := by
  have h := mm_walk0 (List.replicate q o) (fun c hc => eq_of_mem_replicate hc) (s :: L) o rfl
    (z :: Y)
  simp only [List.length_replicate, List.reverse_replicate, List.headD, List.tailD] at h
  rw [h, PvsNP.T9B2.rep_cons_succ]

/-- **`1` 相段（主体 + 倒数第二步）**：从状态格的 `z`（状态 `0`）出发，走填充「全 `w`」+
`s` + 镜像格 `o^(mir+1)`，涂 `x`。

* 跑 `f.length + mir + 3` 步：状态 `1`、头站在镜像格 `z` 上；
* 跑 `f.length + mir + 4` 步：状态 `2`（accept）、头站在 `x` 上。 -/
theorem mmGen_phaseB' : ∀ (f : List ΓL), (∀ c ∈ f, c = w) →
    ∀ (mir : ℕ) (Z X : List ΓL),
      markMirror.run (f.length + mir + 3)
          ⟨(0 : Fin 4), Z, z, f ++ s :: (List.replicate (mir + 1) o ++ z :: X)⟩
        = ⟨(1 : Fin 4), List.replicate (mir + 1) o ++ s :: (f.reverse ++ z :: Z), z, X⟩
      ∧ markMirror.run (f.length + mir + 4)
          ⟨(0 : Fin 4), Z, z, f ++ s :: (List.replicate (mir + 1) o ++ z :: X)⟩
        = ⟨(2 : Fin 4), List.replicate (mir + 1) o ++ s :: (f.reverse ++ z :: Z), x, X⟩
  | [], _, mir, Z, X => by
    have hz : markMirror.run 1
        ⟨(0 : Fin 4), Z, z, s :: (List.replicate (mir + 1) o ++ z :: X)⟩
        = ⟨(1 : Fin 4), z :: Z, s, List.replicate (mir + 1) o ++ z :: X⟩ :=
      mm_step_z0_g Z (s :: (List.replicate (mir + 1) o ++ z :: X))
    have hw : markMirror.run ((List.replicate (mir + 1) o).length + 1)
        ⟨(1 : Fin 4), z :: Z, s, List.replicate (mir + 1) o ++ (z :: X)⟩
        = ⟨(1 : Fin 4), (List.replicate (mir + 1) o).reverse ++ s :: z :: Z, z, X⟩ := by
      have h := mm_walk1 (List.replicate (mir + 1) o)
        (fun c hc => Or.inl (eq_of_mem_replicate hc)) (z :: Z) s (Or.inr (Or.inr rfl)) (z :: X)
      simpa only [List.headD, List.tailD] using h
    have h1 : markMirror.run (mir + 3)
        ⟨(0 : Fin 4), Z, z, s :: (List.replicate (mir + 1) o ++ z :: X)⟩
        = ⟨(1 : Fin 4), List.replicate (mir + 1) o ++ s :: z :: Z, z, X⟩ := by
      rw [show mir + 3 = 1 + ((List.replicate (mir + 1) o).length + 1) by
        simp only [List.length_replicate]; omega, TM.run_add, hz, hw]
      simp only [List.reverse_replicate]
    have h2 : markMirror.run (mir + 4)
        ⟨(0 : Fin 4), Z, z, s :: (List.replicate (mir + 1) o ++ z :: X)⟩
        = ⟨(2 : Fin 4), List.replicate (mir + 1) o ++ s :: z :: Z, x, X⟩ := by
      rw [show mir + 4 = (mir + 3) + 1 by omega, TM.run_add, h1]
      exact PvsNP.T9B2.mm_step_fin _ _
    refine ⟨?_, ?_⟩
    · simpa only [List.nil_append, List.reverse_nil, List.length_nil, Nat.zero_add] using h1
    · simpa only [List.nil_append, List.reverse_nil, List.length_nil, Nat.zero_add] using h2
  | c :: t, hall, mir, Z, X => by
    have hc : c = w := hall c (by simp)
    subst hc
    simp only [List.cons_append]
    have hz : markMirror.run 1
        ⟨(0 : Fin 4), Z, z, w :: (t ++ (s :: (List.replicate (mir + 1) o ++ z :: X)))⟩
        = ⟨(1 : Fin 4), z :: Z, w,
            t ++ (s :: (List.replicate (mir + 1) o ++ z :: X))⟩ :=
      mm_step_z0_g Z (w :: (t ++ (s :: (List.replicate (mir + 1) o ++ z :: X))))
    have hw : markMirror.run (t.length + 2 + mir + 1)
        ⟨(1 : Fin 4), z :: Z, w, t ++ (s :: (List.replicate (mir + 1) o ++ z :: X))⟩
        = ⟨(1 : Fin 4), (t ++ s :: List.replicate (mir + 1) o).reverse ++ w :: z :: Z, z, X⟩ := by
      have ht : ∀ d ∈ t, d = w := fun d hd => hall d (by simp [hd])
      have h := mm_walk1 (t ++ s :: List.replicate (mir + 1) o)
        (by
          intro d hd
          simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with h | h | h
          · exact Or.inr (Or.inl (ht d h))
          · subst h; exact Or.inr (Or.inr rfl)
          · exact Or.inl (eq_of_mem_replicate h))
        (z :: Z) w (Or.inr (Or.inl rfl)) (z :: X)
      have hlen : (t ++ s :: List.replicate (mir + 1) o).length + 1 = t.length + 2 + mir + 1 := by
        simp only [List.length_append, List.length_cons, List.length_replicate]; omega
      simpa only [List.headD, List.tailD, List.cons_append, List.append_assoc, hlen] using h
    have h1 : markMirror.run ((w :: t).length + mir + 3)
        ⟨(0 : Fin 4), Z, z, w :: (t ++ (s :: (List.replicate (mir + 1) o ++ z :: X)))⟩
        = ⟨(1 : Fin 4), List.replicate (mir + 1) o ++ s :: ((w :: t).reverse ++ z :: Z),
            z, X⟩ := by
      rw [show (w :: t).length + mir + 3 = 1 + (t.length + 2 + mir + 1) by
        simp only [List.length_cons]; omega, TM.run_add, hz, hw]
      simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate,
        List.cons_append, List.append_assoc, List.nil_append]
    have h2 : markMirror.run ((w :: t).length + mir + 4)
        ⟨(0 : Fin 4), Z, z, w :: (t ++ (s :: (List.replicate (mir + 1) o ++ z :: X)))⟩
        = ⟨(2 : Fin 4), List.replicate (mir + 1) o ++ s :: ((w :: t).reverse ++ z :: Z),
            x, X⟩ := by
      rw [show (w :: t).length + mir + 4 = ((w :: t).length + mir + 3) + 1 by omega,
        TM.run_add, h1]
      exact PvsNP.T9B2.mm_step_fin _ _
    exact ⟨h1, h2⟩

/-- 旧入口是解耦入口的特例（`q = mir = m`）——旧定理没删，只是被**取代**。 -/
theorem mmInGen_self (W m m' : ℕ) (L R : List ΓL) :
    mmInGen W m m m' L R = PvsNP.T9B2.mmIn W m m' L R := by
  simp [mmInGen, PvsNP.T9B2.mmIn, Lookup.encU, List.append_assoc]

/-- 解耦步数与旧步数在 `q = mir` 时一致。 -/
theorem mmStepsGen_eq (W mir : ℕ) : mmStepsGen W mir = PvsNP.T9B2.mmSteps W mir := by
  simp only [mmStepsGen, PvsNP.T9B2.mmSteps]

/-- **倒数第二步还在 `1` 相**（安全证明要用）。 -/
theorem mmGen_pred_state (W q mir src : ℕ) (hqW : q + 2 ≤ W) (L R : List ΓL) :
    (markMirror.run (mmStepsGen W mir - 1) (mmInGen W q mir src L R)).state = (1 : Fin 4) := by
  have hA : markMirror.run (q + 1) (mmInGen W q mir src L R)
      = ⟨(0 : Fin 4), List.replicate (q + 1) o ++ s :: L, z,
          List.replicate (W - (q + 2)) w ++ s :: (List.replicate (mir + 1) o ++ z ::
            (List.replicate (W - (mir + 2)) w ++ s :: (Lookup.encU src ++ R)))⟩ := by
    simpa only [mmInGen] using mmGen_phaseA q L (List.replicate (W - (q + 2)) w ++ s ::
      (List.replicate (mir + 1) o ++ z :: (List.replicate (W - (mir + 2)) w ++
        s :: (Lookup.encU src ++ R))))
  have hB := (mmGen_phaseB' (List.replicate (W - (q + 2)) w)
    (fun c hc => eq_of_mem_replicate hc) mir (List.replicate (q + 1) o ++ s :: L)
    (List.replicate (W - (mir + 2)) w ++ s :: (Lookup.encU src ++ R))).1
  simp only [List.length_replicate] at hB
  rw [show mmStepsGen W mir - 1 = (q + 1) + ((W - (q + 2)) + mir + 3) by
    simp only [mmStepsGen]; omega, TM.run_add, hA, hB]

/-- **`markMirror` 全程不停机（解耦）**：`mmStepsGen` 步之内，除终点外都不进 accept/reject。 -/
theorem mmGen_safe (W q mir src : ℕ) (hqW : q + 2 ≤ W) (L R : List ΓL) :
    ∀ i < mmStepsGen W mir,
      (markMirror.run i (mmInGen W q mir src L R)).state ≠ markMirror.accept
        ∧ (markMirror.run i (mmInGen W q mir src L R)).state ≠ markMirror.reject := by
  intro i hi
  have hnh : ¬ markMirror.halted
      (markMirror.run (mmStepsGen W mir - 1) (mmInGen W q mir src L R)) := by
    have hst := mmGen_pred_state W q mir src hqW L R
    simp only [TM.halted, hst, markMirror_accept, markMirror_reject]
    rintro (h | h) <;> exact absurd h (by decide)
  have h := TM.not_halted_run_le markMirror (i := i) (k := mmStepsGen W mir - 1) (by omega) hnh
  simp only [TM.halted] at h
  exact ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩

/-- **`markMirror` 主定理（解耦）**：状态格 `q`、镜像格 `mir`、源段 `src` 三个独立参数，
跑 `W + mir + 3` 步（**与 `q` 无关**）。 -/
theorem mmGen_run (W q mir src : ℕ) (hqW : q + 2 ≤ W) (L R : List ΓL) :
    markMirror.run (mmStepsGen W mir) (mmInGen W q mir src L R) = mmOutGen W q mir src L R := by
  have hA : markMirror.run (q + 1) (mmInGen W q mir src L R)
      = ⟨(0 : Fin 4), List.replicate (q + 1) o ++ s :: L, z,
          List.replicate (W - (q + 2)) w ++ s :: (List.replicate (mir + 1) o ++ z ::
            (List.replicate (W - (mir + 2)) w ++ s :: (Lookup.encU src ++ R)))⟩ := by
    simpa only [mmInGen] using mmGen_phaseA q L (List.replicate (W - (q + 2)) w ++ s ::
      (List.replicate (mir + 1) o ++ z :: (List.replicate (W - (mir + 2)) w ++
        s :: (Lookup.encU src ++ R))))
  have hB := (mmGen_phaseB' (List.replicate (W - (q + 2)) w)
    (fun c hc => eq_of_mem_replicate hc) mir (List.replicate (q + 1) o ++ s :: L)
    (List.replicate (W - (mir + 2)) w ++ s :: (Lookup.encU src ++ R))).2
  simp only [List.length_replicate] at hB
  have hsteps : mmStepsGen W mir = (q + 1) + ((W - (q + 2)) + mir + 4) := by
    simp only [mmStepsGen]; omega
  rw [hsteps, TM.run_add, hA, hB]
  simp [mmOutGen, List.reverse_replicate]

/-! ## 4. 刷新机整条链（`markMirror ▸ slotWriteS`，解耦）

`mirrorWrite` 的第二段 `slotWriteS` **只看镜像格的值 `mir` 与源段的值 `src`**，
状态格 `q` 根本不进它的入口——所以解耦在物理上没有任何阻碍（这正是本批要确认的事）。 -/

/-- 刷新机入口（`mmInGen` 提进 `mirrorWrite` 的状态类型）。 -/
def mwGenIn (W q mir src : ℕ) (L R : List ΓL) : Cfg (Fin 4 ⊕ (Fin 5 ⊕ (Fin 6 ⊕ Fin 10))) ΓL :=
  ⟨Sum.inl (mmInGen W q mir src L R).state, (mmInGen W q mir src L R).left,
    (mmInGen W q mir src L R).head, (mmInGen W q mir src L R).right⟩

/-- 刷新机出口（新格装好 `src`，头停在源段终止符 `z` 上）。 -/
def mwGenOut (W q mir src : ℕ) (L R : List ΓL) : Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inr (Sum.inr (8 : Fin 10)),
    PvsNP.Carry.slotOut src (W - 1) (s :: (List.replicate (W - (q + 2)) w ++ z ::
      (List.replicate (q + 1) o ++ s :: L))), z, R⟩

/-- 刷新机出口提进 `mirrorWrite` 的状态类型（`slotWriteS` 那半边）。 -/
def mwGenOutC (W q mir src : ℕ) (L R : List ΓL) :
    Cfg (Fin 4 ⊕ (Fin 5 ⊕ (Fin 6 ⊕ Fin 10))) ΓL :=
  ⟨Sum.inr (mwGenOut W q mir src L R).state, (mwGenOut W q mir src L R).left,
    (mwGenOut W q mir src L R).head, (mwGenOut W q mir src L R).right⟩

/-- 刷新机步数：`markMirror` 段 + 交接 1 步 + `slotWriteS` 段。 -/
def mwStepsGen (W mir src : ℕ) : ℕ := mmStepsGen W mir + 1 + swsSteps mir src W

/-- **刷新机跑完（解耦）**：`mwStepsGen` 步、出口 `mwGenOut`、全程不停机。 -/
theorem mwGen_run (W q mir src : ℕ) (hqW : q + 2 ≤ W) (hmW : mir + 2 ≤ W)
    (hsW : src + 2 ≤ W - 1) (L R : List ΓL) :
    mirrorWrite.run (mwStepsGen W mir src) (mwGenIn W q mir src L R) = mwGenOutC W q mir src L R
      ∧ ∀ i < mwStepsGen W mir src,
          (mirrorWrite.run i (mwGenIn W q mir src L R)).state ≠ mirrorWrite.accept
            ∧ (mirrorWrite.run i (mwGenIn W q mir src L R)).state ≠ mirrorWrite.reject := by
  have hsrun : slotWriteS.run (swsSteps mir src W)
      ⟨Sum.inl eraseSlot.start, (mmOutGen W q mir src L R).left, (mmOutGen W q mir src L R).head,
        (mmOutGen W q mir src L R).right⟩
      = mwGenOut W q mir src L R :=
    slotWriteS_run W mir src (List.replicate (W - (q + 2)) w ++ z ::
      (List.replicate (q + 1) o ++ s :: L)) R hmW hsW
  have hsnsafe : ∀ i < swsSteps mir src W,
      (slotWriteS.run i ⟨Sum.inl eraseSlot.start, (mmOutGen W q mir src L R).left,
        (mmOutGen W q mir src L R).head, (mmOutGen W q mir src L R).right⟩).state
          ≠ slotWriteS.accept ∧
      (slotWriteS.run i ⟨Sum.inl eraseSlot.start, (mmOutGen W q mir src L R).left,
        (mmOutGen W q mir src L R).head, (mmOutGen W q mir src L R).right⟩).state
          ≠ slotWriteS.reject :=
    slotWriteS_run_state W mir src (List.replicate (W - (q + 2)) w ++ z ::
      (List.replicate (q + 1) o ++ s :: L)) R hmW hsW
  exact seq_round markMirror slotWriteS (by rfl) (mmInGen W q mir src L R) (mmStepsGen W mir)
    (mmOutGen W q mir src L R) (mmGen_run W q mir src hqW L R) (mmGen_safe W q mir src hqW L R)
    rfl (swsSteps mir src W) (mwGenOut W q mir src L R) hsrun hsnsafe

/-! ## 5. 一轮真闭环（**无** `m = m'` 前提）

入口 `s │ L │ 状态格(q) │ s │ 镜像格(mir) │ s │ 源段(src)`，跑完
`s │ L │ 状态格(q) │ s │ 镜像格(src) │ s │ 源段(src)`：**只有镜像格变了**（`mir ↦ src`），
状态格、源段、光标全原样。于是下一轮用参数 `(q, src, src)` 就能**无条件**接上
（`roundGen_feeds_next`）——第四批那条 `m = m'` 的必要条件正是被这一条解除的。 -/

/-- 刷新机出口喂得进 `seekSlot`：带子逐字 = `skIn W q src`。 -/
theorem mwGenOut_seam (W q mir src : ℕ) (hsW : src + 2 ≤ W) (L R : List ΓL) :
    (⟨seekSlot.start, (mwGenOut W q mir src L R).left, (mwGenOut W q mir src L R).head,
        (mwGenOut W q mir src L R).right⟩ : Cfg (Fin 5) ΓL) = skIn W q src L R := by
  have hk : W - 1 - (src + 1) = W - (src + 2) := by omega
  simp [mwGenOut, skIn, mCell, scRest, PvsNP.Carry.slotOut, hk, List.append_assoc]; rfl

/-- 一轮的入口（状态提进 `roundTM` 的状态类型）。 -/
def roundGenIn (W q mir src : ℕ) (L R : List ΓL) : Cfg (QMW ⊕ Fin 5) ΓL :=
  ⟨Sum.inl (mwGenIn W q mir src L R).state, (mwGenIn W q mir src L R).left,
    (mwGenIn W q mir src L R).head, (mwGenIn W q mir src L R).right⟩

/-- 一轮的出口（= `seekSlot` 出口 `skOut W q src`）。 -/
def roundGenOut (W q mir src : ℕ) (L R : List ΓL) : Cfg (Fin 5) ΓL := skOut W q src L R

/-- 复合机意义上的出口（状态提进 `roundTM` 的状态类型）。 -/
def roundGenOutC (W q mir src : ℕ) (L R : List ΓL) : Cfg (QMW ⊕ Fin 5) ΓL :=
  ⟨Sum.inr (roundGenOut W q mir src L R).state, (roundGenOut W q mir src L R).left,
    (roundGenOut W q mir src L R).head, (roundGenOut W q mir src L R).right⟩

/-- 一轮步数：刷新机 + 交接 1 步 + 回游标。 -/
def roundGenSteps (W mir src : ℕ) : ℕ := mwStepsGen W mir src + 1 + skSteps W src

/-- **`roundGen_run`：一轮 `roundGenSteps` 步、run 定理 + 全程不停机（解耦，无 `m = m'`）。** -/
theorem roundGen_run (W q mir src : ℕ) (hqW : q + 2 ≤ W) (hmW : mir + 2 ≤ W)
    (hsW : src + 2 ≤ W - 1) (L R : List ΓL) :
    roundTM.run (roundGenSteps W mir src) (roundGenIn W q mir src L R)
        = roundGenOutC W q mir src L R
      ∧ ∀ i < roundGenSteps W mir src,
          (roundTM.run i (roundGenIn W q mir src L R)).state
              ≠ roundTM.accept
            ∧ (roundTM.run i (roundGenIn W q mir src L R)).state
              ≠ roundTM.reject := by
  have hsrcW : src + 2 ≤ W := by omega
  have hrunN : seekSlot.run (skSteps W src)
      (⟨seekSlot.start, (mwGenOut W q mir src L R).left, (mwGenOut W q mir src L R).head,
        (mwGenOut W q mir src L R).right⟩ : Cfg (Fin 5) ΓL) = roundGenOut W q mir src L R := by
    rw [mwGenOut_seam W q mir src hsrcW L R]
    exact sk_run W q src hqW hsrcW L R
  have hnsafe : ∀ i < skSteps W src,
      (seekSlot.run i ⟨seekSlot.start, (mwGenOut W q mir src L R).left,
        (mwGenOut W q mir src L R).head, (mwGenOut W q mir src L R).right⟩).state
          ≠ seekSlot.accept ∧
      (seekSlot.run i ⟨seekSlot.start, (mwGenOut W q mir src L R).left,
        (mwGenOut W q mir src L R).head, (mwGenOut W q mir src L R).right⟩).state
          ≠ seekSlot.reject := by
    rw [mwGenOut_seam W q mir src hsrcW L R]
    exact sk_safe W q src hqW hsrcW L R
  exact seq_round mirrorWrite seekSlot (by rfl) (mwGenIn W q mir src L R)
    (mwStepsGen W mir src) (mwGenOutC W q mir src L R)
    (mwGen_run W q mir src hqW hmW hsW L R).1 (mwGen_run W q mir src hqW hmW hsW L R).2
    rfl (skSteps W src) (roundGenOut W q mir src L R) hrunN hnsafe

/-! ### 5.1 真不变量（逐字） -/

/-- 入口右文：`状态格(q) │ s │ 镜像格(mir) │ s │ 源段(src) │ R`。 -/
theorem roundGenIn_right (W q mir src : ℕ) (L R : List ΓL) :
    (roundGenIn W q mir src L R).right
      = roundMid W q ++ (encCellW W mir ++ roundSuf src R) := by
  simp [roundGenIn, mwGenIn, mmInGen, PvsNP.T9C.roundMid_eq, encCellW, roundSuf,
    List.append_assoc, List.cons_append]

/-- 出口右文：同一形状，**只有镜像格**换成 `src`（新状态）。 -/
theorem roundGenOut_right (W q mir src : ℕ) (L R : List ΓL) :
    (roundGenOut W q mir src L R).right
      = roundMid W q ++ (encCellW W src ++ roundSuf src R) := by
  simp [roundGenOut, skOut, PvsNP.T9C.roundMid_eq, encCellW, roundSuf, List.append_assoc,
    List.cons_append]

/-- **一轮真不变量（无条件）**：左文 / 头逐字不变（光标回起点），
右文只有镜像格那一格 `mir ↦ src`——**没有任何 `m = m'` 前提**。 -/
theorem roundGenInv (W q mir src : ℕ) (L R : List ΓL) :
    (roundGenOut W q mir src L R).left = (roundGenIn W q mir src L R).left
      ∧ (roundGenOut W q mir src L R).head = (roundGenIn W q mir src L R).head
      ∧ (roundGenIn W q mir src L R).right
          = roundMid W q ++ (encCellW W mir ++ roundSuf src R)
      ∧ (roundGenOut W q mir src L R).right
          = roundMid W q ++ (encCellW W src ++ roundSuf src R) :=
  ⟨rfl, rfl, roundGenIn_right W q mir src L R, roundGenOut_right W q mir src L R⟩

/-- **下一轮无条件接得上**：出口带子 = 参数换成 `(q, src, src)` 的入口带子。 -/
theorem roundGen_feeds_next (W q mir src : ℕ) (L R : List ΓL) :
    (roundGenOut W q mir src L R).right = (roundGenIn W q src src L R).right := by
  rw [roundGenOut_right, roundGenIn_right]

/-- **旧边界已解除**：`round_closed_iff`（同参数下必 `m = m'`）在解耦后不再是接得上的
    必要条件——把入口镜像格参数换成新状态即可（上面那条）；而下面对照说明
    **不改参数**时带子确实变了（`mir ≠ src`），所以解耦是必需的、不是空话。 -/
theorem roundGen_needs_decoupling (W q mir src : ℕ) (hne : mir ≠ src) (L R : List ΓL) :
    (roundGenOut W q mir src L R).right ≠ (roundGenIn W q mir src L R).right := by
  intro h
  rw [roundGenOut_right, roundGenIn_right] at h
  have h2 : encCellW W src ++ roundSuf src R = encCellW W mir ++ roundSuf src R :=
    List.append_cancel_left h
  exact hne (PvsNP.T9C.encCellW_inj h2).symm

/-! ### 5.2 光标回起点 / 源段原样 -/

/-- **光标回起点**：出口左文 = `s :: L`、头 = `o`（状态格第一个符号）。 -/
theorem roundGen_cursor_home (W q mir src : ℕ) (L R : List ΓL) :
    (roundGenOut W q mir src L R).left = s :: L ∧ (roundGenOut W q mir src L R).head = o :=
  ⟨rfl, rfl⟩

/-- **源段原样**：两块带子共用一个后缀 `s │ 源段 │ R`，一轮不动它。 -/
theorem roundGen_src_untouched (W q mir src : ℕ) (L R : List ΓL) :
    ∃ P P' : List ΓL,
      (roundGenIn W q mir src L R).right = P ++ roundSuf src R
        ∧ (roundGenOut W q mir src L R).right = P' ++ roundSuf src R :=
  ⟨roundMid W q ++ encCellW W mir, roundMid W q ++ encCellW W src,
    by rw [roundGenIn_right, ← List.append_assoc],
    by rw [roundGenOut_right, ← List.append_assoc]⟩

/-- **状态格原样（不只是源段）**：一轮里 `状态格 + s` 那一段逐字不变。 -/
theorem roundGen_state_cell (W q mir src : ℕ) (L R : List ΓL) :
    (roundGenIn W q mir src L R).right = roundMid W q ++ (encCellW W mir ++ roundSuf src R)
      ∧ (roundGenOut W q mir src L R).right
          = roundMid W q ++ (encCellW W src ++ roundSuf src R) :=
  ⟨roundGenIn_right W q mir src L R, roundGenOut_right W q mir src L R⟩

/-! ## 6. `k = 3` 真跑

链路：`(q, mir, src) → (q, src, src) → (q, src, src)`（第一轮真的换状态，后两轮不动）。
每轮都**无条件**接得上（`roundGen_feeds_next`），所以串联不需要任何定点前提。 -/

/-- 刷新/一轮步数对两个「旧值」参数单调（`csteps` 展开后是 `k` 的线性函数）。 -/
theorem csteps_mono (k k' pad : ℕ) (h : k ≤ k') :
    PvsNP.Carry.csteps k pad ≤ PvsNP.Carry.csteps k' pad := by
  unfold PvsNP.Carry.csteps
  nlinarith [Nat.mul_le_mul_right (2 * pad + 8) (show k + 1 ≤ k' + 1 by omega)]

/-- `roundGenSteps` 对两个旧值参数单调。 -/
theorem roundGenSteps_mono (W a b A B : ℕ) (ha : a ≤ A) (hb : b ≤ B) :
    roundGenSteps W a b ≤ roundGenSteps W A B := by
  have h1 : mmStepsGen W a ≤ mmStepsGen W A := by simp only [mmStepsGen]; omega
  have h2 : swsSteps a b W ≤ swsSteps A B W := by
    simp only [swsSteps]
    have := csteps_mono b B (W - 1) hb
    omega
  have h3 : skSteps W b ≤ skSteps W B := by simp only [skSteps]; omega
  simp only [roundGenSteps, mwStepsGen]; omega

abbrev Q2G : Type := (QMW ⊕ Fin 5) ⊕ (QMW ⊕ Fin 5)

/-- 两轮复合机。 -/
def roundGen2TM : TM Q2G ΓL := roundTM.seq roundTM

abbrev Q3G : Type := Q2G ⊕ (QMW ⊕ Fin 5)

/-- 三轮复合机（`k = 3`）。 -/
def roundGen3TM : TM Q3G ΓL := roundGen2TM.seq roundTM

/-- 第 1 轮入口 / 出口。 -/
def cg1 (W q mir src : ℕ) (L R : List ΓL) : Cfg (QMW ⊕ Fin 5) ΓL := roundGenIn W q mir src L R

def dg1 (W q mir src : ℕ) (L R : List ΓL) : Cfg (QMW ⊕ Fin 5) ΓL :=
  roundGenOutC W q mir src L R

/-- 两轮机的入口（第 1 轮入口提进 `Q2G`）与出口（第 2 轮出口提进 `Q2G`）。 -/
def cg2 (W q mir src : ℕ) (L R : List ΓL) : Cfg Q2G ΓL :=
  ⟨Sum.inl (cg1 W q mir src L R).state, (cg1 W q mir src L R).left,
    (cg1 W q mir src L R).head, (cg1 W q mir src L R).right⟩

def dg2 (W q mir src : ℕ) (L R : List ΓL) : Cfg Q2G ΓL :=
  ⟨Sum.inr (dg1 W q src src L R).state, (dg1 W q src src L R).left,
    (dg1 W q src src L R).head, (dg1 W q src src L R).right⟩

/-- 三轮机的入口 / 出口。 -/
def cg3 (W q mir src : ℕ) (L R : List ΓL) : Cfg Q3G ΓL :=
  ⟨Sum.inl (cg2 W q mir src L R).state, (cg2 W q mir src L R).left,
    (cg2 W q mir src L R).head, (cg2 W q mir src L R).right⟩

def dg3 (W q mir src : ℕ) (L R : List ΓL) : Cfg Q3G ΓL :=
  ⟨Sum.inr (dg1 W q src src L R).state, (dg1 W q src src L R).left,
    (dg1 W q src src L R).head, (dg1 W q src src L R).right⟩

/-- **第 1 轮出口 = 第 2 轮入口**（只换参数，不换带子）——解耦的直接产物。 -/
theorem cg_seam (W q mir src : ℕ) (L R : List ΓL) :
    (⟨roundTM.start, (dg1 W q mir src L R).left, (dg1 W q mir src L R).head,
        (dg1 W q mir src L R).right⟩ : Cfg (QMW ⊕ Fin 5) ΓL) = cg1 W q src src L R := by
  have hs : roundTM.start = (cg1 W q src src L R).state := rfl
  have hl : (dg1 W q mir src L R).left = (cg1 W q src src L R).left := by
    simp only [dg1, cg1, roundGenOutC, roundGenIn, mwGenIn, mmInGen, roundGenOut, skOut]
  have hh : (dg1 W q mir src L R).head = (cg1 W q src src L R).head := by
    simp only [dg1, cg1, roundGenOutC, roundGenIn, mwGenIn, mmInGen, roundGenOut, skOut]
  have hr : (dg1 W q mir src L R).right = (cg1 W q src src L R).right := by
    simpa only [dg1, cg1, roundGenOutC, roundGenIn] using roundGen_feeds_next W q mir src L R
  rw [hs, hl, hh, hr]

/-- **第 2 轮出口 = 第 3 轮入口**。 -/
theorem cg_seam2 (W q mir src : ℕ) (L R : List ΓL) :
    (⟨roundTM.start, (dg2 W q mir src L R).left, (dg2 W q mir src L R).head,
        (dg2 W q mir src L R).right⟩ : Cfg (QMW ⊕ Fin 5) ΓL) = cg1 W q src src L R := by
  simp only [dg2]
  exact cg_seam W q src src L R

/-- **两轮（无定点前提）**：第 1 轮 `(q, mir, src)` + 第 2 轮 `(q, src, src)`。 -/
theorem roundGen2_run (W q mir src : ℕ) (hqW : q + 2 ≤ W) (hmW : mir + 2 ≤ W)
    (hsW : src + 2 ≤ W - 1) (L R : List ΓL) :
    roundGen2TM.run (roundGenSteps W mir src + 1 + roundGenSteps W src src)
        (cg2 W q mir src L R) = dg2 W q mir src L R
      ∧ ∀ i < roundGenSteps W mir src + 1 + roundGenSteps W src src,
          (roundGen2TM.run i (cg2 W q mir src L R)).state ≠ roundGen2TM.accept
            ∧ (roundGen2TM.run i (cg2 W q mir src L R)).state ≠ roundGen2TM.reject := by
  have h1 := roundGen_run W q mir src hqW hmW hsW L R
  have h2 := roundGen_run W q src src hqW (by omega) hsW L R
  exact seq_round roundTM roundTM (by rfl) (cg1 W q mir src L R) (roundGenSteps W mir src)
    (dg1 W q mir src L R) h1.1 h1.2 rfl (roundGenSteps W src src) (dg1 W q src src L R)
    (by rw [cg_seam W q mir src L R]; exact h2.1)
    (by rw [cg_seam W q mir src L R]; exact h2.2)

/-- **三轮（`k = 3`，无定点前提）**：`(q,mir,src) → (q,src,src) → (q,src,src)`。 -/
theorem roundGen3_run (W q mir src : ℕ) (hqW : q + 2 ≤ W) (hmW : mir + 2 ≤ W)
    (hsW : src + 2 ≤ W - 1) (L R : List ΓL) :
    roundGen3TM.run (roundGenSteps W mir src + 1 + roundGenSteps W src src + 1
        + roundGenSteps W src src) (cg3 W q mir src L R) = dg3 W q mir src L R
      ∧ ∀ i < roundGenSteps W mir src + 1 + roundGenSteps W src src + 1
          + roundGenSteps W src src,
          (roundGen3TM.run i (cg3 W q mir src L R)).state ≠ roundGen3TM.accept
            ∧ (roundGen3TM.run i (cg3 W q mir src L R)).state ≠ roundGen3TM.reject := by
  have h2 := roundGen2_run W q mir src hqW hmW hsW L R
  have h3 := roundGen_run W q src src hqW (by omega) hsW L R
  exact seq_round roundGen2TM roundTM (by rfl) (cg2 W q mir src L R)
    (roundGenSteps W mir src + 1 + roundGenSteps W src src) (dg2 W q mir src L R) h2.1 h2.2 rfl
    (roundGenSteps W src src) (dg1 W q src src L R)
    (by rw [cg_seam2 W q mir src L R]; exact h3.1)
    (by rw [cg_seam2 W q mir src L R]; exact h3.2)

/-- **`k = 3` 的步数账**：每轮（含交接）不超过 `R + 1`，则三轮不超过 `3 × (R + 1)`。 -/
theorem roundGen3_steps_bound (W mir src M R : ℕ) (hm : mir ≤ M) (hs : src ≤ M)
    (hR : roundGenSteps W M M = R) :
    roundGenSteps W mir src + 1 + roundGenSteps W src src + 1 + roundGenSteps W src src
      ≤ 3 * (R + 1) := by
  have h0 : roundGenSteps W mir src ≤ R := by
    rw [← hR]; exact roundGenSteps_mono W mir src M M hm hs
  have h1 : roundGenSteps W src src ≤ R := by
    rw [← hR]; exact roundGenSteps_mono W src src M M hs hs
  omega

/-! ### 6.1 实测（`#eval` 真跑） -/

-- 步数表：`W = 6`，一轮 `(q=1, mir=2, src=3)` 与一动不动的那轮 `(3,3)`
#eval (roundGenSteps 6 2 3, roundGenSteps 6 3 3, mwStepsGen 6 2 3, skSteps 6 3)
-- 三轮总步数（第一轮真换状态，后两轮不动）
#eval (roundGenSteps 6 2 3 + 1 + roundGenSteps 6 3 3 + 1 + roundGenSteps 6 3 3)
-- 上界 `3 × (roundGenSteps 6 3 3 + 1)`
#eval (3 * (roundGenSteps 6 3 3 + 1))

-- 第 1 轮：`mir = 2 → src = 3`，出口带子应当 == 参数 `(1, 3, 3)` 的入口带子
#eval (let c := roundTM.run (roundGenSteps 6 2 3) (cg1 6 1 2 3 [] [])
  (decide (c.left = (cg1 6 1 3 3 [] []).left), decide (c.head = (cg1 6 1 3 3 [] []).head),
    decide (c.right = (cg1 6 1 3 3 [] []).right), repr c.state))

-- 三轮真跑（`W = 6, q = 1, mir = 2, src = 3`）：出口带子 + 状态
#eval (let c := roundGen3TM.run (roundGenSteps 6 2 3 + 1 + roundGenSteps 6 3 3 + 1
    + roundGenSteps 6 3 3) (cg3 6 1 2 3 [] [])
  (c.left, c.head, c.right, repr c.state))
-- 出口带子逐字 == `(1,3,3)` 的入口带子
#eval (let c := roundGen3TM.run (roundGenSteps 6 2 3 + 1 + roundGenSteps 6 3 3 + 1
    + roundGenSteps 6 3 3) (cg3 6 1 2 3 [] [])
  (decide (c.left = (cg1 6 1 3 3 [] []).left), decide (c.head = (cg1 6 1 3 3 [] []).head),
    decide (c.right = (cg1 6 1 3 3 [] []).right)))

end T9D
end PvsNP
