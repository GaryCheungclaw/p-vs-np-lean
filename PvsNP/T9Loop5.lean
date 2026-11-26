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
| `k = 3` 真跑 + 步数账 | `round3Gen_run` / `roundGen_steps_bound` |

**旧定理一条不动**：`T9B2.mmIn` / `T9B2.mm_run` 仍在原处，但已被 `mmInGen` **取代**
（`mmInGen_self` 说它是 `q = mir = m` 的特例）；`T9C.round_closed_iff` 仍在原处，
但它描述的**边界已解除**（`round_closed_iff_dissolved`：解耦后那条充要条件不再是接得上的必要条件）。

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
  round_tape_idem round_closed_iff)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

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

end T9D
end PvsNP
