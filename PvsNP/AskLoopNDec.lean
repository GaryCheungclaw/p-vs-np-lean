import PvsNP.AskLoopN

/-!
# F9 · N 圈循环机装进 `SpaceDecider`

F8 的 `askLoopN` 是一台 `TM (LSt N Q Qs) Γ`（状态带圈数计数）。本文件照 F7
`askSingleDecider` 的老路，用 `TM.reindex` 把状态换成 `Fin (card)`，收口成真正的
`SpaceDecider`，并给 `_run`（整趟步数）与 `_accepts`（界够就判真）。

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/

namespace PvsNP

namespace AskLoopN

variable {N k m sk : ℕ}

/-- 状态重命名：`LSt N (Fin k) (Fin sk) ≃ Fin (card)`。 -/
noncomputable abbrev eStateN (N k sk : ℕ) :
    LSt N (Fin k) (Fin sk) ≃ Fin (Fintype.card (LSt N (Fin k) (Fin sk))) :=
  Fintype.equivFin _

/-- **N 圈循环判定器**：状态换名到 `Fin`，行为与 `askLoopN` 逐位相同。 -/
noncomputable def askLoopNDecider (N k : ℕ) (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) : SpaceDecider where
  k := Fintype.card (LSt N (Fin k) (Fin sk))
  m := m
  M := (askLoopN N M ask S ans).reindex (eStateN N k sk)
  d := d

@[simp] theorem askLoopNDecider_k (N k : ℕ) (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) :
    (askLoopNDecider N k M ask S ans d).k =
      Fintype.card (LSt N (Fin k) (Fin sk)) := rfl

@[simp] theorem askLoopNDecider_m (N k : ℕ) (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) :
    (askLoopNDecider N k M ask S ans d).m = m := rfl

set_option maxHeartbeats 1000000 in
/-- **判定器整趟**：同 `askLoopN_run`，只是换了状态名字。 -/
theorem askLoopNDecider_run (hN : 1 ≤ N) (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) (x : List Bool) (t₁ kb₁ bb₁ : ℕ)
    (h₁ : ∀ i < t₁, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask₁ : (M.run t₁ (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf₁ : ∀ a ∈ (M.run t₁ (M.init x)).left, a ≠ M.blank)
    (hlen₁ : (M.run t₁ (M.init x)).left.length = kb₁)
    (hhead₁ : (M.run t₁ (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb₁ : ∀ (r' : List (Fin m)) (i : ℕ), i < bb₁ →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest₁ : ∀ r' : List (Fin m), S.run bb₁ ⟨S.start, [], M.blank, r'⟩
      = ⟨S.accept, [], M.blank, r'⟩)
    (t kb bb : ℕ)
    (h₂ : ∀ r' : List (Fin m),
      (∀ i < t, (M.run i ⟨M.start, [], ans, r'⟩).state ≠ ask ∧
        ¬ M.halted (M.run i ⟨M.start, [], ans, r'⟩)) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).state = ask ∧
      (∀ a ∈ (M.run t ⟨M.start, [], ans, r'⟩).left, a ≠ M.blank) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).left.length = kb ∧
      (M.run t ⟨M.start, [], ans, r'⟩).head ≠ M.blank)
    (hb : ∀ (r' : List (Fin m)) (i : ℕ), i < bb →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List (Fin m), S.run bb ⟨S.start, [], M.blank, r'⟩
      = ⟨S.accept, [], M.blank, r'⟩) :
    ∃ rN : List (Fin m),
      (askLoopNDecider N k M ask S ans d).M.run
          (Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1))
          ((askLoopNDecider N k M ask S ans d).M.init x)
        = ⟨(eStateN N k sk) (Sum.inr (0 : Fin 2)), [], ans, rN⟩ := by
  obtain ⟨rN, hrun⟩ :=
    askLoopN_run N M ask S ans hN x t₁ kb₁ bb₁ h₁ hask₁ hacc hrej hbuf₁ hlen₁ hhead₁ hbl
      hb₁ hrest₁ t kb bb h₂ hb hrest
  refine ⟨rN, ?_⟩
  change ((askLoopN N M ask S ans).reindex (eStateN N k sk)).run
      (Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1))
      (((askLoopN N M ask S ans).reindex (eStateN N k sk)).init x)
    = ⟨(eStateN N k sk) (Sum.inr (0 : Fin 2)), [], ans, rN⟩
  rw [TM.reindex_init,
    TM.reindex_run (eStateN N k sk) (askLoopN N M ask S ans)
      (Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1))
      ((askLoopN N M ask S ans).init x), hrun]
  rfl

/-- 换名不改判定（与未换名版逐位相同）。 -/
theorem askLoopNDecider_accepts_reindex (N k : ℕ) (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) (x : List Bool) (SB T : ℕ) :
    (askLoopNDecider N k M ask S ans d).M.acceptsInSpaceBound x SB T
      = (askLoopN N M ask S ans).acceptsInSpaceBound x SB T :=
  TM.acceptsInSpaceBound_reindex (eStateN N k sk) (askLoopN N M ask S ans) x SB T

set_option maxHeartbeats 1000000 in
/-- **`askLoopNDecider_accepts`**：界够（步数 ≥ N 圈整趟、空间 ≥ 途中占格）时判 `true`。 -/
theorem askLoopNDecider_accepts (hN : 1 ≤ N) (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) (x : List Bool) (t₁ kb₁ bb₁ : ℕ)
    (h₁ : ∀ i < t₁, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask₁ : (M.run t₁ (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf₁ : ∀ a ∈ (M.run t₁ (M.init x)).left, a ≠ M.blank)
    (hlen₁ : (M.run t₁ (M.init x)).left.length = kb₁)
    (hhead₁ : (M.run t₁ (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb₁ : ∀ (r' : List (Fin m)) (i : ℕ), i < bb₁ →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest₁ : ∀ r' : List (Fin m), S.run bb₁ ⟨S.start, [], M.blank, r'⟩
      = ⟨S.accept, [], M.blank, r'⟩)
    (t kb bb : ℕ)
    (h₂ : ∀ r' : List (Fin m),
      (∀ i < t, (M.run i ⟨M.start, [], ans, r'⟩).state ≠ ask ∧
        ¬ M.halted (M.run i ⟨M.start, [], ans, r'⟩)) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).state = ask ∧
      (∀ a ∈ (M.run t ⟨M.start, [], ans, r'⟩).left, a ≠ M.blank) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).left.length = kb ∧
      (M.run t ⟨M.start, [], ans, r'⟩).head ≠ M.blank)
    (hb : ∀ (r' : List (Fin m)) (i : ℕ), i < bb →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List (Fin m), S.run bb ⟨S.start, [], M.blank, r'⟩
      = ⟨S.accept, [], M.blank, r'⟩)
    (SB T : ℕ)
    (hT : Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1) ≤ T)
    (hsp : ∀ i ≤ Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1),
      ((askLoopN N M ask S ans).run i ((askLoopN N M ask S ans).init x)).space ≤ SB) :
    (askLoopNDecider N k M ask S ans d).M.acceptsInSpaceBound x SB T = true := by
  rw [askLoopNDecider_accepts_reindex]
  obtain ⟨rN, hrun⟩ :=
    askLoopN_run N M ask S ans hN x t₁ kb₁ bb₁ h₁ hask₁ hacc hrej hbuf₁ hlen₁ hhead₁ hbl
      hb₁ hrest₁ t kb bb h₂ hb hrest
  refine PvsNP.AskLoop.acceptsInSpaceBound_of_run (askLoopN N M ask S ans) x SB
    (Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1)) T hT ?_ hsp
  rw [hrun]
  rfl

/-! ## 小例（`decide`）：三圈判定器判 `true` -/

section Smoke

/-- `Fin 2` 版 `oneAsk`：`0 → ask(2)`，回应后 `1`（接受），δ 不动带子。 -/
def oneAskF2 : TM (Fin 4) (Fin 2) where
  start := 0
  accept := 1
  reject := 3
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a => if q = 0 then (2, a, Dir.stay) else (1, a, Dir.stay)

/-- `Fin 2` 版「一步接受」子机（`0` 既是入口又是接受态，`b = 0`）。 -/
def accIdleF2 : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 0
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (0, a, Dir.stay)

set_option maxHeartbeats 2000000 in
/-- 三圈（`oneAskF2`/`accIdleF2`/`ans = 1`/`[true]`，`T = 27`、`SB = 4`）：
循环判定器（换名后）判 `true`。（换名用了 `Fintype.equivFin`（非计算），
所以先退回未换名机再算。） -/
example :
    (askLoopNDecider 3 4 oneAskF2 (2 : Fin 4) accIdleF2 (1 : Fin 2) 1).M.acceptsInSpaceBound
      [true] 4 27 = true := by
  rw [askLoopNDecider_accepts_reindex]
  decide

end Smoke

end AskLoopN

end PvsNP

#print axioms PvsNP.AskLoopN.askLoopNDecider_run
#print axioms PvsNP.AskLoopN.askLoopNDecider_accepts
