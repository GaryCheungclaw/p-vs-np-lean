import PvsNP.AskSingle
import PvsNP.Reindex

/-!
# F7 · `askRound`（一问的**可接续**版）+ `askSingleDecider`（真 `SpaceDecider`）

F6 的 `askSingle` 整趟落 `⟨Sum.inr 1, [], ans, r'⟩` —— 状态 `1` 是写回机的**可续不动点**，
不是停机态。所以 `askSingle` 永远不接受，也接不进 `TM.seq`。

本文件做两件事：

1. `writeAnsAcc`：把写回机的接受态改成 `1`（可续态即本轮终点），δ 一字不变；
   `askRound := hangHalt.seq writeAnsAcc` —— 于是 `askRound` 的 `accept` 恰是本轮终点，
   可以**再 `seq` 一台 `askRound`**（多 ask 循环的接缝就在这里）。
2. `askSingleDecider`：`askRound` 经 `TM.reindex` 装成真正的 `SpaceDecider`
   （照 F5 `askDecider` 的老路），给 `_run`（整趟步数）与 `_accepts`（界够就判真）。

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/

namespace PvsNP

-- `AskSingle.Ctl` 只 `deriving DecidableEq`，这里补 `Fintype`（不改原文件）。
deriving instance Fintype for AskSingle.Ctl

namespace AskLoop

open TM

/-! ## 1. 可续写回机 + 一问（可续版） -/

/-- 写回机（可续版）：`accept := 1`（写回后停住的那一格）。δ 与 `AskWriteBack.writeAns` 逐字相同。 -/
def writeAnsAcc {Γ : Type} (ans blank : Γ) : TM (Fin 4) Γ where
  start := 0
  accept := 1
  reject := 3
  blank := blank
  inp := fun b => if b then ans else blank
  δ q c := if q = 0 then (1, ans, Dir.stay) else (1, c, Dir.stay)

section WriteAnsAcc

variable {Γ : Type} (ans blank : Γ)

/-- 写回一步：`0 ↦ 1`、写 `ans`、头不动。 -/
theorem writeAnsAcc_run_one (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAnsAcc ans blank).run 1 ⟨(0 : Fin 4), l, a, r⟩ = ⟨1, l, ans, r⟩ := by
  have hnh : ¬ (writeAnsAcc ans blank).halted ⟨(0 : Fin 4), l, a, r⟩ := by
    simp only [TM.halted, writeAnsAcc]
    decide
  show (writeAnsAcc ans blank).step ⟨(0 : Fin 4), l, a, r⟩ = ⟨1, l, ans, r⟩
  rw [TM.step, if_neg hnh]
  simp [writeAnsAcc, TM.move]

/-- 入口一步内不停机（`accept = 1`、`reject = 3`，入口是 `0`）。 -/
theorem writeAnsAcc_noHalt_zero (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (writeAnsAcc ans blank).halted
        ((writeAnsAcc ans blank).run 0 ⟨(0 : Fin 4), l, a, r⟩) := by
  simp only [TM.run, TM.halted, writeAnsAcc]
  decide

end WriteAnsAcc

/-- **一问（可续）**：`hangHalt ▸ writeAnsAcc`。接受态 = 写回可续态 `1`，
所以可以直接再 `seq` 一台本机（多 ask 循环）。 -/
def askRound {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
    (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ) : TM ((Q ⊕ AskSingle.Ctl Qs) ⊕ Fin 4) Γ :=
  (AskSingle.hangHalt M ask S).seq (writeAnsAcc ans M.blank)

section Round

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)

set_option maxHeartbeats 1000000 in
/-- **一问整趟（一台机器）**：`t+1+(k+2)+(1+b+1)` 步进挂机段出口，`seq` 交接 1 步，
写回 1 步 ⇒ 共 `(t+1+(k+2)+(1+b+1))+1+1` 步落 `⟨Sum.inr 1, [], ans, r'⟩`（本机接受态）。 -/
theorem askRound_run (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (ans : Γ) :
    ∃ r' : List Γ,
      (askRound M ask S ans).run ((t + 1 + (k + 2) + (1 + b + 1)) + 1 + 1)
          ((askRound M ask S ans).init x)
        = ⟨Sum.inr (1 : Fin 4), [], ans, r'⟩ := by
  obtain ⟨r', hrun⟩ :=
    AskSingle.hangHalt_run M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hb
      (fun r' => by rw [hrest r'])
  have hexit : (AskSingle.hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((AskSingle.hangHalt M ask S).init x)
        = ⟨Sum.inr AskSingle.Ctl.acc, [], M.blank, r'⟩ := by
    rw [hrun]
    simp only [hrest r']
  have hnoHalt := AskSingle.hangHalt_noHalt M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hb
  have hM : ∀ i < t + 1 + (k + 2) + (1 + b + 1),
      ((AskSingle.hangHalt M ask S).run i ((AskSingle.hangHalt M ask S).init x)).state
        ≠ (AskSingle.hangHalt M ask S).accept ∧
      ((AskSingle.hangHalt M ask S).run i ((AskSingle.hangHalt M ask S).init x)).state
        ≠ (AskSingle.hangHalt M ask S).reject := by
    intro i hi
    have hi' : i ≤ t + 1 + (k + 2) + (1 + b) := by omega
    exact ⟨fun hh => hnoHalt i hi' (Or.inl hh), fun hh => hnoHalt i hi' (Or.inr hh)⟩
  have hN : ∀ i < 1,
      ((writeAnsAcc ans M.blank).run i
        ⟨(writeAnsAcc ans M.blank).start, [], M.blank, r'⟩).state
          ≠ (writeAnsAcc ans M.blank).accept ∧
      ((writeAnsAcc ans M.blank).run i
        ⟨(writeAnsAcc ans M.blank).start, [], M.blank, r'⟩).state
          ≠ (writeAnsAcc ans M.blank).reject := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨fun hh => writeAnsAcc_noHalt_zero ans M.blank [] M.blank r' (Or.inl hh),
      fun hh => writeAnsAcc_noHalt_zero ans M.blank [] M.blank r' (Or.inr hh)⟩
  have hseq := TM.seq_run_accept_from' (M := AskSingle.hangHalt M ask S)
    (N := writeAnsAcc ans M.blank) (hbl := rfl)
    ((AskSingle.hangHalt M ask S).init x) ⟨Sum.inr AskSingle.Ctl.acc, [], M.blank, r'⟩
    hexit hM rfl 1 hN
  refine ⟨r', ?_⟩
  simp only [askRound]
  have hstart : ((AskSingle.hangHalt M ask S).seq (writeAnsAcc ans M.blank)).init x
      = ⟨Sum.inl ((AskSingle.hangHalt M ask S).init x).state,
          ((AskSingle.hangHalt M ask S).init x).left,
          ((AskSingle.hangHalt M ask S).init x).head,
          ((AskSingle.hangHalt M ask S).init x).right⟩ := by
    cases x <;> rfl
  rw [hstart, hseq]
  have hw : (writeAnsAcc ans M.blank).run 1 ⟨(writeAnsAcc ans M.blank).start, [], M.blank, r'⟩
      = ⟨1, [], ans, r'⟩ := writeAnsAcc_run_one ans M.blank [] M.blank r'
  simp only [hw]

set_option maxHeartbeats 1000000 in
/-- 空间：一问整趟出口格数 `= 1 + |r'|`（带子只被改了一格）。 -/
theorem askRound_space (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (ans : Γ) :
    ∃ r' : List Γ,
      (askRound M ask S ans).run ((t + 1 + (k + 2) + (1 + b + 1)) + 1 + 1)
          ((askRound M ask S ans).init x)
        = ⟨Sum.inr (1 : Fin 4), [], ans, r'⟩ ∧
      AskSpace.cells ((askRound M ask S ans).run ((t + 1 + (k + 2) + (1 + b + 1)) + 1 + 1)
          ((askRound M ask S ans).init x)) = 1 + r'.length := by
  obtain ⟨r', hrun⟩ := askRound_run M ask S x t k b h hask hacc hrej hbuf hlen hhead hbl hb hrest ans
  exact ⟨r', hrun, by rw [hrun]; simp [AskSpace.cells]⟩

end Round

/-! ## 2. 判定器：`askRound` 换名装进 `SpaceDecider` -/

variable {k m sk : ℕ}

/-- 状态重命名：`((Fin k ⊕ Ctl (Fin sk)) ⊕ Fin 4) ≃ Fin (card)`。 -/
noncomputable abbrev eState (k sk : ℕ) :
    ((Fin k ⊕ AskSingle.Ctl (Fin sk)) ⊕ Fin 4) ≃
      Fin (Fintype.card ((Fin k ⊕ AskSingle.Ctl (Fin sk)) ⊕ Fin 4)) :=
  Fintype.equivFin _

/-- **一问判定器**：机器段 = `askRound` 换名到 `Fin`（写回可续态 `1` 就是它的接受态）。 -/
noncomputable def askSingleDecider (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) : SpaceDecider where
  k := Fintype.card ((Fin k ⊕ AskSingle.Ctl (Fin sk)) ⊕ Fin 4)
  m := m
  M := (askRound M ask S ans).reindex (eState k sk)
  d := d

@[simp] theorem askSingleDecider_k (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) :
    (askSingleDecider M ask S ans d).k =
      Fintype.card ((Fin k ⊕ AskSingle.Ctl (Fin sk)) ⊕ Fin 4) := rfl

@[simp] theorem askSingleDecider_m (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) :
    (askSingleDecider M ask S ans d).m = m := rfl

set_option maxHeartbeats 1000000 in
/-- **判定器整趟**：同 `askRound_run`，只是换了状态名字。 -/
theorem askSingleDecider_run (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) (x : List Bool) (t kk b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = kk)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List (Fin m)) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List (Fin m), S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩) :
    ∃ r' : List (Fin m),
      (askSingleDecider M ask S ans d).M.run ((t + 1 + (kk + 2) + (1 + b + 1)) + 1 + 1)
          ((askSingleDecider M ask S ans d).M.init x)
        = ⟨(eState k sk) (Sum.inr (1 : Fin 4)), [], ans, r'⟩ := by
  obtain ⟨r', hrun⟩ := askRound_run M ask S x t kk b h hask hacc hrej hbuf hlen hhead hbl hb hrest ans
  refine ⟨r', ?_⟩
  change ((askRound M ask S ans).reindex (eState k sk)).run
      ((t + 1 + (kk + 2) + (1 + b + 1)) + 1 + 1)
      (((askRound M ask S ans).reindex (eState k sk)).init x)
    = ⟨(eState k sk) (Sum.inr (1 : Fin 4)), [], ans, r'⟩
  have hinit : (askRound M ask S ans).init x
      = ⟨Sum.inl ((AskSingle.hangHalt M ask S).init x).state,
          ((AskSingle.hangHalt M ask S).init x).left,
          ((AskSingle.hangHalt M ask S).init x).head,
          ((AskSingle.hangHalt M ask S).init x).right⟩ := by
    cases x <;> rfl
  rw [TM.reindex_init,
    TM.reindex_run (eState k sk) (askRound M ask S ans)
      ((t + 1 + (kk + 2) + (1 + b + 1)) + 1 + 1) ((askRound M ask S ans).init x), hrun]
  rfl

/-- 换名不改判定（与未换名版逐位相同）。 -/
theorem askSingleDecider_accepts_reindex (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) (x : List Bool) (SB T : ℕ) :
    (askSingleDecider M ask S ans d).M.acceptsInSpaceBound x SB T
      = (askRound M ask S ans).acceptsInSpaceBound x SB T :=
  TM.acceptsInSpaceBound_reindex (eState k sk) (askRound M ask S ans) x SB T

/-- 出口已接受、步数够 → `acceptsInSpaceBound = true`。 -/
theorem acceptsInSpaceBound_of_run {Q Γ : Type} [DecidableEq Q]
    (MM : TM Q Γ) (x : List Bool) (S t tmax : ℕ) (ht : t ≤ tmax)
    (hacc : (MM.run t (MM.init x)).state = MM.accept)
    (hsp : ∀ i ≤ t, (MM.run i (MM.init x)).space ≤ S) :
    MM.acceptsInSpaceBound x S tmax = true := by
  unfold TM.acceptsInSpaceBound
  have hhalt : MM.halted (MM.run t (MM.init x)) := Or.inl hacc
  have hstep : ∀ j, MM.run (t + j) (MM.init x) = MM.run t (MM.init x) := by
    intro j
    rw [TM.run_add (M := MM) t j]
    exact TM.run_of_halted MM hhalt j
  have hsp' : ∀ i ≤ tmax, (MM.run i (MM.init x)).space ≤ S := by
    intro i hi
    by_cases hle : i ≤ t
    · exact hsp i hle
    · obtain ⟨j, hj⟩ : ∃ j, i = t + j := ⟨i - t, by omega⟩
      subst hj
      rw [hstep j]
      exact hsp t le_rfl
  rw [TM.runInSpace_eq_run MM S tmax (MM.init x) hsp']
  have hrt : MM.run tmax (MM.init x) = MM.run t (MM.init x) := by
    obtain ⟨j, hj⟩ : ∃ j, tmax = t + j := ⟨tmax - t, by omega⟩
    subst hj
    exact hstep j
  rw [hrt]
  show decide ((MM.run t (MM.init x)).state = MM.accept) = true
  simp [hacc]

set_option maxHeartbeats 1000000 in
/-- **`askSingleDecider_accepts`**：界够（步数 ≥ 一问整趟、空间 ≥ 途中占格）时判 `true`。 -/
theorem askSingleDecider_accepts (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (ans : Fin m) (d : ℕ) (x : List Bool) (t kk b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = kk)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List (Fin m)) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List (Fin m), S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (SB T : ℕ)
    (hT : (t + 1 + (kk + 2) + (1 + b + 1)) + 1 + 1 ≤ T)
    (hsp : ∀ i ≤ (t + 1 + (kk + 2) + (1 + b + 1)) + 1 + 1,
      ((askRound M ask S ans).run i ((askRound M ask S ans).init x)).space ≤ SB) :
    (askSingleDecider M ask S ans d).M.acceptsInSpaceBound x SB T = true := by
  rw [askSingleDecider_accepts_reindex]
  obtain ⟨r', hrun⟩ :=
    askRound_run M ask S x t kk b h hask hacc hrej hbuf hlen hhead hbl hb hrest ans
  refine acceptsInSpaceBound_of_run (askRound M ask S ans) x SB
    ((t + 1 + (kk + 2) + (1 + b + 1)) + 1 + 1) T hT ?_ hsp
  rw [hrun]
  rfl

/-! ## 3. 小例（`decide`）：一台一问，再串第二问 -/

namespace Smoke

open AskWriteBack (writeAns)

/-- 一问（`oneAsk`、`t=1`、`k=0`、`b=0`）：检测 4 + 交接 1 + 子机 0 + 收尾 1 + 交接 1 + 写回 1 = 8 步，
落本机接受态 `Sum.inr 1`（写回可续态）。 -/
example : (askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).run 8
    ((askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).init [true])
      = (⟨Sum.inr (1 : Fin 4), [], true, [true]⟩ :
          Cfg ((Fin 4 ⊕ AskSingle.Ctl (Fin 3)) ⊕ Fin 4) Bool) := by
  decide

/-- 第 7 步还没接受（第 8 步才写回完）。 -/
example : ¬ (askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).halted
    ((askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).run 7
      ((askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).init [true])) := by
  decide

/-- 接第二问：`seq` 在第 8 步接受后 1 步内把带子交给第二台机的入口（`Sum.inr (Sum.inl 0)`）。 -/
example : ((askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).seq
      (askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true)).run 9
    (((askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).seq
      (askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true)).init [true])
      = (⟨Sum.inr (Sum.inl (Sum.inl (0 : Fin 4))), [], true, [true]⟩ :
          Cfg (((Fin 4 ⊕ AskSingle.Ctl (Fin 3)) ⊕ Fin 4) ⊕
            ((Fin 4 ⊕ AskSingle.Ctl (Fin 3)) ⊕ Fin 4)) Bool) := by
  decide

/-- **两问真跑**：`(8) + 交接 1 + (8) = 17` 步，第二台机也跑完一轮，
停在 `Sum.inr (Sum.inr 1)`；注意带子**长了一格**（每圈把「答案格 + 余带」往右推一格）：
入口 `⟨[], true, []⟩` → 出口 `⟨[], true, [true, true]⟩`。 -/
example : ((askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).seq
      (askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true)).run 17
    (((askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).seq
      (askRound AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true)).init [true])
      = (⟨Sum.inr (Sum.inr (1 : Fin 4)), [], true, [true, true]⟩ :
          Cfg (((Fin 4 ⊕ AskSingle.Ctl (Fin 3)) ⊕ Fin 4) ⊕
            ((Fin 4 ⊕ AskSingle.Ctl (Fin 3)) ⊕ Fin 4)) Bool) := by
  decide

end Smoke

end AskLoop

end PvsNP

#print axioms PvsNP.AskLoop.askRound_run
#print axioms PvsNP.AskLoop.askRound_space
#print axioms PvsNP.AskLoop.askSingleDecider_run
#print axioms PvsNP.AskLoop.askSingleDecider_accepts
