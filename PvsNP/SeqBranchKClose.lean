import PvsNP.SeqBranchK

set_option synthInstance.maxSize 4000

/-!
# F17 · 收尾三小件

1. `LaneIdle` + `step_lane_fix` + `run_lane_fix` + `run_max`：把 `seqBranchK_run` 的精确步数
   `m + 1 + s` 抬成统一上界 `m + 1 + S`（`S ≥ s`）。抬步靠「该路停在停机态后一步不动」：
   `i = i0` 时本机停机（`TM.step` 的 `if_pos`），`i ≠ i0` 时靠 `LaneIdle` 直接算 `δ`。
2. `two_lane_eq`：k=2、两路都是 `M2` 时**路侧**转移逐条等于 `seqBranch`（`pairMap` 投影掉
   `Fin 2` 标签）。需要 `M1.blank = M2.blank`（`step_lane`）与 `M2` 停机态一步不动。
3. `OutWire`：`hangHalt` 的 k 标签版 —— `Ctl.out : Fin k → Ctl`，`sub qs` 跑完按 `nout qs`
   打标签；`routeOut` 把 `out i` 指到第 `i` 路，`wire_out_step` 给出「一步派进第 `i` 路」。

零 sorry / 零 admit；公理只 `propext` / `Quot.sound`。
-/

namespace PvsNP

namespace SeqBranchK

open TM
open PvsNP.AskBranch

/-! ## 1. 抬步：`LaneIdle` ⇒ `m + 1 + S` -/

/-- 该路停在**自己的**停机态后，`δ` 一步不动（`Dir.stay` + 状态不变）。 -/
def LaneIdle {Q Γ : Type} (k : ℕ) (Br : Fin k → TM Q Γ) (i : Fin k) : Prop :=
  (∀ g : Γ, (Br i).δ (Br i).accept g = ((Br i).accept, g, Dir.stay)) ∧
    (∀ g : Γ, (Br i).δ (Br i).reject g = ((Br i).reject, g, Dir.stay))

section FixStep

variable {Q Γ : Type} [DecidableEq Q]
variable (k : ℕ) (M : TM Q Γ) (Br : Fin k → TM Q Γ) (route : Q → Option (Fin k))
variable (e : Fin k → Q) (i0 : Fin k)

/-- **`step_lane_fix`**：`q` 是该路自己的停机态 ⇒ 整机在该格局上一步不动。
`i = i0` 时整机已停机（`step` 的 `if_pos`）；`i ≠ i0` 时状态不可能等于本机停机态，
`LaneIdle` 把 `δ` 算成 `(inr (i,q), g, stay)`。 -/
theorem step_lane_fix (i : Fin k) (hidle : LaneIdle k Br i) {q : Q}
    (hq : q = (Br i).accept ∨ q = (Br i).reject) (l : List Γ) (g : Γ) (r : List Γ) :
    (seqBranchK k M Br route e i0).step ⟨Sum.inr (i, q), l, g, r⟩ =
      ⟨Sum.inr (i, q), l, g, r⟩ := by
  rcases hq with hq | hq <;> subst hq
  · by_cases hi : i = i0
    · rw [← hi] at *
      have hh : (seqBranchK k M Br route e i).halted
          ⟨Sum.inr (i, (Br i).accept), l, g, r⟩ := Or.inl (by simp [seqBranchK])
      rw [TM.step, if_pos hh]
    · have hnh : ¬ (seqBranchK k M Br route e i0).halted
          ⟨Sum.inr (i, (Br i).accept), l, g, r⟩ := by
        intro hh
        rcases hh with hh | hh
        · have h' : (Sum.inr (i, (Br i).accept) : Q ⊕ (Fin k × Q)) =
              Sum.inr (i0, (Br i0).accept) := by simpa using hh
          exact hi (congrArg (fun p : Fin k × Q => p.1) (Sum.inr.inj h'))
        · have h' : (Sum.inr (i, (Br i).accept) : Q ⊕ (Fin k × Q)) =
              Sum.inr (i0, (Br i0).reject) := by simpa using hh
          exact hi (congrArg (fun p : Fin k × Q => p.1) (Sum.inr.inj h'))
      rw [TM.step, if_neg hnh]
      simp [seqBranchK, hidle.1, TM.move]
  · by_cases hi : i = i0
    · rw [← hi] at *
      have hh : (seqBranchK k M Br route e i).halted
          ⟨Sum.inr (i, (Br i).reject), l, g, r⟩ := Or.inr (by simp [seqBranchK])
      rw [TM.step, if_pos hh]
    · have hnh : ¬ (seqBranchK k M Br route e i0).halted
          ⟨Sum.inr (i, (Br i).reject), l, g, r⟩ := by
        intro hh
        rcases hh with hh | hh
        · have h' : (Sum.inr (i, (Br i).reject) : Q ⊕ (Fin k × Q)) =
              Sum.inr (i0, (Br i0).accept) := by simpa using hh
          exact hi (congrArg (fun p : Fin k × Q => p.1) (Sum.inr.inj h'))
        · have h' : (Sum.inr (i, (Br i).reject) : Q ⊕ (Fin k × Q)) =
              Sum.inr (i0, (Br i0).reject) := by simpa using hh
          exact hi (congrArg (fun p : Fin k × Q => p.1) (Sum.inr.inj h'))
      rw [TM.step, if_neg hnh]
      simp [seqBranchK, hidle.2, TM.move]

/-- **`run_lane_fix`**：路内格局一旦落在该路停机态，整机任意多步不动。 -/
theorem run_lane_fix (i : Fin k) (hidle : LaneIdle k Br i) (c : Cfg Q Γ)
    (hc : c.state = (Br i).accept ∨ c.state = (Br i).reject) (n : ℕ) :
    (seqBranchK k M Br route e i0).run n (mapSt (laneMap i) c) = mapSt (laneMap i) c := by
  obtain ⟨q, l, g, r⟩ := c
  induction n with
  | zero => rfl
  | succ n ih =>
    show (seqBranchK k M Br route e i0).run n
        ((seqBranchK k M Br route e i0).step ⟨Sum.inr (i, q), l, g, r⟩) = _
    rw [step_lane_fix k M Br route e i0 i hidle hc l g r]
    exact ih

/-- **`run_max`**：`m` 步判机 + `1` 步派发 + `S` 步该路（`S ≥ s`，`s` 步时该路已停在自己的
停机态，之后靠 `run_lane_fix` 空转到 `S`）。 -/
theorem run_max (hblankAll : ∀ i, M.blank = (Br i).blank) (hidle : ∀ i, LaneIdle k Br i)
    {i : Fin k} (c0 : Cfg Q Γ) (m s S : ℕ) (hsS : s ≤ S)
    (hroute : ∀ j, j < m → route ((M.run j c0).state) = none)
    (hnh : ∀ j, j < m → (M.run j c0).state ≠ M.accept ∧ (M.run j c0).state ≠ M.reject)
    (hm : route ((M.run m c0).state) = some i)
    (hlane : ∀ j, j < s →
      ((Br i).run j ⟨e i, (M.run m c0).left, (M.run m c0).head, (M.run m c0).right⟩).state ≠
          (Br i).accept ∧
        ((Br i).run j ⟨e i, (M.run m c0).left, (M.run m c0).head, (M.run m c0).right⟩).state ≠
          (Br i).reject)
    (hstop : ((Br i).run s ⟨e i, (M.run m c0).left, (M.run m c0).head,
      (M.run m c0).right⟩).state = (Br i).accept ∨
      ((Br i).run s ⟨e i, (M.run m c0).left, (M.run m c0).head,
        (M.run m c0).right⟩).state = (Br i).reject) :
    (seqBranchK k M Br route e i0).run (m + 1 + S) (mapSt Sum.inl c0) =
      mapSt (laneMap i)
        ((Br i).run s ⟨e i, (M.run m c0).left, (M.run m c0).head, (M.run m c0).right⟩) := by
  rw [show m + 1 + S = (m + 1 + s) + (S - s) by omega, TM.run_add]
  rw [run k M Br route e i0 hblankAll c0 m s hroute hnh hm hlane]
  exact run_lane_fix k M Br route e i0 i (hidle i) _ hstop (S - s)

end FixStep

/-! ## 2. k=2 退化的路侧 -/

section TwoLane

variable {Q Γ : Type} [DecidableEq Q]
variable (M1 M2 : TM Q Γ) (eA eR : Q) (route : Q → Option (Fin 2)) (e : Fin 2 → Q)

/-- **`two_lane_eq`**：k=2、两路都是 `M2` ⇒ **路侧**转移逐条等于 `seqBranch`。 -/
theorem two_lane_eq (hblank : M1.blank = M2.blank)
    (hidle : ∀ j : Fin 2, LaneIdle 2 (fun _ => M2) j)
    (j : Fin 2) (q : Q) (l : List Γ) (g : Γ) (r : List Γ) :
    mapSt (pairMap (k := 2))
        ((seqBranchK 2 M1 (fun _ => M2) route e 0).step ⟨Sum.inr (j, q), l, g, r⟩) =
      (seqBranch M1 M2 eA eR).step ⟨Sum.inr q, l, g, r⟩ := by
  by_cases hacc : q = M2.accept
  · subst hacc
    rw [step_lane_fix 2 M1 (fun _ => M2) route e 0 j (hidle j) (Or.inl rfl) l g r]
    have hh : (seqBranch M1 M2 eA eR).halted ⟨Sum.inr M2.accept, l, g, r⟩ := Or.inl rfl
    rw [TM.step, if_pos hh]
    rfl
  · by_cases hrej : q = M2.reject
    · subst hrej
      rw [step_lane_fix 2 M1 (fun _ => M2) route e 0 j (hidle j) (Or.inr rfl) l g r]
      have hh : (seqBranch M1 M2 eA eR).halted ⟨Sum.inr M2.reject, l, g, r⟩ := Or.inr rfl
      rw [TM.step, if_pos hh]
      rfl
    · rw [step_lane 2 M1 (fun _ => M2) route e 0 j hblank hacc hrej l g r]
      rw [seqBranch_step_inr M1 M2 eA eR hblank hacc hrej]
      rfl

end TwoLane

/-! ## 3. `Ctl.out : Fin k` —— k 标签出口环 -/

namespace OutWire

/-- k 标签版控制态：`scan` / `pending` / `sub qs` 同 `hangHalt`；`out i` 是**标签出口**
（不是本机停机态，留给 `seqBranchK` 的 `route` 派发）。 -/
inductive Ctl (k : ℕ) (Qs : Type) where
  | scan : Ctl k Qs
  | pending : Ctl k Qs
  | sub : Qs → Ctl k Qs
  | out : Fin k → Ctl k Qs
  deriving DecidableEq

/-- **`hangHalt` 的 k 标签版**：`M` 走到 `ask` ⇒ 扫到空白进子机 `S`；`sub qs` 上
`nout qs = some i` ⇒ 打 `out i` 标签；否则继续跑 `S`。本机 accept/reject 仍是 `M` 自己的
（`out i` 不停机，故意留给上层派发）。 -/
def hangHaltK {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
    (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (nout : Qs → Option (Fin k)) :
    TM (Q ⊕ Ctl k Qs) Γ where
  start := Sum.inl M.start
  accept := Sum.inl M.accept
  reject := Sum.inl M.reject
  blank := M.blank
  inp := M.inp
  δ q c :=
    match q with
    | Sum.inl q0 =>
      if q0 = ask then (Sum.inr Ctl.scan, c, Dir.stay)
      else
        let r := M.δ q0 c
        (Sum.inl r.1, r.2.1, r.2.2)
    | Sum.inr ctl =>
      match ctl with
      | Ctl.scan =>
        if c = M.blank then (Sum.inr Ctl.pending, c, Dir.stay)
        else (Sum.inr Ctl.scan, c, Dir.left)
      | Ctl.pending => (Sum.inr (Ctl.sub S.start), c, Dir.stay)
      | Ctl.sub qs =>
        match nout qs with
        | some i => (Sum.inr (Ctl.out i), c, Dir.stay)
        | none =>
          let r := S.δ qs c
          (Sum.inr (Ctl.sub r.1), r.2.1, r.2.2)
      | Ctl.out i => (Sum.inr (Ctl.out i), c, Dir.stay)

section Ring

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (nout : Qs → Option (Fin k))

/-- **标签环一步**：`nout qs = some i` ⇒ 从 `sub qs` 一步到 `out i`（带子不动）。 -/
theorem hangHaltK_step_out (qs : Qs) (i : Fin k) (h : nout qs = some i)
    (l : List Γ) (g : Γ) (r : List Γ) :
    (hangHaltK k M ask S nout).step ⟨Sum.inr (Ctl.sub qs), l, g, r⟩ =
      ⟨Sum.inr (Ctl.out i), l, g, r⟩ := by
  have hnh : ¬ (hangHaltK k M ask S nout).halted ⟨Sum.inr (Ctl.sub qs), l, g, r⟩ := by
    simp [TM.halted, hangHaltK]
  rw [TM.step, if_neg hnh]
  simp [hangHaltK, h, TM.move]

/-- `out i` 上一步不动（`Dir.stay`）。 -/
theorem hangHaltK_out_idle (i : Fin k) (g : Γ) :
    (hangHaltK k M ask S nout).δ (Sum.inr (Ctl.out i)) g =
      (Sum.inr (Ctl.out i), g, Dir.stay) := rfl

/-- 派发表：`out i` ⇒ 第 `i` 路；其它 ⇒ `none`（照 `M` 走）。 -/
def routeOut {Q Qs : Type} {k : ℕ} : (Q ⊕ Ctl k Qs) → Option (Fin k)
  | Sum.inr (Ctl.out i) => some i
  | _ => none

/-- `out i` **不是**本机停机态（留给上层 `route` 派发）。 -/
theorem hangHaltK_out_notHalted (i : Fin k) (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (hangHaltK k M ask S nout).halted ⟨Sum.inr (Ctl.out i), l, g, r⟩ := by
  simp [TM.halted, hangHaltK]

@[simp] theorem routeOut_out (i : Fin k) :
    routeOut (Q := Q) (Qs := Qs) (k := k) (Sum.inr (Ctl.out i) : Q ⊕ Ctl k Qs) = some i := rfl

/-- **接线**：把 `hangHaltK` 当判机、`routeOut` 当派发表塞进 `seqBranchK`，
`out i` 状态上一步就进第 `i` 路的 `e i`。 -/
theorem wire_out_step (Br : Fin k → TM (Q ⊕ Ctl k Qs) Γ) (e : Fin k → (Q ⊕ Ctl k Qs))
    (i0 : Fin k) (i : Fin k) (l : List Γ) (g : Γ) (r : List Γ) :
    (seqBranchK k (hangHaltK k M ask S nout) Br (routeOut (k := k)) e i0).step
        ⟨Sum.inl (Sum.inr (Ctl.out i)), l, g, r⟩ =
      ⟨Sum.inr (i, e i), l, g, r⟩ :=
  step_bridge k (hangHaltK k M ask S nout) Br (routeOut (k := k)) e i0 rfl l g r

end Ring

end OutWire

end SeqBranchK

end PvsNP
