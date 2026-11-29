import PvsNP.AskBranch

set_option synthInstance.maxSize 4000

/-!
# F16 · `k` 路分流 + `k` 答案写回

`AskBranch` 只给了**两路**分流（接受/拒绝各一路）。本文件把分流推广到 `k` 路：

1. `seqBranchK`：判机 `M` 走到 `route q = some i` 的态 ⇒ 一步进第 `i` 路（该路从 `e i` 起跑）；
   否则照 `M` 走。第 `i` 路内部就是 `Br i` 的镜像。本机的停机态是
   `inr (i0, (Br i0).accept)` / `inr (i0, (Br i0).reject)` ——**只有 `i0` 这一路的停机态**
   参与停机判定（`i0` 显式给出，k=2 时取 `0`）。
2. `seqBranchK_run`：`m` 步判机 + `1` 步派发 + `s` 步该路，逐字给出出口格局。
   `seqBranchK_run_max`：给各路的统一上界 `S`（即各路自步数的 max），用「该路停机态一步不动」
   把 `s` 抬到 `S`，步数变成 `m + 1 + S`。
3. `seqBranchK_noHalt`：同前提下的不停机。
4. `seqBranchK_two_eq` / `seqBranchK_two_lane_eq`：k=2、两路同一台 `M2` 时退化成 `seqBranch`
   （逐条转移，状态用 `Sum.map id Prod.snd` 投影）。
5. `writeAnsK`：k 个入口各写 `v i` —— `writeAnsB` 的 k 版。

零 sorry / 零 admit；没用 Classical。
-/

namespace PvsNP

namespace SeqBranchK

open TM
open PvsNP.AskBranch

/-- 第 `i` 路的注入：`q ↦ inr (i, q)`。 -/
def laneMap {Q : Type} {k : ℕ} (i : Fin k) (q : Q) : Q ⊕ (Fin k × Q) := Sum.inr (i, q)

/-- 第 `i` 路的投影：`inl q ↦ q`，`inr (_, q) ↦ q`（k=2 退化时用）。 -/
def pairMap {Q : Type} {k : ℕ} : Q ⊕ (Fin k × Q) → Q ⊕ Q
  | Sum.inl q => Sum.inl q
  | Sum.inr p => Sum.inr p.2

@[simp] theorem pairMap_inl {Q : Type} {k : ℕ} (q : Q) : (pairMap (k := k)) (Sum.inl q) = Sum.inl q := rfl

@[simp] theorem pairMap_inr {Q : Type} {k : ℕ} (i : Fin k) (q : Q) :
    (pairMap (k := k)) (Sum.inr (i, q)) = Sum.inr q := rfl

/-! ## 1. 定义 -/

/-- **k 路分流机**。 -/
def seqBranchK {Q Γ : Type} [DecidableEq Q] (k : ℕ)
    (M : TM Q Γ) (Br : Fin k → TM Q Γ) (route : Q → Option (Fin k))
    (e : Fin k → Q) (i0 : Fin k) : TM (Q ⊕ (Fin k × Q)) Γ where
  start := Sum.inl M.start
  accept := Sum.inr (i0, (Br i0).accept)
  reject := Sum.inr (i0, (Br i0).reject)
  blank := M.blank
  inp := M.inp
  δ q g :=
    match q with
    | Sum.inl q1 =>
      match route q1 with
      | none =>
        match M.δ q1 g with
        | (q', g', d) => (Sum.inl q', g', d)
      | some i => (Sum.inr (i, e i), g, Dir.stay)
    | Sum.inr p =>
      match (Br p.1).δ p.2 g with
      | (q', g', d) => (Sum.inr (p.1, q'), g', d)

section Defs

variable {Q Γ : Type} [DecidableEq Q]
variable (k : ℕ) (M : TM Q Γ) (Br : Fin k → TM Q Γ) (route : Q → Option (Fin k))
variable (e : Fin k → Q) (i0 : Fin k)

@[simp] theorem seqBranchK_accept : (seqBranchK k M Br route e i0).accept =
    Sum.inr (i0, (Br i0).accept) := rfl

@[simp] theorem seqBranchK_reject : (seqBranchK k M Br route e i0).reject =
    Sum.inr (i0, (Br i0).reject) := rfl

/-- 换状态与移动可交换（判机侧）。 -/
theorem move_comm (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    mapSt Sum.inl (M.move s l a r d) = (seqBranchK k M Br route e i0).move (Sum.inl s) l a r d := by
  cases d <;> (cases r <;> cases l <;> rfl)

/-- 换状态与移动可交换（第 `i` 路，需空白一致）。 -/
theorem move_comm_lane (i : Fin k) (hblank : M.blank = (Br i).blank) (s : Q) (l : List Γ)
    (a : Γ) (r : List Γ) (d : Dir) :
    mapSt (laneMap i) ((Br i).move s l a r d) =
      (seqBranchK k M Br route e i0).move (Sum.inr (i, s)) l a r d := by
  cases d <;> (cases r <;> cases l <;> simp [TM.move, mapSt, laneMap, seqBranchK, hblank])

/-- 落在第 `i` 路且该路没到自己的停机态 ⇒ 本机不停机。 -/
theorem not_halted_inr {i : Fin k} {q : Q} (hA : q ≠ (Br i).accept) (hR : q ≠ (Br i).reject)
    (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (seqBranchK k M Br route e i0).halted (Cfg.mk (Sum.inr (i, q)) l g r) := by
  intro hh
  rcases hh with hh | hh
  · have hh' : (Sum.inr (i, q) : Q ⊕ (Fin k × Q)) = Sum.inr (i0, (Br i0).accept) := by
      simpa using hh
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj hh')
    rw [h1] at hA
    exact hA h2
  · have hh' : (Sum.inr (i, q) : Q ⊕ (Fin k × Q)) = Sum.inr (i0, (Br i0).reject) := by
      simpa using hh
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj hh')
    rw [h1] at hR
    exact hR h2

/-- `route q = none` ⇒ 判机照走（`q` 不是判机自己的停机态）。 -/
theorem step_inl (hroute : route q = none) (ha : q ≠ M.accept) (hr : q ≠ M.reject)
    (l : List Γ) (g : Γ) (r : List Γ) :
    (seqBranchK k M Br route e i0).step (Cfg.mk (Sum.inl q) l g r) =
      mapSt Sum.inl (M.step (Cfg.mk q l g r)) := by
  have hnh : ¬ (seqBranchK k M Br route e i0).halted (Cfg.mk (Sum.inl q) l g r) := by
    simp [TM.halted, seqBranchK]
  have hnh1 : ¬ M.halted (Cfg.mk q l g r) := by
    intro hh
    rcases hh with hh | hh
    · exact ha hh
    · exact hr hh
  rw [TM.step, if_neg hnh, TM.step, if_neg hnh1]
  generalize hδ : M.δ q g = δq
  obtain ⟨s, a, d⟩ := δq
  simp only [hδ, seqBranchK, hroute, mapSt]
  exact (move_comm k M Br route e i0 s l a r d).symm

/-- `route q = some i` ⇒ 一步派进第 `i` 路的 `e i`（带子不动）。 -/
theorem step_bridge (hroute : route q = some i) (l : List Γ) (g : Γ) (r : List Γ) :
    (seqBranchK k M Br route e i0).step (Cfg.mk (Sum.inl q) l g r) =
      Cfg.mk (Sum.inr (i, e i)) l g r := by
  have hnh : ¬ (seqBranchK k M Br route e i0).halted (Cfg.mk (Sum.inl q) l g r) := by
    simp [TM.halted, seqBranchK]
  rw [TM.step, if_neg hnh]
  simp [seqBranchK, hroute, TM.move]

/-- 第 `i` 路没到该路自己的停机态 ⇒ 就是该路的镜像（需空白一致）。 -/
theorem step_lane (i : Fin k) (hblank : M.blank = (Br i).blank) (ha : q ≠ (Br i).accept)
    (hr : q ≠ (Br i).reject) (l : List Γ) (g : Γ) (r : List Γ) :
    (seqBranchK k M Br route e i0).step (Cfg.mk (Sum.inr (i, q)) l g r) =
      mapSt (laneMap i) ((Br i).step (Cfg.mk q l g r)) := by
  have hnh := not_halted_inr k M Br route e i0 ha hr l g r
  have hnh2 : ¬ (Br i).halted (Cfg.mk q l g r) := by
    intro hh
    rcases hh with hh | hh
    · exact ha hh
    · exact hr hh
  rw [TM.step, if_neg hnh, TM.step, if_neg hnh2]
  generalize hδ : (Br i).δ q g = δq
  obtain ⟨s, a, d⟩ := δq
  simp only [hδ, seqBranchK, mapSt, laneMap]
  exact (move_comm_lane k M Br route e i0 i hblank s l a r d).symm

/-! ## 2. 整段 run -/

/-- 判机整段搬运（沿途 `route = none` 且没到判机自己的停机态）。 -/
theorem run_inl (c : Cfg Q Γ) (m : ℕ)
    (hroute : ∀ j, j < m → route ((M.run j c).state) = none)
    (hnh : ∀ j, j < m → (M.run j c).state ≠ M.accept ∧ (M.run j c).state ≠ M.reject) :
    (seqBranchK k M Br route e i0).run m (mapSt Sum.inl c) = mapSt Sum.inl (M.run m c) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    have h0 := hnh 0 (by omega)
    have hshift : ∀ j, j < m →
        route ((M.run j (M.step c)).state) = none ∧
          ((M.run j (M.step c)).state ≠ M.accept ∧ (M.run j (M.step c)).state ≠ M.reject) := by
      intro j hj
      have hr := hroute (j + 1) (by omega)
      have hn := hnh (j + 1) (by omega)
      simpa [TM.run] using And.intro hr hn
    show (seqBranchK k M Br route e i0).run m
        ((seqBranchK k M Br route e i0).step (mapSt Sum.inl c)) = _
    rw [show (seqBranchK k M Br route e i0).step (mapSt Sum.inl c) =
        mapSt Sum.inl (M.step c) from
      step_inl k M Br route e i0 (hroute 0 (by omega)) h0.1 h0.2 c.left c.head c.right]
    rw [ih (M.step c) (fun j hj => (hshift j hj).1) (fun j hj => (hshift j hj).2)]
    rfl

/-- 第 `i` 路整段搬运（沿途没到该路自己的停机态）。 -/
theorem run_lane (hblankAll : ∀ i, M.blank = (Br i).blank) {i : Fin k} (c : Cfg Q Γ) (s : ℕ)
    (hs : ∀ j, j < s →
      ((Br i).run j c).state ≠ (Br i).accept ∧ ((Br i).run j c).state ≠ (Br i).reject) :
    (seqBranchK k M Br route e i0).run s (mapSt (laneMap i) c) =
      mapSt (laneMap i) ((Br i).run s c) := by
  induction s generalizing c with
  | zero => rfl
  | succ s ih =>
    have h0 := hs 0 (by omega)
    have hshift : ∀ j, j < s →
        ((Br i).run j ((Br i).step c)).state ≠ (Br i).accept ∧
          ((Br i).run j ((Br i).step c)).state ≠ (Br i).reject := by
      intro j hj
      have := hs (j + 1) (by omega)
      simpa [TM.run] using this
    show (seqBranchK k M Br route e i0).run s
        ((seqBranchK k M Br route e i0).step (mapSt (laneMap i) c)) = _
    rw [show (seqBranchK k M Br route e i0).step (mapSt (laneMap i) c) =
        mapSt (laneMap i) ((Br i).step c) from
      step_lane k M Br route e i0 i (hblankAll i) h0.1 h0.2 c.left c.head c.right]
    rw [ih ((Br i).step c) hshift]
    rfl

/-- **k 路分流的整段 run**：`m` 步判机 + `1` 步派发 + `s` 步该路。 -/
theorem run (hblankAll : ∀ i, M.blank = (Br i).blank) {i : Fin k} (c0 : Cfg Q Γ) (m s : ℕ)
    (hroute : ∀ j, j < m → route ((M.run j c0).state) = none)
    (hnh : ∀ j, j < m → (M.run j c0).state ≠ M.accept ∧ (M.run j c0).state ≠ M.reject)
    (hm : route ((M.run m c0).state) = some i)
    (hlane : ∀ j, j < s →
      ((Br i).run j ⟨e i, (M.run m c0).left, (M.run m c0).head, (M.run m c0).right⟩).state ≠
          (Br i).accept ∧
        ((Br i).run j ⟨e i, (M.run m c0).left, (M.run m c0).head, (M.run m c0).right⟩).state ≠
          (Br i).reject) :
    (seqBranchK k M Br route e i0).run (m + 1 + s) (mapSt Sum.inl c0) =
      mapSt (laneMap i)
        ((Br i).run s ⟨e i, (M.run m c0).left, (M.run m c0).head, (M.run m c0).right⟩) := by
  have h1 : (seqBranchK k M Br route e i0).run (m + 1) (mapSt Sum.inl c0) =
      mapSt (laneMap i)
        ⟨e i, (M.run m c0).left, (M.run m c0).head, (M.run m c0).right⟩ := by
    rw [show m + 1 = m + 1 from rfl, TM.run_add (m := m) (n := 1),
      run_inl k M Br route e i0 c0 m hroute hnh]
    show (seqBranchK k M Br route e i0).step (mapSt Sum.inl (M.run m c0)) = _
    rw [show mapSt Sum.inl (M.run m c0) =
        Cfg.mk (Sum.inl (M.run m c0).state) (M.run m c0).left (M.run m c0).head
          (M.run m c0).right from rfl]
    rw [step_bridge k M Br route e i0 hm]
    rfl
  rw [show m + 1 + s = (m + 1) + s by omega, TM.run_add (m := m + 1) (n := s), h1]
  exact run_lane k M Br route e i0 hblankAll ⟨e i, (M.run m c0).left, (M.run m c0).head,
    (M.run m c0).right⟩ s hlane

/-- **不停机**：出口落在第 `i` 路且该路沿途（含第 `s` 步）没到自己的停机态。 -/
theorem noHalt (hblankAll : ∀ i, M.blank = (Br i).blank) {i : Fin k} (c0 : Cfg Q Γ) (m s : ℕ)
    (hroute : ∀ j, j < m → route ((M.run j c0).state) = none)
    (hnh : ∀ j, j < m → (M.run j c0).state ≠ M.accept ∧ (M.run j c0).state ≠ M.reject)
    (hm : route ((M.run m c0).state) = some i)
    (hlane : ∀ j, j ≤ s →
      ((Br i).run j ⟨e i, (M.run m c0).left, (M.run m c0).head, (M.run m c0).right⟩).state ≠
          (Br i).accept ∧
        ((Br i).run j ⟨e i, (M.run m c0).left, (M.run m c0).head, (M.run m c0).right⟩).state ≠
          (Br i).reject) :
    ¬ (seqBranchK k M Br route e i0).halted
        ((seqBranchK k M Br route e i0).run (m + 1 + s) (mapSt Sum.inl c0)) := by
  rw [run k M Br route e i0 hblankAll c0 m s hroute hnh hm (fun j hj => hlane j (by omega))]
  exact not_halted_inr k M Br route e i0 (hlane s le_rfl).1 (hlane s le_rfl).2 _ _ _

/-- 到了本机停机态之后，再跑多少步都一样（`TM.run_of_halted` 的直接推论）。 -/
theorem run_halted_stable {c : Cfg (Q ⊕ (Fin k × Q)) Γ}
    (h : (seqBranchK k M Br route e i0).halted c) (n : ℕ) :
    (seqBranchK k M Br route e i0).run n c = c :=
  TM.run_of_halted (seqBranchK k M Br route e i0) h n

end Defs

/-! ## 3. k=2 退化 -/

section Two

variable {Q Γ : Type} [DecidableEq Q]
variable (M1 M2 : TM Q Γ) (eA eR : Q) (route : Q → Option (Fin 2)) (e : Fin 2 → Q)

/-- k=2、两路都是 `M2` 时，判机侧的转移逐条等于 `seqBranch`（接受/拒绝/普通三档）。 -/
theorem two_eq (hne : M1.accept ≠ M1.reject)
    (hA : route M1.accept = some 0) (hR : route M1.reject = some 1)
    (hnone : ∀ q, q ≠ M1.accept → q ≠ M1.reject → route q = none)
    (he0 : e 0 = eA) (he1 : e 1 = eR) (q : Q) (l : List Γ) (g : Γ) (r : List Γ) :
    mapSt pairMap
        ((seqBranchK 2 M1 (fun _ => M2) route e 0).step (Cfg.mk (Sum.inl q) l g r)) =
      (seqBranch M1 M2 eA eR).step (Cfg.mk (Sum.inl q) l g r) := by
  by_cases hacc : q = M1.accept
  · subst hacc
    rw [step_bridge 2 M1 (fun _ => M2) route e 0 hA]
    rw [seqBranch_step_bridgeA]
    simp [mapSt, he0]
  · by_cases hrej : q = M1.reject
    · subst hrej
      rw [step_bridge 2 M1 (fun _ => M2) route e 0 hR]
      rw [seqBranch_step_bridgeR M1 M2 eA eR hne]
      simp [mapSt, he1]
    · rw [step_inl 2 M1 (fun _ => M2) route e 0 (hnone q hacc hrej) hacc hrej]
      rw [seqBranch_step_inl M1 M2 eA eR hacc hrej]
      rfl

end Two

/-! ## 4. k 答案写回 -/

namespace WriteAnsK

/-- k 个入口 + 终点 + 坏态。 -/
inductive WBK (k : ℕ) where
  | entry : Fin k → WBK k
  | done : WBK k
  | bad : WBK k
  deriving DecidableEq

/-- **k 答案写回机**：从 `entry i` 进 ⇒ 头格写 `v i`，停在 `done`；带子只改头格。 -/
def writeAnsK {Γ : Type} {k : ℕ} (v : Fin k → Γ) (blank : Γ) (i0 : Fin k) : TM (WBK k) Γ where
  start := WBK.entry i0
  accept := WBK.done
  reject := WBK.bad
  blank := blank
  inp := fun _ => blank
  δ q c :=
    match q with
    | WBK.entry i => (WBK.done, v i, Dir.stay)
    | WBK.done => (WBK.done, c, Dir.stay)
    | WBK.bad => (WBK.bad, c, Dir.stay)

section WriteAnsK

variable {Γ : Type} {k : ℕ} (v : Fin k → Γ) (blank : Γ) (i0 : Fin k)

theorem writeAnsK_step (i : Fin k) (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAnsK v blank i0).step ⟨WBK.entry i, l, a, r⟩ = ⟨WBK.done, l, v i, r⟩ := by
  have hnh : ¬ (writeAnsK v blank i0).halted ⟨WBK.entry i, l, a, r⟩ := by
    simp [TM.halted, writeAnsK]
  rw [TM.step, if_neg hnh]
  simp [writeAnsK, TM.move]

/-- 一步后的出口形：从 `entry i` 进 ⇒ 头格 `v i`。 -/
theorem writeAnsK_run_one (i : Fin k) (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAnsK v blank i0).run 1 ⟨WBK.entry i, l, a, r⟩ = ⟨WBK.done, l, v i, r⟩ := by
  show (writeAnsK v blank i0).step ⟨WBK.entry i, l, a, r⟩ = ⟨WBK.done, l, v i, r⟩
  exact writeAnsK_step v blank i0 i l a r

/-- 入口一步内不停机。 -/
theorem writeAnsK_noHalt (i : Fin k) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (writeAnsK v blank i0).halted ((writeAnsK v blank i0).run 0 ⟨WBK.entry i, l, a, r⟩) := by
  simp [TM.run, TM.halted, writeAnsK]

/-- `done` 上一步不动（喂 `seqBranchK` 的 `LaneIdle`）。 -/
theorem writeAnsK_laneIdle :
    (∀ g : Γ, (writeAnsK v blank i0).δ (writeAnsK v blank i0).accept g =
        ((writeAnsK v blank i0).accept, g, Dir.stay)) ∧
      (∀ g : Γ, (writeAnsK v blank i0).δ (writeAnsK v blank i0).reject g =
        ((writeAnsK v blank i0).reject, g, Dir.stay)) := by
  refine ⟨fun g => ?_, fun g => ?_⟩ <;> rfl

/-- `decide` 小例：`k=2`、`v = ![true, false]`，从 1 号入口进 ⇒ 头格 `false`。 -/
example : ((writeAnsK (![true, false] : Fin 2 → Bool) false 0).run 1
    ⟨WBK.entry 1, [], false, []⟩).head = false := by
  decide

end WriteAnsK

end WriteAnsK

end SeqBranchK

end PvsNP
