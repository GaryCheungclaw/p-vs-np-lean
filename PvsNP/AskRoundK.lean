import PvsNP.SeqBranchKClose

set_option synthInstance.maxSize 4000

/-!
# F18 · `k` 版整机：`hangHaltK` 的 run 闭式 + `askRoundBK = seqBranchK ◂ hangHaltK ◂ 写回`

F17 给了 `hangHaltK`（`Ctl.out : Fin k` 标签版）的**一步**件（`hangHaltK_step_out`、
`hangHaltK_out_idle`、`routeOut`、`wire_out_step`），本文件补两块：

1. **`hangHaltK` 的 run 闭式**（子机段）：
   - `step_sub_none`：`nout qs = none` ⇒ 从 `sub qs` 一步就是子机 `S` 的镜像（需 `M.blank = S.blank`）。
   - `run_sub_prefix`：`j ≤ t` 步后仍在 `sub`，且状态逐字是 `Ctl.sub (S.run j c).state`。
   - `run_sub`：`t` 步子机 + `1` 步打标签 ⇒ 在 `Ctl.out i`。
   - **`none` 支的语义**：`hangHaltK` 的 `sub` 分支在 `none` 时**不看 `S` 是否停机**，直接按
     `S.δ` 走；所以闭式要一个接口条件
     `hnA / hnR : nout qs = none ⇒ qs ≠ S.accept ∧ qs ≠ S.reject`
     （即「`nout` 必须在 `S` 的停机态上给出标签」）。有了它，`none` 支永远拿不到已停机的
     `S` 态，缺口就补上了 —— 这是**接口契约**，不是偷懒；缺了它 `hangHaltK` 会把 `S.accept`
     当普通态继续跑（NOTES_F17 §4.1 记的正是这条）。
2. **`askRoundBK` 整机**：`seqBranchK k (hangHaltK …) ansLane routeOut (out ·) i0`。
   `ansLane` 是 `writeAnsK` 在 `Q ⊕ Ctl k Qs` 上的抬版（入口 `out i` ⇒ 一步写 `v i`，停在
   `pending`）。步数账：`hangHaltK` 闭式 `t + 1` + 派发 `1` + 写回 `1` = `t + 3`。

零 sorry / 零 admit；公理只 `propext` / `Quot.sound`（本文件不用 `Classical`）。
-/

namespace PvsNP

namespace AskRoundK

open TM
open PvsNP.AskBranch
open PvsNP.SeqBranchK
open PvsNP.SeqBranchK.OutWire

/-! ## 1. `hangHaltK` 的 run 闭式 -/

/-- `sub` 状态嵌入：`qs ↦ inr (Ctl.sub qs)`。 -/
def subMap {Q Qs : Type} {k : ℕ} : Qs → Q ⊕ Ctl k Qs := fun qs => Sum.inr (Ctl.sub qs)

section RunSub

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (nout : Qs → Option (Fin k))

/-- **`none` 支一步 = 子机镜像**：`nout qs = none` 且 `qs` 不是 `S` 的停机态 ⇒ 从 `sub qs`
一步等价于 `S` 自己走一步（状态嵌回 `Ctl.sub`）。 -/
theorem step_sub_none (hbl : M.blank = S.blank) {qs : Qs} (h : nout qs = none)
    (hA : qs ≠ S.accept) (hR : qs ≠ S.reject) (l : List Γ) (g : Γ) (r : List Γ) :
    (hangHaltK k M ask S nout).step ⟨Sum.inr (Ctl.sub qs), l, g, r⟩ =
      mapSt (subMap (Q := Q) (Qs := Qs) (k := k)) (S.step ⟨qs, l, g, r⟩) := by
  have hnh : ¬ (hangHaltK k M ask S nout).halted ⟨Sum.inr (Ctl.sub qs), l, g, r⟩ := by
    simp [TM.halted, hangHaltK]
  have hnhS : ¬ S.halted ⟨qs, l, g, r⟩ := by
    intro hh
    exact hh.elim hA hR
  rw [TM.step, if_neg hnh, TM.step, if_neg hnhS]
  generalize hδ : S.δ qs g = dd
  obtain ⟨s', a', dir⟩ := dd
  cases dir <;> (cases l <;> cases r <;>
    simp [hangHaltK, h, hδ, TM.move, mapSt, subMap, hbl])

/-- **`sub` 段前缀闭式**：沿途 `nout` 都 `none` 时，`j` 步后状态逐字是 `Ctl.sub (S.run j c).state`
（带子也就是 `S.run j c` 的带子）。 -/
theorem run_sub_prefix (hbl : M.blank = S.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    {c : Cfg Qs Γ} (t : ℕ) (hnone : ∀ j, j < t → nout ((S.run j c).state) = none) :
    ∀ j, j ≤ t →
      (hangHaltK k M ask S nout).run j ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩ =
        mapSt (subMap (Q := Q) (Qs := Qs) (k := k)) (S.run j c) := by
  have hpref : ∀ (t : ℕ) (c : Cfg Qs Γ),
      (∀ j, j < t → nout ((S.run j c).state) = none) →
      (hangHaltK k M ask S nout).run t ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩ =
        mapSt (subMap (Q := Q) (Qs := Qs) (k := k)) (S.run t c) := by
    intro t
    induction t with
    | zero => intro c _; rfl
    | succ t ih =>
      intro c hn
      show (hangHaltK k M ask S nout).run t
        ((hangHaltK k M ask S nout).step
          ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩) =
        mapSt (subMap (Q := Q) (Qs := Qs) (k := k)) (S.run t (S.step c))
      rw [step_sub_none k M ask S nout hbl (qs := c.state) (hn 0 (by omega))
        (hnA _ (hn 0 (by omega))) (hnR _ (hn 0 (by omega)))]
      exact ih (S.step c) (fun j hj => hn (j + 1) (by omega))
  intro j hj
  exact hpref j c (fun i hi => hnone i (by omega))

/-- **`hangHaltK` 子机段 run 闭式**：`t` 步跑到 `nout` 给出标签 `i` ⇒ 再 `1` 步打进 `Ctl.out i`。 -/
theorem run_sub (hbl : M.blank = S.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    (t : ℕ) {c : Cfg Qs Γ} {i : Fin k}
    (hnone : ∀ j, j < t → nout ((S.run j c).state) = none)
    (hsome : nout ((S.run t c).state) = some i) :
    (hangHaltK k M ask S nout).run (t + 1)
        ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩ =
      ⟨Sum.inr (Ctl.out i), (S.run t c).left, (S.run t c).head, (S.run t c).right⟩ := by
  rw [show t + 1 = t + 1 from rfl, TM.run_add (m := t) (n := 1),
    run_sub_prefix k M ask S nout hbl hnA hnR t hnone t le_rfl]
  show (hangHaltK k M ask S nout).step
      (mapSt (subMap (Q := Q) (Qs := Qs) (k := k)) (S.run t c)) = _
  rw [show mapSt (subMap (Q := Q) (Qs := Qs) (k := k)) (S.run t c) =
      (⟨Sum.inr (Ctl.sub ((S.run t c).state)), (S.run t c).left, (S.run t c).head,
        (S.run t c).right⟩ : Cfg (Q ⊕ Ctl k Qs) Γ) from rfl]
  rw [hangHaltK_step_out k M ask S nout ((S.run t c).state) i hsome
    (S.run t c).left (S.run t c).head (S.run t c).right]

/-- `sub` 段的 run **不会**落进 `hangHaltK` 的停机态（停机态只在 `Sum.inl`）。 -/
theorem run_sub_not_halted (hbl : M.blank = S.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    {c : Cfg Qs Γ} (t : ℕ) (hnone : ∀ j, j < t → nout ((S.run j c).state) = none)
    (j : ℕ) (hj : j < t + 1) :
    ((hangHaltK k M ask S nout).run j
        ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩).state ≠
        (hangHaltK k M ask S nout).accept ∧
      ((hangHaltK k M ask S nout).run j
        ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩).state ≠
        (hangHaltK k M ask S nout).reject := by
  have hst : ((hangHaltK k M ask S nout).run j
      ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩).state =
      Sum.inr (Ctl.sub ((S.run j c).state)) :=
    congrArg Cfg.state (run_sub_prefix k M ask S nout hbl hnA hnR t hnone j (by omega))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hst] at h
    rw [show (hangHaltK k M ask S nout).accept = Sum.inl M.accept from rfl] at h
    exact (by cases h)
  · rw [hst] at h
    rw [show (hangHaltK k M ask S nout).reject = Sum.inl M.reject from rfl] at h
    exact (by cases h)

end RunSub

/-! ## 2. 写回路的 `k` 路抬版（`writeAnsK` 在 `Q ⊕ Ctl k Qs` 上的版本） -/

/-- **写回路的抬版**：入口 `Ctl.out i` ⇒ 一步把头上写成 `v i`，停在 `Ctl.pending`；
`pending`（accept）/ `scan`（reject）上一步不动（喂 `LaneIdle`）；其余状态原样不动。 -/
def ansLane {Q Γ Qs : Type} {k : ℕ} (v : Fin k → Γ) (blank : Γ) (i0 : Fin k) :
    TM (Q ⊕ Ctl k Qs) Γ where
  start := Sum.inr (Ctl.out i0)
  accept := Sum.inr Ctl.pending
  reject := Sum.inr Ctl.scan
  blank := blank
  inp := fun _ => blank
  δ q g :=
    match q with
    | Sum.inr (Ctl.out i) => (Sum.inr Ctl.pending, v i, Dir.stay)
    | Sum.inr Ctl.pending => (Sum.inr Ctl.pending, g, Dir.stay)
    | Sum.inr Ctl.scan => (Sum.inr Ctl.scan, g, Dir.stay)
    | _ => (q, g, Dir.stay)

section AnsLane

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Qs]
variable {k : ℕ} (v : Fin k → Γ) (blank : Γ) (i0 : Fin k)

/-- **入口一步写回**：从 `inr (Ctl.out i)` 一步 ⇒ 头格 `v i`，停在 `Ctl.pending`。 -/
theorem ansLane_step_entry (i : Fin k) (l : List Γ) (g : Γ) (r : List Γ) :
    (ansLane (Q := Q) (Qs := Qs) v blank i0).step ⟨Sum.inr (Ctl.out i), l, g, r⟩ =
      ⟨Sum.inr (Ctl.pending : Ctl k Qs), l, v i, r⟩ := by
  have hnh : ¬ (ansLane (Q := Q) (Qs := Qs) v blank i0).halted
      ⟨Sum.inr (Ctl.out i), l, g, r⟩ := by
    simp [TM.halted, ansLane]
  rw [TM.step, if_neg hnh]
  simp [ansLane, TM.move]

/-- 抬版写回路的停机态一步不动（`LaneIdle` 需要的两条）。 -/
theorem ansLane_laneIdle (i : Fin k) :
    LaneIdle k (fun _ => ansLane (Q := Q) (Qs := Qs) v blank i0) i :=
  ⟨fun g => rfl, fun g => rfl⟩

end AnsLane

/-! ## 3. 整机：`askRoundBK = seqBranchK ◂ hangHaltK ◂ ansLane` -/

section Whole

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (nout : Qs → Option (Fin k))
variable (v : Fin k → Γ) (i0 : Fin k)

/-- **`k` 版整机**：判机 = `hangHaltK`；派发表 = `routeOut`；第 `i` 路 = `ansLane`
（入口 `Ctl.out i`，写 `v i`）。停机态是 `inr (i0, inr Ctl.pending)`。 -/
def askRoundBK : TM ((Q ⊕ Ctl k Qs) ⊕ (Fin k × (Q ⊕ Ctl k Qs))) Γ :=
  seqBranchK k (hangHaltK k M ask S nout)
    (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
    (routeOut (Q := Q) (Qs := Qs) (k := k))
    (fun i => Sum.inr (Ctl.out i)) i0

/-- 整机入口 = `hangHaltK` 入口的 `Sum.inl` 嵌入。 -/
theorem askRoundBK_init (x : List Bool) :
    (askRoundBK k M ask S nout v i0).init x =
      mapSt Sum.inl ((hangHaltK k M ask S nout).init x) := by
  cases x <;> rfl

/-- **整机 run**：`hangHaltK` 闭式 `t + 1`（到 `out i`）+ 派发 `1` + 写回 `1` = `t + 3` 步，
出口头格 `v i`，状态 `inr (i, inr Ctl.pending)`。 -/
theorem askRoundBK_run (hbl : M.blank = S.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    (t : ℕ) {c : Cfg Qs Γ} {i : Fin k}
    (hnone : ∀ j, j < t → nout ((S.run j c).state) = none)
    (hsome : nout ((S.run t c).state) = some i) :
    (askRoundBK k M ask S nout v i0).run (t + 3)
        ⟨Sum.inl (Sum.inr (Ctl.sub c.state)), c.left, c.head, c.right⟩ =
      ⟨Sum.inr (i, (Sum.inr (Ctl.pending : Ctl k Qs))), (S.run t c).left, v i,
        (S.run t c).right⟩ := by
  -- ① `t + 1` 步：`hangHaltK` 走到 `Ctl.out i`（判机段由 `run_inl` 搬）
  have hHrun := run_sub k M ask S nout hbl hnA hnR t hnone hsome
  have hHnh : ∀ j, j < t + 1 →
      ((hangHaltK k M ask S nout).run j
          ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩).state ≠
          (hangHaltK k M ask S nout).accept ∧
        ((hangHaltK k M ask S nout).run j
          ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩).state ≠
          (hangHaltK k M ask S nout).reject :=
    fun j hj => run_sub_not_halted k M ask S nout hbl hnA hnR t hnone j hj
  have hroute0 : ∀ j, j < t + 1 →
      (routeOut (Q := Q) (Qs := Qs) (k := k))
        (((hangHaltK k M ask S nout).run j
          ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩).state) = none := by
    intro j hj
    have hst : ((hangHaltK k M ask S nout).run j
        ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩).state =
        Sum.inr (Ctl.sub ((S.run j c).state)) :=
      congrArg Cfg.state (run_sub_prefix k M ask S nout hbl hnA hnR t hnone j (by omega))
    rw [hst]
    rfl
  have h1 : (askRoundBK k M ask S nout v i0).run (t + 1)
      ⟨Sum.inl (Sum.inr (Ctl.sub c.state)), c.left, c.head, c.right⟩ =
      ⟨Sum.inl (Sum.inr (Ctl.out i)), (S.run t c).left, (S.run t c).head,
        (S.run t c).right⟩ := by
    show (seqBranchK k (hangHaltK k M ask S nout)
        (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
        (routeOut (Q := Q) (Qs := Qs) (k := k))
        (fun i => Sum.inr (Ctl.out i)) i0).run (t + 1)
        (mapSt Sum.inl ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩) = _
    rw [run_inl k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0
      ⟨Sum.inr (Ctl.sub c.state), c.left, c.head, c.right⟩ (t + 1) hroute0 hHnh, hHrun]
    rfl
  -- ② `1` 步：派进第 `i` 路
  have h2 : (askRoundBK k M ask S nout v i0).run (t + 2)
      ⟨Sum.inl (Sum.inr (Ctl.sub c.state)), c.left, c.head, c.right⟩ =
      ⟨Sum.inr (i, Sum.inr (Ctl.out i)), (S.run t c).left, (S.run t c).head,
        (S.run t c).right⟩ := by
    rw [show t + 2 = (t + 1) + 1 by omega, TM.run_add (m := t + 1) (n := 1), h1]
    show (askRoundBK k M ask S nout v i0).step
        ⟨Sum.inl (Sum.inr (Ctl.out i)), (S.run t c).left, (S.run t c).head,
          (S.run t c).right⟩ = _
    show (seqBranchK k (hangHaltK k M ask S nout)
        (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
        (routeOut (Q := Q) (Qs := Qs) (k := k))
        (fun i => Sum.inr (Ctl.out i)) i0).step
        ⟨Sum.inl (Sum.inr (Ctl.out i)), (S.run t c).left, (S.run t c).head,
          (S.run t c).right⟩ = _
    rw [wire_out_step k M ask S nout
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (fun i => Sum.inr (Ctl.out i)) i0 i]
  -- ③ `1` 步：写回 `v i`
  rw [show t + 3 = (t + 2) + 1 by omega, TM.run_add (m := t + 2) (n := 1), h2]
  show (askRoundBK k M ask S nout v i0).step
      ⟨Sum.inr (i, Sum.inr (Ctl.out i)), (S.run t c).left, (S.run t c).head,
        (S.run t c).right⟩ = _
  show (seqBranchK k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0).step
      ⟨Sum.inr (i, Sum.inr (Ctl.out i)), (S.run t c).left, (S.run t c).head,
        (S.run t c).right⟩ = _
  rw [step_lane k (hangHaltK k M ask S nout)
    (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
    (routeOut (Q := Q) (Qs := Qs) (k := k))
    (fun i => Sum.inr (Ctl.out i)) i0 i rfl
    (fun h => by cases h) (fun h => by cases h)]
  show mapSt (laneMap i) ((ansLane (Q := Q) (Qs := Qs) v M.blank i0).step
      ⟨Sum.inr (Ctl.out i), (S.run t c).left, (S.run t c).head, (S.run t c).right⟩) = _
  rw [ansLane_step_entry]
  rfl

/-- **整机停机**：`i = i0` 时出口正是 `askRoundBK` 的接受态。 -/
theorem askRoundBK_halted (hbl : M.blank = S.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    (t : ℕ) {c : Cfg Qs Γ}
    (hnone : ∀ j, j < t → nout ((S.run j c).state) = none)
    (hsome : nout ((S.run t c).state) = some i0) :
    (askRoundBK k M ask S nout v i0).halted
      ((askRoundBK k M ask S nout v i0).run (t + 3)
        ⟨Sum.inl (Sum.inr (Ctl.sub c.state)), c.left, c.head, c.right⟩) := by
  rw [askRoundBK_run k M ask S nout v i0 hbl hnA hnR t hnone hsome]
  exact Or.inl rfl

end Whole

/-! ## 4. `decide` 小例（k=2，最小参数） -/

namespace Demo

/-- 子机：单态自环；`nout` 一进就给 `1` 号标签（`t = 0`）。 -/
def dS : TM Unit Bool where
  start := ()
  accept := ()
  reject := ()
  blank := false
  inp := fun _ => false
  δ _ _ := ((), false, Dir.stay)

/-- `dS` 的标签表：全给 `1`。 -/
def dNout : Unit → Option (Fin 2) := fun _ => some 1

/-- 答案表：`![true, false]`。 -/
def dV : Fin 2 → Bool := ![true, false]

/-- `t = 0`：进 `sub` 一步就打 `1` 号标签 ⇒ 总共 `0 + 3 = 3` 步，头格是 `v 1 = false`。 -/
theorem demo_sub0 :
    ((PvsNP.AskRoundK.askRoundBK 2 dS () dS dNout dV 1).run 3
        ⟨Sum.inl (Sum.inr (OutWire.Ctl.sub ())), [], false, []⟩).head = false := by
  decide

/-- 两态子机：`0 → 1`、`1` 自环；`nout 0 = none`、`nout 1 = some 0` —— 真走了一步子机
（`t = 1`），整机 `1 + 3 = 4` 步，头格 `v 0 = true`，且 `i = i0 = 0` ⇒ 停机。 -/
def eS : TM (Fin 2) Bool where
  start := 0
  accept := 1
  reject := 1
  blank := false
  inp := fun _ => false
  δ q _ := if q = 0 then (1, false, Dir.stay) else (1, false, Dir.stay)

/-- `eS` 的标签表：`0 ↦ none`，`1 ↦ some 0`。 -/
def eNout : Fin 2 → Option (Fin 2) := fun q => if q = 0 then none else some 0

theorem demo_sub1 :
    ((PvsNP.AskRoundK.askRoundBK 2 eS 0 eS eNout dV 0).run 4
        ⟨Sum.inl (Sum.inr (OutWire.Ctl.sub 0)), [], false, []⟩).head = true := by
  decide

theorem demo_sub1_halted :
    (PvsNP.AskRoundK.askRoundBK 2 eS 0 eS eNout dV 0).halted
      ((PvsNP.AskRoundK.askRoundBK 2 eS 0 eS eNout dV 0).run 4
        ⟨Sum.inl (Sum.inr (OutWire.Ctl.sub 0)), [], false, []⟩) := by
  decide

end Demo

end AskRoundK

end PvsNP
