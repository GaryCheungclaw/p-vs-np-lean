import PvsNP.SpaceSim

/-!
# F1 · ask 应答设备（第一段：检测 + 派发 + 子机接口规格）

`NOTES_COLLAPSE_FINAL.md` §1 第 6 行 / §2 Q2 第 3 条：TM 层**完全没有** ask 应答设备。
本文件只做第一段（不许贪）：

1. `AskDevice.detect`：一台包住内层机 `M` 的机子。内层没进 `ask` 态就**逐字直通**；
   一进 `ask` 态就切到 `Ctl.scan`，沿左带（= 查询块 `z`）一路左走，
   碰到空白 ⇒ 切到 `Ctl.pending`（「子机待跑」态，不动点、永不停机）。
   此刻**查询 `z` 就是当时的左带**（不用搬、不用抄，这正是下一棒子机要读的东西）。
2. `askDetect_run`：逐字镜像 + 线性步数 `t + 1 + (k + 2)` + `pending` 不停机 + `decide` 小例。
3. `AskDevice.SubAnswerSpec`：子 `SpaceDecider` 的接口规格（一个 `Prop`，**本棒不实现**）。

## 坐标约定（写给下一棒）

- `Cfg` 的 `left` 是「最近的格子在前」。所以「查询块」= 进入 `ask` 那一刻的 `left`。
- `scan` 的扫描规则是「头格是空白就停」，因为 `move .left` 在 `left = []` 时会自动补一格空白，
  所以空查询（`z = []`）也统一吃 `k + 2` 步（`k = 0`）。
- `pending` 是**不动点**：`δ pending _ = (pending, 原符号, stay)`，因此它既不停机也不改带，
  子机要接进来只需把 `pending` 的 `δ` 换成「启动子机」。
-/

namespace PvsNP

namespace AskDevice

open TM

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- 检测机的控制态。`scan` = 沿左带找查询块尾；`pending` = 子机待跑（不动点）。 -/
inductive Ctl
  | scan
  | pending
  deriving DecidableEq, Repr

/-- 检测机：状态 `Q ⊕ Ctl`，带字母表**与内层机相同**（不占额外格）。 -/
def detect (M : TM Q Γ) (ask : Q) : TM (Q ⊕ Ctl) Γ where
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
    | Sum.inr Ctl.scan =>
      if c = M.blank then (Sum.inr Ctl.pending, c, Dir.stay)
      else (Sum.inr Ctl.scan, c, Dir.left)
    | Sum.inr Ctl.pending => (Sum.inr Ctl.pending, c, Dir.stay)

section Basic

variable (M : TM Q Γ) (ask : Q)

/-- `Ctl` 两个态都不是停机态。 -/
theorem not_halted_scan (c : Cfg (Q ⊕ Ctl) Γ) (h : c.state = Sum.inr Ctl.scan) :
    ¬ (detect M ask).halted c := by
  unfold TM.halted
  rw [h]
  intro hx
  rcases hx with hx | hx <;> exact Sum.inr_ne_inl hx

theorem not_halted_pending (c : Cfg (Q ⊕ Ctl) Γ) (h : c.state = Sum.inr Ctl.pending) :
    ¬ (detect M ask).halted c := by
  unfold TM.halted
  rw [h]
  intro hx
  rcases hx with hx | hx <;> exact Sum.inr_ne_inl hx

/-- `pending` 是不动点：一步之后原样。 -/
theorem step_pending (c : Cfg (Q ⊕ Ctl) Γ) (h : c.state = Sum.inr Ctl.pending) :
    (detect M ask).step c = c := by
  obtain ⟨s, l, a, r⟩ := c
  have hs : s = Sum.inr Ctl.pending := h
  subst hs
  simp only [TM.step, detect]
  rfl

theorem run_pending (c : Cfg (Q ⊕ Ctl) Γ) (h : c.state = Sum.inr Ctl.pending) :
    ∀ n, (detect M ask).run n c = c
  | 0 => rfl
  | n + 1 => by
    show (detect M ask).run n ((detect M ask).step c) = c
    rw [step_pending M ask c h]
    exact run_pending c h n

/-- `pending` 永不停机。 -/
theorem pending_noHalt (c : Cfg (Q ⊕ Ctl) Γ) (h : c.state = Sum.inr Ctl.pending) (n : ℕ) :
    ¬ (detect M ask).halted ((detect M ask).run n c) := by
  rw [run_pending M ask c h n]
  exact not_halted_pending M ask c h

end Basic

/-- 内层机在 `inl q0` 且未停机、`q0 ≠ ask` ⇒ 检测机与内层机**同一格同一方向**走一步。 -/
theorem step_inl (M : TM Q Γ) (ask : Q) (q0 : Q) (hq : q0 ≠ ask)
    (l : List Γ) (a : Γ) (r : List Γ)
    (hc : ¬ M.halted ⟨q0, l, a, r⟩) :
    (detect M ask).step ⟨Sum.inl q0, l, a, r⟩
      = ⟨Sum.inl (M.step ⟨q0, l, a, r⟩).state,
          (M.step ⟨q0, l, a, r⟩).left, (M.step ⟨q0, l, a, r⟩).head,
          (M.step ⟨q0, l, a, r⟩).right⟩ := by
  have hnh : ¬ (detect M ask).halted ⟨Sum.inl q0, l, a, r⟩ := by
    rintro (h | h)
    · exact hc (Or.inl (Sum.inl.inj h))
    · exact hc (Or.inr (Sum.inl.inj h))
  rw [TM.step, if_neg hnh, TM.step, if_neg hc]
  rcases hδ : M.δ q0 a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, detect, hq, hδ]

/-- 逐字镜像：内层前 `t` 步既不进 `ask` 也不停机 ⇒ 检测机与内层机**带子逐字相同**。 -/
theorem run_mirror (M : TM Q Γ) (ask : Q) (t : ℕ) (c : Cfg Q Γ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c)) :
    (detect M ask).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head,
          (M.run t c).right⟩ := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have h0 : c.state ≠ ask ∧ ¬ M.halted c := h 0 (by omega)
    have hshift : ∀ i < t,
        (M.run i (M.step c)).state ≠ ask ∧ ¬ M.halted (M.run i (M.step c)) := by
      intro i hi
      have := h (i + 1) (by omega)
      simpa only [TM.run] using this
    show (detect M ask).run t ((detect M ask).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩) = _
    rw [step_inl M ask c.state h0.1 c.left c.head c.right h0.2]
    exact ih (M.step c) hshift

/-- 镜像 + 进入扫描：内层恰在第 `t` 步进 `ask` ⇒ 检测机第 `t+1` 步在 `scan`、带子逐字相同。 -/
theorem run_to_scan (M : TM Q Γ) (ask : Q) (t : ℕ) (c : Cfg Q Γ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject) :
    (detect M ask).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr Ctl.scan, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩ := by
  have hmir := run_mirror M ask t c h
  rw [TM.run_add (M := detect M ask) t 1, hmir]
  -- 现在在内层第 t 步的格局上走一步：状态 `inl ask`
  have hnh : ¬ (detect M ask).halted
      ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩ := by
    rw [hask]
    unfold TM.halted
    simp only [detect, Sum.inl.injEq, not_or]
    exact ⟨hacc, hrej⟩
  have hδ : (detect M ask).δ (Sum.inl (M.run t c).state) (M.run t c).head
      = (Sum.inr Ctl.scan, (M.run t c).head, Dir.stay) := by
    simp only [detect, hask, ↓reduceIte]
  show (detect M ask).step
      ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩
      = ⟨Sum.inr Ctl.scan, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩
  rw [TM.step, if_neg hnh, hδ]
  rfl

/-- 扫描段：左带全非空白 ⇒ `k + 2` 步后停在 `pending`（`k` = 查询块长度）。 -/
theorem scan_run (M : TM Q Γ) (ask : Q) (l : List Γ) (g : Γ) (r : List Γ)
    (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    ∃ r', (detect M ask).run (l.length + 2) ⟨Sum.inr Ctl.scan, l, g, r⟩
      = ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩ := by
  induction l generalizing g r with
  | nil =>
    refine ⟨g :: r, ?_⟩
    have h1 : (detect M ask).step ⟨Sum.inr Ctl.scan, [], g, r⟩
        = ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩ := by
      have hnh := not_halted_scan M ask ⟨Sum.inr Ctl.scan, [], g, r⟩ rfl
      have hδ : (detect M ask).δ (Sum.inr Ctl.scan) g = (Sum.inr Ctl.scan, g, Dir.left) := by
        simp only [detect, hg, ↓reduceIte]
      rw [TM.step, if_neg hnh, hδ]
      rfl
    have h2 : (detect M ask).step ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩
        = ⟨Sum.inr Ctl.pending, [], M.blank, g :: r⟩ := by
      have hnh := not_halted_scan M ask ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩ rfl
      have hδ : (detect M ask).δ (Sum.inr Ctl.scan) M.blank
          = (Sum.inr Ctl.pending, M.blank, Dir.stay) := by
        simp only [detect, ↓reduceIte]
      rw [TM.step, if_neg hnh, hδ]
      rfl
    show (detect M ask).run 2 ⟨Sum.inr Ctl.scan, [], g, r⟩ = _
    show (detect M ask).run 1 ((detect M ask).step ⟨Sum.inr Ctl.scan, [], g, r⟩) = _
    rw [h1]
    show (detect M ask).step ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩ = _
    rw [h2]
  | cons b l ih =>
    have hb : b ≠ M.blank := hl b (by simp)
    have hl' : ∀ a ∈ l, a ≠ M.blank := fun a ha => hl a (by simp [ha])
    have h1 : (detect M ask).step ⟨Sum.inr Ctl.scan, b :: l, g, r⟩
        = ⟨Sum.inr Ctl.scan, l, b, g :: r⟩ := by
      have hnh := not_halted_scan M ask ⟨Sum.inr Ctl.scan, b :: l, g, r⟩ rfl
      have hδ : (detect M ask).δ (Sum.inr Ctl.scan) g = (Sum.inr Ctl.scan, g, Dir.left) := by
        simp only [detect, hg, ↓reduceIte]
      rw [TM.step, if_neg hnh]
      simp only [hδ]
      simp [TM.move]
    obtain ⟨r', hr'⟩ := ih b (g :: r) hl' hb
    refine ⟨r', ?_⟩
    have hlen : (b :: l).length + 2 = (l.length + 2) + 1 := by simp only [List.length_cons]
    show (detect M ask).run ((b :: l).length + 2) ⟨Sum.inr Ctl.scan, b :: l, g, r⟩ = _
    rw [hlen]
    show (detect M ask).run (l.length + 2)
      ((detect M ask).step ⟨Sum.inr Ctl.scan, b :: l, g, r⟩) = _
    rw [h1]
    exact hr'

/-- **主定理**：内层机第 `t` 步首次进 `ask`、查询块 `z`（长 `k`）全非空白 ⇒
检测机 `t + 1 + (k + 2)` 步后停在 `pending`，左带已清空（查询块原位不动，只在头右）。 -/
theorem askDetect_run (M : TM Q Γ) (ask : Q) (x : List Bool) (t : ℕ) (k : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank) :
    ∃ r', (detect M ask).run (t + 1 + (k + 2)) ((detect M ask).init x)
      = ⟨Sum.inr Ctl.pending, [], M.blank, r'⟩ := by
  have hi : (detect M ask).init x
      = ⟨Sum.inl (M.init x).state, (M.init x).left, (M.init x).head, (M.init x).right⟩ := by
    cases x <;> rfl
  rw [hi]
  have hs := run_to_scan M ask t (M.init x) h hask hacc hrej
  rw [TM.run_add (M := detect M ask) (t + 1) (k + 2), hs, ← hlen]
  exact scan_run M ask _ _ _ hbuf hhead

/-- **子机接口规格**（本棒只写规格，不实现）：`A` 可由一台 `SpaceDecider` 在
`|z|^D + D` 空间内判定，答案落在「查询块左端那一格」。 -/
def SubAnswerSpec (A : List Bool → Bool) (D : ℕ) : Prop :=
  ∃ s : SpaceDecider, ∀ z : List Bool,
    acceptsInSpace s.M z (z.length ^ D + D) = A z

/-! ### 小例（`decide`，三档：无 ask / 一个 ask / 两个 ask）

带字母表 `Bool`（空白 = `false`）。内层机状态：`0` 起、`1` 接受、`2` = `ask`。 -/

namespace Smoke

/-- 无 ask：第一步就接受。 -/
def noAsk : TM (Fin 4) Bool where
  start := 0
  accept := 1
  reject := 3
  blank := false
  inp := id
  δ := fun _ _ => (1, true, Dir.stay)

/-- 一个 ask：`0 → ask(2)`，回应后走 `2` 的 δ（此处直接接受）。 -/
def oneAsk : TM (Fin 4) Bool where
  start := 0
  accept := 1
  reject := 3
  blank := false
  inp := id
  δ := fun q a => if q = 0 then (2, a, Dir.stay) else (1, a, Dir.stay)

/-- 连续两个 ask：`0 → ask`，回应落在 `3`，`3 → ask` 又一次；`4 → 接受`。 -/
def twoAsk : TM (Fin 6) Bool where
  start := 0
  accept := 1
  reject := 5
  blank := false
  inp := id
  δ := fun q a =>
    if q = 0 then (2, a, Dir.stay)
    else if q = 3 then (2, a, Dir.stay)
    else if q = 4 then (1, a, Dir.stay)
    else (2, a, Dir.stay)

/-- 无 ask：检测机直通，1 步即到 `inl accept`。 -/
example : ((detect noAsk 2).run 1 ((detect noAsk 2).init [true])).state = Sum.inl 1 := by
  decide

/-- 一个 ask：`t = 1`、`k = 0` ⇒ `1 + 1 + (0 + 2) = 4` 步停在 `pending`。 -/
example : ((detect oneAsk 2).run 4 ((detect oneAsk 2).init [true])).state
    = Sum.inr Ctl.pending := by
  decide

/-- 同例：停住后头在空白、右带 = 原头格（查询块原位没动）。 -/
example : ((detect oneAsk 2).run 4 ((detect oneAsk 2).init [true])).head = false
    ∧ ((detect oneAsk 2).run 4 ((detect oneAsk 2).init [true])).right = [true] := by
  decide

/-- 一个 ask：`pending` 是不动点（再跑 5 步还是它）。 -/
example : (detect oneAsk 2).run 5 ((detect oneAsk 2).run 4 ((detect oneAsk 2).init [true]))
    = (detect oneAsk 2).run 4 ((detect oneAsk 2).init [true]) := by
  decide

/-- 两个 ask：检测机在**第一次** ask 就停下（`4` 步），不会去追第二次。 -/
example : ((detect twoAsk 2).run 4 ((detect twoAsk 2).init [true])).state
    = Sum.inr Ctl.pending := by
  decide

/-- 两个 ask：再跑 12 步仍在 `pending`（不动点）。 -/
example : ((detect twoAsk 2).run 16 ((detect twoAsk 2).init [true])).state
    = Sum.inr Ctl.pending := by
  decide

end Smoke

end AskDevice

end PvsNP

#print axioms PvsNP.AskDevice.pending_noHalt
#print axioms PvsNP.AskDevice.run_mirror
#print axioms PvsNP.AskDevice.scan_run
#print axioms PvsNP.AskDevice.askDetect_run
