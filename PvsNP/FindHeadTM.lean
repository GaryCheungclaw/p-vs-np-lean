import PvsNP.TapeL5g
import PvsNP.SeqTM

/-!
# L5i · 第一台真机器：扫到 `markH` 的**定位机** `findH`

交接卡：`CARD_L5i_定位机.md`。字母表沿用 `TapeL5g.LSym`（`data n / markL / markH /
markR / markS / st n`），机器字母表取 `Γ = Option LSym`（`none` = 空白）。

## 机器（逐字）

状态 `FS = scan | acc | rej`：

* `scan`：只看当前格，**回写原符号**，`Dir.right` 继续右扫；
* 当前格是 `markH` → 一步 `stay` 进 `acc`；
* 当前格是 `markS` 或空白 `none`（布局坏了 / 扫穿右端）→ 一步 `stay` 进 `rej`；
* `acc`、`rej` 都是 `stay` 自环（`WF`）。

**带子一格不改**：`δ` 的第二个分量恒等于当前格符号，唯一的非 `stay` 是右移。

## 与卡的差异（必须写清）

1. **步数 `d + 2` 而非 `d + 1`**。本模型 `TM.step` 先在**当前格**上应用 `δ` 再移动，
   所以「走过 `d+1` 步恰好**落在** `markH` 上」时状态仍是 `scan`（`δ` 在 `markH`
   上的那一步还没跑）。故：
   * `findH_reach`：`run (d+1)` → 读头正压 `markH`、状态 `scan`（这是「扫到」那一刻）；
   * `findH_run`：`run (d+2)` → `state = acc`（真接受）。
   卡的 `d+1` 与之只差这一步，含义不变。
2. **空白拒绝也要两步**：右端写区耗尽时，第 1 步右移落到空白（状态仍 `scan`），
   第 2 步才 `rej`。`findH_reject` 给的是「扫到 `markS`」那条路径（`d+2` 步）；
   空白那条单列 `reject_blank_cfg`（2 步），并注明带尾会多出一个 `none`。

判据：零 `sorry` / 零 `admit` / 零新 axiom / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace FindHeadTM

open PvsNP.TapeL5g

/-! ## 1. 状态、字母表、机器 -/

/-- 状态：`scan` 右扫；`acc` 撞 `markH`；`rej` 撞 `markS` / 空白。 -/
inductive FS
  | scan
  | acc
  | rej
  deriving DecidableEq, Repr

/-- 带字母表：`none` = 空白（带外）。 -/
abbrev Γ : Type := Option LSym

/-- **定位机**：从当前读头向右扫到 `markH`，带子一格不改。 -/
def findH : TM FS Γ where
  start := FS.scan
  accept := FS.acc
  reject := FS.rej
  blank := none
  inp := fun b => some (if b then LSym.data 1 else LSym.data 0)
  δ := fun q g =>
    match q with
    | FS.acc => (FS.acc, g, Dir.stay)
    | FS.rej => (FS.rej, g, Dir.stay)
    | FS.scan =>
      if g = none then (FS.rej, none, Dir.stay)
      else if g = some LSym.markS then (FS.rej, g, Dir.stay)
      else if g = some LSym.markH then (FS.acc, g, Dir.stay)
      else (FS.scan, g, Dir.right)

/-- 入口配置：左带 `l`（近→远），读头在 `a`，右边 `xs`（都是「好符号」）之后是
`mark` 记号（`markH` 收 / `markS` 拒），再往右 `r`。 -/
def scanCfg (l : List LSym) (a : LSym) (xs : List LSym) (mark : LSym) (r : List LSym) :
    Cfg FS Γ :=
  ⟨FS.scan, l.map some, some a, xs.map some ++ some mark :: r.map some⟩

@[simp] theorem scanCfg_state (l a xs mark r) : (scanCfg l a xs mark r).state = FS.scan := rfl
@[simp] theorem scanCfg_left (l a xs mark r) : (scanCfg l a xs mark r).left = l.map some := rfl
@[simp] theorem scanCfg_head (l a xs mark r) : (scanCfg l a xs mark r).head = some a := rfl
@[simp] theorem scanCfg_right (l a xs mark r) :
    (scanCfg l a xs mark r).right = xs.map some ++ some mark :: r.map some := rfl

theorem scanCfg_eq (l : List LSym) (a : LSym) (xs : List LSym) (mark : LSym)
    (r : List LSym) :
    scanCfg l a xs mark r
      = ⟨FS.scan, l.map some, some a, xs.map some ++ some mark :: r.map some⟩ := rfl

theorem acc_ne_rej : FS.acc ≠ FS.rej := by decide

/-! ## 2. 单步展开 -/

theorem halted_scan (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ findH.halted ⟨FS.scan, l, a, r⟩ := by
  show ¬(FS.scan = FS.acc ∨ FS.scan = FS.rej)
  simp

theorem δ_scan_none : findH.δ FS.scan none = (FS.rej, none, Dir.stay) := by simp [findH]

theorem δ_scan_markS :
    findH.δ FS.scan (some LSym.markS) = (FS.rej, some LSym.markS, Dir.stay) := by
  simp [findH]

theorem δ_scan_markH :
    findH.δ FS.scan (some LSym.markH) = (FS.acc, some LSym.markH, Dir.stay) := by
  simp [findH]

/-- 好符号上的转移：回写原符号、右移。 -/
theorem δ_scan_ok {s : LSym} (h1 : s ≠ LSym.markH) (h2 : s ≠ LSym.markS) :
    findH.δ FS.scan (some s) = (FS.scan, some s, Dir.right) := by
  simp [findH, h1, h2]

theorem step_scan_ok {s : LSym} (h1 : s ≠ LSym.markH) (h2 : s ≠ LSym.markS)
    (l : List Γ) (r : List Γ) :
    findH.step ⟨FS.scan, l, some s, r⟩ = findH.move FS.scan l (some s) r Dir.right := by
  rw [SeqTM.step_def]
  have hh := halted_scan l (some s) r
  rw [ite_eq_right hh, δ_scan_ok h1 h2]

theorem step_scan_none (l : List Γ) (r : List Γ) :
    findH.step ⟨FS.scan, l, none, r⟩ = ⟨FS.rej, l, none, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_scan l none r
  rw [ite_eq_right hh, δ_scan_none]
  rfl

theorem step_scan_markH (l : List Γ) (r : List Γ) :
    findH.step ⟨FS.scan, l, some LSym.markH, r⟩ = ⟨FS.acc, l, some LSym.markH, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_scan l (some LSym.markH) r
  rw [ite_eq_right hh, δ_scan_markH]
  rfl

theorem step_scan_markS (l : List Γ) (r : List Γ) :
    findH.step ⟨FS.scan, l, some LSym.markS, r⟩ = ⟨FS.rej, l, some LSym.markS, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_scan l (some LSym.markS) r
  rw [ite_eq_right hh, δ_scan_markS]
  rfl

theorem step_acc (l : List Γ) (a : Γ) (r : List Γ) :
    findH.step ⟨FS.acc, l, a, r⟩ = ⟨FS.acc, l, a, r⟩ :=
  findH.step_of_halted (by show FS.acc = FS.acc ∨ FS.acc = FS.rej; simp)

theorem step_rej (l : List Γ) (a : Γ) (r : List Γ) :
    findH.step ⟨FS.rej, l, a, r⟩ = ⟨FS.rej, l, a, r⟩ :=
  findH.step_of_halted (by show FS.rej = FS.acc ∨ FS.rej = FS.rej; simp)

@[simp] theorem move_right_cons (s : FS) (l : List Γ) (a b : Γ) (r : List Γ) :
    findH.move s l a (b :: r) Dir.right = ⟨s, a :: l, b, r⟩ := rfl

@[simp] theorem move_right_nil (s : FS) (l : List Γ) (a : Γ) :
    findH.move s l a [] Dir.right = ⟨s, a :: l, none, []⟩ := rfl

@[simp] theorem move_stay' (s : FS) (l : List Γ) (a : Γ) (r : List Γ) :
    findH.move s l a r Dir.stay = ⟨s, l, a, r⟩ := rfl

theorem run_one (c : Cfg FS Γ) : findH.run 1 c = findH.step c := rfl

theorem run_succ (n : ℕ) (c : Cfg FS Γ) :
    findH.run (n + 1) c = findH.run n (findH.step c) := rfl

/-! ## 3. 核心归纳：好符号串上右扫，正好落到 `markH`（`run (xs.length + 1)`） -/

theorem scan_to_markH (l : List Γ) (a : LSym) (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) (r : List Γ) :
    findH.run (xs.length + 1) ⟨FS.scan, l, some a, xs.map some ++ some LSym.markH :: r⟩
      = ⟨FS.scan, (xs.map some).reverse ++ some a :: l, some LSym.markH, r⟩ := by
  induction xs generalizing l a with
  | nil =>
    rw [show ([].length : ℕ) + 1 = 1 from rfl, run_one, step_scan_ok ha1 ha2]
    rfl
  | cons b bs ih =>
    have hb : b ≠ LSym.markH ∧ b ≠ LSym.markS := hxs b (by simp)
    have hxs' : ∀ x ∈ bs, x ≠ LSym.markH ∧ x ≠ LSym.markS :=
      fun x hx => hxs x (List.mem_cons_of_mem b hx)
    rw [List.length_cons, run_succ, List.map_cons, step_scan_ok ha1 ha2]
    change findH.run (bs.length + 1)
        ⟨FS.scan, some a :: l, some b, List.map some bs ++ some LSym.markH :: r⟩
      = ⟨FS.scan, (some b :: List.map some bs).reverse ++ some a :: l, some LSym.markH, r⟩
    simpa using ih (some a :: l) b hb.1 hb.2 hxs'

/-- 同上，`markS` 版：扫到 `markS` 停在 `rej`（带子照样不动）。 -/
theorem scan_to_markS (l : List Γ) (a : LSym) (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) (r : List Γ) :
    findH.run (xs.length + 1) ⟨FS.scan, l, some a, xs.map some ++ some LSym.markS :: r⟩
      = ⟨FS.scan, (xs.map some).reverse ++ some a :: l, some LSym.markS, r⟩ := by
  induction xs generalizing l a with
  | nil =>
    rw [show ([].length : ℕ) + 1 = 1 from rfl, run_one, step_scan_ok ha1 ha2]
    rfl
  | cons b bs ih =>
    have hb : b ≠ LSym.markH ∧ b ≠ LSym.markS := hxs b (by simp)
    have hxs' : ∀ x ∈ bs, x ≠ LSym.markH ∧ x ≠ LSym.markS :=
      fun x hx => hxs x (List.mem_cons_of_mem b hx)
    rw [List.length_cons, run_succ, List.map_cons, step_scan_ok ha1 ha2]
    change findH.run (bs.length + 1)
        ⟨FS.scan, some a :: l, some b, List.map some bs ++ some LSym.markS :: r⟩
      = ⟨FS.scan, (some b :: List.map some bs).reverse ++ some a :: l, some LSym.markS, r⟩
    simpa using ih (some a :: l) b hb.1 hb.2 hxs'

/-! ## 4. 三条主定理（`d = xs.length`，`cfg = scanCfg l a xs mark r`） -/

/-- **扫到那一刻**：`d+1` 步后读头正压在 `markH` 上（状态还是 `scan`）。 -/
theorem findH_reach (l r : List LSym) (a : LSym) (d : ℕ)
    (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) :
    findH.run (d + 1) (scanCfg l a xs LSym.markH r)
      = ⟨FS.scan, (xs.map some).reverse ++ some a :: l.map some, some LSym.markH, r.map some⟩ := by
  rw [← hd, scanCfg_eq]
  exact scan_to_markH (l.map some) a ha1 ha2 xs hxs (r.map some)

/-- **接受**：`d+2` 步后状态是 `acc`。 -/
theorem findH_run (l r : List LSym) (a : LSym) (d : ℕ)
    (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) :
    (findH.run ((d + 1) + 1) (scanCfg l a xs LSym.markH r)).state = FS.acc := by
  rw [← hd, scanCfg_eq, findH.run_add (xs.length + 1) 1,
    scan_to_markH (l.map some) a ha1 ha2 xs hxs (r.map some), run_one, step_scan_markH]

/-- **接受后的精确配置**（`findH_run`/`findH_tape_preserved`/`findH_cells_le` 的公共源头）。 -/
theorem accept_cfg (l r : List LSym) (a : LSym) (d : ℕ)
    (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) :
    findH.run ((d + 1) + 1) (scanCfg l a xs LSym.markH r)
      = ⟨FS.acc, (xs.map some).reverse ++ some a :: l.map some, some LSym.markH, r.map some⟩ := by
  rw [← hd, scanCfg_eq, findH.run_add (xs.length + 1) 1,
    scan_to_markH (l.map some) a ha1 ha2 xs hxs (r.map some), run_one, step_scan_markH]

/-- **拒绝（撞 `markS`）**：`d+2` 步后状态是 `rej`。 -/
theorem findH_reject (l r : List LSym) (a : LSym) (d : ℕ)
    (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) :
    (findH.run ((d + 1) + 1) (scanCfg l a xs LSym.markS r)).state = FS.rej := by
  rw [← hd, scanCfg_eq, findH.run_add (xs.length + 1) 1,
    scan_to_markS (l.map some) a ha1 ha2 xs hxs (r.map some), run_one, step_scan_markS]

/-! ## 5. 带子原样（只移动读头） -/

/-- 整条带子（`left` 反序 ++ 读头 :: `right`）。 -/
def tape (c : Cfg FS Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- **带子不变**（接受路径）：`d+2` 步后的带子与起点逐格相同。 -/
theorem findH_tape_preserved (l r : List LSym) (a : LSym) (d : ℕ)
    (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) :
    tape (findH.run ((d + 1) + 1) (scanCfg l a xs LSym.markH r))
      = tape (scanCfg l a xs LSym.markH r) := by
  rw [accept_cfg l r a d ha1 ha2 xs hd hxs, scanCfg_eq]
  simp [tape]

/-- **带子不变**（拒绝路径，撞 `markS`）。 -/
theorem findH_tape_preserved_rej (l r : List LSym) (a : LSym) (d : ℕ)
    (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) :
    tape (findH.run ((d + 1) + 1) (scanCfg l a xs LSym.markS r))
      = tape (scanCfg l a xs LSym.markS r) := by
  have h := scan_to_markS (l.map some) a ha1 ha2 xs hxs (r.map some)
  have hcfg : findH.run ((d + 1) + 1) (scanCfg l a xs LSym.markS r)
      = ⟨FS.rej, (xs.map some).reverse ++ some a :: l.map some, some LSym.markS,
          r.map some⟩ := by
    rw [← hd, scanCfg_eq, findH.run_add (xs.length + 1) 1, h, run_one, step_scan_markS]
  rw [hcfg, scanCfg_eq]
  simp [tape]

/-! ## 6. 空间：格子数不增长（≤ 起点 + 1） -/

/-- **空间界**：接受时占用格子数与起点同（故 ≤ 起点 + 1）。 -/
theorem findH_cells_le (l r : List LSym) (a : LSym) (d : ℕ)
    (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) :
    SeqTM.cells (findH.run ((d + 1) + 1) (scanCfg l a xs LSym.markH r))
      ≤ SeqTM.cells (scanCfg l a xs LSym.markH r) + 1 := by
  rw [accept_cfg l r a d ha1 ha2 xs hd hxs, scanCfg_eq]
  simp only [SeqTM.cells, List.length_append, List.length_reverse, List.length_map,
    List.length_cons]
  omega

/-- 更强：扫完 `markH` 那一刻，格子数与起点**完全相等**（全程不开新格）。 -/
theorem scan_cells_eq (l r : List LSym) (a : LSym) (d : ℕ)
    (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS) :
    SeqTM.cells (findH.run (d + 1) (scanCfg l a xs LSym.markH r))
      = SeqTM.cells (scanCfg l a xs LSym.markH r) := by
  rw [findH_reach l r a d ha1 ha2 xs hd hxs, scanCfg_eq]
  simp only [SeqTM.cells, List.length_append, List.length_reverse, List.length_map,
    List.length_cons]
  omega

/-! ## 7. 空白那条路：扫穿右端 → 两步 `rej`，带尾多一个 `none` -/

theorem reject_blank_cfg (l : List Γ) (a : LSym) (ha1 : a ≠ LSym.markH)
    (ha2 : a ≠ LSym.markS) :
    findH.run 2 ⟨FS.scan, l, some a, []⟩ = ⟨FS.rej, some a :: l, none, []⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, run_succ, step_scan_ok ha1 ha2]
  change findH.run 1 ⟨FS.scan, some a :: l, none, []⟩ = ⟨FS.rej, some a :: l, none, []⟩
  rw [run_one, step_scan_none]

/-- 空白路径的带子：与起点相同，但带尾多出一个空白格（`none`）。 -/
theorem reject_blank_tape (l : List Γ) (a : LSym) (ha1 : a ≠ LSym.markH)
    (ha2 : a ≠ LSym.markS) :
    tape (findH.run 2 ⟨FS.scan, l, some a, []⟩) = tape (⟨FS.scan, l, some a, []⟩ : Cfg FS Γ) ++ [none] := by
  rw [reject_blank_cfg l a ha1 ha2]
  simp [tape]

/-! ## 8. 小测（`decide`）+ `WF`（供 `seqTM` 组合用） -/

example : (findH.run 3 (scanCfg [] (LSym.data 0) [LSym.data 1] LSym.markH [])).state
    = FS.acc := by decide

example : (findH.run 3 (scanCfg [] (LSym.data 0) [LSym.data 1] LSym.markS [])).state
    = FS.rej := by decide

example : findH.run 2 ⟨FS.scan, [], some (LSym.data 0), []⟩
    = ⟨FS.rej, [some (LSym.data 0)], none, []⟩ := by decide

/-- 停机态上的 `δ` 是 `stay` 自环（`SeqTM.WF`），组合时必需。 -/
theorem findH_wf : SeqTM.WF findH := by
  intro q a h
  cases q with
  | scan => exact absurd (by simpa using h) (by decide)
  | acc => rfl
  | rej => rfl

/-- §2.2 接线：`findH` 可做 `seqTM` 的第二台（交接步 +1 由 `seqTM_run` 付）。 -/
example (Q₁ : Type) [DecidableEq Q₁] (M₁ : TM Q₁ Γ) :
    (SeqTM.seqTM M₁ findH).accept = Sum.inr FS.acc := rfl

#print axioms findH_run
#print axioms findH_tape_preserved
#print axioms findH_reject
#print axioms findH_cells_le

end FindHeadTM
end PvsNP
