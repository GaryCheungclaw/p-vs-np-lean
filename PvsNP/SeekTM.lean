import PvsNP.TapeL5g
import PvsNP.SeqTM
import PvsNP.FindHeadTM

/-!
# L5l · 通用扫描机 `seekTM (P : LSym → Bool)`

交接卡：`CARD_L5l_通用扫描机.md`。字母表沿用 `TapeL5g.LSym`，带字母表 `Γ = Option LSym`
（`none` = 空白），与 `FindHeadTM.findH` 完全同构，只是把「目标 = `markH`」抽成
**任意谓词** `P : LSym → Bool`。

## 机器（三状态，只往右走，带子一字不改）

状态 `SS = scan | acc | rej`：

* `scan` 读到 `none` → 一步 `stay` 进 `rej`；
* `scan` 读到 `some s` 且 `P s = true` → 一步 `stay` 进 `acc`（读头恰好压在它上面）；
* `scan` 读到左端记号 `markL`（`P markL = false` 时）→ 一步 `stay` 进 `rej`（结构守卫）；
* 其余好符号：**回写原符号** + `Dir.right` 继续右扫；
* `acc`、`rej` 都是 `stay` 自环（`SeqTM.WF`）。

`δ` 的第二个分量恒等于当前格符号，唯一的非 `stay` 是右移 ⇒ 带子逐格不变。

## 与卡的差异（必须写清）

1. **步数是 `d + 2` 才 accept，不是 `d + 1`**。本模型 `TM.step` 先在**当前格**应用 `δ`
   再移动，所以右移 `d` 格后「落在目标上」那一步状态仍是 `scan`（`δ` 在目标上的
   那一步还没跑）。因此：
   * `seek_reach`：`run (d+1)` 后读头正压目标、状态 `scan`（「扫到」那一刻）；
   * `seek_run`：`run ((d+1)+1)` 后 `state = acc`（真接受）。
   卡的 `d+1` 与之只差这一步，含义不变（同 `FindHeadTM` 的处理）。
2. **空白拒绝也要两步**：右端写区耗尽时第 1 步右移落到空白（状态仍 `scan`），第 2 步
   才 `rej`，且带尾多出一个 `none`。与 `findH` 一致。
3. **`markL` 守卫**：卡的「到达指定左端记号 → reject」在本机里由 `markL` 承担；右扫中
   撞它意味着布局坏了（正常带子左端在起点左边，不会被右扫撞到）。

判据：零 `sorry` / 零 `admit` / 零新 axiom / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace SeekTM

open PvsNP.TapeL5g

/-! ## 1. 状态、字母表、机器 -/

/-- 状态：`scan` 右扫；`acc` 命中谓词；`rej` 撞空白 / `markL`。 -/
inductive SS
  | scan
  | acc
  | rej
  deriving DecidableEq, Repr

/-- 带字母表：`none` = 空白（带外）。 -/
abbrev Γ : Type := Option LSym

/-- **通用扫描机**：参数 `P` 决定「什么符号算命中」。命中即 accept（读头停在其上），
失败即右移；撞空白或 `markL` 即 reject。带子一格不改。 -/
def seekTM (P : LSym → Bool) : TM SS Γ where
  start := SS.scan
  accept := SS.acc
  reject := SS.rej
  blank := none
  inp := fun b => some (if b then LSym.data 1 else LSym.data 0)
  δ := fun q g =>
    match q with
    | SS.acc => (SS.acc, g, Dir.stay)
    | SS.rej => (SS.rej, g, Dir.stay)
    | SS.scan =>
      match g with
      | none => (SS.rej, none, Dir.stay)
      | some s =>
        if P s then (SS.acc, g, Dir.stay)
        else if s = LSym.markL then (SS.rej, g, Dir.stay)
        else (SS.scan, g, Dir.right)

/-- 入口配置：左带 `l`（近→远），读头在 `a`，右边是「不命中」串 `xs`，再往右是目标
`mark`（`P mark = true`），再往右 `r`。 -/
def seekCfg (l : List LSym) (a : LSym) (xs : List LSym) (mark : LSym) (r : List LSym) :
    Cfg SS Γ :=
  ⟨SS.scan, l.map some, some a, xs.map some ++ some mark :: r.map some⟩

@[simp] theorem seekCfg_state (l a xs mark r) : (seekCfg l a xs mark r).state = SS.scan := rfl
@[simp] theorem seekCfg_left (l a xs mark r) : (seekCfg l a xs mark r).left = l.map some := rfl
@[simp] theorem seekCfg_head (l a xs mark r) : (seekCfg l a xs mark r).head = some a := rfl
@[simp] theorem seekCfg_right (l a xs mark r) :
    (seekCfg l a xs mark r).right = xs.map some ++ some mark :: r.map some := rfl

theorem seekCfg_eq (l : List LSym) (a : LSym) (xs : List LSym) (mark : LSym)
    (r : List LSym) :
    seekCfg l a xs mark r
      = ⟨SS.scan, l.map some, some a, xs.map some ++ some mark :: r.map some⟩ := rfl

theorem acc_ne_rej : SS.acc ≠ SS.rej := by decide

/-! ## 2. 单步展开 -/

theorem halted_scan (P : LSym → Bool) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬(seekTM P).halted ⟨SS.scan, l, a, r⟩ := by
  show ¬(SS.scan = SS.acc ∨ SS.scan = SS.rej)
  simp

theorem δ_scan_none (P : LSym → Bool) :
    (seekTM P).δ SS.scan none = (SS.rej, none, Dir.stay) := by simp [seekTM]

theorem δ_scan_hit (P : LSym → Bool) {s : LSym} (h : P s = true) :
    (seekTM P).δ SS.scan (some s) = (SS.acc, some s, Dir.stay) := by
  simp [seekTM, h]

theorem δ_scan_markL (P : LSym → Bool) (h : P LSym.markL = false) :
    (seekTM P).δ SS.scan (some LSym.markL) = (SS.rej, some LSym.markL, Dir.stay) := by
  simp [seekTM, h]

/-- 好符号（不命中、也不是 `markL`）上的转移：回写原符号、右移。 -/
theorem δ_scan_ok (P : LSym → Bool) {s : LSym} (hP : P s = false)
    (hL : s ≠ LSym.markL) :
    (seekTM P).δ SS.scan (some s) = (SS.scan, some s, Dir.right) := by
  simp [seekTM, hP, hL]

theorem step_scan_ok (P : LSym → Bool) {s : LSym} (hP : P s = false)
    (hL : s ≠ LSym.markL) (l : List Γ) (r : List Γ) :
    (seekTM P).step ⟨SS.scan, l, some s, r⟩
      = (seekTM P).move SS.scan l (some s) r Dir.right := by
  rw [SeqTM.step_def]
  have hh := halted_scan P l (some s) r
  rw [ite_eq_right hh, δ_scan_ok P hP hL]

theorem step_scan_none (P : LSym → Bool) (l : List Γ) (r : List Γ) :
    (seekTM P).step ⟨SS.scan, l, none, r⟩ = ⟨SS.rej, l, none, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_scan P l none r
  rw [ite_eq_right hh, δ_scan_none P]
  rfl

theorem step_scan_hit (P : LSym → Bool) {s : LSym} (h : P s = true)
    (l : List Γ) (r : List Γ) :
    (seekTM P).step ⟨SS.scan, l, some s, r⟩ = ⟨SS.acc, l, some s, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_scan P l (some s) r
  rw [ite_eq_right hh, δ_scan_hit P h]
  rfl

theorem step_scan_markL (P : LSym → Bool) (h : P LSym.markL = false)
    (l : List Γ) (r : List Γ) :
    (seekTM P).step ⟨SS.scan, l, some LSym.markL, r⟩
      = ⟨SS.rej, l, some LSym.markL, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_scan P l (some LSym.markL) r
  rw [ite_eq_right hh, δ_scan_markL P h]
  rfl

theorem step_acc (P : LSym → Bool) (l : List Γ) (a : Γ) (r : List Γ) :
    (seekTM P).step ⟨SS.acc, l, a, r⟩ = ⟨SS.acc, l, a, r⟩ :=
  (seekTM P).step_of_halted (by show SS.acc = SS.acc ∨ SS.acc = SS.rej; simp)

theorem step_rej (P : LSym → Bool) (l : List Γ) (a : Γ) (r : List Γ) :
    (seekTM P).step ⟨SS.rej, l, a, r⟩ = ⟨SS.rej, l, a, r⟩ :=
  (seekTM P).step_of_halted (by show SS.rej = SS.acc ∨ SS.rej = SS.rej; simp)

@[simp] theorem move_right_cons (P : LSym → Bool) (s : SS) (l : List Γ) (a b : Γ)
    (r : List Γ) :
    (seekTM P).move s l a (b :: r) Dir.right = ⟨s, a :: l, b, r⟩ := rfl

@[simp] theorem move_right_nil (P : LSym → Bool) (s : SS) (l : List Γ) (a : Γ) :
    (seekTM P).move s l a [] Dir.right = ⟨s, a :: l, none, []⟩ := rfl

@[simp] theorem move_stay (P : LSym → Bool) (s : SS) (l : List Γ) (a : Γ) (r : List Γ) :
    (seekTM P).move s l a r Dir.stay = ⟨s, l, a, r⟩ := rfl

theorem run_one (P : LSym → Bool) (c : Cfg SS Γ) : (seekTM P).run 1 c = (seekTM P).step c := rfl

theorem run_succ (P : LSym → Bool) (n : ℕ) (c : Cfg SS Γ) :
    (seekTM P).run (n + 1) c = (seekTM P).run n ((seekTM P).step c) := rfl

/-! ## 3. 核心归纳：不命中串上右扫，正好落到目标（`run (xs.length + 1)`） -/

theorem scan_to_target (P : LSym → Bool) (l : List Γ) (a : LSym)
    (haP : P a = false) (haL : a ≠ LSym.markL)
    (xs : List LSym) (hxs : ∀ x ∈ xs, P x = false ∧ x ≠ LSym.markL)
    (mark : LSym) (r : List Γ) :
    (seekTM P).run (xs.length + 1) ⟨SS.scan, l, some a, xs.map some ++ some mark :: r⟩
      = ⟨SS.scan, (xs.map some).reverse ++ some a :: l, some mark, r⟩ := by
  induction xs generalizing l a with
  | nil =>
    rw [show ([].length : ℕ) + 1 = 1 from rfl, run_one, step_scan_ok P haP haL]
    rfl
  | cons b bs ih =>
    have hb : P b = false ∧ b ≠ LSym.markL := hxs b (by simp)
    have hxs' : ∀ x ∈ bs, P x = false ∧ x ≠ LSym.markL :=
      fun x hx => hxs x (List.mem_cons_of_mem b hx)
    rw [List.length_cons, run_succ, List.map_cons, step_scan_ok P haP haL]
    change (seekTM P).run (bs.length + 1)
        ⟨SS.scan, some a :: l, some b, List.map some bs ++ some mark :: r⟩
      = ⟨SS.scan, (some b :: List.map some bs).reverse ++ some a :: l, some mark, r⟩
    simpa using ih (some a :: l) b hb.1 hb.2 hxs'

/-! ## 4. 主定理（`d = xs.length`，`cfg = seekCfg l a xs mark r`） -/

/-- **扫到那一刻**：`d+1` 步后读头正压在目标上（状态还是 `scan`）。 -/
theorem seek_reach (P : LSym → Bool) (l r : List LSym) (a : LSym) (d : ℕ)
    (haP : P a = false) (haL : a ≠ LSym.markL)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, P x = false ∧ x ≠ LSym.markL) (mark : LSym) :
    (seekTM P).run (d + 1) (seekCfg l a xs mark r)
      = ⟨SS.scan, (xs.map some).reverse ++ some a :: l.map some, some mark, r.map some⟩ := by
  rw [← hd, seekCfg_eq]
  exact scan_to_target P (l.map some) a haP haL xs hxs mark (r.map some)

/-- **接受**：目标满足 `P` 时，`(d+1)+1` 步后状态是 `acc`。 -/
theorem seek_run (P : LSym → Bool) (l r : List LSym) (a : LSym) (d : ℕ)
    (haP : P a = false) (haL : a ≠ LSym.markL)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, P x = false ∧ x ≠ LSym.markL)
    (mark : LSym) (hmark : P mark = true) :
    ((seekTM P).run ((d + 1) + 1) (seekCfg l a xs mark r)).state = SS.acc := by
  have h : (seekTM P).run ((d + 1) + 1) (seekCfg l a xs mark r)
      = ⟨SS.acc, (xs.map some).reverse ++ some a :: l.map some, some mark, r.map some⟩ := by
    rw [← hd, seekCfg_eq, (seekTM P).run_add (xs.length + 1) 1,
      scan_to_target P (l.map some) a haP haL xs hxs mark (r.map some), run_one,
      step_scan_hit P hmark]
  rw [h]

/-- **接受后的精确配置**（`seek_run` / `seek_tape_eq` / `seek_cells_le` 的公共源头）。 -/
theorem seek_cfg (P : LSym → Bool) (l r : List LSym) (a : LSym) (d : ℕ)
    (haP : P a = false) (haL : a ≠ LSym.markL)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, P x = false ∧ x ≠ LSym.markL)
    (mark : LSym) (hmark : P mark = true) :
    (seekTM P).run ((d + 1) + 1) (seekCfg l a xs mark r)
      = ⟨SS.acc, (xs.map some).reverse ++ some a :: l.map some, some mark, r.map some⟩ := by
  rw [← hd, seekCfg_eq, (seekTM P).run_add (xs.length + 1) 1,
    scan_to_target P (l.map some) a haP haL xs hxs mark (r.map some), run_one,
    step_scan_hit P hmark]

/-! ## 5. 带子原样（只移动读头） -/

/-- 整条带子（`left` 反序 ++ 读头 :: `right`）。 -/
def tape {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- **带子不变**（接受路径）：`(d+1)+1` 步后的带子与起点逐格相同。 -/
theorem seek_tape_eq (P : LSym → Bool) (l r : List LSym) (a : LSym) (d : ℕ)
    (haP : P a = false) (haL : a ≠ LSym.markL)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, P x = false ∧ x ≠ LSym.markL)
    (mark : LSym) (hmark : P mark = true) :
    tape ((seekTM P).run ((d + 1) + 1) (seekCfg l a xs mark r))
      = tape (seekCfg l a xs mark r) := by
  rw [seek_cfg P l r a d haP haL xs hd hxs mark hmark, seekCfg_eq]
  simp [tape]

/-! ## 6. 空间：格子数不增长（≤ 起点 + 1） -/

/-- **空间界**：接受时占用格子数与起点同（故 ≤ 起点 + 1）。 -/
theorem seek_cells_le (P : LSym → Bool) (l r : List LSym) (a : LSym) (d : ℕ)
    (haP : P a = false) (haL : a ≠ LSym.markL)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, P x = false ∧ x ≠ LSym.markL)
    (mark : LSym) (hmark : P mark = true) :
    SeqTM.cells ((seekTM P).run ((d + 1) + 1) (seekCfg l a xs mark r))
      ≤ SeqTM.cells (seekCfg l a xs mark r) + 1 := by
  rw [seek_cfg P l r a d haP haL xs hd hxs mark hmark, seekCfg_eq]
  simp only [SeqTM.cells, List.length_append, List.length_reverse, List.length_map,
    List.length_cons]
  omega

/-- 更强：扫到目标那一刻，格子数与起点**完全相等**（全程不开新格）。 -/
theorem seek_cells_eq_reach (P : LSym → Bool) (l r : List LSym) (a : LSym) (d : ℕ)
    (haP : P a = false) (haL : a ≠ LSym.markL)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, P x = false ∧ x ≠ LSym.markL) (mark : LSym) :
    SeqTM.cells ((seekTM P).run (d + 1) (seekCfg l a xs mark r))
      = SeqTM.cells (seekCfg l a xs mark r) := by
  rw [seek_reach P l r a d haP haL xs hd hxs mark, seekCfg_eq]
  simp only [SeqTM.cells, List.length_append, List.length_reverse, List.length_map,
    List.length_cons]
  omega

/-! ## 7. 拒绝路径：撞空白（两步） / 撞 `markL`（一步） -/

/-- **撞空白拒绝**：右端写区耗尽后 2 步进 `rej`，带尾多一个空白 `none`。 -/
theorem reject_blank_cfg (P : LSym → Bool) (l : List Γ) (a : LSym)
    (haP : P a = false) (haL : a ≠ LSym.markL) :
    (seekTM P).run 2 ⟨SS.scan, l, some a, []⟩ = ⟨SS.rej, some a :: l, none, []⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, run_succ, step_scan_ok P haP haL]
  change (seekTM P).run 1 ⟨SS.scan, some a :: l, none, []⟩ = ⟨SS.rej, some a :: l, none, []⟩
  rw [run_one, step_scan_none]

/-- **撞空白拒绝**（卡的 `seek_reject`）：状态 `rej`，且带子与起点相同、仅带尾多一格空白。 -/
theorem seek_reject (P : LSym → Bool) (l : List Γ) (a : LSym)
    (haP : P a = false) (haL : a ≠ LSym.markL) :
    ((seekTM P).run 2 ⟨SS.scan, l, some a, []⟩).state = SS.rej
      ∧ tape ((seekTM P).run 2 ⟨SS.scan, l, some a, []⟩)
        = tape (⟨SS.scan, l, some a, []⟩ : Cfg SS Γ) ++ [none] := by
  rw [reject_blank_cfg P l a haP haL]
  exact ⟨rfl, by simp [tape]⟩

/-- **撞 `markL` 拒绝**（一步，带子逐字不变；需要 `P markL = false`）。 -/
theorem seek_reject_markL (P : LSym → Bool) (h : P LSym.markL = false)
    (l : List Γ) (r : List Γ) :
    (seekTM P).run 1 ⟨SS.scan, l, some LSym.markL, r⟩
        = ⟨SS.rej, l, some LSym.markL, r⟩
      ∧ tape ((seekTM P).run 1 ⟨SS.scan, l, some LSym.markL, r⟩)
        = tape ((⟨SS.scan, l, some LSym.markL, r⟩ : Cfg SS Γ)) := by
  rw [run_one, step_scan_markL P h]
  exact ⟨rfl, rfl⟩

/-! ## 8. 实例化：`P = (· = markH)` 复现 L5i 的 `findH` -/

/-- 把 `findH` 的专项谓词写成参数：`P s := decide (s = markH)`。 -/
def PmarkH : LSym → Bool := fun s => decide (s = LSym.markH)

theorem PmarkH_self : PmarkH LSym.markH = true := by simp [PmarkH]

theorem PmarkH_ne {s : LSym} (h : s ≠ LSym.markH) : PmarkH s = false := by
  simp [PmarkH, h]

theorem PmarkH_markL : PmarkH LSym.markL = false := by simp [PmarkH]

/-- **通用版覆盖专项版**：在 `findH` 能工作的同一批前提（无 `markS`、无 `markL`）下，
`seekTM PmarkH` 与 `findH` 跑同样步数后，`left / head / right` 逐项相同。
（状态类型不同，接受态分别是 `SS.acc` 与 `FS.acc`；带子布局完全一致。） -/
theorem seek_covers_findH (l r : List LSym) (a : LSym) (d : ℕ)
    (ha1 : a ≠ LSym.markH) (ha2 : a ≠ LSym.markS) (haL : a ≠ LSym.markL)
    (xs : List LSym) (hd : xs.length = d)
    (hxs : ∀ x ∈ xs, x ≠ LSym.markH ∧ x ≠ LSym.markS)
    (hxsL : ∀ x ∈ xs, x ≠ LSym.markL) :
    ((seekTM PmarkH).run ((d + 1) + 1) (seekCfg l a xs LSym.markH r)).left
        = (FindHeadTM.findH.run ((d + 1) + 1) (FindHeadTM.scanCfg l a xs LSym.markH r)).left
      ∧ ((seekTM PmarkH).run ((d + 1) + 1) (seekCfg l a xs LSym.markH r)).head
        = (FindHeadTM.findH.run ((d + 1) + 1) (FindHeadTM.scanCfg l a xs LSym.markH r)).head
      ∧ ((seekTM PmarkH).run ((d + 1) + 1) (seekCfg l a xs LSym.markH r)).right
        = (FindHeadTM.findH.run ((d + 1) + 1)
            (FindHeadTM.scanCfg l a xs LSym.markH r)).right := by
  have hP : ∀ x ∈ xs, PmarkH x = false ∧ x ≠ LSym.markL :=
    fun x hx => ⟨PmarkH_ne (hxs x hx).1, hxsL x hx⟩
  have hseek := seek_cfg PmarkH l r a d (PmarkH_ne ha1) haL xs hd hP LSym.markH PmarkH_self
  have hfind := FindHeadTM.accept_cfg l r a d ha1 ha2 xs hd hxs
  rw [hseek, hfind]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 9. 小测（`decide`）+ `WF`（供 `seqTM` 组合用） -/

example : ((seekTM PmarkH).run 3
      (seekCfg [] (LSym.data 0) [LSym.data 1] LSym.markH [])).state = SS.acc := by decide

example : (seekTM PmarkH).run 3 (seekCfg [] (LSym.data 0) [LSym.data 1] LSym.markH [])
    = ⟨SS.acc, [some (LSym.data 1), some (LSym.data 0)], some LSym.markH, []⟩ := by
  decide

example : (seekTM PmarkH).run 2 ⟨SS.scan, [], some (LSym.data 0), []⟩
    = ⟨SS.rej, [some (LSym.data 0)], none, []⟩ := by decide

/-- 停机态上的 `δ` 是 `stay` 自环（`SeqTM.WF`），组合时必需。 -/
theorem seek_wf (P : LSym → Bool) : SeqTM.WF (seekTM P) := by
  intro q a h
  cases q with
  | scan => exact absurd h (by simp [seekTM])
  | acc => rfl
  | rej => rfl

#check @seek_run
#print axioms seek_run
#print axioms seek_tape_eq
#print axioms seek_reject
#print axioms seek_cells_le
#print axioms seek_covers_findH

end SeekTM
end PvsNP
