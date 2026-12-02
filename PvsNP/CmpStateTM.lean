import PvsNP.TapeL5g
import PvsNP.SeqTM

/-!
# L5m · 状态区比对机 `cmpSt`

交接卡：`CARD_L5m_状态比对.md`。字母表沿用 `TapeL5g.LSym`，机器字母表 `Γ = Option LSym`
（`none` = 空白）。

## 机器（逐字）

`cmpSt (target : List LSym)` 的状态是 `scan | cmp t | acc | rej`，其中 `cmp` 携带
**还没比对完的目标串** `t`（`t = []` 表示目标已比完，进入收尾判定）：

* `scan`：右扫找 `markS`；撞 `markS` 一步右移进 `cmp target`（读头随即落在
  `markS` 右邻）；遇空白 `none` → `rej`；其它格子原样右移；
* `cmp (b :: bs)`：当前格 `= some b` → 右移进 `cmp bs`；否则 → `rej`（`stay`）；
* `cmp []`：当前格是 `some (st _)` → `rej`（防止把状态区当成数据区）；
  否则 → `acc`（`stay`）；
* `acc` / `rej` 都是 `stay` 自环（`SeqTM.WF`）。

**带子一字不改**：`δ` 第二分量恒等于当前格符号，唯一的非 `stay` 是右移。

## 语义（由机器行为定义，与卡对齐）

尾部 `markS :: C` 被接受 ⟺ **`C` 以 `target` 开头，且（当 `target = []` 时）
`C` 的首格不是 `st _`**（这正是卡 §2.2 的特例；`target ≠ []` 时收尾判定不执行，
因为它们会被 `cmp` 的逐格比对吃满）。

## 步数

记 `pre` 为入口读头与 `markS` 之间的格子（`pre` 个，全非 `markS`），则
`pre.length + 1` 步落到 `markS`，`+1` 步跨进 `markS` 右邻，`target.length` 步逐格比对，
`+1` 步收尾判定 ⇒ **总步数 `pre.length + target.length + 3`**（卡中的「扫描距离」即
`pre.length + 1`，常数 `= 3`）。

判据：零 `sorry` / 零 `admit` / 零新 axiom / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace CmpStateTM

open PvsNP.TapeL5g

/-! ## 1. 状态、字母表、机器 -/

/-- 状态：`scan` 找 `markS`；`cmp t` 逐格比对剩余目标 `t`；`acc` / `rej` 停机。 -/
inductive FS
  | scan
  | cmp (t : List LSym)
  | acc
  | rej
  deriving DecidableEq, Repr

/-- 带字母表：`none` = 空白（带外）。 -/
abbrev Γ : Type := Option LSym

/-- **状态区比对机**：扫到 `markS` 后把右邻串与 `target` 逐格比对，带子一格不改。 -/
def cmpSt (target : List LSym) : TM FS Γ where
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
      match g with
      | none => (FS.rej, none, Dir.stay)
      | some LSym.markS => (FS.cmp target, g, Dir.right)
      | _ => (FS.scan, g, Dir.right)
    | FS.cmp t =>
      match t with
      | [] =>
        match g with
        | some (LSym.st _) => (FS.rej, g, Dir.stay)
        | _ => (FS.acc, g, Dir.stay)
      | b :: bs =>
        if g = some b then (FS.cmp bs, g, Dir.right) else (FS.rej, g, Dir.stay)

/-- 入口配置：读头在 `a`，右侧 `pre` 个空格后是 `markS`，再往右是待比对的 `C`
（`markS` 的右邻串）。 -/
def entCfg (l : List LSym) (a : LSym) (pre : List LSym) (C : List LSym) : Cfg FS Γ :=
  ⟨FS.scan, l.map some, some a, pre.map some ++ some LSym.markS :: C.map some⟩

@[simp] theorem entCfg_state (l a pre C) : (entCfg l a pre C).state = FS.scan := rfl
@[simp] theorem entCfg_left (l a pre C) : (entCfg l a pre C).left = l.map some := rfl
@[simp] theorem entCfg_head (l a pre C) : (entCfg l a pre C).head = some a := rfl
@[simp] theorem entCfg_right (l a pre C) :
    (entCfg l a pre C).right = pre.map some ++ some LSym.markS :: C.map some := rfl

/-- 比对段配置：状态 `cmp T`，读头压在 `A` 的第一枚符号上（`A` 是还没比对的实串），
其后是任意带尾 `Rg`。 -/
def cmpGo (T : List LSym) (l : List Γ) (A : List LSym) (Rg : List Γ) : Cfg FS Γ :=
  match A.map some ++ Rg with
  | [] => ⟨FS.cmp T, l, none, []⟩
  | a :: t => ⟨FS.cmp T, l, a, t⟩

@[simp] theorem cmpGo_state (T l A Rg) : (cmpGo T l A Rg).state = FS.cmp T := by
  unfold cmpGo; split <;> rfl

@[simp] theorem cmpGo_left (T l A Rg) : (cmpGo T l A Rg).left = l := by
  unfold cmpGo; split <;> rfl

/-- 实串耗尽且带尾也空：读头压在空白上。 -/
@[simp] theorem cmpGo_nil_empty (T l) : cmpGo T l [] [] = ⟨FS.cmp T, l, none, []⟩ := rfl

/-- 实串耗尽：读头直接压在带尾 `Rg` 上。 -/
@[simp] theorem cmpGo_nil_cons (T l) {a : Γ} {r : List Γ} :
    cmpGo T l [] (a :: r) = ⟨FS.cmp T, l, a, r⟩ := rfl

/-- 非空实串：头部即 `some` 包起来的第一枚符号。 -/
@[simp] theorem cmpGo_cons (T l) {a : LSym} {A : List LSym} (Rg : List Γ) :
    cmpGo T l (a :: A) Rg = ⟨FS.cmp T, l, some a, A.map some ++ Rg⟩ := rfl

theorem acc_ne_rej : FS.acc ≠ FS.rej := by decide

/-! ## 2. 单步展开 -/

theorem halted_scan (target : List LSym) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (cmpSt target).halted ⟨FS.scan, l, a, r⟩ := by
  show ¬(FS.scan = FS.acc ∨ FS.scan = FS.rej)
  simp

theorem halted_cmp (target : List LSym) (T : List LSym) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (cmpSt target).halted ⟨FS.cmp T, l, a, r⟩ := by
  show ¬(FS.cmp T = FS.acc ∨ FS.cmp T = FS.rej)
  simp

theorem δ_scan_none (target : List LSym) :
    (cmpSt target).δ FS.scan none = (FS.rej, none, Dir.stay) := by
  simp [cmpSt]

theorem δ_scan_markS (target : List LSym) :
    (cmpSt target).δ FS.scan (some LSym.markS)
      = (FS.cmp target, some LSym.markS, Dir.right) := by
  simp [cmpSt]

theorem δ_scan_ok (target : List LSym) {s : LSym} (h : s ≠ LSym.markS) :
    (cmpSt target).δ FS.scan (some s) = (FS.scan, some s, Dir.right) := by
  cases s <;> simp_all [cmpSt]

theorem δ_cmp_nil_ok (target : List LSym) {g : Γ} (h : ∀ n : ℕ, g ≠ some (LSym.st n)) :
    (cmpSt target).δ (FS.cmp []) g = (FS.acc, g, Dir.stay) := by
  cases g with
  | none => simp [cmpSt]
  | some s => cases s <;> simp_all [cmpSt]

theorem δ_cmp_nil_st (target : List LSym) (n : ℕ) :
    (cmpSt target).δ (FS.cmp []) (some (LSym.st n))
      = (FS.rej, some (LSym.st n), Dir.stay) := by
  simp [cmpSt]

theorem δ_cmp_cons_eq (target : List LSym) {b : LSym} {bs : List LSym} :
    (cmpSt target).δ (FS.cmp (b :: bs)) (some b)
      = (FS.cmp bs, some b, Dir.right) := by
  simp [cmpSt]

theorem δ_cmp_cons_ne (target : List LSym) {b : LSym} {bs : List LSym} {g : Γ}
    (h : g ≠ some b) :
    (cmpSt target).δ (FS.cmp (b :: bs)) g = (FS.rej, g, Dir.stay) := by
  simp [cmpSt, h]

theorem step_scan_ok (target : List LSym) {s : LSym} (hs : s ≠ LSym.markS)
    (l : List Γ) (r : List Γ) :
    (cmpSt target).step ⟨FS.scan, l, some s, r⟩
      = (cmpSt target).move FS.scan l (some s) r Dir.right := by
  rw [SeqTM.step_def]
  have hh := halted_scan target l (some s) r
  rw [ite_eq_right hh, δ_scan_ok target hs]

theorem step_scan_none (target : List LSym) (l : List Γ) (r : List Γ) :
    (cmpSt target).step ⟨FS.scan, l, none, r⟩ = ⟨FS.rej, l, none, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_scan target l none r
  rw [ite_eq_right hh, δ_scan_none]
  rfl

theorem step_scan_markS (target : List LSym) (l : List Γ) (r : List Γ) :
    (cmpSt target).step ⟨FS.scan, l, some LSym.markS, r⟩
      = (cmpSt target).move (FS.cmp target) l (some LSym.markS) r Dir.right := by
  rw [SeqTM.step_def]
  have hh := halted_scan target l (some LSym.markS) r
  rw [ite_eq_right hh, δ_scan_markS]

theorem step_cmp_cons_eq (target : List LSym) {b : LSym} {bs : List LSym}
    (l : List Γ) (r : List Γ) :
    (cmpSt target).step ⟨FS.cmp (b :: bs), l, some b, r⟩
      = (cmpSt target).move (FS.cmp bs) l (some b) r Dir.right := by
  rw [SeqTM.step_def]
  have hh := halted_cmp target (b :: bs) l (some b) r
  rw [ite_eq_right hh, δ_cmp_cons_eq]

theorem step_cmp_cons_ne (target : List LSym) {b : LSym} {bs : List LSym} {g : Γ}
    (h : g ≠ some b) (l : List Γ) (r : List Γ) :
    (cmpSt target).step ⟨FS.cmp (b :: bs), l, g, r⟩ = ⟨FS.rej, l, g, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_cmp target (b :: bs) l g r
  rw [ite_eq_right hh, δ_cmp_cons_ne target h]
  rfl

theorem step_cmp_nil_ok (target : List LSym) {g : Γ} (h : ∀ n : ℕ, g ≠ some (LSym.st n))
    (l : List Γ) (r : List Γ) :
    (cmpSt target).step ⟨FS.cmp [], l, g, r⟩ = ⟨FS.acc, l, g, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_cmp target [] l g r
  rw [ite_eq_right hh, δ_cmp_nil_ok target h]
  rfl

theorem step_cmp_nil_st (target : List LSym) (n : ℕ) (l : List Γ) (r : List Γ) :
    (cmpSt target).step ⟨FS.cmp [], l, some (LSym.st n), r⟩
      = ⟨FS.rej, l, some (LSym.st n), r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_cmp target [] l (some (LSym.st n)) r
  rw [ite_eq_right hh, δ_cmp_nil_st]
  rfl

theorem step_acc (target : List LSym) (l : List Γ) (a : Γ) (r : List Γ) :
    (cmpSt target).step ⟨FS.acc, l, a, r⟩ = ⟨FS.acc, l, a, r⟩ :=
  (cmpSt target).step_of_halted (by show FS.acc = FS.acc ∨ FS.acc = FS.rej; simp)

theorem step_rej (target : List LSym) (l : List Γ) (a : Γ) (r : List Γ) :
    (cmpSt target).step ⟨FS.rej, l, a, r⟩ = ⟨FS.rej, l, a, r⟩ :=
  (cmpSt target).step_of_halted (by show FS.rej = FS.acc ∨ FS.rej = FS.rej; simp)

@[simp] theorem move_right_cons (target : List LSym) (s : FS) (l : List Γ) (a b : Γ)
    (r : List Γ) :
    (cmpSt target).move s l a (b :: r) Dir.right = ⟨s, a :: l, b, r⟩ := rfl

@[simp] theorem move_right_nil (target : List LSym) (s : FS) (l : List Γ) (a : Γ) :
    (cmpSt target).move s l a [] Dir.right = ⟨s, a :: l, none, []⟩ := rfl

@[simp] theorem move_stay' (target : List LSym) (s : FS) (l : List Γ) (a : Γ) (r : List Γ) :
    (cmpSt target).move s l a r Dir.stay = ⟨s, l, a, r⟩ := rfl

theorem run_one (target : List LSym) (c : Cfg FS Γ) : (cmpSt target).run 1 c = (cmpSt target).step c :=
  rfl

theorem run_succ (target : List LSym) (n : ℕ) (c : Cfg FS Γ) :
    (cmpSt target).run (n + 1) c = (cmpSt target).run n ((cmpSt target).step c) := rfl

end CmpStateTM
end PvsNP

namespace PvsNP
namespace CmpStateTM

open PvsNP.TapeL5g

variable (target : List LSym)

/-! ## 3. 扫描段：`pre` 个格子后正好落到 `markS` -/

theorem scan_to_markS (l : List Γ) (a : LSym) (ha : a ≠ LSym.markS)
    (pre : List LSym) (hpre : ∀ x ∈ pre, x ≠ LSym.markS) (C : List Γ) :
    (cmpSt target).run (pre.length + 1)
        ⟨FS.scan, l, some a, pre.map some ++ some LSym.markS :: C⟩
      = ⟨FS.scan, (pre.map some).reverse ++ some a :: l, some LSym.markS, C⟩ := by
  induction pre generalizing l a with
  | nil =>
    rw [show ([].length : ℕ) + 1 = 1 from rfl, run_one, step_scan_ok target ha]
    rfl
  | cons b bs ih =>
    have hb : b ≠ LSym.markS := hpre b (by simp)
    have hpre' : ∀ x ∈ bs, x ≠ LSym.markS := fun x hx => hpre x (List.mem_cons_of_mem b hx)
    rw [List.length_cons, show bs.length + 1 + 1 = (bs.length + 1) + 1 from rfl,
      run_succ, List.map_cons, step_scan_ok target ha]
    change (cmpSt target).run (bs.length + 1)
        ⟨FS.scan, some a :: l, some b, List.map some bs ++ some LSym.markS :: C⟩
      = ⟨FS.scan, (some b :: List.map some bs).reverse ++ some a :: l, some LSym.markS, C⟩
    rw [ih (some a :: l) b hb hpre']
    simp [List.reverse_cons]

/-! ## 4. 比对段：共同前缀 `P` 逐格吃掉 -/

/-- 一步比对（相等）：`cmp (b :: bs)` 在 `b` 上 → 右移进 `cmp bs`。 -/
theorem step_cmp_go (b : LSym) (bs A' : List LSym) (l : List Γ) (Rg : List Γ) :
    (cmpSt target).step (cmpGo (b :: bs) l (b :: A') Rg) = cmpGo bs (some b :: l) A' Rg := by
  rw [cmpGo_cons, step_cmp_cons_eq]
  cases A' with
  | nil => cases Rg <;> rfl
  | cons c rest => rfl

/-- **共同前缀消去**：`P` 与实串前 `|P|` 格全等时，走 `|P|` 步后剩 `T'` 对 `A'`。 -/
theorem cmp_prefix (P T' A' : List LSym) (l : List Γ) (Rg : List Γ) :
    (cmpSt target).run P.length (cmpGo (P ++ T') l (P ++ A') Rg)
      = cmpGo T' ((P.map some).reverse ++ l) A' Rg := by
  induction P generalizing l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons, run_succ,
      show (p :: ps) ++ T' = p :: (ps ++ T') from rfl,
      show (p :: ps) ++ A' = p :: (ps ++ A') from rfl,
      step_cmp_go target p (ps ++ T') (ps ++ A') l Rg, ih (some p :: l)]
    simp [List.reverse_cons]

/-! ## 5. 收尾判定（`cmp []` 一步到 `acc` / `rej`） -/

theorem finish_nil (l : List Γ) :
    (cmpSt target).run 1 (cmpGo [] l [] []) = ⟨FS.acc, l, none, []⟩ := by
  rw [run_one, cmpGo_nil_empty, step_cmp_nil_ok target (fun n => by simp)]

theorem finish_cons {c : LSym} (cs : List LSym) (l : List Γ) (hc : ∀ n, c ≠ LSym.st n) :
    (cmpSt target).run 1 (cmpGo [] l (c :: cs) [])
      = ⟨FS.acc, l, some c, cs.map some⟩ := by
  rw [run_one, cmpGo_cons, step_cmp_nil_ok target
    (fun n h => hc n (Option.some.inj h))]
  simp

/-! ## 6. 主流水线：`pre.length + target.length + 2` 步停在 `cmp []` -/

theorem cmp_done (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS) (C : List LSym) :
    (cmpSt target).run (pre.length + target.length + 2) (entCfg l a pre (target ++ C))
      = cmpGo [] ((target.map some).reverse ++ some LSym.markS
          :: ((pre.map some).reverse ++ some a :: l.map some)) C [] := by
  have hscan := scan_to_markS target (l.map some) a ha pre hpre ((target ++ C).map some)
  have hstep : (cmpSt target).run 1
      ⟨FS.scan, (pre.map some).reverse ++ some a :: l.map some, some LSym.markS,
        (target ++ C).map some⟩
      = cmpGo target (some LSym.markS
          :: ((pre.map some).reverse ++ some a :: l.map some)) (target ++ C) [] := by
    rw [run_one, step_scan_markS]
    cases hC : target ++ C with
    | nil => rfl
    | cons c cs => simp [List.map_cons]
  have hcmp := cmp_prefix target target [] C
    (some LSym.markS :: ((pre.map some).reverse ++ some a :: l.map some)) []
  rw [List.append_nil] at hcmp
  simp only [entCfg]
  rw [show pre.length + target.length + 2 = (pre.length + 1 + 1) + target.length from by omega,
    (cmpSt target).run_add (pre.length + 1 + 1) target.length,
    (cmpSt target).run_add (pre.length + 1) 1,
    hscan, hstep, hcmp]

end CmpStateTM
end PvsNP

namespace PvsNP
namespace CmpStateTM

open PvsNP.TapeL5g

variable (target : List LSym)

/-! ## 7. 接受：精确终态（`target ++ R` 两情形） -/

theorem cmpSt_accept_nil (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS) :
    (cmpSt target).run (pre.length + target.length + 3) (entCfg l a pre target)
      = ⟨FS.acc, (target.map some).reverse ++ some LSym.markS
          :: ((pre.map some).reverse ++ some a :: l.map some), none, []⟩ := by
  have h := cmp_done target l a pre ha hpre []
  rw [List.append_nil] at h
  rw [show pre.length + target.length + 3 = (pre.length + target.length + 2) + 1 from by omega,
    (cmpSt target).run_add (pre.length + target.length + 2) 1, h, finish_nil target _]

theorem cmpSt_accept_cons (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (c : LSym) (cs : List LSym) (hc : ∀ n, c ≠ LSym.st n) :
    (cmpSt target).run (pre.length + target.length + 3) (entCfg l a pre (target ++ c :: cs))
      = ⟨FS.acc, (target.map some).reverse ++ some LSym.markS
          :: ((pre.map some).reverse ++ some a :: l.map some), some c, cs.map some⟩ := by
  have h := cmp_done target l a pre ha hpre (c :: cs)
  rw [show pre.length + target.length + 3 = (pre.length + target.length + 2) + 1 from by omega,
    (cmpSt target).run_add (pre.length + target.length + 2) 1, h, finish_cons target cs _ (c := c) hc]

/-- **接受**（卡 §2.2）：尾部 `markS :: target ++ R`、`R` 不以 `st _` 开头 ⇒
`pre.length + target.length + 3` 步后进 `acc`。 -/
theorem cmpSt_accept (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (R : List LSym) (hR : ∀ (n : ℕ) (rs : List LSym), R ≠ LSym.st n :: rs) :
    ((cmpSt target).run (pre.length + target.length + 3)
      (entCfg l a pre (target ++ R))).state = FS.acc := by
  cases R with
  | nil => rw [List.append_nil, cmpSt_accept_nil target l a pre ha hpre]
  | cons c cs =>
    have hc : ∀ n, c ≠ LSym.st n := fun n h => hR n cs (by rw [h])
    rw [cmpSt_accept_cons target l a pre ha hpre c cs hc]

/-! ## 8. 拒绝：比对点不一致（`A'` 空 → 撞空白；`A' = c :: cs` 且 `c ≠ b`） -/

theorem step_diff_blank (b : LSym) (bs : List LSym) (l : List Γ) :
    (cmpSt target).step (cmpGo (b :: bs) l [] []) = ⟨FS.rej, l, none, []⟩ := by
  rw [cmpGo_nil_empty, step_cmp_cons_ne target (by simp)]

theorem step_diff_symbol {b c : LSym} (h : c ≠ b) (bs cs : List LSym) (l : List Γ)
    (Rg : List Γ) :
    (cmpSt target).step (cmpGo (b :: bs) l (c :: cs) Rg)
      = ⟨FS.rej, l, some c, cs.map some ++ Rg⟩ := by
  rw [cmpGo_cons, step_cmp_cons_ne target (fun hh => h (Option.some.inj hh))]

/-- **拒绝终态（`A' = []`，撞空白）**。 -/
theorem cmpSt_reject_cfg_nil (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (P : List LSym) (b : LSym) (bs : List LSym) (hT : target = P ++ b :: bs) :
    (cmpSt target).run (pre.length + P.length + 3) (entCfg l a pre (P ++ []))
      = ⟨FS.rej, (P.map some).reverse ++ some LSym.markS
          :: ((pre.map some).reverse ++ some a :: l.map some), none, []⟩ := by
  have hscan := scan_to_markS target (l.map some) a ha pre hpre ((P ++ []).map some)
  have hstep : (cmpSt target).run 1
      ⟨FS.scan, (pre.map some).reverse ++ some a :: l.map some, some LSym.markS,
        (P ++ []).map some⟩
      = cmpGo target (some LSym.markS
          :: ((pre.map some).reverse ++ some a :: l.map some)) (P ++ []) [] := by
    rw [run_one, step_scan_markS]
    cases hC : P ++ [] with
    | nil => rfl
    | cons c cs => simp [List.map_cons]
  have hcmp := cmp_prefix target P (b :: bs) []
    (some LSym.markS :: ((pre.map some).reverse ++ some a :: l.map some)) []
  rw [← hT] at hcmp
  simp only [entCfg]
  rw [show pre.length + P.length + 3 = ((pre.length + 1 + 1) + P.length) + 1 from by omega,
    (cmpSt target).run_add ((pre.length + 1 + 1) + P.length) 1,
    (cmpSt target).run_add (pre.length + 1 + 1) P.length,
    (cmpSt target).run_add (pre.length + 1) 1,
    hscan, hstep, hcmp, run_one, step_diff_blank]

/-- **拒绝终态（`A' = c :: cs`，`c ≠ b`）**。 -/
theorem cmpSt_reject_cfg_cons (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (P : List LSym) (b : LSym) (bs : List LSym) (hT : target = P ++ b :: bs)
    (c : LSym) (cs : List LSym) (hcb : c ≠ b) :
    (cmpSt target).run (pre.length + P.length + 3) (entCfg l a pre (P ++ c :: cs))
      = ⟨FS.rej, (P.map some).reverse ++ some LSym.markS
          :: ((pre.map some).reverse ++ some a :: l.map some), some c, cs.map some⟩ := by
  have hscan := scan_to_markS target (l.map some) a ha pre hpre ((P ++ c :: cs).map some)
  have hstep : (cmpSt target).run 1
      ⟨FS.scan, (pre.map some).reverse ++ some a :: l.map some, some LSym.markS,
        (P ++ c :: cs).map some⟩
      = cmpGo target (some LSym.markS
          :: ((pre.map some).reverse ++ some a :: l.map some)) (P ++ c :: cs) [] := by
    rw [run_one, step_scan_markS]
    cases hC : P ++ c :: cs with
    | nil => rfl
    | cons d ds => simp [List.map_cons]
  have hcmp := cmp_prefix target P (b :: bs) (c :: cs)
    (some LSym.markS :: ((pre.map some).reverse ++ some a :: l.map some)) []
  rw [← hT] at hcmp
  simp only [entCfg]
  rw [show pre.length + P.length + 3 = ((pre.length + 1 + 1) + P.length) + 1 from by omega,
    (cmpSt target).run_add ((pre.length + 1 + 1) + P.length) 1,
    (cmpSt target).run_add (pre.length + 1 + 1) P.length,
    (cmpSt target).run_add (pre.length + 1) 1,
    hscan, hstep, hcmp, run_one, step_diff_symbol target hcb]
  simp

/-- **拒绝**（卡 §2.2）：尾部是 `markS :: P ++ A'`，`target = P ++ b :: bs`，
而 `A'` 空或首格 `c ≠ b` ⇒ `pre.length + P.length + 3` 步后进 `rej`。 -/
theorem cmpSt_reject (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (P : List LSym) (b : LSym) (bs : List LSym) (hT : target = P ++ b :: bs)
    (A' : List LSym) (hA : ∀ (c : LSym) (cs : List LSym), A' = c :: cs → c ≠ b) :
    ((cmpSt target).run (pre.length + P.length + 3) (entCfg l a pre (P ++ A'))).state
      = FS.rej := by
  cases A' with
  | nil => rw [cmpSt_reject_cfg_nil target l a pre ha hpre P b bs hT]
  | cons c cs =>
    have hcb : c ≠ b := hA c cs rfl
    rw [cmpSt_reject_cfg_cons target l a pre ha hpre P b bs hT c cs hcb]

end CmpStateTM
end PvsNP

namespace PvsNP
namespace CmpStateTM

open PvsNP.TapeL5g

variable (target : List LSym)

/-! ## 9. 带子：只动读头，一格不改（唯一例外：读到带外时会把一个 `none` 显式化） -/

/-- 整条带子（左带反序 ++ 读头 :: 右带）。 -/
def tape (c : Cfg FS Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- **带子一字不改**（接受、`R = c :: cs` 非空）：`pre.length + target.length + 3`
步后整条带子逐格相同。 -/
theorem cmpSt_tape_eq (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (c : LSym) (cs : List LSym) (hc : ∀ n, c ≠ LSym.st n) :
    tape ((cmpSt target).run (pre.length + target.length + 3)
        (entCfg l a pre (target ++ c :: cs)))
      = tape (entCfg l a pre (target ++ c :: cs)) := by
  rw [cmpSt_accept_cons target l a pre ha hpre c cs hc]
  simp [tape, entCfg, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- 接受但 `R = []`：带尾隐式空白被显式化，带子 = 起点 ++ `[none]`
（所有原格符号不变）。 -/
theorem cmpSt_tape_accept_nil (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS) :
    tape ((cmpSt target).run (pre.length + target.length + 3) (entCfg l a pre target))
      = tape (entCfg l a pre target) ++ [none] := by
  rw [cmpSt_accept_nil target l a pre ha hpre]
  simp [tape, entCfg, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- 拒绝（比对点在带尾之外，撞空白）：带子 = 起点 ++ `[none]`。 -/
theorem cmpSt_tape_reject_nil (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (P : List LSym) (b : LSym) (bs : List LSym) (hT : target = P ++ b :: bs) :
    tape ((cmpSt target).run (pre.length + P.length + 3) (entCfg l a pre (P ++ [])))
      = tape (entCfg l a pre (P ++ [])) ++ [none] := by
  rw [cmpSt_reject_cfg_nil target l a pre ha hpre P b bs hT]
  simp [tape, entCfg, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- 拒绝（逐格不符）：带子逐格不变。 -/
theorem cmpSt_tape_reject_cons (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (P : List LSym) (b : LSym) (bs : List LSym) (hT : target = P ++ b :: bs)
    (c : LSym) (cs : List LSym) (hcb : c ≠ b) :
    tape ((cmpSt target).run (pre.length + P.length + 3) (entCfg l a pre (P ++ c :: cs)))
      = tape (entCfg l a pre (P ++ c :: cs)) := by
  rw [cmpSt_reject_cfg_cons target l a pre ha hpre P b bs hT c cs hcb]
  simp [tape, entCfg, List.reverse_append, List.reverse_cons, List.append_assoc]

/-! ## 10. 步数界与 `WF` -/

/-- **步数界**（卡 §2.1）：接受所需步数 ≤ `pre.length + target.length + 3`
（扫描距离 `= pre.length + 1`，常数项 `= 3`）。 -/
theorem cmpSt_steps_le (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (R : List LSym) (hR : ∀ (n : ℕ) (rs : List LSym), R ≠ LSym.st n :: rs) :
    ∃ t, t ≤ pre.length + target.length + 3 ∧
      ((cmpSt target).run t (entCfg l a pre (target ++ R))).state = FS.acc :=
  ⟨_, le_refl _, cmpSt_accept target l a pre ha hpre R hR⟩

/-- **`WF`**：停机态 `δ` 是 `stay` 自环，可做 `seqTM` 的第二台。 -/
theorem cmpSt_wf : SeqTM.WF (cmpSt target) := by
  intro q a h
  cases q with
  | scan => exact absurd h (by simp [cmpSt])
  | cmp t => exact absurd h (by simp [cmpSt])
  | acc => rfl
  | rej => rfl

/-- §2.2 接线：`cmpSt` 可做 `seqTM` 的第二台（交接步 +1 由 `seqTM_run` 付）。 -/
example (Q₁ : Type) [DecidableEq Q₁] (M₁ : TM Q₁ Γ) :
    (SeqTM.seqTM M₁ (cmpSt target)).accept = Sum.inr FS.acc := rfl

/-! ## 11. 小测（`decide`，不用 `native_decide`） -/

/-- 目标 `[data 1]`、实串 `[data 1]`：4 步进 `acc`。 -/
example : ((cmpSt [LSym.data 1]).run 4
    (entCfg [] (LSym.data 0) [] [LSym.data 1])).state = FS.acc := by decide

/-- 目标 `[data 1]`、实串 `[data 2]`：4 步进 `rej`。 -/
example : ((cmpSt [LSym.data 1]).run 4
    (entCfg [] (LSym.data 0) [] [LSym.data 2])).state = FS.rej := by decide

/-- 目标 `[]`、实串 `[data 5]`：3 步进 `acc`（右邻不是 `st`）。 -/
example : ((cmpSt []).run 3
    (entCfg [] (LSym.data 0) [] [LSym.data 5])).state = FS.acc := by decide

/-- 目标 `[]`、`markS` 右邻是 `st 7`：3 步进 `rej`（卡 §2.1 的空目标特例）。 -/
example : ((cmpSt []).run 3
    (entCfg [] (LSym.data 0) [] [LSym.st 7])).state = FS.rej := by decide

/-- 实串比目标短（提前撞空白）：`rej`。 -/
example : ((cmpSt [LSym.data 1, LSym.data 2]).run 5
    (entCfg [] (LSym.data 0) [] [LSym.data 1])).state = FS.rej := by decide

#print axioms cmpSt_accept
#print axioms cmpSt_reject
#print axioms cmpSt_tape_eq
#print axioms cmpSt_steps_le
#print axioms cmpSt_wf

end CmpStateTM
end PvsNP
