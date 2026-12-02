import PvsNP.TapeL5g
import PvsNP.SeqTM

/-!
# L5o · 状态区改写机 `writeSt`（定宽，仅覆盖）

交接卡：`CARD_L5o_写状态.md`。字母表沿用 `TapeL5g.LSym`，机器字母表 `Γ = Option LSym`
（`none` = 空白）。

## 语义（定宽只覆盖）

带子尾部形状：`… a :: pre.map some ++ [markS] ++ old.map some ++ rest.map some`，
其中 `old` 是**旧状态区**（都应当是 `st _` 记号），入口读头在 `a`。

机器：扫到 `markS`，进入右邻；然后**边读边写**：对 `target` 的每一枚符号，
当前格若为 `some (st n)` 就写上新符号、右移；写完 `target` 后：
* 下一格不是 `st _` ⇒ **accept**（`stay`）；
* 下一格是 `st _`（区段比 `target` 长）⇒ 回滚后 **reject**；
* 中途撞空白 `none` 或撞非 `st` 记号（区段比 `target` 短）⇒ 回滚后 **reject**。

## 失败策略：**失败回滚**（卡 §2 二选一，本文件选这个）

`go` 状态携带 `hist`（已写各格的**原符号编号**），回滚状态 `rb` 向左逐格把
`st n` 写回、`hist` 耗尽即 `rej`。因此 reject 之后**实格逐字复原**（见
`writeSt_reject*`：`rejCfg` 的带子内容与入口完全一致；撞空白那一支会在尾部
多记一枚显式空白 `none`，物理带不变，`cells` 计数 +1，见文件末说明）。

## 步数（成功路径）

`pre.length + 1` 步扫到 `markS`，`1` 步进入区段，`target.length` 步逐格写入，
`1` 步收尾判定 ⇒ **总步数 `pre.length + target.length + 3`**。若把「扫描距离」记为
`pre.length + 1`，则 `步数 = 扫描距离 + target.length + 2`（卡 §2.1 的常数 `= 2`）。

## 显式前提

`hrest : ∀ n, rest.head? ≠ some (LSym.st _)`：状态区右边界之后**不能紧跟** `st` 记号
（否则「区段」概念本身无界，宽度判定无意义）。`rest = []` 天然满足。

判据：零 `sorry` / 零 `admit` / 零新 axiom / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteStateTM

open PvsNP.TapeL5g

/-! ## 1. 状态、字母表、机器 -/

/-- 状态：`scan` 找 `markS`；`go t hist` 边读边写剩余目标 `t`、`hist` 记已写格原符号；
`rb hist` 回滚（左走恢复）；`acc` / `rej` 停机。 -/
inductive FS
  | scan
  | go (t : List LSym) (hist : List ℕ)
  | rb (hist : List ℕ)
  | acc
  | rej
  deriving DecidableEq, Repr

/-- 带字母表：`none` = 空白（带外）。 -/
abbrev Γ : Type := Option LSym

/-- `st n` 的带符号。 -/
def someSt (n : ℕ) : Γ := some (LSym.st n)

/-- 区段右邻第一个符号（带外记空白）。 -/
def afterHd (rest : List LSym) : Γ :=
  match rest with
  | [] => none
  | r :: _ => some r

/-- **状态区改写机**：定宽、只覆盖；失败回滚。 -/
def writeSt (target : List LSym) : TM FS Γ where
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
      | some LSym.markS => (FS.go target [], g, Dir.right)
      | _ => (FS.scan, g, Dir.right)
    | FS.go t hist =>
      match t with
      | [] =>
        match g with
        | some (LSym.st _) => (FS.rb hist, g, Dir.left)
        | _ => (FS.acc, g, Dir.stay)
      | b :: bs =>
        match g with
        | some (LSym.st n) => (FS.go bs (n :: hist), some b, Dir.right)
        | _ => (FS.rb hist, g, Dir.left)
    | FS.rb hist =>
      match hist with
      | [] => (FS.rej, g, Dir.stay)
      | n :: ns => (FS.rb ns, someSt n, Dir.left)

/-! ## 2. 配置与带子视图 -/

/-- 「读头压在某格、其后是 `R`」：`R = []` 时读头在空白上。 -/
def atG (q : FS) (l : List Γ) (R : List Γ) : Cfg FS Γ :=
  match R with
  | [] => ⟨q, l, none, []⟩
  | b :: bs => ⟨q, l, b, bs⟩

@[simp] theorem atG_nil (q : FS) (l : List Γ) : atG q l [] = ⟨q, l, none, []⟩ := rfl
@[simp] theorem atG_cons (q : FS) (l : List Γ) (b : Γ) (bs : List Γ) :
    atG q l (b :: bs) = ⟨q, l, b, bs⟩ := rfl

/-- 入口配置：读头在 `a`，右侧 `pre` 格后是 `markS`，再往右是旧状态区 `old` 与带尾 `rest`。 -/
def entCfg (l : List LSym) (a : LSym) (pre old rest : List LSym) : Cfg FS Γ :=
  ⟨FS.scan, l.map some, some a,
    pre.map some ++ some LSym.markS :: ((old.map some) ++ rest.map some)⟩

/-- 成功出口：读头落在区段右邻（带尾首格 / 空白），左侧是写好的 `target`。 -/
def outCfg (l : List LSym) (a : LSym) (pre target rest : List LSym) : Cfg FS Γ :=
  atG FS.acc
    ((target.reverse).map some ++ some LSym.markS ::
      ((pre.reverse).map some ++ some a :: l.map some))
    (rest.map some)

/-- 回滚出口：读头落在 `markS` 上，右侧带子内容由 `rgt` 给定。 -/
def rejCfg (l : List LSym) (a : LSym) (pre : List LSym) (rgt : List Γ) : Cfg FS Γ :=
  ⟨FS.rej, (pre.reverse).map some ++ some a :: l.map some, some LSym.markS, rgt⟩

/-- 失败后带子右段（撞空白那一支尾部多一枚显式空白 `none`）。 -/
def shortRight (old rest : List LSym) : List Γ :=
  old.map some ++ afterHd rest :: (rest.map some).tail

/-- 失败后带子右段（写在 `st` 记号半途，无空白记号）。 -/
def longRight (old rest : List LSym) : List Γ := old.map some ++ rest.map some

/-- 整条带子（从左到右，含读头格）。 -/
def tapeList (c : Cfg FS Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 去掉尾部显式空白的带子（「逐字不变」的判定视图）。 -/
def tapeN (c : Cfg FS Γ) : List Γ :=
  ((tapeList c).reverse.dropWhile (fun g => g = none)).reverse

/-! ## 3. 停机与 `δ` 展开 -/

theorem halted_scan (target : List LSym) (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (writeSt target).halted ⟨FS.scan, l, g, r⟩ := by
  show ¬ (FS.scan = FS.acc ∨ FS.scan = FS.rej)
  simp

theorem halted_go (target : List LSym) (t : List LSym) (hist : List ℕ) (l : List Γ)
    (g : Γ) (r : List Γ) :
    ¬ (writeSt target).halted ⟨FS.go t hist, l, g, r⟩ := by
  show ¬ (FS.go t hist = FS.acc ∨ FS.go t hist = FS.rej)
  simp

theorem halted_rb (target : List LSym) (hist : List ℕ) (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (writeSt target).halted ⟨FS.rb hist, l, g, r⟩ := by
  show ¬ (FS.rb hist = FS.acc ∨ FS.rb hist = FS.rej)
  simp

theorem δ_scan_none (target : List LSym) :
    (writeSt target).δ FS.scan none = (FS.rej, none, Dir.stay) := rfl

theorem δ_scan_markS (target : List LSym) :
    (writeSt target).δ FS.scan (some LSym.markS)
      = (FS.go target [], some LSym.markS, Dir.right) := rfl

theorem δ_scan_ok (target : List LSym) {s : LSym} (h : s ≠ LSym.markS) :
    (writeSt target).δ FS.scan (some s) = (FS.scan, some s, Dir.right) := by
  cases s <;> simp_all [writeSt]

theorem δ_go_write (target : List LSym) (b : LSym) (bs : List LSym) (hist : List ℕ) (n : ℕ) :
    (writeSt target).δ (FS.go (b :: bs) hist) (some (LSym.st n))
      = (FS.go bs (n :: hist), some b, Dir.right) := rfl

theorem δ_go_short (target : List LSym) (b : LSym) (bs : List LSym) (hist : List ℕ) {g : Γ}
    (h : ∀ n : ℕ, g ≠ some (LSym.st n)) :
    (writeSt target).δ (FS.go (b :: bs) hist) g = (FS.rb hist, g, Dir.left) := by
  cases g with
  | none => rfl
  | some s => cases s <;> simp_all [writeSt]

theorem δ_go_done_acc (target : List LSym) (hist : List ℕ) {g : Γ}
    (h : ∀ n : ℕ, g ≠ some (LSym.st n)) :
    (writeSt target).δ (FS.go [] hist) g = (FS.acc, g, Dir.stay) := by
  cases g with
  | none => rfl
  | some s => cases s <;> simp_all [writeSt]

theorem δ_go_done_long (target : List LSym) (hist : List ℕ) (n : ℕ) :
    (writeSt target).δ (FS.go [] hist) (some (LSym.st n))
      = (FS.rb hist, some (LSym.st n), Dir.left) := rfl

theorem δ_rb_cons (target : List LSym) (n : ℕ) (ns : List ℕ) (g : Γ) :
    (writeSt target).δ (FS.rb (n :: ns)) g = (FS.rb ns, someSt n, Dir.left) := rfl

theorem δ_rb_nil (target : List LSym) (g : Γ) :
    (writeSt target).δ (FS.rb []) g = (FS.rej, g, Dir.stay) := rfl

/-! ## 4. 移动与单步展开 -/

theorem move_right_cons (target : List LSym) (s : FS) (l : List Γ) (a b : Γ) (r : List Γ) :
    (writeSt target).move s l a (b :: r) Dir.right = ⟨s, a :: l, b, r⟩ := rfl

theorem move_right_nil (target : List LSym) (s : FS) (l : List Γ) (a : Γ) :
    (writeSt target).move s l a [] Dir.right = ⟨s, a :: l, none, []⟩ := rfl

theorem move_left_cons (target : List LSym) (s : FS) (b : Γ) (l' : List Γ) (a : Γ)
    (r : List Γ) :
    (writeSt target).move s (b :: l') a r Dir.left = ⟨s, l', b, a :: r⟩ := rfl

theorem move_left_nil (target : List LSym) (s : FS) (a : Γ) (r : List Γ) :
    (writeSt target).move s [] a r Dir.left = ⟨s, [], none, a :: r⟩ := rfl

theorem step_scan_ok (target : List LSym) {s : LSym} (h : s ≠ LSym.markS)
    (l : List Γ) (r : List Γ) :
    (writeSt target).step ⟨FS.scan, l, some s, r⟩ = atG FS.scan (some s :: l) r := by
  rw [SeqTM.step_def]
  have hh := halted_scan target l (some s) r
  rw [ite_eq_right hh, δ_scan_ok target h]
  cases r with
  | nil => rfl
  | cons b r' => rfl

theorem step_scan_none (target : List LSym) (l : List Γ) (r : List Γ) :
    (writeSt target).step ⟨FS.scan, l, none, r⟩ = ⟨FS.rej, l, none, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_scan target l none r
  rw [ite_eq_right hh, δ_scan_none target]
  rfl

theorem step_scan_markS (target : List LSym) (l : List Γ) (r : List Γ) :
    (writeSt target).step ⟨FS.scan, l, some LSym.markS, r⟩
      = atG (FS.go target []) (some LSym.markS :: l) r := by
  rw [SeqTM.step_def]
  have hh := halted_scan target l (some LSym.markS) r
  rw [ite_eq_right hh, δ_scan_markS target]
  cases r with
  | nil => rfl
  | cons b r' => rfl

theorem step_go_write (target : List LSym) (b : LSym) (bs : List LSym) (hist : List ℕ)
    (n : ℕ) (l : List Γ) (r : List Γ) :
    (writeSt target).step ⟨FS.go (b :: bs) hist, l, some (LSym.st n), r⟩
      = atG (FS.go bs (n :: hist)) (some b :: l) r := by
  rw [SeqTM.step_def]
  have hh := halted_go target (b :: bs) hist l (some (LSym.st n)) r
  rw [ite_eq_right hh, δ_go_write target]
  cases r with
  | nil => rfl
  | cons c r' => rfl

theorem step_go_short' (target : List LSym) (b : LSym) (bs : List LSym) (hist : List ℕ)
    {g : Γ} (h : ∀ n : ℕ, g ≠ some (LSym.st n)) (l : List Γ) (r : List Γ) :
    (writeSt target).step ⟨FS.go (b :: bs) hist, l, g, r⟩
      = (writeSt target).move (FS.rb hist) l g r Dir.left := by
  rw [SeqTM.step_def]
  have hh := halted_go target (b :: bs) hist l g r
  rw [ite_eq_right hh, δ_go_short target b bs hist h]

theorem step_go_acc (target : List LSym) (hist : List ℕ) {g : Γ}
    (h : ∀ n : ℕ, g ≠ some (LSym.st n)) (l : List Γ) (r : List Γ) :
    (writeSt target).step ⟨FS.go [] hist, l, g, r⟩ = ⟨FS.acc, l, g, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_go target [] hist l g r
  rw [ite_eq_right hh, δ_go_done_acc target hist h]
  rfl

theorem step_go_long (target : List LSym) (hist : List ℕ) (n : ℕ) (l : List Γ)
    (r : List Γ) :
    (writeSt target).step ⟨FS.go [] hist, l, some (LSym.st n), r⟩
      = (writeSt target).move (FS.rb hist) l (some (LSym.st n)) r Dir.left := by
  rw [SeqTM.step_def]
  have hh := halted_go target [] hist l (some (LSym.st n)) r
  rw [ite_eq_right hh, δ_go_done_long target hist n]

theorem step_rb_cons (target : List LSym) (n : ℕ) (ns : List ℕ) (l : List Γ) (g : Γ)
    (r : List Γ) :
    (writeSt target).step ⟨FS.rb (n :: ns), l, g, r⟩
      = (writeSt target).move (FS.rb ns) l (someSt n) r Dir.left := by
  rw [SeqTM.step_def]
  have hh := halted_rb target (n :: ns) l g r
  rw [ite_eq_right hh, δ_rb_cons target n ns g]

theorem step_rb_nil (target : List LSym) (l : List Γ) (g : Γ) (r : List Γ) :
    (writeSt target).step ⟨FS.rb [], l, g, r⟩ = ⟨FS.rej, l, g, r⟩ := by
  rw [SeqTM.step_def]
  have hh := halted_rb target [] l g r
  rw [ite_eq_right hh, δ_rb_nil target g]
  rfl

theorem step_acc (target : List LSym) (l : List Γ) (g : Γ) (r : List Γ) :
    (writeSt target).step ⟨FS.acc, l, g, r⟩ = ⟨FS.acc, l, g, r⟩ :=
  (writeSt target).step_of_halted (by show FS.acc = FS.acc ∨ FS.acc = FS.rej; simp)

/-! ## 5. 右扫 `pre` -/

theorem scan_run (target : List LSym) :
    ∀ (pre : List LSym), (∀ s ∈ pre, s ≠ LSym.markS) →
      ∀ (a : LSym), a ≠ LSym.markS → ∀ (l : List Γ) (T : List Γ),
      (writeSt target).run (pre.length + 1) ⟨FS.scan, l, some a, pre.map some ++ some LSym.markS :: T⟩
        = ⟨FS.scan, (pre.reverse).map some ++ some a :: l, some LSym.markS, T⟩
  | [], _, a, ha, l, T => by
      show (writeSt target).step ⟨FS.scan, l, some a, some LSym.markS :: T⟩ = _
      rw [step_scan_ok target ha]
      rfl
  | a0 :: pre', hpre, a, ha, l, T => by
      have ha0 : a0 ≠ LSym.markS := hpre a0 (by simp)
      have hpre' : ∀ s ∈ pre', s ≠ LSym.markS := fun s hs => hpre s (by simp [hs])
      show (writeSt target).run (pre'.length + 1)
        ((writeSt target).step ⟨FS.scan, l, some a, (a0 :: pre').map some ++ some LSym.markS :: T⟩) = _
      rw [show (writeSt target).step ⟨FS.scan, l, some a, (a0 :: pre').map some ++ some LSym.markS :: T⟩
            = ⟨FS.scan, some a :: l, some a0, pre'.map some ++ some LSym.markS :: T⟩ from by
          rw [step_scan_ok target ha]
          rfl]
      rw [scan_run target pre' hpre' a0 ha0 (some a :: l) T]
      simp [List.reverse_cons]

/-! ## 6. 写入段（`go`）

`go` 段按 `target` 逐格写入并记录原符号；`go_run` 允许目标只是旧区段的前缀
（`t.length ≤ ns.length`），同一引理同时服务「宽度相等」「区段更长」两种情形。 -/

theorem go_run (target : List LSym) :
    ∀ (t t' : List LSym) (hist : List ℕ) (ns : List ℕ), t.length ≤ ns.length →
      ∀ (l : List Γ) (R : List Γ),
      (writeSt target).run t.length
          (atG (FS.go (t ++ t') hist) l ((ns.map LSym.st).map some ++ R))
        = atG (FS.go t' ((ns.take t.length).reverse ++ hist))
            ((t.reverse).map some ++ l)
            (((ns.drop t.length).map LSym.st).map some ++ R)
  | [], t', hist, ns, h, l, R => by
      show (writeSt target).run 0
        (atG (FS.go ([] ++ t') hist) l ((ns.map LSym.st).map some ++ R)) = _
      rfl
  | b :: bs, t', hist, ns, h, l, R => by
      cases ns with
      | nil => simp at h
      | cons n0 ns' =>
        have hlen : bs.length ≤ ns'.length := by simpa using h
        show (writeSt target).run (bs.length + 1)
          (atG (FS.go ((b :: bs) ++ t') hist) l (((n0 :: ns').map LSym.st).map some ++ R)) = _
        rw [show (writeSt target).run (bs.length + 1)
              (atG (FS.go ((b :: bs) ++ t') hist) l (((n0 :: ns').map LSym.st).map some ++ R))
            = (writeSt target).run bs.length
              ((writeSt target).step
                (atG (FS.go (b :: (bs ++ t')) hist) l
                  (someSt n0 :: (ns'.map LSym.st).map some ++ R))) from rfl]
        rw [show (writeSt target).step
              (atG (FS.go (b :: (bs ++ t')) hist) l (someSt n0 :: (ns'.map LSym.st).map some ++ R))
            = atG (FS.go (bs ++ t') (n0 :: hist)) (some b :: l)
                ((ns'.map LSym.st).map some ++ R) from by
          show (writeSt target).step ⟨FS.go (b :: (bs ++ t')) hist, l,
            some (LSym.st n0), (ns'.map LSym.st).map some ++ R⟩
            = atG (FS.go (bs ++ t') (n0 :: hist)) (some b :: l) ((ns'.map LSym.st).map some ++ R)
          exact step_go_write target b (bs ++ t') hist n0 l ((ns'.map LSym.st).map some ++ R)]
        rw [go_run target bs t' (n0 :: hist) ns' hlen (some b :: l) R]
        simp [List.reverse_cons, List.append_assoc]

/-- `go` 段、目标写完即停（`t' = []`）的形态：状态直接就是 `go t`。 -/
theorem go_run0 (target : List LSym) :
    ∀ (t : List LSym) (hist : List ℕ) (ns : List ℕ), t.length ≤ ns.length →
      ∀ (l : List Γ) (R : List Γ),
      (writeSt target).run t.length
          (atG (FS.go t hist) l ((ns.map LSym.st).map some ++ R))
        = atG (FS.go [] ((ns.take t.length).reverse ++ hist))
            ((t.reverse).map some ++ l)
            (((ns.drop t.length).map LSym.st).map some ++ R)
  | [], hist, ns, h, l, R => by
      show (writeSt target).run 0
        (atG (FS.go [] hist) l ((ns.map LSym.st).map some ++ R)) = _
      rfl
  | b :: bs, hist, ns, h, l, R => by
      cases ns with
      | nil => simp at h
      | cons n0 ns' =>
        have hlen : bs.length ≤ ns'.length := by simpa using h
        show (writeSt target).run (bs.length + 1)
          (atG (FS.go (b :: bs) hist) l (((n0 :: ns').map LSym.st).map some ++ R)) = _
        rw [show (writeSt target).run (bs.length + 1)
              (atG (FS.go (b :: bs) hist) l (((n0 :: ns').map LSym.st).map some ++ R))
            = (writeSt target).run bs.length
              ((writeSt target).step
                (atG (FS.go (b :: bs) hist) l
                  (some (LSym.st n0) :: ((ns'.map LSym.st).map some ++ R)))) from rfl]
        rw [show (writeSt target).step
              (atG (FS.go (b :: bs) hist) l
                (some (LSym.st n0) :: ((ns'.map LSym.st).map some ++ R)))
            = atG (FS.go bs (n0 :: hist)) (some b :: l)
                (((ns'.map LSym.st).map some) ++ R) from by
          show (writeSt target).step ⟨FS.go (b :: bs) hist, l,
            some (LSym.st n0), ((ns'.map LSym.st).map some ++ R)⟩
            = atG (FS.go bs (n0 :: hist)) (some b :: l)
                (((ns'.map LSym.st).map some) ++ R)
          exact step_go_write target b bs hist n0 l ((ns'.map LSym.st).map some ++ R)]
        rw [go_run0 target bs (n0 :: hist) ns' hlen (some b :: l) R]
        simp [List.reverse_cons, List.append_assoc]

/-! ## 7. 回滚段（`rb`） -/

theorem rb_run (target : List LSym) :
    ∀ (w : List Γ) (ns : List ℕ), w.length + 1 = ns.length →
      ∀ (l0 : List Γ), l0 ≠ [] → ∀ (g : Γ) (C : List Γ),
      (writeSt target).run ns.length ⟨FS.rb ns, w ++ l0, g, C⟩
        = ⟨FS.rb [], l0.tail, l0.head!, ((ns.reverse).map LSym.st).map some ++ C⟩
  | [], ns, h, l0, hl0, g, C => by
      have h1 : ns.length = 1 := by
        have := h
        simp at this
        omega
      obtain ⟨n0, rfl⟩ : ∃ n0, ns = [n0] := by
        cases ns with
        | nil => simp at h1
        | cons n0 ns' =>
          cases ns' with
          | nil => exact ⟨n0, rfl⟩
          | cons n1 ns'' => simp at h1
      obtain ⟨d, l', rfl⟩ : ∃ d l', l0 = d :: l' := by
        cases l0 with
        | nil => exact absurd rfl hl0
        | cons d l' => exact ⟨d, l', rfl⟩
      show (writeSt target).step ⟨FS.rb [n0], d :: l', g, C⟩ = _
      rw [step_rb_cons]
      rw [move_left_cons]
      simp [someSt]
  | d :: w', ns, h, l0, hl0, g, C => by
      have hpos : 0 < ns.length := by simp at h ⊢; omega
      obtain ⟨n0, ns', rfl⟩ : ∃ n0 ns', ns = n0 :: ns' := by
        cases ns with
        | nil => simp at hpos
        | cons n0 ns' => exact ⟨n0, ns', rfl⟩
      have hw : w'.length + 1 = ns'.length := by
        simp at h ⊢
        omega
      show (writeSt target).run (ns'.length + 1)
        ⟨FS.rb (n0 :: ns'), d :: w' ++ l0, g, C⟩ = _
      rw [show (writeSt target).run (ns'.length + 1)
            ⟨FS.rb (n0 :: ns'), d :: w' ++ l0, g, C⟩
          = (writeSt target).run ns'.length
            ((writeSt target).step ⟨FS.rb (n0 :: ns'), d :: w' ++ l0, g, C⟩) from rfl]
      rw [step_rb_cons]
      rw [show (writeSt target).move (FS.rb ns') (d :: w' ++ l0) (someSt n0) C Dir.left
          = ⟨FS.rb ns', w' ++ l0, d, someSt n0 :: C⟩ from rfl]
      rw [rb_run target w' ns' hw l0 hl0 d (someSt n0 :: C)]
      simp [someSt]

/-! ## 8. 辅助：`st` 区段的编号化 -/

theorem exists_sts {old : List LSym} (h : ∀ s ∈ old, ∃ n : ℕ, s = LSym.st n) :
    ∃ ns : List ℕ, old = ns.map LSym.st := by
  induction old with
  | nil => exact ⟨[], rfl⟩
  | cons s ss ih =>
    obtain ⟨n, rfl⟩ := h s (by simp)
    obtain ⟨ns, rfl⟩ := ih (fun t ht => h t (by simp [ht]))
    exact ⟨n :: ns, rfl⟩

/-- 回滚段入口左侧还剩 `tp.length - 1` 格：这是 `rb_run` 的 `w` 的长度账。 -/
theorem tail_map_rev_length (tp : List LSym) (hne : tp ≠ []) :
    (((tp.reverse).map some).tail).length + 1 = tp.length := by
  have hnon : ((tp.reverse).map some) ≠ [] := by
    cases tp with
    | nil => exact absurd rfl hne
    | cons t ts => simp
  rw [List.length_tail, List.length_map, List.length_reverse]
  have hpos : 0 < tp.length := by
    cases tp with
    | nil => exact absurd rfl hne
    | cons t ts => simp
  omega


/-- 非空写区的左侧符号段：左移一步后 `tail` 穿过拼接。 -/
theorem tail_map_append (tp : List LSym) (hne : tp ≠ []) (L : List Γ) :
    (((tp.reverse).map some) ++ L).tail = (((tp.reverse).map some).tail) ++ L := by
  exact List.tail_append_of_ne_nil (by cases tp with
    | nil => exact absurd rfl hne
    | cons t ts => simp)

/-! ## 9. 成功路径 -/

theorem writeSt_accept (target : List LSym) (l : List LSym) (a : LSym) (pre old rest : List LSym)
    (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hlen : old.length = target.length)
    (hst : ∀ s ∈ old, ∃ n : ℕ, s = LSym.st n)
    (hrest : ∀ n : ℕ, rest.head? ≠ some (LSym.st n)) :
    (writeSt target).run (pre.length + target.length + 3) (entCfg l a pre old rest)
      = outCfg l a pre target rest := by
  rcases exists_sts hst with ⟨ns, rfl⟩
  have hnl : ns.length = target.length := by simpa using hlen
  set L1 : List Γ := (pre.reverse).map some ++ some a :: l.map some with hL1
  set T1 : List Γ := (ns.map LSym.st).map some ++ rest.map some with hT1
  have h1 : (writeSt target).run (pre.length + 1) (entCfg l a pre (ns.map LSym.st) rest)
      = ⟨FS.scan, L1, some LSym.markS, T1⟩ := by
    have h := scan_run target pre hpre a ha (l.map some) T1
    simpa [entCfg, hL1, hT1] using h
  have h2 : (writeSt target).run 1 ⟨FS.scan, L1, some LSym.markS, T1⟩
      = atG (FS.go target []) (some LSym.markS :: L1) T1 := by
    show (writeSt target).step ⟨FS.scan, L1, some LSym.markS, T1⟩ = _
    rw [step_scan_markS]
  have h3 : (writeSt target).run target.length
      (atG (FS.go target []) (some LSym.markS :: L1) T1)
      = atG (FS.go [] (ns.reverse ++ []))
          ((target.reverse).map some ++ some LSym.markS :: L1) (rest.map some) := by
    have h := go_run target target [] [] ns (le_of_eq hnl.symm) (some LSym.markS :: L1)
      (rest.map some)
    rw [show ns.take target.length = ns from List.take_of_length_le (le_of_eq hnl),
        show ns.drop target.length = [] from List.drop_eq_nil_of_le (le_of_eq hnl)] at h
    simpa [hT1, List.append_assoc] using h
  have h4 : (writeSt target).run 1
      (atG (FS.go [] (ns.reverse ++ []))
        ((target.reverse).map some ++ some LSym.markS :: L1) (rest.map some))
      = outCfg l a pre target rest := by
    cases rest with
    | nil =>
      show (writeSt target).step
        (atG (FS.go [] (ns.reverse ++ []))
          ((target.reverse).map some ++ some LSym.markS :: L1) []) = _
      rw [atG_nil, step_go_acc target (ns.reverse ++ []) (g := none) (fun n hn => by cases hn)]
      rfl
    | cons r rs =>
      show (writeSt target).step
        (atG (FS.go [] (ns.reverse ++ []))
          ((target.reverse).map some ++ some LSym.markS :: L1) (some r :: rs.map some)) = _
      rw [atG_cons,
        step_go_acc target (ns.reverse ++ []) (g := some r) (fun n hn => by
          have h := hrest n
          simp only [List.head?_cons] at h
          exact h hn)]
      rfl
  have hA : (writeSt target).run ((pre.length + 1) + 1) (entCfg l a pre (ns.map LSym.st) rest)
      = atG (FS.go target []) (some LSym.markS :: L1) T1 := by
    rw [TM.run_add, h1, h2]
  have hB : (writeSt target).run (target.length + 1)
      (atG (FS.go target []) (some LSym.markS :: L1) T1) = outCfg l a pre target rest := by
    rw [TM.run_add, h3, h4]
  rw [show pre.length + target.length + 3 = ((pre.length + 1) + 1) + (target.length + 1) by omega]
  rw [TM.run_add, hA, hB]

/-! ## 10. 失败路径 A：区段比目标短（撞空白 / 撞非 `st`） -/

/-- 区段非空、比目标短：写 `k` 格后撞坏格，回滚 `k` 格，`rej`。 -/
theorem reject_short_pos (target : List LSym) (l : List LSym) (a : LSym) (pre : List LSym)
    (ns : List ℕ) (rest : List LSym)
    (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hpos : 0 < ns.length) (hlt : ns.length < target.length)
    (hcell : ∀ n : ℕ, afterHd rest ≠ some (LSym.st n)) :
    (writeSt target).run (pre.length + 2 * ns.length + 4)
        (entCfg l a pre (ns.map LSym.st) rest)
      = rejCfg l a pre (shortRight (ns.map LSym.st) rest) := by
  obtain ⟨n0, ns', rfl⟩ : ∃ n0 ns', ns = n0 :: ns' := by
    cases ns with
    | nil => simp at hpos
    | cons n0 ns' => exact ⟨n0, ns', rfl⟩
  obtain ⟨q, qs, hq⟩ : ∃ q qs, target.drop (n0 :: ns').length = q :: qs := by
    cases hd : target.drop (n0 :: ns').length with
    | nil =>
      have h0 : (target.drop (n0 :: ns').length).length = 0 := by rw [hd]; rfl
      rw [List.length_drop] at h0
      omega
    | cons q qs => exact ⟨q, qs, rfl⟩
  have hcat : target = target.take (n0 :: ns').length ++ (q :: qs) := by
    rw [← hq]
    exact (List.take_append_drop (n0 :: ns').length target).symm
  have htake : (target.take (n0 :: ns').length).length = (n0 :: ns').length := by
    rw [List.length_take, Nat.min_eq_left (le_of_lt hlt)]
  set L1 : List Γ := (pre.reverse).map some ++ some a :: l.map some with hL1
  set T1 : List Γ := ((n0 :: ns').map LSym.st).map some ++ rest.map some with hT1
  set L2 : List Γ := ((target.take (n0 :: ns').length).reverse).map some ++
    some LSym.markS :: L1 with hL2
  have h1 : (writeSt target).run (pre.length + 1) (entCfg l a pre ((n0 :: ns').map LSym.st) rest)
      = ⟨FS.scan, L1, some LSym.markS, T1⟩ := by
    have h := scan_run target pre hpre a ha (l.map some) T1
    simpa [entCfg, hL1, hT1] using h
  have h2 : (writeSt target).run 1 ⟨FS.scan, L1, some LSym.markS, T1⟩
      = atG (FS.go (target.take (n0 :: ns').length ++ (q :: qs)) [])
          (some LSym.markS :: L1) T1 := by
    show (writeSt target).step ⟨FS.scan, L1, some LSym.markS, T1⟩ = _
    rw [step_scan_markS]
    rw [← hcat]
  have h3 : (writeSt target).run (target.take (n0 :: ns').length).length
      (atG (FS.go (target.take (n0 :: ns').length ++ (q :: qs)) [])
        (some LSym.markS :: L1) T1)
      = atG (FS.go (q :: qs) ((n0 :: ns').reverse)) L2 (rest.map some) := by
    have h := go_run target (target.take (n0 :: ns').length) (q :: qs) [] (n0 :: ns')
      (le_of_eq htake) (some LSym.markS :: L1) (rest.map some)
    rw [show (n0 :: ns').take (target.take (n0 :: ns').length).length = (n0 :: ns') from
          List.take_of_length_le (le_of_eq htake.symm),
        show (n0 :: ns').drop (target.take (n0 :: ns').length).length = [] from
          List.drop_eq_nil_of_le (le_of_eq htake.symm)] at h
    simpa [hT1, hL2, List.append_assoc] using h
  have h4 : (writeSt target).run 1
      (atG (FS.go (q :: qs) (n0 :: ns').reverse) L2 (rest.map some))
      = ⟨FS.rb (n0 :: ns').reverse, L2.tail, L2.head!,
          afterHd rest :: (rest.map some).tail⟩ := by
    cases rest with
    | nil =>
      show (writeSt target).step (atG (FS.go (q :: qs) (n0 :: ns').reverse) L2 []) = _
      rw [atG_nil, step_go_short' target q qs (n0 :: ns').reverse (g := none)
        (fun n hn => by
          have h := hcell n
          simp only [afterHd] at h
          exact h hn) L2 []]
      rw [show (writeSt target).move (FS.rb (n0 :: ns').reverse) L2 none [] Dir.left
          = ⟨FS.rb (n0 :: ns').reverse, L2.tail, L2.head!, none :: []⟩ from by
        cases L2 <;> rfl]
      rfl
    | cons r rs =>
      show (writeSt target).step
        (atG (FS.go (q :: qs) (n0 :: ns').reverse) L2 (some r :: rs.map some)) = _
      rw [atG_cons, step_go_short' target q qs (n0 :: ns').reverse (g := some r)
        (fun n hn => by
          have h := hcell n
          simp only [afterHd] at h
          exact h hn) L2 (rs.map some)]
      rw [show (writeSt target).move (FS.rb (n0 :: ns').reverse) L2 (some r)
            (rs.map some) Dir.left
          = ⟨FS.rb (n0 :: ns').reverse, L2.tail, L2.head!, some r :: rs.map some⟩ from by
        cases L2 <;> rfl]
      rfl
  have hne : target.take (n0 :: ns').length ≠ [] := by
    intro hnil
    have h0 : (target.take (n0 :: ns').length).length = 0 := by rw [hnil]; rfl
    rw [htake] at h0
    simp at h0
  have hw : ((((target.take (n0 :: ns').length).reverse).map some).tail).length + 1
      = ((n0 :: ns').reverse).length := by
    rw [tail_map_rev_length (target.take (n0 :: ns').length) hne, htake, List.length_reverse]
  have htail : L2.tail
      = ((((target.take (n0 :: ns').length).reverse).map some).tail) ++
          (some LSym.markS :: L1) := by
    rw [hL2]
    exact tail_map_append (target.take (n0 :: ns').length) hne (some LSym.markS :: L1)
  have h5 : (writeSt target).run ((n0 :: ns').reverse).length
      ⟨FS.rb (n0 :: ns').reverse, L2.tail, L2.head!, afterHd rest :: (rest.map some).tail⟩
      = ⟨FS.rb [], L1, some LSym.markS,
          ((((n0 :: ns').reverse).reverse).map LSym.st).map some ++
            (afterHd rest :: (rest.map some).tail)⟩ := by
    rw [htail]
    exact rb_run target ((((target.take (n0 :: ns').length).reverse).map some).tail)
      (n0 :: ns').reverse hw (some LSym.markS :: L1) (by simp) L2.head!
      (afterHd rest :: (rest.map some).tail)
  have h6 : (writeSt target).run 1
      ⟨FS.rb [], L1, some LSym.markS,
        ((((n0 :: ns').reverse).reverse).map LSym.st).map some ++
          (afterHd rest :: (rest.map some).tail)⟩
      = rejCfg l a pre (shortRight ((n0 :: ns').map LSym.st) rest) := by
    show (writeSt target).step
      ⟨FS.rb [], L1, some LSym.markS,
        ((((n0 :: ns').reverse).reverse).map LSym.st).map some ++
          (afterHd rest :: (rest.map some).tail)⟩ = _
    rw [step_rb_nil]
    simp [rejCfg, shortRight, hL1]
  have hA : (writeSt target).run ((pre.length + 1) + 1)
      (entCfg l a pre ((n0 :: ns').map LSym.st) rest)
      = atG (FS.go (target.take (n0 :: ns').length ++ (q :: qs)) [])
          (some LSym.markS :: L1) T1 := by
    rw [TM.run_add, h1, h2]
  have hB : (writeSt target).run ((target.take (n0 :: ns').length).length + 1)
      (atG (FS.go (target.take (n0 :: ns').length ++ (q :: qs)) [])
        (some LSym.markS :: L1) T1)
      = ⟨FS.rb (n0 :: ns').reverse, L2.tail, L2.head!,
          afterHd rest :: (rest.map some).tail⟩ := by
    rw [TM.run_add, h3, h4]
  have hC : (writeSt target).run (((n0 :: ns').reverse).length + 1)
      ⟨FS.rb (n0 :: ns').reverse, L2.tail, L2.head!,
        afterHd rest :: (rest.map some).tail⟩
      = rejCfg l a pre (shortRight ((n0 :: ns').map LSym.st) rest) := by
    rw [TM.run_add, h5, h6]
  rw [show pre.length + 2 * (n0 :: ns').length + 4
      = ((pre.length + 1) + 1)
        + (((target.take (n0 :: ns').length).length + 1) + (((n0 :: ns').reverse).length + 1)) by
    rw [htake, List.length_reverse]; omega]
  rw [TM.run_add (writeSt target) ((pre.length + 1) + 1)
    (((target.take (n0 :: ns').length).length + 1) + (((n0 :: ns').reverse).length + 1))]
  rw [hA, TM.run_add (writeSt target) ((target.take (n0 :: ns').length).length + 1)
    (((n0 :: ns').reverse).length + 1), hB, hC]

/-- 区段为空且比目标短：坏格就在 `markS` 右邻。 -/
theorem reject_short_nil (target : List LSym) (l : List LSym) (a : LSym) (pre : List LSym)
    (rest : List LSym) (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hlt : 0 < target.length) (hcell : ∀ n : ℕ, afterHd rest ≠ some (LSym.st n)) :
    (writeSt target).run (pre.length + 4) (entCfg l a pre [] rest)
      = rejCfg l a pre (shortRight [] rest) := by
  obtain ⟨q, qs, hq⟩ : ∃ q qs, target = q :: qs := by
    cases target with
    | nil => simp at hlt
    | cons q qs => exact ⟨q, qs, rfl⟩
  set L1 : List Γ := (pre.reverse).map some ++ some a :: l.map some with hL1
  have h1 : (writeSt target).run (pre.length + 1) (entCfg l a pre [] rest)
      = ⟨FS.scan, L1, some LSym.markS, rest.map some⟩ := by
    have h := scan_run target pre hpre a ha (l.map some) (rest.map some)
    simpa [entCfg, hL1] using h
  have h2 : (writeSt target).run 1 ⟨FS.scan, L1, some LSym.markS, rest.map some⟩
      = atG (FS.go (q :: qs) ([] : List ℕ).reverse) (some LSym.markS :: L1)
          (rest.map some) := by
    show (writeSt target).step ⟨FS.scan, L1, some LSym.markS, rest.map some⟩ = _
    rw [step_scan_markS, hq]
    rfl
  have h3 : (writeSt target).run 1
      (atG (FS.go (q :: qs) ([] : List ℕ).reverse) (some LSym.markS :: L1) (rest.map some))
      = ⟨FS.rb [], L1, some LSym.markS, afterHd rest :: (rest.map some).tail⟩ := by
    cases rest with
    | nil =>
      show (writeSt target).step
        (atG (FS.go (q :: qs) ([] : List ℕ).reverse) (some LSym.markS :: L1) []) = _
      rw [atG_nil, step_go_short' target q qs ([] : List ℕ).reverse (g := none)
        (fun n hn => by
          have h := hcell n
          simp only [afterHd] at h
          exact h hn) (some LSym.markS :: L1) []]
      rw [show (writeSt target).move (FS.rb ([] : List ℕ).reverse)
            (some LSym.markS :: L1) none [] Dir.left
          = ⟨FS.rb [], L1, some LSym.markS, none :: []⟩ from rfl]
      rfl
    | cons r rs =>
      show (writeSt target).step
        (atG (FS.go (q :: qs) ([] : List ℕ).reverse) (some LSym.markS :: L1)
          (some r :: rs.map some)) = _
      rw [atG_cons, step_go_short' target q qs ([] : List ℕ).reverse (g := some r)
        (fun n hn => by
          have h := hcell n
          simp only [afterHd] at h
          exact h hn) (some LSym.markS :: L1) (rs.map some)]
      rw [show (writeSt target).move (FS.rb ([] : List ℕ).reverse)
            (some LSym.markS :: L1) (some r) (rs.map some) Dir.left
          = ⟨FS.rb [], L1, some LSym.markS, some r :: rs.map some⟩ from rfl]
      rfl
  have h4 : (writeSt target).run 1
      ⟨FS.rb [], L1, some LSym.markS, afterHd rest :: (rest.map some).tail⟩
      = rejCfg l a pre (shortRight [] rest) := by
    show (writeSt target).step ⟨FS.rb [], L1, some LSym.markS, _⟩ = _
    rw [step_rb_nil]
    simp [rejCfg, shortRight, hL1]
  have hA : (writeSt target).run ((pre.length + 1) + 1) (entCfg l a pre [] rest)
      = atG (FS.go (q :: qs) ([] : List ℕ).reverse) (some LSym.markS :: L1) (rest.map some) := by
    rw [TM.run_add, h1, h2]
  rw [show pre.length + 4 = ((pre.length + 1) + 1) + (1 + 1) by omega]
  rw [TM.run_add (writeSt target) ((pre.length + 1) + 1) (1 + 1), hA,
    TM.run_add (writeSt target) 1 1, h3, h4]

/-- **失败路径 A 总定理**：区段比目标短（含撞空白）⇒ 回滚后 `rej`，带子复原。 -/
theorem writeSt_reject_short (target : List LSym) (l : List LSym) (a : LSym) (pre : List LSym)
    (ns : List ℕ) (rest : List LSym)
    (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hlt : ns.length < target.length)
    (hcell : ∀ n : ℕ, afterHd rest ≠ some (LSym.st n)) :
    (writeSt target).run (pre.length + 2 * ns.length + 4)
        (entCfg l a pre (ns.map LSym.st) rest)
      = rejCfg l a pre (shortRight (ns.map LSym.st) rest) := by
  cases ns with
  | nil => exact reject_short_nil target l a pre rest hpre ha hlt hcell
  | cons n0 ns' =>
    exact reject_short_pos target l a pre (n0 :: ns') rest hpre ha (by simp) hlt hcell

/-! ## 11. 失败路径 B：区段比目标长（写到 `st` 记号上） -/

theorem reject_long_pos (target : List LSym) (l : List LSym) (a : LSym) (pre : List LSym)
    (ns : List ℕ) (rest : List LSym)
    (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hgt : target.length < ns.length) (htpos : 0 < target.length) :
    (writeSt target).run (pre.length + 2 * target.length + 4)
        (entCfg l a pre (ns.map LSym.st) rest)
      = rejCfg l a pre (longRight (ns.map LSym.st) rest) := by
  have hne : target ≠ [] := by
    intro h; rw [h] at htpos; simp at htpos
  obtain ⟨m, ms, hdrop⟩ : ∃ m ms, ns.drop target.length = m :: ms := by
    cases hd : ns.drop target.length with
    | nil =>
      have h0 : (ns.drop target.length).length = 0 := by rw [hd]; rfl
      rw [List.length_drop] at h0
      omega
    | cons m ms => exact ⟨m, ms, rfl⟩
  have hsplit : ns = ns.take target.length ++ (m :: ms) :=
    (List.take_append_drop target.length ns).symm.trans (by rw [hdrop])
  set L1 : List Γ := (pre.reverse).map some ++ some a :: l.map some with hL1
  set L2 : List Γ := (target.reverse).map some ++ some LSym.markS :: L1 with hL2
  have h1 : (writeSt target).run (pre.length + 1) (entCfg l a pre (ns.map LSym.st) rest)
      = ⟨FS.scan, L1, some LSym.markS, (ns.map LSym.st).map some ++ rest.map some⟩ := by
    have h := scan_run target pre hpre a ha (l.map some)
      ((ns.map LSym.st).map some ++ rest.map some)
    simpa [entCfg, hL1] using h
  have h2 : (writeSt target).run 1
      ⟨FS.scan, L1, some LSym.markS, (ns.map LSym.st).map some ++ rest.map some⟩
      = atG (FS.go target []) (some LSym.markS :: L1)
          ((ns.map LSym.st).map some ++ rest.map some) := by
    show (writeSt target).step
      ⟨FS.scan, L1, some LSym.markS, (ns.map LSym.st).map some ++ rest.map some⟩ = _
    rw [step_scan_markS]
  have h3 : (writeSt target).run target.length
      (atG (FS.go target []) (some LSym.markS :: L1)
        ((ns.map LSym.st).map some ++ rest.map some))
      = atG (FS.go [] ((ns.take target.length).reverse)) L2
          (((ns.drop target.length).map LSym.st).map some ++ rest.map some) := by
    have hgo := go_run0 target target [] ns (le_of_lt hgt) (some LSym.markS :: L1) (rest.map some)
    simpa only [List.append_nil] using hgo
  have h3r : (ns.drop target.length).map LSym.st = (m :: ms).map LSym.st := by rw [hdrop]
  have h4 : (writeSt target).run 1
      (atG (FS.go [] ((ns.take target.length).reverse)) L2
        (((ns.drop target.length).map LSym.st).map some ++ rest.map some))
      = ⟨FS.rb ((ns.take target.length).reverse), L2.tail, L2.head!,
          some (LSym.st m) :: ((ms.map LSym.st).map some ++ rest.map some)⟩ := by
    conv_lhs => rw [h3r]
    show (writeSt target).step
      ⟨FS.go [] ((ns.take target.length).reverse), L2, some (LSym.st m),
        ((ms.map LSym.st).map some ++ rest.map some)⟩ = _
    rw [step_go_long]
    rw [show (writeSt target).move (FS.rb ((ns.take target.length).reverse)) L2
          (some (LSym.st m)) ((ms.map LSym.st).map some ++ rest.map some) Dir.left
        = ⟨FS.rb ((ns.take target.length).reverse), L2.tail, L2.head!,
            some (LSym.st m) :: ((ms.map LSym.st).map some ++ rest.map some)⟩ from by
      cases L2 <;> rfl]
  have hw : (((target.reverse).map some).tail).length + 1
      = ((ns.take target.length).reverse).length := by
    rw [tail_map_rev_length target hne, List.length_reverse, List.length_take,
      Nat.min_eq_left (le_of_lt hgt)]
  have htail : L2.tail = (((target.reverse).map some).tail) ++ (some LSym.markS :: L1) := by
    rw [hL2]
    exact tail_map_append target hne (some LSym.markS :: L1)
  have h5 : (writeSt target).run ((ns.take target.length).reverse).length
      ⟨FS.rb ((ns.take target.length).reverse), L2.tail, L2.head!,
        some (LSym.st m) :: ((ms.map LSym.st).map some ++ rest.map some)⟩
      = ⟨FS.rb [], L1, some LSym.markS,
          (((ns.take target.length).reverse).reverse).map LSym.st |> List.map some |> fun x =>
            x ++ (some (LSym.st m) :: ((ms.map LSym.st).map some ++ rest.map some))⟩ := by
    rw [htail]
    exact rb_run target (((target.reverse).map some).tail) ((ns.take target.length).reverse) hw
      (some LSym.markS :: L1) (by simp) L2.head!
      (some (LSym.st m) :: ((ms.map LSym.st).map some ++ rest.map some))
  have h6 : (writeSt target).run 1
      ⟨FS.rb [], L1, some LSym.markS,
        (((ns.take target.length).reverse).reverse).map LSym.st |> List.map some |> fun x =>
          x ++ (some (LSym.st m) :: ((ms.map LSym.st).map some ++ rest.map some))⟩
      = rejCfg l a pre (longRight (ns.map LSym.st) rest) := by
    have hR5 : ((((ns.take target.length).reverse).reverse).map LSym.st |> List.map some |>
          fun x => x ++ (some (LSym.st m) :: ((ms.map LSym.st).map some ++ rest.map some)))
        = (ns.map LSym.st).map some ++ rest.map some := by
      simp only [List.reverse_reverse]
      conv_rhs => rw [hsplit]
      simp [List.map_append, List.append_assoc]
    show (writeSt target).step ⟨FS.rb [], L1, some LSym.markS, _⟩ = _
    rw [step_rb_nil, hR5]
    rfl
  have hA : (writeSt target).run ((pre.length + 1) + 1) (entCfg l a pre (ns.map LSym.st) rest)
      = atG (FS.go target []) (some LSym.markS :: L1)
          ((ns.map LSym.st).map some ++ rest.map some) := by
    rw [TM.run_add (writeSt target) (pre.length + 1) 1, h1, h2]
  have hB : (writeSt target).run (target.length + 1)
      (atG (FS.go target []) (some LSym.markS :: L1)
        ((ns.map LSym.st).map some ++ rest.map some))
      = ⟨FS.rb ((ns.take target.length).reverse), L2.tail, L2.head!,
          some (LSym.st m) :: ((ms.map LSym.st).map some ++ rest.map some)⟩ := by
    rw [TM.run_add (writeSt target) target.length 1, h3, h4]
  have hC : (writeSt target).run (((ns.take target.length).reverse).length + 1)
      ⟨FS.rb ((ns.take target.length).reverse), L2.tail, L2.head!,
        some (LSym.st m) :: ((ms.map LSym.st).map some ++ rest.map some)⟩
      = rejCfg l a pre (longRight (ns.map LSym.st) rest) := by
    rw [TM.run_add (writeSt target) ((ns.take target.length).reverse).length 1, h5, h6]
  rw [show pre.length + 2 * target.length + 4
      = ((pre.length + 1) + 1) + ((target.length + 1) + (((ns.take target.length).reverse).length + 1)) by
    rw [List.length_reverse, List.length_take, Nat.min_eq_left (le_of_lt hgt)]; omega]
  rw [TM.run_add (writeSt target) ((pre.length + 1) + 1)
      ((target.length + 1) + (((ns.take target.length).reverse).length + 1)), hA]
  rw [TM.run_add (writeSt target) (target.length + 1)
      (((ns.take target.length).reverse).length + 1), hB, hC]

/-- 目标为空、区段非空：读到的第一格就是 `st` 记号 ⇒ 立刻回滚 `rej`。 -/
theorem reject_long_zero (l : List LSym) (a : LSym) (pre : List LSym) (ns : List ℕ)
    (rest : List LSym) (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hpos : 0 < ns.length) :
    (writeSt []).run (pre.length + 4) (entCfg l a pre (ns.map LSym.st) rest)
      = rejCfg l a pre (longRight (ns.map LSym.st) rest) := by
  obtain ⟨n0, ns', rfl⟩ : ∃ n0 ns', ns = n0 :: ns' := by
    cases ns with
    | nil => simp at hpos
    | cons n0 ns' => exact ⟨n0, ns', rfl⟩
  set L1 : List Γ := (pre.reverse).map some ++ some a :: l.map some with hL1
  have h1 : (writeSt []).run (pre.length + 1)
      (entCfg l a pre ((n0 :: ns').map LSym.st) rest)
      = ⟨FS.scan, L1, some LSym.markS,
          ((n0 :: ns').map LSym.st).map some ++ rest.map some⟩ := by
    have h := scan_run [] pre hpre a ha (l.map some)
      (((n0 :: ns').map LSym.st).map some ++ rest.map some)
    simpa [entCfg, hL1] using h
  have h2 : (writeSt []).run 1
      ⟨FS.scan, L1, some LSym.markS, ((n0 :: ns').map LSym.st).map some ++ rest.map some⟩
      = atG (FS.go [] []) (some LSym.markS :: L1)
          ((some (LSym.st n0)) :: ((ns'.map LSym.st).map some ++ rest.map some)) := by
    show (writeSt []).step
      ⟨FS.scan, L1, some LSym.markS,
        ((n0 :: ns').map LSym.st).map some ++ rest.map some⟩ = _
    rw [step_scan_markS]
    rw [show ((some (LSym.st n0)) :: ((ns'.map LSym.st).map some ++ rest.map some))
          = ((n0 :: ns').map LSym.st).map some ++ rest.map some from rfl]
  have h3 : (writeSt []).run 1
      (atG (FS.go [] []) (some LSym.markS :: L1)
        ((some (LSym.st n0)) :: ((ns'.map LSym.st).map some ++ rest.map some)))
      = ⟨FS.rb [], L1, some LSym.markS,
          some (LSym.st n0) :: ((ns'.map LSym.st).map some ++ rest.map some)⟩ := by
    show (writeSt []).step
      ⟨FS.go [] [], some LSym.markS :: L1, some (LSym.st n0),
        ((ns'.map LSym.st).map some ++ rest.map some)⟩ = _
    rw [step_go_long]
    rw [show (writeSt []).move (FS.rb []) (some LSym.markS :: L1) (some (LSym.st n0))
          ((ns'.map LSym.st).map some ++ rest.map some) Dir.left
        = ⟨FS.rb [], L1, some LSym.markS,
            some (LSym.st n0) :: ((ns'.map LSym.st).map some ++ rest.map some)⟩ from rfl]
  have h4 : (writeSt []).run 1
      ⟨FS.rb [], L1, some LSym.markS,
        some (LSym.st n0) :: ((ns'.map LSym.st).map some ++ rest.map some)⟩
      = rejCfg l a pre (longRight ((n0 :: ns').map LSym.st) rest) := by
    show (writeSt []).step ⟨FS.rb [], L1, some LSym.markS, _⟩ = _
    rw [step_rb_nil]
    simp only [rejCfg, longRight, hL1]
    rfl
  have hA : (writeSt []).run ((pre.length + 1) + 1)
      (entCfg l a pre ((n0 :: ns').map LSym.st) rest)
      = atG (FS.go [] []) (some LSym.markS :: L1)
          ((some (LSym.st n0)) :: ((ns'.map LSym.st).map some ++ rest.map some)) := by
    rw [TM.run_add (writeSt []) (pre.length + 1) 1, h1, h2]
  rw [show pre.length + 4 = ((pre.length + 1) + 1) + (1 + 1) by omega]
  rw [TM.run_add (writeSt []) ((pre.length + 1) + 1) (1 + 1), hA,
    TM.run_add (writeSt []) 1 1, h3, h4]

/-- **失败路径 B 总定理**：区段比目标长 ⇒ 回滚后 `rej`，带子复原。 -/
theorem writeSt_reject_long (target : List LSym) (l : List LSym) (a : LSym) (pre : List LSym)
    (ns : List ℕ) (rest : List LSym)
    (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hgt : target.length < ns.length) :
    (writeSt target).run (pre.length + 2 * target.length + 4)
        (entCfg l a pre (ns.map LSym.st) rest)
      = rejCfg l a pre (longRight (ns.map LSym.st) rest) := by
  cases target with
  | nil =>
    have hpos : 0 < ns.length := by simpa using hgt
    exact reject_long_zero l a pre ns rest hpre ha hpos
  | cons t0 ts =>
    have htpos : 0 < (t0 :: ts).length := by simp
    exact reject_long_pos (t0 :: ts) l a pre ns rest hpre ha hgt htpos

/-! ## 12. 带子视图、合并的失败定理、`cells`、步数与 `WF` -/

/-- 入口带子（从左到右）。 -/
theorem tapeList_ent (l : List LSym) (a : LSym) (pre old rest : List LSym) :
    tapeList (entCfg l a pre old rest)
      = (l.map some).reverse ++ some a ::
          ((pre.map some) ++ some LSym.markS :: (old.map some ++ rest.map some)) := by
  simp [tapeList, entCfg]

/-- 回滚出口带子（从左到右）：与入口只差 `markS` 右侧那一段。 -/
theorem tapeList_rej (l : List LSym) (a : LSym) (pre : List LSym) (rgt : List Γ) :
    tapeList (rejCfg l a pre rgt)
      = (l.map some).reverse ++ some a ::
          ((pre.map some) ++ some LSym.markS :: rgt) := by
  simp [tapeList, rejCfg, List.reverse_append, List.map_reverse, List.append_assoc]

/-- **失败总定理**：区段宽度与 `target` 不符（或撞空白）⇒ `rej`，带子逐字复原。 -/
theorem writeSt_reject (target : List LSym) (l : List LSym) (a : LSym) (pre : List LSym)
    (ns : List ℕ) (rest : List LSym)
    (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hne : ns.length ≠ target.length)
    (hcell : ∀ n : ℕ, afterHd rest ≠ some (LSym.st n)) :
    ∃ t : ℕ, t ≤ 2 * pre.length + 2 * target.length + 4 ∧
      ((writeSt target).run t (entCfg l a pre (ns.map LSym.st) rest)).state = FS.rej ∧
      (tapeList ((writeSt target).run t (entCfg l a pre (ns.map LSym.st) rest))
          = tapeList (entCfg l a pre (ns.map LSym.st) rest) ∨
       tapeList ((writeSt target).run t (entCfg l a pre (ns.map LSym.st) rest))
          = tapeList (entCfg l a pre (ns.map LSym.st) rest) ++ [none]) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨pre.length + 2 * ns.length + 4, by omega, ?_, ?_⟩
    · rw [writeSt_reject_short target l a pre ns rest hpre ha hlt hcell]
      rfl
    · rw [writeSt_reject_short target l a pre ns rest hpre ha hlt hcell,
        tapeList_rej, tapeList_ent]
      cases rest with
      | nil => right; simp [shortRight, afterHd]
      | cons r rs => left; simp [shortRight, afterHd]
  · refine ⟨pre.length + 2 * target.length + 4, by omega, ?_, ?_⟩
    · rw [writeSt_reject_long target l a pre ns rest hpre ha hgt]
      rfl
    · rw [writeSt_reject_long target l a pre ns rest hpre ha hgt, tapeList_rej, tapeList_ent]
      left
      simp [longRight]

/-- 特殊情形：区段比目标短、右邻就是空白（`rest = []`）。 -/
theorem writeSt_reject_blank (target : List LSym) (l : List LSym) (a : LSym) (pre : List LSym)
    (ns : List ℕ) (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hlt : ns.length < target.length) :
    (writeSt target).run (pre.length + 2 * ns.length + 4) (entCfg l a pre (ns.map LSym.st) [])
      = rejCfg l a pre (shortRight (ns.map LSym.st) []) :=
  writeSt_reject_short target l a pre ns [] hpre ha hlt (by
    intro n h
    simp [afterHd] at h)

/-- **定宽：不挪格、不开新格**（步数取成功路径）。右侧带尾非空时 `cells` 严格不变；
`rest = []` 时机器会在末尾读一格空白，`cells` 记 `+1`（物理带不变）。 -/
theorem writeSt_cells_eq (target : List LSym) (l : List LSym) (a : LSym) (pre old rest : List LSym)
    (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hlen : old.length = target.length)
    (hst : ∀ s ∈ old, ∃ n : ℕ, s = LSym.st n)
    (hrest : ∀ n : ℕ, rest.head? ≠ some (LSym.st n)) :
    SeqTM.cells ((writeSt target).run (pre.length + target.length + 3)
        (entCfg l a pre old rest))
        ≤ SeqTM.cells (entCfg l a pre old rest) + 1 := by
  rw [writeSt_accept target l a pre old rest hpre ha hlen hst hrest]
  cases rest with
  | nil =>
    simp [SeqTM.cells, outCfg, entCfg, atG]
    omega
  | cons r rs =>
    have hc : outCfg l a pre target (r :: rs)
        = ⟨FS.acc, (target.reverse).map some ++ some LSym.markS ::
            ((pre.reverse).map some ++ some a :: l.map some), some r, rs.map some⟩ := rfl
    rw [hc]
    simp only [SeqTM.cells, entCfg, List.length_map, List.length_append,
      List.length_cons, List.length_reverse]
    omega

/-- 带尾非空时 `cells` **严格不变**（读头始终落在实格里）。 -/
theorem writeSt_cells_eq_of_ne (target : List LSym) (l : List LSym) (a : LSym) (pre old rest : List LSym)
    (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hlen : old.length = target.length)
    (hst : ∀ s ∈ old, ∃ n : ℕ, s = LSym.st n)
    (hrest : ∀ n : ℕ, rest.head? ≠ some (LSym.st n)) (hne : rest ≠ []) :
    SeqTM.cells ((writeSt target).run (pre.length + target.length + 3)
        (entCfg l a pre old rest))
      = SeqTM.cells (entCfg l a pre old rest) := by
  rw [writeSt_accept target l a pre old rest hpre ha hlen hst hrest]
  cases rest with
  | nil => exact absurd rfl hne
  | cons r rs =>
    have hc : outCfg l a pre target (r :: rs)
        = ⟨FS.acc, (target.reverse).map some ++ some LSym.markS ::
            ((pre.reverse).map some ++ some a :: l.map some), some r, rs.map some⟩ := rfl
    rw [hc]
    simp only [SeqTM.cells, entCfg, List.length_map, List.length_append,
      List.length_cons, List.length_reverse]
    omega

/-- **步数上界**：扫到 `markS` 的 `pre.length + 1` 步 + 写入 + 收尾。 -/
theorem writeSt_steps_le (target : List LSym) (l : List LSym) (a : LSym) (pre old rest : List LSym)
    (hpre : ∀ s ∈ pre, s ≠ LSym.markS) (ha : a ≠ LSym.markS)
    (hlen : old.length = target.length)
    (hst : ∀ s ∈ old, ∃ n : ℕ, s = LSym.st n)
    (hrest : ∀ n : ℕ, rest.head? ≠ some (LSym.st n)) :
    ∃ t : ℕ, t ≤ pre.length + target.length + 3 ∧
      ((writeSt target).run t (entCfg l a pre old rest)).state = FS.acc ∧
      tapeList ((writeSt target).run t (entCfg l a pre old rest))
        = tapeList (outCfg l a pre target rest) := by
  refine ⟨pre.length + target.length + 3, le_refl _, ?_, ?_⟩
  · rw [writeSt_accept target l a pre old rest hpre ha hlen hst hrest]
    cases rest <;> rfl
  · rw [writeSt_accept target l a pre old rest hpre ha hlen hst hrest]

/-- 停机态都是 `stay` 自环 ⇒ 可作 `seqTM` 的任意一台。 -/
theorem writeSt_wf (target : List LSym) : SeqTM.WF (writeSt target) := by
  intro q g h
  cases q with
  | scan => exact absurd h (by simp [writeSt])
  | go t hist => exact absurd h (by simp [writeSt])
  | rb hist => exact absurd h (by simp [writeSt])
  | acc => rfl
  | rej => rfl

/-! ## 13. `decide` 小测 -/

/-- 空目标、空区段：1 步扫到 `markS`、1 步进区段、1 步收尾 = 3 步 accept。 -/
example : (writeSt []).run 3 (entCfg [] (LSym.data 1) [] [] [])
    = outCfg [] (LSym.data 1) [] [] [] := by decide

/-- 区段比目标长：`rej`。 -/
example : ((writeSt [LSym.data 1]).run 6
    (entCfg [] (LSym.data 1) [] [LSym.st 3, LSym.st 4] [])).state = FS.rej := by decide

/-- 成功重写：`st 3` 被改写成 `data 1`。 -/
example : (writeSt [LSym.data 1]).run 4
    (entCfg [] (LSym.data 0) [] [LSym.st 3] []) 
    = outCfg [] (LSym.data 0) [] [LSym.data 1] [] := by decide


end WriteStateTM
end PvsNP
