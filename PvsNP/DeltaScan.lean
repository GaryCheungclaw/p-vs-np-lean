/-
# M4b · 「比较-回退」寻址（第一层）

`StepSimulator.lean`（`4e762d8`）钉死了「状态数与输入无关」的常数 `Kstep = 42`，
留下三条缺口：①δ 表两层寻址 · ②`left` 逆序导致左右移不对称 · ③计数器必须上带。
本文件只做 **缺口 ① 的第一层**：一台**状态数固定（`Fin 8`）、无参数**的机器，
在带上把**两个定长块（各长 `w`）**逐位比较，把「相等/不等」写到**指定格**，
步数是**具体常数 × w**（不是 `∃ C`）。另给回退机 `backTM` 与「比较两次」的第一层循环。

**带格式（写死）**：`Γ = Fin 3`：`0` 空白 · `1` 位假 · `2` 位真。两块**交错**摆在带上
`a₀b₀a₁b₁…`（`stream (a.zip b)`），段尾一个空白 `0`，读头从左端起。
⚠️ 字母表**必须** 3 个符号：若 `Γ = Fin 2`，空白与位假撞码，固定状态数的机器无法判尾
（判尾只能计数，计数进状态就得随 `w` 长状态数）。`Fin 3` 是这把锁的最小字母表。

**本文件做成的**：① `cmpTM : TM (Fin 8) Γ`（`#check @cmpTM` 无 `k`/`w`）；
② `cmp_run`：`2w + 2` 步，`a = 2, b = 2` 的具体常数；③ `cmpTM_correct`：
判定 ⇔ `bitsToNat` 相等；④ `backTM_run`：退回第 0 格 `= 位置 + 2 ≤ 2w + 2`；
⑤ `loop2_run`：**恰好两次**整块比较（`4w + 3` 步），第一块不等**不中止**。

**诚实边界（这一层不是通用循环）**：次数写死 2，不是 `N`；真循环要计数器上带（缺口 ③）。
「不等就继续」是向前继续，不是退回块首再按 `w` 前进——后者要按 `w` 导航，而左移越过
端点留一格已写空白（`backTM_run` 的 `[0]`）、右移越过端点长新格，这是缺口 ② 的不对称；
本层只在相邻布局上绕开它。δ 仍是闭项表，不是「读表再查表」（缺口 ① 第二层）。

零 `sorry` / 零 `admit` / 零新增 `axiom`；只新建本文件。
-/
import PvsNP.TuringMachine
import PvsNP.RouteWilliams
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace DeltaScan

/-! ## §0 字母表、交错布局、格局构造 -/

/-- 带字母表：`0` 空白，`1` 位假，`2` 位真。 -/
abbrev Γ : Type := Fin 3

/-- 位 → 带符号。 -/
def encB (b : Bool) : Γ := if b then 2 else 1

@[simp] theorem encB_false : encB false = 1 := rfl
@[simp] theorem encB_true : encB true = 2 := rfl

/-- 把一对块（按位配对）交错铺成带串。 -/
def stream (ps : List (Bool × Bool)) : List Γ := ps.flatMap fun p => [encB p.1, encB p.2]

@[simp] theorem stream_cons (p : Bool × Bool) (ps : List (Bool × Bool)) :
    stream (p :: ps) = encB p.1 :: encB p.2 :: stream ps := by obtain ⟨x, y⟩ := p; rfl

/-- 交错串没有空白。 -/
theorem stream_ne_zero (ps : List (Bool × Bool)) : ∀ c ∈ stream ps, c ≠ 0 := by
  intro c hc
  simp only [stream, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨⟨x, y⟩, _, hc⟩ := hc
  cases x <;> cases y <;> simp [encB] at hc ⊢ <;>
    (intro h; subst h; exact absurd hc (by decide))

/-- 交错串长度：每对 2 格。 -/
theorem stream_length (ps : List (Bool × Bool)) : (stream ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => obtain ⟨x, y⟩ := p; simp [stream_cons, ih]; omega

/-- 全部配对是否逐位相等（判定的 `Bool`）。 -/
def good (ps : List (Bool × Bool)) : Bool := ps.all fun p => p.1 == p.2

theorem good_ff (ps) : good ((false, false) :: ps) = good ps := by simp [good]
theorem good_tt (ps) : good ((true, true) :: ps) = good ps := by simp [good]
theorem good_ft (ps) : good ((false, true) :: ps) = false := by simp [good]
theorem good_tf (ps) : good ((true, false) :: ps) = false := by simp [good]

/-- 从读头起的一段带子构造格局（空段 = 读头在空白上）。 -/
def cfgOf {Q : Type} (q : Q) (l : List Γ) (s : List Γ) : Cfg Q Γ :=
  match s with
  | [] => ⟨q, l, 0, []⟩
  | a :: r => ⟨q, l, a, r⟩

@[simp] theorem cfgOf_cons {Q : Type} (q : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    cfgOf q l (a :: r) = ⟨q, l, a, r⟩ := rfl

@[simp] theorem cfgOf_nil {Q : Type} (q : Q) (l : List Γ) :
    cfgOf q l ([] : List Γ) = ⟨q, l, 0, []⟩ := rfl

/-! ## §1 比较机：8 个状态，无参数

`0` 等一对首位 · `1`/`2` 等次位（记住首位=假/真）· `3` 冲到底（已不等）· `4` 接受 ·
`5` 拒绝 · `6`/`7` 刚写「相等/不等」的守候态（守空=收，见符号=接着比下一段）。
遇空白时在**当前格**写判定并右移一格；守候态再看一格：空白则同码写一次后停机。 -/
def cmpTM : TM (Fin 8) Γ where
  start := 0
  accept := 4
  reject := 5
  blank := 0
  inp := fun b => encB b
  δ := fun q a =>
    match q.val, a.val with
    | 0, 0 => (6, 2, .right)
    | 0, 1 => (1, 1, .right)
    | 0, 2 => (2, 2, .right)
    | 1, 1 => (0, 1, .right)
    | 1, 2 => (3, 2, .right)
    | 1, 0 => (3, 0, .right)
    | 2, 2 => (0, 2, .right)
    | 2, 1 => (3, 1, .right)
    | 2, 0 => (3, 0, .right)
    | 3, 0 => (7, 1, .right)
    | 3, 1 => (3, 1, .right)
    | 3, 2 => (3, 2, .right)
    | 6, 0 => (4, 2, .stay)
    | 6, 1 => (1, 1, .right)
    | 6, 2 => (2, 2, .right)
    | 7, 0 => (5, 1, .stay)
    | 7, 1 => (1, 1, .right)
    | 7, 2 => (2, 2, .right)
    | _, _ => (q, a, .stay)

/-! ## §2 单步表（16 条闭项） -/

theorem st0_0 (l r : List Γ) : cmpTM.step (cfgOf 0 l (0 :: r)) = cfgOf 6 (2 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st0_1 (l r : List Γ) : cmpTM.step (cfgOf 0 l (1 :: r)) = cfgOf 1 (1 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st0_2 (l r : List Γ) : cmpTM.step (cfgOf 0 l (2 :: r)) = cfgOf 2 (2 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st1_1 (l r : List Γ) : cmpTM.step (cfgOf 1 l (1 :: r)) = cfgOf 0 (1 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st1_2 (l r : List Γ) : cmpTM.step (cfgOf 1 l (2 :: r)) = cfgOf 3 (2 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st2_2 (l r : List Γ) : cmpTM.step (cfgOf 2 l (2 :: r)) = cfgOf 0 (2 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st2_1 (l r : List Γ) : cmpTM.step (cfgOf 2 l (1 :: r)) = cfgOf 3 (1 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st3_0 (l r : List Γ) : cmpTM.step (cfgOf 3 l (0 :: r)) = cfgOf 7 (1 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st3_1 (l r : List Γ) : cmpTM.step (cfgOf 3 l (1 :: r)) = cfgOf 3 (1 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st3_2 (l r : List Γ) : cmpTM.step (cfgOf 3 l (2 :: r)) = cfgOf 3 (2 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st6_0 (l r : List Γ) : cmpTM.step (cfgOf 6 l (0 :: r)) = cfgOf 4 l (2 :: r) := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st6_1 (l r : List Γ) : cmpTM.step (cfgOf 6 l (1 :: r)) = cfgOf 1 (1 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st6_2 (l r : List Γ) : cmpTM.step (cfgOf 6 l (2 :: r)) = cfgOf 2 (2 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st7_0 (l r : List Γ) : cmpTM.step (cfgOf 7 l (0 :: r)) = cfgOf 5 l (1 :: r) := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st7_1 (l r : List Γ) : cmpTM.step (cfgOf 7 l (1 :: r)) = cfgOf 1 (1 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]
theorem st7_2 (l r : List Γ) : cmpTM.step (cfgOf 7 l (2 :: r)) = cfgOf 2 (2 :: l) r := by cases r <;> simp [cmpTM, TM.step, TM.halted, TM.move, cfgOf]

/-! ## §3 冲到底（状态 `3` 越过一段：不改字、不改状态） -/

theorem skip (ss : List Γ) (l rest : List Γ) (h : ∀ c ∈ ss, c ≠ 0) :
    cmpTM.run ss.length (cfgOf 3 l (ss ++ rest)) = cfgOf 3 (ss.reverse ++ l) rest := by
  induction ss generalizing l rest with
  | nil => simp [TM.run, cfgOf]
  | cons c cs ih =>
    have hc : c ≠ 0 := h c (by simp)
    have hcs : ∀ x ∈ cs, x ≠ 0 := fun x hx => h x (by simp [hx])
    have hstep : cmpTM.step (cfgOf 3 l (c :: cs ++ rest)) = cfgOf 3 (c :: l) (cs ++ rest) := by
      rcases (by fin_cases c <;> simp_all : c = 1 ∨ c = 2) with h1 | h2
      · rw [h1]; exact st3_1 l (cs ++ rest)
      · rw [h2]; exact st3_2 l (cs ++ rest)
    rw [show (c :: cs).length = 1 + cs.length by simp only [List.length_cons]; omega, cmpTM.run_add,
      show cmpTM.run 1 (cfgOf 3 l (c :: cs ++ rest)) = cmpTM.step (cfgOf 3 l (c :: cs ++ rest)) from rfl,
      hstep, ih (c :: l) rest hcs]
    simp [List.reverse_cons, List.append_assoc]

/-! ## §4 一整段的比较（`2w` 步；终态 `0` = 都相等，`3` = 已不等） -/

/-- 判定态：`0` = 这一段全相等；`3` = 已发现不等。 -/
def roleOf (ps : List (Bool × Bool)) : Fin 8 := if good ps then 0 else 3

theorem run2_match (c : Γ) (hc : c = 1 ∨ c = 2) (l rest : List Γ) :
    cmpTM.run 2 (cfgOf 0 l (c :: c :: rest)) = cfgOf 0 (c :: c :: l) rest := by
  rcases hc with h | h <;> rw [h]
  · show cmpTM.run (1 + 1) (cfgOf 0 l (1 :: 1 :: rest)) = cfgOf 0 (1 :: 1 :: l) rest
    simp only [TM.run]; rw [st0_1, st1_1]
  · show cmpTM.run (1 + 1) (cfgOf 0 l (2 :: 2 :: rest)) = cfgOf 0 (2 :: 2 :: l) rest
    simp only [TM.run]; rw [st0_2, st2_2]

theorem run2_mismatch (c d : Γ) (hc : c = 1 ∨ c = 2) (hd : d = 1 ∨ d = 2) (hne : c ≠ d)
    (l rest : List Γ) :
    cmpTM.run 2 (cfgOf 0 l (c :: d :: rest)) = cfgOf 3 (d :: c :: l) rest := by
  rcases hc with h | h <;> rw [h] at hne ⊢ <;> rcases hd with k | k <;> rw [k] at hne ⊢
  · exact absurd rfl hne
  · show cmpTM.run (1 + 1) (cfgOf 0 l (1 :: 2 :: rest)) = cfgOf 3 (2 :: 1 :: l) rest
    simp only [TM.run]; rw [st0_1, st1_2]
  · show cmpTM.run (1 + 1) (cfgOf 0 l (2 :: 1 :: rest)) = cfgOf 3 (1 :: 2 :: l) rest
    simp only [TM.run]; rw [st0_2, st2_1]
  · exact absurd rfl hne

/-- **一段比较**：`2·|ps|` 步，带子一字不改，读头落在段尾，状态按「全相等/已不等」落 `0`/`3`。 -/
theorem sweep (ps : List (Bool × Bool)) (l rest : List Γ) :
    cmpTM.run (2 * ps.length) (cfgOf 0 l (stream ps ++ rest))
      = cfgOf (roleOf ps) ((stream ps).reverse ++ l) rest := by
  induction ps generalizing l rest with
  | nil => simp [stream, roleOf, good, TM.run, cfgOf]
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    cases x <;> cases y
    · calc cmpTM.run (2 * ((false, false) :: ps).length) (cfgOf 0 l (stream ((false, false) :: ps) ++ rest))
          = cmpTM.run (2 * ps.length) (cmpTM.run 2 (cfgOf 0 l (1 :: 1 :: stream ps ++ rest))) := by
              rw [stream_cons, encB_false]
              simp only [List.cons_append]
              rw [show 2 * ((false, false) :: ps).length = 2 + 2 * ps.length by simp [List.length_cons]; omega,
                cmpTM.run_add]
        _ = cmpTM.run (2 * ps.length) (cfgOf 0 (1 :: 1 :: l) (stream ps ++ rest)) :=
              congrArg (fun c => cmpTM.run (2 * ps.length) c) (run2_match 1 (Or.inl rfl) l (stream ps ++ rest))
        _ = cfgOf (roleOf ps) ((stream ps).reverse ++ 1 :: 1 :: l) rest := ih (1 :: 1 :: l) rest
        _ = cfgOf (roleOf ((false, false) :: ps)) ((stream ((false, false) :: ps)).reverse ++ l) rest := by
              simp [stream_cons, encB_false, roleOf, good_ff, List.reverse_cons, List.append_assoc]
    · calc cmpTM.run (2 * ((false, true) :: ps).length) (cfgOf 0 l (stream ((false, true) :: ps) ++ rest))
          = cmpTM.run (2 * ps.length) (cmpTM.run 2 (cfgOf 0 l (1 :: 2 :: stream ps ++ rest))) := by
              rw [stream_cons, encB_false, encB_true]
              simp only [List.cons_append]
              rw [show 2 * ((false, true) :: ps).length = 2 + 2 * ps.length by simp [List.length_cons]; omega,
                cmpTM.run_add]
        _ = cmpTM.run (2 * ps.length) (cfgOf 3 (2 :: 1 :: l) (stream ps ++ rest)) :=
              congrArg (fun c => cmpTM.run (2 * ps.length) c)
                (run2_mismatch 1 2 (Or.inl rfl) (Or.inr rfl) (by decide) l (stream ps ++ rest))
        _ = cfgOf 3 ((stream ps).reverse ++ 2 :: 1 :: l) rest := by
              rw [← stream_length]; exact skip (stream ps) (2 :: 1 :: l) rest (stream_ne_zero ps)
        _ = cfgOf (roleOf ((false, true) :: ps)) ((stream ((false, true) :: ps)).reverse ++ l) rest := by
              simp [stream_cons, encB_false, encB_true, roleOf, good_ft, List.reverse_cons, List.append_assoc]
    · calc cmpTM.run (2 * ((true, false) :: ps).length) (cfgOf 0 l (stream ((true, false) :: ps) ++ rest))
          = cmpTM.run (2 * ps.length) (cmpTM.run 2 (cfgOf 0 l (2 :: 1 :: stream ps ++ rest))) := by
              rw [stream_cons, encB_true, encB_false]
              simp only [List.cons_append]
              rw [show 2 * ((true, false) :: ps).length = 2 + 2 * ps.length by simp [List.length_cons]; omega,
                cmpTM.run_add]
        _ = cmpTM.run (2 * ps.length) (cfgOf 3 (1 :: 2 :: l) (stream ps ++ rest)) :=
              congrArg (fun c => cmpTM.run (2 * ps.length) c)
                (run2_mismatch 2 1 (Or.inr rfl) (Or.inl rfl) (by decide) l (stream ps ++ rest))
        _ = cfgOf 3 ((stream ps).reverse ++ 1 :: 2 :: l) rest := by
              rw [← stream_length]; exact skip (stream ps) (1 :: 2 :: l) rest (stream_ne_zero ps)
        _ = cfgOf (roleOf ((true, false) :: ps)) ((stream ((true, false) :: ps)).reverse ++ l) rest := by
              simp [stream_cons, encB_true, encB_false, roleOf, good_tf, List.reverse_cons, List.append_assoc]
    · calc cmpTM.run (2 * ((true, true) :: ps).length) (cfgOf 0 l (stream ((true, true) :: ps) ++ rest))
          = cmpTM.run (2 * ps.length) (cmpTM.run 2 (cfgOf 0 l (2 :: 2 :: stream ps ++ rest))) := by
              rw [stream_cons, encB_true]
              simp only [List.cons_append]
              rw [show 2 * ((true, true) :: ps).length = 2 + 2 * ps.length by simp [List.length_cons]; omega,
                cmpTM.run_add]
        _ = cmpTM.run (2 * ps.length) (cfgOf 0 (2 :: 2 :: l) (stream ps ++ rest)) :=
              congrArg (fun c => cmpTM.run (2 * ps.length) c) (run2_match 2 (Or.inr rfl) l (stream ps ++ rest))
        _ = cfgOf (roleOf ps) ((stream ps).reverse ++ 2 :: 2 :: l) rest := ih (2 :: 2 :: l) rest
        _ = cfgOf (roleOf ((true, true) :: ps)) ((stream ((true, true) :: ps)).reverse ++ l) rest := by
              simp [stream_cons, encB_true, roleOf, good_tt, List.reverse_cons, List.append_assoc]

/-- 同一段比较从守候态 `6`/`7` 起步（守候态遇符号时与 `0` 同表，故先剥一步）。 -/
theorem sweep_q (q : Fin 8) (hq : q = 6 ∨ q = 7) (p : Bool × Bool) (ps : List (Bool × Bool))
    (l rest : List Γ) :
    cmpTM.run (2 * (p :: ps).length) (cfgOf q l (stream (p :: ps) ++ rest))
      = cfgOf (roleOf (p :: ps)) ((stream (p :: ps)).reverse ++ l) rest := by
  have hstep : cmpTM.step (cfgOf q l (stream (p :: ps) ++ rest))
      = cmpTM.step (cfgOf 0 l (stream (p :: ps) ++ rest)) := by
    rw [stream_cons]
    cases h1 : p.1 <;> cases h2 : p.2 <;> simp only [encB_false, encB_true, List.cons_append] <;>
      rcases hq with h | h <;> subst h <;>
      first
        | rw [st6_1, st0_1] | rw [st7_1, st0_1]
        | rw [st6_2, st0_2] | rw [st7_2, st0_2]
  obtain ⟨n, hn⟩ : ∃ n, 2 * ((p :: ps).length) = n + 1 :=
    ⟨2 * (p :: ps).length - 1, by simp [List.length_cons]; omega⟩
  calc cmpTM.run (2 * (p :: ps).length) (cfgOf q l (stream (p :: ps) ++ rest))
      = cmpTM.run n (cmpTM.step (cfgOf 0 l (stream (p :: ps) ++ rest))) := by
          rw [hn]; simp only [TM.run]; rw [hstep]
    _ = cfgOf (roleOf (p :: ps)) ((stream (p :: ps)).reverse ++ l) rest := by
          have h : cmpTM.run n (cmpTM.step (cfgOf 0 l (stream (p :: ps) ++ rest)))
              = cmpTM.run (2 * (p :: ps).length) (cfgOf 0 l (stream (p :: ps) ++ rest)) := by
            rw [hn]; rfl
          rw [h]; exact sweep (p :: ps) l rest

/-! ## §5 单段：写判定并停机（`2w + 2` 步） -/

theorem pass1 (ps : List (Bool × Bool)) (tl : List Γ) :
    cmpTM.run (2 * ps.length + 1) (cfgOf 0 [] (stream ps ++ 0 :: tl))
      = cfgOf (if good ps then 6 else 7) (encB (good ps) :: (stream ps).reverse) tl := by
  rw [cmpTM.run_add, sweep ps [] (0 :: tl)]
  cases hg : good ps
  · rw [show roleOf ps = 3 from by simp [roleOf, hg]]
    simp only [hg, Bool.false_eq_true, ite_false, encB_false, List.append_nil, TM.run]
    exact st3_0 _ tl
  · rw [show roleOf ps = 0 from by simp [roleOf, hg]]
    simp only [hg, ite_true, encB_true, List.append_nil, TM.run]
    exact st0_0 _ tl

/-- **单段判定**：`2w + 2` 步后停机；第 `2w` 格（`left` 头）与第 `2w+1` 格（读头下）
都写着判定码；`accept` ⇔ 这一段逐位相等。**步数与内容无关**。 -/
theorem cmp_run (ps : List (Bool × Bool)) :
    cmpTM.run (2 * ps.length + 2) (cfgOf 0 [] (stream ps ++ [0, 0]))
      = cfgOf (if good ps then 4 else 5) (encB (good ps) :: (stream ps).reverse)
          (encB (good ps) :: []) := by
  rw [show 2 * ps.length + 2 = (2 * ps.length + 1) + 1 by omega, cmpTM.run_add, pass1 ps [0]]
  cases hg : good ps
  · simp only [hg, Bool.false_eq_true, ite_false, encB_false, TM.run]; exact st7_0 _ []
  · simp only [hg, ite_true, encB_true, TM.run]; exact st6_0 _ []

/-! ## §6 第一层循环：**恰好两次**整块比较（各长 `w` 时 `4w + 3` 步） -/

theorem pass2 (q : Fin 8) (hq : q = 6 ∨ q = 7) (p : Bool × Bool) (ps : List (Bool × Bool))
    (pre : List Γ) :
    cmpTM.run (2 * (p :: ps).length + 2) (cfgOf q pre (stream (p :: ps) ++ [0, 0]))
      = cfgOf (if good (p :: ps) then 4 else 5)
          (encB (good (p :: ps)) :: ((stream (p :: ps)).reverse ++ pre))
          (encB (good (p :: ps)) :: []) := by
  rw [cmpTM.run_add, sweep_q q hq p ps pre [0, 0]]
  cases hg : good (p :: ps)
  · rw [show roleOf (p :: ps) = 3 from by simp [roleOf, hg]]
    simp only [hg, Bool.false_eq_true, ite_false, encB_false,
      show (2 : ℕ) = 1 + 1 from rfl, TM.run, st3_0, st7_0]
  · rw [show roleOf (p :: ps) = 0 from by simp [roleOf, hg]]
    simp only [hg, ite_true, encB_true, show (2 : ℕ) = 1 + 1 from rfl, TM.run, st0_0, st6_0]

/-- **第一层循环（2 次）**：先比 `ps1`，写判定后**不中止**、接着比非空的 `ps2'`，再写第二个判定。
第一段判定留在第 `2w₁` 格，第二段判定进终态。 -/
theorem loop2_run (ps1 : List (Bool × Bool)) (p2 : Bool × Bool) (ps2 : List (Bool × Bool)) :
    cmpTM.run (2 * (ps1.length + (p2 :: ps2).length) + 3)
        (cfgOf 0 [] (stream ps1 ++ 0 :: (stream (p2 :: ps2) ++ [0, 0])))
      = cfgOf (if good (p2 :: ps2) then 4 else 5)
          (encB (good (p2 :: ps2)) :: ((stream (p2 :: ps2)).reverse
            ++ encB (good ps1) :: (stream ps1).reverse))
          (encB (good (p2 :: ps2)) :: []) := by
  rw [show 2 * (ps1.length + (p2 :: ps2).length) + 3
        = (2 * ps1.length + 1) + (2 * (p2 :: ps2).length + 2) by simp [List.length_cons]; omega,
    cmpTM.run_add, pass1 ps1 (stream (p2 :: ps2) ++ [0, 0])]
  cases hg1 : good ps1
  · simp only [hg1, ↓reduceIte, ite_true, ite_false, encB_false]
    exact pass2 7 (Or.inr rfl) p2 ps2 _
  · simp only [hg1, ↓reduceIte, ite_true, ite_false, encB_true]
    exact pass2 6 (Or.inl rfl) p2 ps2 _

/-- **两次比较各长 `w`**：总步数 `4w + 3`（`a = 4, b = 3` 的具体常数）。 -/
theorem loop2_run_w (w : ℕ) (ps1 : List (Bool × Bool)) (p2 : Bool × Bool)
    (ps2 : List (Bool × Bool)) (h1 : ps1.length = w) (h2 : (p2 :: ps2).length = w) :
    cmpTM.run (4 * w + 3) (cfgOf 0 [] (stream ps1 ++ 0 :: (stream (p2 :: ps2) ++ [0, 0])))
      = cfgOf (if good (p2 :: ps2) then 4 else 5)
          (encB (good (p2 :: ps2)) :: ((stream (p2 :: ps2)).reverse
            ++ encB (good ps1) :: (stream ps1).reverse))
          (encB (good (p2 :: ps2)) :: []) := by
  rw [show 4 * w + 3 = 2 * (ps1.length + (p2 :: ps2).length) + 3 by omega]
  exact loop2_run ps1 p2 ps2

/-! ## §7 语义正确性（与 `bitsToNat` 对齐）：判定 ⇔ 块编码相等 -/

/-- 逐位相等 ⇔ `good` 判定为真。 -/
theorem good_spec (ps : List (Bool × Bool)) : good ps = true ↔ ∀ p ∈ ps, p.1 = p.2 := by
  rw [good, List.all_eq_true]
  exact ⟨fun h p hp => by simpa using h p hp, fun h p hp => by simpa using h p hp⟩

theorem zip_self : ∀ (a : List Bool) (p : Bool × Bool), p ∈ a.zip a → p.1 = p.2 := by
  intro a
  induction a with
  | nil => intro p hp; simp at hp
  | cons x xs ih =>
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih p hp

/-- 交错配对全相等 ⇔ 两块相等（等长前提）。 -/
theorem zip_all_eq (a b : List Bool) (h : a.length = b.length) :
    ((∀ p ∈ a.zip b, p.1 = p.2) ↔ a = b) := by
  revert b
  induction a with
  | nil =>
    intro b h
    cases b
    · simp
    · simp at h
  | cons x xs ih =>
    intro b h
    cases b
    · simp at h
    · rename_i y ys
      simp only [List.length_cons] at h
      have h' : xs.length = ys.length := by omega
      constructor
      · intro hp
        have hxy : x = y := by have := hp (x, y) (by simp); simpa using this
        have hxs : xs = ys := (ih ys h').1 (fun p hp' => hp p (by simp [hp']))
        rw [hxy, hxs]
      · intro heq
        rw [heq]
        intro p hp
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · rfl
        · exact zip_self ys p hp

/-- **语义正确**：交错比较的判定 ⇔ 两块 `bitsToNat` 相等（等长前提）。 -/
theorem cmpTM_correct (a b : List Bool) (h : a.length = b.length) :
    good (a.zip b) = true ↔ bitsToNat a = bitsToNat b := by
  rw [good_spec, zip_all_eq a b h]
  exact ⟨fun heq => by rw [heq], fun hb => bitsToNat_inj_of_length_eq h hb⟩

/-- **判定写到指定位置（相等）**：`2w+2` 步，停 `accept`，第 `2w` 格与第 `2w+1` 格都是 `2`。 -/
theorem cmp_cells (a b : List Bool) (h : a.length = b.length) (hb : bitsToNat a = bitsToNat b) :
    ∃ L : List Γ, cmpTM.run (2 * (a.zip b).length + 2)
        (cfgOf 0 [] (stream (a.zip b) ++ [0, 0])) = ⟨(4 : Fin 8), 2 :: L, 2, []⟩ := by
  refine ⟨(stream (a.zip b)).reverse, ?_⟩
  rw [cmp_run, show good (a.zip b) = true from (cmpTM_correct a b h).2 hb]
  simp only [ite_true, encB_true, cfgOf_cons]

/-- **判定写到指定位置（不等）**：同样 `2w+2` 步，停 `reject`，两格都是 `1`。 -/
theorem cmp_cells_ne (a b : List Bool) (h : a.length = b.length) (hb : bitsToNat a ≠ bitsToNat b) :
    ∃ L : List Γ, cmpTM.run (2 * (a.zip b).length + 2)
        (cfgOf 0 [] (stream (a.zip b) ++ [0, 0])) = ⟨(5 : Fin 8), 1 :: L, 1, []⟩ := by
  refine ⟨(stream (a.zip b)).reverse, ?_⟩
  have hf : good (a.zip b) = false := by
    cases hg : good (a.zip b)
    · rfl
    · exact absurd ((cmpTM_correct a b h).1 hg) hb
  rw [cmp_run, hf]; simp only [Bool.false_eq_true, ite_false, encB_false, cfgOf_cons]

/-! ## §8 回退机 `backTM`：退回第 0 格，步数 = 位置 + 2

`0` 先无条件左移一格 · `1` 左移到空白止 · `3` 接受。状态数 4，无参数。
左移越过端点会**留下一格已写的空白**（结论里的 `[0]`）——缺口 ② 的实拍。 -/
def backTM : TM (Fin 4) Γ where
  start := 0
  accept := 3
  reject := 2
  blank := 0
  inp := fun b => encB b
  δ := fun q a =>
    match q.val, a.val with
    | 0, _ => (1, a, .left)
    | 1, 0 => (3, 0, .right)
    | 1, _ => (1, a, .left)
    | _, _ => (3, a, .stay)

theorem bstep_entry (c : Γ) (cs : List Γ) (a : Γ) (r : List Γ) :
    backTM.step (cfgOf 0 (c :: cs) (a :: r)) = cfgOf 1 cs (c :: a :: r) := by
  cases r <;> simp [backTM, TM.step, TM.halted, TM.move, cfgOf]

theorem bstep_walk_nil (b : Γ) (tail : List Γ) (hb : b ≠ 0) :
    backTM.step (cfgOf 1 [] (b :: tail)) = cfgOf 1 [] (0 :: b :: tail) := by
  have hb12 : b = 1 ∨ b = 2 := by fin_cases b <;> simp_all
  rcases hb12 with h | h <;> rw [h] <;> cases tail <;>
    simp [backTM, TM.step, TM.halted, TM.move, cfgOf]

theorem bstep_walk_cons (c : Γ) (cs : List Γ) (b : Γ) (tail : List Γ) (hb : b ≠ 0) :
    backTM.step (cfgOf 1 (c :: cs) (b :: tail)) = cfgOf 1 cs (c :: b :: tail) := by
  have hb12 : b = 1 ∨ b = 2 := by fin_cases b <;> simp_all
  rcases hb12 with h | h <;> rw [h] <;> cases tail <;>
    simp [backTM, TM.step, TM.halted, TM.move, cfgOf]

theorem bstep_stop (ds : List Γ) (tail : List Γ) :
    backTM.step (cfgOf 1 ds (0 :: tail)) = cfgOf 3 (0 :: ds) tail := by
  cases tail <;> simp [backTM, TM.step, TM.halted, TM.move, cfgOf]

theorem back_walk (ds : List Γ) (hds : ∀ c ∈ ds, c ≠ 0) (b : Γ) (hb : b ≠ 0) (tail : List Γ) :
    backTM.run (ds.length + 2) (cfgOf 1 ds (b :: tail)) = cfgOf 3 [0] (ds.reverse ++ b :: tail) := by
  induction ds generalizing b tail with
  | nil =>
    show backTM.run (0 + 2) (cfgOf 1 [] (b :: tail)) = cfgOf 3 [0] ([] ++ b :: tail)
    rw [show (0 : ℕ) + 2 = 1 + 1 from rfl, backTM.run_add,
      show backTM.run 1 (cfgOf 1 [] (b :: tail)) = backTM.step (cfgOf 1 [] (b :: tail)) from rfl,
      bstep_walk_nil b tail hb,
      show backTM.run 1 (cfgOf 1 [] (0 :: b :: tail)) = backTM.step (cfgOf 1 [] (0 :: b :: tail)) from rfl,
      bstep_stop [] (b :: tail)]
    rfl
  | cons c cs ih =>
    have hc : c ≠ 0 := hds c (by simp)
    have hcs : ∀ x ∈ cs, x ≠ 0 := fun x hx => hds x (by simp [hx])
    rw [show (c :: cs).length + 2 = 1 + (cs.length + 2) by simp only [List.length_cons]; omega, backTM.run_add,
      show backTM.run 1 (cfgOf 1 (c :: cs) (b :: tail)) = backTM.step (cfgOf 1 (c :: cs) (b :: tail)) from rfl,
      bstep_walk_cons c cs b tail hb, ih hcs c hc (b :: tail)]
    simp [List.reverse_cons, List.append_assoc]

/-- **退回第 0 格**：从第 `p = |cs| + 1` 格退到第 0 格，`= p + 2 = |cs| + 3` 步。 -/
theorem backTM_run (c : Γ) (cs : List Γ) (hc : c ≠ 0) (hcs : ∀ x ∈ cs, x ≠ 0)
    (a : Γ) (r : List Γ) :
    backTM.run (cs.length + 3) (cfgOf 0 (c :: cs) (a :: r))
      = cfgOf 3 [0] ((c :: cs).reverse ++ a :: r) := by
  rw [show cs.length + 3 = 1 + (cs.length + 2) by omega, backTM.run_add,
    show backTM.run 1 (cfgOf 0 (c :: cs) (a :: r)) = backTM.step (cfgOf 0 (c :: cs) (a :: r)) from rfl,
    bstep_entry c cs a r, back_walk cs hcs c hc (a :: r)]
  simp [List.reverse_cons, List.append_assoc]

/-- **回退上界**：位置 `≤ 2w` 时退回第 0 格只需 `≤ 2w + 2` 步（`c = 2` 的具体常数）。 -/
theorem backTM_le (w : ℕ) (c : Γ) (cs : List Γ) (a : Γ) (r : List Γ)
    (hw : cs.length + 1 ≤ 2 * w) : cs.length + 3 ≤ 2 * w + 2 := by omega

/-! ## §9 实例与公理审计 -/

#check @cmpTM
#check @backTM
-- 交错布局 `[(真,假)] ↦ [2,1]`；两对不等式用 6 步、两对相等也用 6 步（步数与内容无关）
#eval stream [(true, false)]
#eval (cmpTM.run 6 (cfgOf 0 [] (stream [(true, true), (false, false)] ++ [0, 0]))).state
#eval (cmpTM.run 6 (cfgOf 0 [] (stream [(true, false), (false, false)] ++ [0, 0]))).state
-- 第一段不等、第二段相等：7 步后终态 4（**继续**了），第一段判定 `1` 留在带上第 2 格
#eval (cmpTM.run 7 (cfgOf 0 [] (stream [(true, false)] ++ 0 :: stream [(true, true)] ++ [0, 0]))).state
#eval (cmpTM.run 7 (cfgOf 0 [] (stream [(true, false)] ++ 0 :: stream [(true, true)] ++ [0, 0]))).left

#print axioms cmp_run
#print axioms cmpTM_correct
#print axioms cmp_cells
#print axioms cmp_cells_ne
#print axioms loop2_run
#print axioms loop2_run_w
#print axioms backTM_run
#print axioms backTM_le

end DeltaScan
end PvsNP
