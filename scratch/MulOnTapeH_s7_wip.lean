import PvsNP.CntRefillH

/-!
# P12 `MulOnTapeH`：无参数一元乘法机 `mulTape`（从带上的一元块自己算出 `a*b`）

背景见 `NOTES_P11_PLAN.md` 缺口 2：`cntRefillH q m g` 把 `q*m+g` 当状态参数，
而真运行里 `q,m,g` 由输入决定 ⇒ 非一致。本文件造一台**固定机器**（无参数），
入口 `hw^a ho hw^b ho :: T`，自己数 `b` 次、每次冲压 `a` 格，产出 `hw^(a*b)` 块。

## 几何（填充形陈述）

入口：`hz`（左端空白）· `hw^a` · `ho` · `hw^b` · `ho` · `T`，读头压在第一块左端。

出口：`hz` · `hw^(a*b)` · `hx`（产物块右墙）· `hw^a` · `ho` · `hw^b` · `ho` · `T`。
两块原块**逐字保住**（a 块在 `hx` 右边，b 块在第二个 `ho` 右边）。

## 机器（10 个状态，0 = 停机）

* `1`：左移一格（把读头请到块左边的空白上）；
* `2`：写 `hx`（产物右墙）、左移；
* `3`：右扫（`hz/hm/hx/hw` 都右移），见 `ho` 进 `4`（= a 块吃完，去数 b）；
* `4`：在 b 块里右扫 `hy`（已数过的 b 格）；见 `hw` → 写 `hy`（数掉一格 b）进 `5`；
  见 `ho` → b 也吃完，进 `8`（收尾，左走恢复 b 块）；
* `5`：左走回前沿，途中把 a 块的 `hs` 擦回 `hw`（恢复 a 块）；见 `hz` 进 `6`；
* `6`：右扫（`hz/hm/hx/hs` 都右移），见 `hw` → 写 `hs`（啃掉一格 a 票）进 `7`；见 `ho` 进 `4`；
* `7`：左走回前沿，见 `hz` → 写 `hm`（冲压一格产物）、左移进 `6`；
* `8`：左走把 b 块的 `hy` 擦回 `hw`，见 `ho`（第一道）→ 进 `10`；
* `10`：左走把 a 块 `hs` 擦回 `hw`、产物 `hm` 转 `hw`、`hx` 留着；见 `hz` → 停机 `0`。

时间不是本项目的账（最终账本只卡空间），只给粗多项式界。

## 当前进度（P12 第一段，全绿零 sorry）

* ✅ 机器定义 + 转移引理 + 出口/入口 `decide` 两例（(2,3)、(1,4) 逐字出口）；
* ✅ 走段引擎 `walkR` / `walkL`（左走可按 `f` 逐格重写，恢复/转换都靠它）；
* ✅ `inner_step`：一次内层迭代（右扫到票 → 吃票 → 左走回前沿 → 冲压一格 `hm`）；
* ✅ `inner_loop`：内层整段（用掉 `a` 票、产物长 `P+a`）；
* ⏳ 待写：`init_phase`（入口 → 第一轮内层起点）、`round_step`（一轮收尾：数掉一格 `b`、
  左走恢复 a 块，回到内层起点）、`final_phase`（`hy`/`hs` 擦回 `hw`、`hm` 转 `hw`、
  `hx` 留墙）、按 `b` 的外层归纳 `chain`，然后 `mulTape_run` / `mulTape_steps` /
  `mulTape_space` / `mulTape_noHalt`。各段形状见本文档「几何」一节，段间状态：
  `inner P j a B`（内层）、`fr 6`（前沿）。
-/

set_option autoImplicit false

namespace PvsNP
namespace MulOnTapeH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-! ## 1. 转移函数与机器 -/

/-- `mulTape` 的转移函数。总函数，未覆盖的符号一律按「不动/右移」兜底。 -/
def mulδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  match q with
  | 0 => (0, g, Dir.stay)
  | 1 => (2, g, Dir.left)
  | 2 => (3, hx, Dir.left)
  | 3 => if g = ho then (4, ho, Dir.right) else (3, g, Dir.right)
  | 4 => if g = hy then (4, hy, Dir.right)
         else if g = hw then (5, hy, Dir.stay)
         else (8, ho, Dir.stay)
  | 5 => if g = hz then (6, hz, Dir.stay)
         else if g = hs then (5, hw, Dir.left)
         else (5, g, Dir.left)
  | 6 => if g = ho then (4, ho, Dir.right)
         else if g = hw then (7, hs, Dir.stay)
         else (6, g, Dir.right)
  | 7 => if g = hz then (6, hm, Dir.left) else (7, g, Dir.left)
  | 8 => if g = hz then (0, hz, Dir.stay)
         else if g = hy ∨ g = hs ∨ g = hm then (8, hw, Dir.left)
         else (8, g, Dir.left)
  | _ => (0, g, Dir.stay)

/-- 无参数一元乘法机。`accept = reject = 0`。 -/
def mulTape : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := mulδ

theorem mulTape_blank : mulTape.blank = hz := rfl

theorem mulTape_not_halted (q : ℕ) (hq : q ≠ 0) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ¬ mulTape.halted (⟨q, L, a, R⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, mulTape, hq]

/-- 一步：非停机态按 `mulδ` 走。 -/
theorem step_go (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (d : Dir) (L R : List ΓH)
    (hδ : mulδ q g = (q', g', d)) :
    mulTape.step (⟨q, L, g, R⟩ : Cfg ℕ ΓH) = TM.move (M := mulTape) q' L g' R d := by
  have h : ¬ mulTape.halted (⟨q, L, g, R⟩ : Cfg ℕ ΓH) := mulTape_not_halted q hq L g R
  unfold TM.step
  rw [if_neg h]
  show (let t := mulTape.δ q g; TM.move (M := mulTape) t.1 L t.2.1 R t.2.2)
      = TM.move (M := mulTape) q' L g' R d
  rw [show mulTape.δ q g = (q', g', d) from hδ]

/-! ## 2. 各状态在具体符号上的转移（全部 `decide`） -/

theorem mδ1 (g : ΓH) : mulδ 1 g = (2, g, Dir.left) := rfl
theorem mδ2 (g : ΓH) : mulδ 2 g = (3, hx, Dir.left) := rfl
theorem mδ3_ho : mulδ 3 ho = (4, ho, Dir.right) := by decide
theorem mδ3_skip (g : ΓH) (h : g ≠ ho) : mulδ 3 g = (3, g, Dir.right) := by simp [mulδ, h]
theorem mδ4_hy : mulδ 4 hy = (4, hy, Dir.right) := by decide
theorem mδ4_hw : mulδ 4 hw = (5, hy, Dir.stay) := by decide
theorem mδ4_other (g : ΓH) (h1 : g ≠ hy) (h2 : g ≠ hw) : mulδ 4 g = (8, ho, Dir.stay) := by
  simp [mulδ, h1, h2]
theorem mδ5_hz : mulδ 5 hz = (6, hz, Dir.stay) := by decide
/-- 状态 `5` 左走：`hs` 擦回 `hw`，其余原样左移。 -/
theorem mδ5_f (x : ΓH) (hx : x ≠ hz) :
    mulδ 5 x = (5, (if x = hs then hw else x), Dir.left) := by
  by_cases h : x = hs
  · subst h; decide
  · simp [mulδ, hx, h]
theorem mδ6_ho : mulδ 6 ho = (4, ho, Dir.right) := by decide
theorem mδ6_hw : mulδ 6 hw = (7, hs, Dir.stay) := by decide
theorem mδ6_skip (g : ΓH) (h1 : g ≠ ho) (h2 : g ≠ hw) : mulδ 6 g = (6, g, Dir.right) := by
  simp [mulδ, h1, h2]
theorem mδ7_hz : mulδ 7 hz = (6, hm, Dir.left) := by decide
theorem mδ7_skip (g : ΓH) (h : g ≠ hz) : mulδ 7 g = (7, g, Dir.left) := by simp [mulδ, h]
theorem mδ8_hz : mulδ 8 hz = (0, hz, Dir.stay) := by decide
/-- 状态 `8` 左走：`hy`/`hs`/`hm` 都擦回 `hw`（恢复 b 块、恢复 a 块、产物转 `hw`），其余原样。 -/
theorem mδ8_f (x : ΓH) (hx : x ≠ hz) :
    mulδ 8 x = (8, (if x = hy ∨ x = hs ∨ x = hm then hw else x), Dir.left) := by
  by_cases h : x = hy ∨ x = hs ∨ x = hm
  · rcases h with rfl | rfl | rfl <;> decide
  · simp [mulδ, hx, h]

theorem hz_ne_hx : hz ≠ hx := by decide
theorem hw_ne_hx : hw ≠ hx := by decide
theorem ho_ne_hx : ho ≠ hx := by decide
theorem hs_ne_hx : hs ≠ hx := by decide
theorem hz_ne_hm : hz ≠ hm := by decide
theorem ho_ne_hz' : ho ≠ hz := by decide
theorem hs_ne_hz : hs ≠ hz := by decide
theorem hw_ne_ho : hw ≠ ho := by decide
theorem hy_ne_hz : hy ≠ hz := by decide
theorem hw_ne_hz' : hw ≠ hz := by decide
theorem hm_ne_hz' : hm ≠ hz := by decide
theorem hs_ne_ho : hs ≠ ho := by decide
theorem hm_ne_ho : hm ≠ ho := by decide
theorem hx_ne_ho' : hx ≠ ho := by decide
theorem hy_ne_ho : hy ≠ ho := by decide

/-! ## 3. 入口 / 出口 -/

/-- 入口：`hz` 左空白 · `hw^a` · `ho` · `hw^b` · `ho` · `T`，读头压第一块左端。 -/
def entry (a b : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, [], hw, List.replicate (a - 1) hw ++ ho :: List.replicate b hw ++ ho :: T⟩

/-- 出口：`hz` · `hw^(a*b)` · `hx` · `hw^a` · `ho` · `hw^b` · `ho` · `T`。 -/
def exit (a b : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, [], hz,
    List.replicate (a * b) hw ++ hx :: List.replicate a hw ++ ho ::
      List.replicate b hw ++ ho :: T⟩

/-! ## 5. 单步与走段 -/

theorem step_S (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (L R : List ΓH)
    (hδ : mulδ q g = (q', g', Dir.stay)) :
    mulTape.step (⟨q, L, g, R⟩ : Cfg ℕ ΓH) = ⟨q', L, g', R⟩ := by
  rw [step_go q q' hq g g' Dir.stay L R hδ]; rfl

theorem step_R (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (L : List ΓH) (p : ΓH) (R' : List ΓH)
    (hδ : mulδ q g = (q', g', Dir.right)) :
    mulTape.step (⟨q, L, g, p :: R'⟩ : Cfg ℕ ΓH) = ⟨q', g' :: L, p, R'⟩ := by
  rw [step_go q q' hq g g' Dir.right L (p :: R') hδ]
  simp [TM.move]

theorem step_L (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (p : ΓH) (L : List ΓH) (R : List ΓH)
    (hδ : mulδ q g = (q', g', Dir.left)) :
    mulTape.step (⟨q, p :: L, g, R⟩ : Cfg ℕ ΓH) = ⟨q', L, p, g' :: R⟩ := by
  rw [step_go q q' hq g g' Dir.left (p :: L) R hδ]
  simp [TM.move]

theorem step_L_nil (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (R : List ΓH)
    (hδ : mulδ q g = (q', g', Dir.left)) :
    mulTape.step (⟨q, [], g, R⟩ : Cfg ℕ ΓH) = ⟨q', [], hz, g' :: R⟩ := by
  rw [step_go q q' hq g g' Dir.left [] R hδ]
  simp [TM.move, mulTape]

/-- `s^n ++ s :: X = s^(n+1) ++ X`。 -/
theorem rep_cons_rep (n : ℕ) (s : ΓH) (X : List ΓH) :
    List.replicate n s ++ s :: X = List.replicate (n + 1) s ++ X := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, List.cons_append, ih]

/-- `s :: (s^n ++ Y) = s^(n+1) ++ Y`。 -/
theorem rep_succ_append (n : ℕ) (s : ΓH) (Y : List ΓH) :
    s :: (List.replicate n s ++ Y) = List.replicate (n + 1) s ++ Y := by
  rw [List.replicate_succ, List.cons_append]

/-- `s :: s^n = s^(n+1)`。 -/
theorem rep_cons_self (n : ℕ) (s : ΓH) :
    s :: List.replicate n s = List.replicate (n + 1) s :=
  (List.replicate_succ ..).symm

/-- 前沿配置：读头是左端空白 `hz`，左带空。 -/
def fr (q : ℕ) (C : List ΓH) : Cfg ℕ ΓH := ⟨q, [], hz, C⟩

/-- 右走：`h :: pre` 每格都「原样右移」，走完落在 `g` 上。 -/
theorem walkR (q : ℕ) (hq : q ≠ 0) (h : ΓH) (pre : List ΓH) (g : ΓH) (post : List ΓH)
    (hall : ∀ x ∈ h :: pre, mulδ q x = (q, x, Dir.right)) :
    ∀ L : List ΓH,
      mulTape.run (pre.length + 1) (⟨q, L, h, pre ++ g :: post⟩ : Cfg ℕ ΓH)
        = ⟨q, pre.reverse ++ h :: L, g, post⟩ := by
  induction pre generalizing h with
  | nil =>
    intro L
    simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
    show mulTape.step (⟨q, L, h, g :: post⟩ : Cfg ℕ ΓH) = ⟨q, h :: L, g, post⟩
    rw [step_R q q hq h h L g post (hall h (by simp))]
  | cons p ps ih =>
    intro L
    have hh : mulδ q h = (q, h, Dir.right) := hall h (by simp)
    have hps : ∀ x ∈ p :: ps, mulδ q x = (q, x, Dir.right) :=
      fun x hx => hall x (List.mem_cons_of_mem h hx)
    have e : (p :: ps).length + 1 = 1 + (ps.length + 1) := by
      simp [List.length_cons]; omega
    rw [e, TM.run_add]
    have hone : mulTape.run 1 (⟨q, L, h, p :: (ps ++ g :: post)⟩ : Cfg ℕ ΓH)
        = ⟨q, h :: L, p, ps ++ g :: post⟩ := by
      show mulTape.step (⟨q, L, h, p :: (ps ++ g :: post)⟩ : Cfg ℕ ΓH) = _
      rw [step_R q q hq h h L p (ps ++ g :: post) hh]
    simp only [List.cons_append]
    rw [hone, ih p hps (h :: L)]
    simp [List.reverse_cons, List.append_assoc]

/-- 左走：左带 `pre ++ h :: L'` 每格按 `f` 重写后左移，走完落在 `h` 上。 -/
theorem walkL (q : ℕ) (hq : q ≠ 0) (h : ΓH) (pre : List ΓH) (L' : List ΓH) (f : ΓH → ΓH)
    (hall : ∀ x ∈ pre, mulδ q x = (q, f x, Dir.left)) :
    ∀ (a : ΓH) (R : List ΓH), mulδ q a = (q, f a, Dir.left) →
      mulTape.run (pre.length + 1) (⟨q, pre ++ h :: L', a, R⟩ : Cfg ℕ ΓH)
        = ⟨q, L', h, (pre.map f).reverse ++ f a :: R⟩ := by
  induction pre with
  | nil =>
    intro a R ha
    simp only [List.nil_append, List.map_nil, List.reverse_nil]
    show mulTape.step (⟨q, h :: L', a, R⟩ : Cfg ℕ ΓH) = ⟨q, L', h, f a :: R⟩
    rw [step_L q q hq a (f a) h L' R ha]
  | cons x xs ih =>
    intro a R ha
    have e : (x :: xs).length + 1 = 1 + (xs.length + 1) := by
      simp [List.length_cons]; omega
    rw [e, TM.run_add]
    simp only [List.cons_append]
    have hone : mulTape.run 1 (⟨q, x :: (xs ++ h :: L'), a, R⟩ : Cfg ℕ ΓH)
        = ⟨q, xs ++ h :: L', x, f a :: R⟩ := by
      show mulTape.step (⟨q, x :: (xs ++ h :: L'), a, R⟩ : Cfg ℕ ΓH) = _
      rw [step_L q q hq a (f a) x (xs ++ h :: L') R ha]
    have hxs : ∀ y ∈ xs, mulδ q y = (q, f y, Dir.left) :=
      fun y hy => hall y (List.mem_cons_of_mem x hy)
    rw [hone, ih hxs x (f a :: R) (hall x (by simp))]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

/-- 两段跑拼起来。 -/
theorem run_trans {c1 c2 c3 : Cfg ℕ ΓH}
    (h1 : ∃ n, mulTape.run n c1 = c2) (h2 : ∃ n, mulTape.run n c2 = c3) :
    ∃ n, mulTape.run n c1 = c3 := by
  obtain ⟨n1, e1⟩ := h1
  obtain ⟨n2, e2⟩ := h2
  exact ⟨n1 + n2, by rw [TM.run_add, e1, e2]⟩

/-! ## 6. 内层循环：一枚 a 票一次冲压 -/

/-- 内层状态：P 格产物、a 块用掉 j 格（`hs^j`）、还没吃的票 `hw^(a-j)`，`ho` 之后是 `B`。 -/
def inner (P j a : ℕ) (B : List ΓH) : Cfg ℕ ΓH :=
  fr 6 (List.replicate P hm ++ hx :: List.replicate j hs
    ++ List.replicate (a - j) hw ++ ho :: B)

/-- 带界两段拼接（目标界显式给，`K1+K2 ≤ K` 交给 `omega`）。 -/
theorem run_le_trans {c1 c2 c3 : Cfg ℕ ΓH} {K K1 K2 : ℕ}
    (h1 : ∃ n, n ≤ K1 ∧ mulTape.run n c1 = c2)
    (h2 : ∃ n, n ≤ K2 ∧ mulTape.run n c2 = c3)
    (hK : K1 + K2 ≤ K) :
    ∃ n, n ≤ K ∧ mulTape.run n c1 = c3 := by
  obtain ⟨n1, hb1, e1⟩ := h1
  obtain ⟨n2, hb2, e2⟩ := h2
  exact ⟨n1 + n2, by omega, by rw [TM.run_add, e1, e2]⟩

/-- **一次内层迭代**：右扫到票 → 吃票 → 左走回前沿 → 冲压一格 `hm`（带步数界）。 -/
theorem inner_step (P j a : ℕ) (hj : j < a) (B : List ΓH) :
    ∃ N, N ≤ 2 * P + 2 * j + 6 ∧
      mulTape.run N (inner P j a B) = inner (P + 1) (j + 1) a B := by
  have h1 : List.replicate (a - j) hw = hw :: List.replicate (a - j - 1) hw := by
    have e : a - j = a - j - 1 + 1 := by omega
    conv_lhs => rw [e]
    rw [List.replicate_succ]
  have h2 : a - (j + 1) = a - j - 1 := by omega
  have hall6 : ∀ x ∈ hz :: (List.replicate P hm ++ hx :: List.replicate j hs),
      mulδ 6 x = (6, x, Dir.right) := by
    intro x hxm
    have h : x = hz ∨ x = hm ∨ x = hx ∨ x = hs := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hxm; tauto
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have hall7 : ∀ x ∈ (List.replicate j hs ++ hx :: List.replicate P hm),
      mulδ 7 x = (7, x, Dir.left) := by
    intro x hxm
    have h : x = hs ∨ x = hx ∨ x = hm := by
      simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hxm; tauto
    rcases h with rfl | rfl | rfl <;> decide
  -- 段 1：右扫到票
  have s1 : ∃ n, n ≤ P + j + 2 ∧ mulTape.run n (inner P j a B)
      = ⟨6, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
          hw, List.replicate (a - j - 1) hw ++ ho :: B⟩ := by
    refine ⟨(List.replicate P hm ++ hx :: List.replicate j hs).length + 1, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
    · have hw1 := walkR 6 (by decide) hz (List.replicate P hm ++ hx :: List.replicate j hs) hw
        (List.replicate (a - j - 1) hw ++ ho :: B) hall6 []
      simpa [inner, fr, h1, List.cons_append, List.append_assoc, List.reverse_append,
        List.reverse_replicate, List.reverse_cons] using hw1
  -- 段 2：吃票（写 `hs`、留在原地）
  have s2 : ∃ n, n ≤ 1 ∧ mulTape.run n
      ⟨6, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
        hw, List.replicate (a - j - 1) hw ++ ho :: B⟩
      = ⟨7, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
          hs, List.replicate (a - j - 1) hw ++ ho :: B⟩ := by
    refine ⟨1, le_refl 1, ?_⟩
    simp only [TM.run]
    rw [step_S 6 7 (by decide) hw hs
      ((List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz])
      (List.replicate (a - j - 1) hw ++ ho :: B) mδ6_hw]
  -- 段 3：左走回前沿
  have s3 : ∃ n, n ≤ j + P + 2 ∧ mulTape.run n
      ⟨7, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
        hs, List.replicate (a - j - 1) hw ++ ho :: B⟩
      = ⟨7, [], hz, List.replicate P hm ++ hx :: List.replicate j hs
          ++ hs :: (List.replicate (a - j - 1) hw ++ ho :: B)⟩ := by
    refine ⟨(List.replicate j hs ++ hx :: List.replicate P hm).length + 1, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
    · have hw3 := walkL 7 (by decide) hz (List.replicate j hs ++ hx :: List.replicate P hm) []
        (fun x => x) hall7 hs (List.replicate (a - j - 1) hw ++ ho :: B) (mδ7_skip hs (by decide))
      simpa [List.map_id, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.append_assoc] using hw3
  -- 段 4：冲压一格 `hm`
  have s4 : ∃ n, n ≤ 1 ∧ mulTape.run n
      ⟨7, [], hz, List.replicate P hm ++ hx :: List.replicate j hs
          ++ hs :: (List.replicate (a - j - 1) hw ++ ho :: B)⟩
      = inner (P + 1) (j + 1) a B := by
    refine ⟨1, le_refl 1, ?_⟩
    simp only [TM.run]
    rw [step_L_nil 7 6 (by decide) hz hm
      (List.replicate P hm ++ hx :: List.replicate j hs
        ++ hs :: (List.replicate (a - j - 1) hw ++ ho :: B)) mδ7_hz]
    have key : (hm :: (List.replicate P hm ++ (hx :: (List.replicate j hs
          ++ (hs :: (List.replicate (a - j - 1) hw ++ (ho :: B)))))))
        = List.replicate (P + 1) hm ++ (hx :: (List.replicate (j + 1) hs
            ++ (List.replicate (a - j - 1) hw ++ (ho :: B)))) := by
      rw [rep_cons_rep j hs (List.replicate (a - j - 1) hw ++ (ho :: B)),
        rep_succ_append P hm (hx :: (List.replicate (j + 1) hs
          ++ (List.replicate (a - j - 1) hw ++ (ho :: B))))]
    rw [inner, fr, h2]
    simp only [List.append_assoc]
    exact congrArg (fun C : List ΓH => (⟨6, [], hz, C⟩ : Cfg ℕ ΓH)) key
  have h12 := run_le_trans s1 s2 (K := P + j + 3) (by omega)
  have h123 := run_le_trans h12 s3 (K := P + j + 3 + (j + P + 2)) (by omega)
  exact run_le_trans h123 s4 (K := 2 * P + 2 * j + 6) (by omega)

/-- **内层整段**：从「用掉 `j` 格、产物 `P` 格」跑到「用掉 `a` 格、产物 `P+(a-j)` 格」。 -/
theorem inner_loop (P j k a : ℕ) (ha : a = j + k) (B : List ΓH) :
    ∃ N, mulTape.run N (inner P j a B) = inner (P + k) (j + k) a B := by
  induction k generalizing P j with
  | zero =>
    exact ⟨0, by rw [ha]; rfl⟩
  | succ k ih =>
    have ha' : a = j + 1 + k := by omega
    obtain ⟨n1, _, e1⟩ := inner_step P j a (by omega) B
    have hP : P + 1 + k = P + (k + 1) := by omega
    have hj : j + 1 + k = j + (k + 1) := by omega
    have step2 : ∃ N, mulTape.run N (inner (P + 1) (j + 1) a B)
        = inner ((P + 1) + k) ((j + 1) + k) a B := ih (P + 1) (j + 1) ha'
    obtain ⟨n2, e2⟩ := step2
    exact run_trans ⟨n1, e1⟩ ⟨n2, by rw [e2, hP, hj]⟩

/-- **内层整段（带步数界）**：`k` 次迭代，总步数 `≤ k*(2*(P+k)+2*j+6)`。 -/
theorem inner_loop_le (P j k a : ℕ) (ha : a = j + k) (B : List ΓH) :
    ∃ N, N ≤ k * (2 * (P + k) + 2 * j + 6) ∧
      mulTape.run N (inner P j a B) = inner (P + k) (j + k) a B := by
  induction k generalizing P j with
  | zero =>
    exact ⟨0, by omega, by rw [ha]; rfl⟩
  | succ k ih =>
    have ha' : a = j + 1 + k := by omega
    obtain ⟨n1, hb1, e1⟩ := inner_step P j a (by omega) B
    obtain ⟨n2, hb2, e2⟩ := ih (P + 1) (j + 1) ha'
    have hP : P + 1 + k = P + (k + 1) := by omega
    have hj : j + 1 + k = j + (k + 1) := by omega
    refine ⟨n1 + n2, ?_, ?_⟩
    · have hb2' : n2 ≤ k * (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6) := by
        rw [← hP, ← hj]
        exact le_trans hb2 (Nat.mul_le_mul_left k (by omega))
      have hsum : k * (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6)
          + (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6)
          = (k + 1) * (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6) := by ring
      omega
    · rw [TM.run_add, e1, e2]
      simp only [hP, hj]
/-! ## 7. 外层：`b` 块计数 · 初相 · 一轮 · 终相 · 按 `b` 归纳 -/

/-- `Bblk b jb T`：`b` 块前 `jb` 格已数（`hy`），其余 `hw`，后面 `ho :: T`。 -/
def Bblk (b jb : ℕ) (T : List ΓH) : List ΓH :=
  List.replicate jb hy ++ (List.replicate (b - jb) hw ++ ho :: T)

theorem Bblk_zero (b : ℕ) (T : List ΓH) :
    Bblk b 0 T = List.replicate b hw ++ ho :: T := by
  simp [Bblk]

theorem Bblk_one (b : ℕ) (T : List ΓH) :
    Bblk b 1 T = hy :: (List.replicate (b - 1) hw ++ ho :: T) := by
  simp [Bblk]

/-- `b` 块「数过 `jb+1` 格」的拆法：`hy^jb ++ hy :: 剩下`。 -/
theorem Bblk_succ (b jb : ℕ) (h : jb < b) (T : List ΓH) :
    Bblk b (jb + 1) T
      = List.replicate jb hy ++ (hy :: (List.replicate (b - jb - 1) hw ++ ho :: T)) := by
  unfold Bblk
  have h1 : b - (jb + 1) = b - jb - 1 := by omega
  rw [h1, ← rep_cons_rep jb hy (List.replicate (b - jb - 1) hw ++ ho :: T)]

/-- `b` 块「数过 `jb` 格」的拆法：`hy^jb ++ 第一格 hw :: 剩下`。 -/
theorem Bblk_split (b jb : ℕ) (h : jb < b) (T : List ΓH) :
    Bblk b jb T
      = List.replicate jb hy ++ (hw :: (List.replicate (b - jb - 1) hw ++ ho :: T)) := by
  unfold Bblk
  have h1 : b - jb = (b - jb - 1) + 1 := by omega
  rw [h1, List.replicate_succ, List.cons_append]

/-- 粗界工具：`1 ≤ X` 时线性的量也塞进 `100*X^3`。 -/
theorem le_cube {X n : ℕ} (hX : 1 ≤ X) (h : n ≤ 12 * X) : n ≤ 100 * X ^ 3 := by
  have h1 : X ≤ X ^ 3 := by
    have := Nat.le_self_pow (by omega : X ≠ 0) 2
    simpa using this
  calc n ≤ 12 * X := h
    _ ≤ 12 * X ^ 3 := Nat.mul_le_mul_left 12 h1
    _ ≤ 100 * X ^ 3 := Nat.mul_le_mul_right _ (by omega)

/-- 粗界工具 2：二次出头的量也塞进 `100*X^3`（`1 ≤ X`）。 -/
theorem quad_le {X n : ℕ} (hX : 1 ≤ X) (h : n ≤ 10 * X * X + 10 * X + 20) :
    n ≤ 100 * X ^ 3 := by
  have h2 : 10 * X * X + 10 * X + 20 ≤ 23 * (X * X) := by nlinarith
  have h3 : X * X ≤ X * X * X := by
    conv_lhs => rw [← Nat.mul_one (X * X)]
    exact Nat.mul_le_mul_left (X * X) hX
  calc n ≤ 10 * X * X + 10 * X + 20 := h
    _ ≤ 23 * (X * X) := h2
    _ ≤ 23 * (X * X * X) := Nat.mul_le_mul_left 23 h3
    _ ≤ 100 * X ^ 3 := by
        have hh : X * X * X = X ^ 3 := by ring
        rw [hh]
        exact Nat.mul_le_mul_right _ (by omega)

/-! ### 7.1 单状态走段（初相/终相/一轮共用） -/

/-- 状态 `4` 在 `hw` 上：写 `hy`（原地），进状态 `5`。 -/
theorem s4_hw (L R : List ΓH) :
    mulTape.run 1 (⟨4, L, hw, R⟩ : Cfg ℕ ΓH) = ⟨5, L, hy, R⟩ := by
  show mulTape.step _ = _
  rw [step_S 4 5 (by decide) hw hy _ _ mδ4_hw]

/-- 状态 `4` 扫 `hy^j` 后在 `hw` 上写 `hy`（`j ≥ 1`）：左带累积 `hy^(j+1)`。 -/
theorem s4_scan (j : ℕ) (hj : 1 ≤ j) (L R : List ΓH) :
    mulTape.run (j + 1) (⟨4, L, hy, List.replicate (j - 1) hy ++ (hw :: R)⟩ : Cfg ℕ ΓH)
      = ⟨5, List.replicate j hy ++ L, hy, R⟩ := by
  have hall : ∀ x ∈ hy :: List.replicate (j - 1) hy, mulδ 4 x = (4, x, Dir.right) := by
    intro x hx1
    have h : x = hy := by
      simp only [List.mem_cons, List.mem_replicate] at hx1; tauto
    subst h; decide
  have h1 := walkR 4 (by decide) hy (List.replicate (j - 1) hy) hw R hall L
  have h2 := s4_hw (List.replicate (j - 1) hy ++ (hy :: L)) R
  have e : (List.replicate (j - 1) hy).length + 1 = j := by
    simp; omega
  rw [← e]
  rw [TM.run_add]
  rw [h1, h2]
  congr 2
  rw [← rep_cons_rep (j - 1) hy L]
  congr 1
  omega

/-- 状态 `5` 左走：`hs ↦ hw`，走回前沿（`pre` 里没有 `hz`）。 -/
theorem s5_back (pre : List ΓH) (R : List ΓH) (hpre : ∀ x ∈ pre, x ≠ hz) :
    mulTape.run (pre.length + 1) (⟨5, pre ++ [hz], hy, R⟩ : Cfg ℕ ΓH)
      = ⟨5, [], hz, (pre.map (fun x => if x = hs then hw else x)).reverse ++ hy :: R⟩ := by
  have hall : ∀ x ∈ pre, mulδ 5 x = (5, (if x = hs then hw else x), Dir.left) :=
    fun x hx => mδ5_f x (hpre x hx)
  have h := walkL 5 (by decide) hz pre [] (fun x => if x = hs then hw else x) hall hy R
    (mδ5_f hy (by decide))
  simpa [List.nil_append] using h

/-- 状态 `8` 左走的擦除函数：`hy`/`hs`/`hm` 都擦回 `hw`。 -/
def f8 (x : ΓH) : ΓH := if x = hy ∨ x = hs ∨ x = hm then hw else x

/-- 状态 `8` 左走：`hy/hs/hm ↦ hw`，走回前沿（`pre` 里没有 `hz`）。 -/
theorem s8_back (pre : List ΓH) (hd : ΓH) (R : List ΓH) (hpre : ∀ x ∈ pre, x ≠ hz)
    (hhd : hd ≠ hz) :
    mulTape.run (pre.length + 1) (⟨8, pre ++ [hz], hd, R⟩ : Cfg ℕ ΓH)
      = ⟨8, [], hz, (pre.map f8).reverse ++ f8 hd :: R⟩ := by
  have hall : ∀ x ∈ pre, mulδ 8 x = (8, f8 x, Dir.left) :=
    fun x hx => mδ8_f x (hpre x hx)
  have h := walkL 8 (by decide) hz pre [] f8 hall hd R (mδ8_f hd hhd)
  simpa [List.nil_append] using h

/-! ### 7.2 初相：入口 → 第一轮内层起点 -/

/-- 初相段 1：入口 → 状态 `2`（左移一格）。 -/
theorem init_s0 (a b : ℕ) (ha : 1 ≤ a) (T : List ΓH) :
    mulTape.run 1 (entry a b T)
      = ⟨2, [], hz, List.replicate a hw ++ (ho :: List.replicate b hw ++ ho :: T)⟩ := by
  have htape : hw :: (List.replicate (a - 1) hw ++ (ho :: List.replicate b hw ++ ho :: T))
      = List.replicate a hw ++ (ho :: List.replicate b hw ++ ho :: T) := by
    rw [List.cons_append, show hw :: List.replicate (a - 1) hw = List.replicate a hw from by
      rw [rep_cons_self]; congr 1; omega]
  show mulTape.step (entry a b T) = _
  unfold entry
  rw [step_L_nil 1 2 (by decide) hw hw
    (List.replicate (a - 1) hw ++ (ho :: List.replicate b hw ++ ho :: T)) (mδ1 hw)]
  exact congrArg (fun X : List ΓH => (⟨2, [], hz, X⟩ : Cfg ℕ ΓH)) htape

/-- 初相段 2：状态 `2` → `3`（写 `hx`、左移）。 -/
theorem init_s1 (a b : ℕ) (T : List ΓH) :
    mulTape.run 1 ⟨2, [], hz, List.replicate a hw ++ (ho :: List.replicate b hw ++ ho :: T)⟩
      = ⟨3, [], hz, hx :: (List.replicate a hw ++ (ho :: List.replicate b hw ++ ho :: T))⟩ := by
  show mulTape.step _ = _
  rw [step_L_nil 2 3 (by decide) hz hx _ (mδ2 hz)]

/-- 初相段 3：状态 `3` 右扫 `hx hw^a` 到第一个 `ho`。 -/
theorem init_s2 (a b : ℕ) (T : List ΓH) :
    mulTape.run (a + 2)
      ⟨3, [], hz, hx :: (List.replicate a hw ++ (ho :: List.replicate b hw ++ ho :: T))⟩
      = ⟨3, List.replicate a hw ++ (hx :: (hz :: [])), ho,
          List.replicate b hw ++ ho :: T⟩ := by
  have hall3 : ∀ x ∈ hx :: List.replicate a hw, mulδ 3 x = (3, x, Dir.right) := by
    intro x hx1
    have hne : x ≠ ho := by
      simp only [List.mem_cons, List.mem_replicate] at hx1
      rcases hx1 with rfl | ⟨-, rfl⟩ <;> decide
    exact mδ3_skip x hne
  have h := walkR 3 (by decide) hz (hx :: List.replicate a hw) ho
    (List.replicate b hw ++ ho :: T) hall3 []
  simpa [List.length_cons, List.length_replicate, List.reverse_cons, List.reverse_replicate,
    List.nil_append, List.append_assoc] using h

/-- 初相段 4：状态 `3` 过第一个 `ho`（右移）进 `4`，落在 `b` 块首格 `hw` 上。 -/
theorem init_s3 (a b : ℕ) (hb : 1 ≤ b) (T : List ΓH) :
    mulTape.run 1
      ⟨3, List.replicate a hw ++ (hx :: (hz :: [])), ho, List.replicate b hw ++ ho :: T⟩
      = ⟨4, ho :: (List.replicate a hw ++ (hx :: (hz :: []))), hw,
          List.replicate (b - 1) hw ++ ho :: T⟩ := by
  have hb1 : List.replicate b hw = hw :: List.replicate (b - 1) hw := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega]
    rw [List.replicate_succ]
  show mulTape.step _ = _
  rw [show List.replicate b hw ++ ho :: T = hw :: (List.replicate (b - 1) hw ++ ho :: T) from by
    rw [hb1, List.cons_append]]
  rw [step_R 3 4 (by decide) ho ho _ hw _ mδ3_ho]

/-- 初相段 5：状态 `4` 在 `b` 首格写 `hy`。 -/
theorem init_s4 (a b : ℕ) (hb : 1 ≤ b) (T : List ΓH) :
    mulTape.run 1
      ⟨4, ho :: (List.replicate a hw ++ (hx :: (hz :: []))), hw,
          List.replicate (b - 1) hw ++ ho :: T⟩
      = ⟨5, ho :: (List.replicate a hw ++ (hx :: (hz :: []))), hy,
          List.replicate (b - 1) hw ++ ho :: T⟩ := by
  exact s4_hw _ _

/-- 初相段 6：状态 `5` 左走回前沿（`a` 块未动）。 -/
theorem init_s5 (a b : ℕ) (T : List ΓH) :
    mulTape.run (a + 3)
      ⟨5, (ho :: (List.replicate a hw ++ hx)) ++ [hz], hy,
          List.replicate (b - 1) hw ++ ho :: T⟩
      = ⟨5, [], hz, hx :: (List.replicate a hw ++
          (ho :: hy :: List.replicate (b - 1) hw ++ ho :: T))⟩ := by
  have hpre : ∀ x ∈ ho :: (List.replicate a hw ++ hx), x ≠ hz := by
    intro x hx1
    have h : x = ho ∨ x = hw ∨ x = hx := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
    rcases h with rfl | rfl | rfl <;> decide
  have h := s5_back (ho :: (List.replicate a hw ++ hx)) (List.replicate (b - 1) hw ++ ho :: T) hpre
  have e : (ho :: (List.replicate a hw ++ hx)).length + 1 = a + 3 := by
    simp; omega
  rw [e] at h
  simpa [List.map_cons, List.map_append, List.map_replicate, List.reverse_cons, List.reverse_append,
    List.reverse_replicate] using h

/-- 初相段 7：状态 `5` 在前沿 → `6`（进内层起点）。 -/
theorem init_s6 (a b : ℕ) (T : List ΓH) :
    mulTape.run 1
      ⟨5, [], hz, hx :: (List.replicate a hw ++
          (ho :: hy :: List.replicate (b - 1) hw ++ ho :: T))⟩
      = inner 0 0 a (Bblk b 1 T) := by
  have hB : Bblk b 1 T = hy :: (List.replicate (b - 1) hw ++ ho :: T) := Bblk_one b T
  show mulTape.step _ = _
  rw [step_S 5 6 (by decide) hz hz _ _ mδ5_hz]
  unfold inner fr
  rw [hB]
  simp

/-- **`init_phase`**：入口 → `inner 0 0 a (Bblk b 1 T)`。 -/
theorem init_phase (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, N ≤ 100 * (a * b + a + b + 2) ^ 3 ∧
      mulTape.run N (entry a b T) = inner 0 0 a (Bblk b 1 T) := by
  have e1 : ∃ n, n ≤ 1 ∧ mulTape.run n (entry a b T)
      = ⟨2, [], hz, List.replicate a hw ++ (ho :: List.replicate b hw ++ ho :: T)⟩ :=
    ⟨1, le_refl 1, init_s0 a b ha T⟩
  have e2 := run_le_trans e1 ⟨1, le_refl 1, init_s1 a b T⟩
  have e3 := run_le_trans e2 ⟨a + 2, by omega, init_s2 a b T⟩
  have e4 := run_le_trans e3 ⟨1, le_refl 1, init_s3 a b hb T⟩
  have e5 := run_le_trans e4 ⟨1, le_refl 1, init_s4 a b hb T⟩
  have e6 := run_le_trans e5 ⟨a + 3, by omega, init_s5 a b T⟩
  have e7 := run_le_trans e6 ⟨1, le_refl 1, init_s6 a b T⟩
  obtain ⟨n, hbn, he⟩ := e7
  refine ⟨n, ?_, he⟩
  have hX : 1 ≤ a * b + a + b + 2 := by omega
  have haX : a ≤ a * b + a + b + 2 := by omega
  exact le_cube hX (by omega)

/-! ### 7.3 一轮：数掉一格 `b`、恢复 `a` 块、内层冲压 `a` 格 -/

/-- 一轮段 1：状态 `6` 右扫 `hm^P hx hs^a` 到第一个 `ho`。 -/
theorem round_s1 (P a : ℕ) (post : List ΓH) :
    mulTape.run (P + a + 2)
      ⟨6, [], hz, List.replicate P hm ++ (hx :: (List.replicate a hs ++ (ho :: post)))⟩
      = ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])), ho, post⟩ := by
  have hall6 : ∀ x ∈ hz :: (List.replicate P hm ++ (hx :: List.replicate a hs)),
      mulδ 6 x = (6, x, Dir.right) := by
    intro x hx1
    have h : x = hz ∨ x = hm ∨ x = hx ∨ x = hs := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have h := walkR 6 (by decide) hz (List.replicate P hm ++ (hx :: List.replicate a hs)) ho post
    hall6 []
  simpa [List.length_append, List.length_replicate, List.length_cons, List.reverse_append,
    List.reverse_cons, List.reverse_replicate, List.nil_append, List.append_assoc] using h

/-- 一轮段 2（`jb = 0`）：状态 `6` 过第一个 `ho` → `4`，在 `b` 首格 `hw` 上写 `hy` → `5`。 -/
theorem round_s2a (b : ℕ) (hb : 1 ≤ b) (LL : List ΓH) (T : List ΓH) :
    mulTape.run 2
      ⟨6, LL, ho, Bblk b 0 T⟩
      = ⟨5, ho :: LL, hy, List.replicate (b - 1) hw ++ ho :: T⟩ := by
  have hB : Bblk b 0 T = hw :: (List.replicate (b - 1) hw ++ ho :: T) := by
    rw [Bblk_split b 0 (by omega) T]; simp
  have e1 : mulTape.run 1 (⟨6, LL, ho, Bblk b 0 T⟩ : Cfg ℕ ΓH)
      = ⟨4, ho :: LL, hw, List.replicate (b - 1) hw ++ ho :: T⟩ := by
    rw [hB]
    show mulTape.step _ = _
    rw [step_R 6 4 (by decide) ho ho _ hw _ mδ6_ho]
  have e2 := s4_hw (ho :: LL) (List.replicate (b - 1) hw ++ ho :: T)
  show mulTape.run (1 + 1) _ = _
  rw [TM.run_add, e1, e2]

/-- 一轮段 2（`jb ≥ 1`）：状态 `6` 过第一个 `ho` → `4`，扫 `hy^jb` 后写第 `jb+1` 格 `hy` → `5`。 -/
theorem round_s2b (b jb : ℕ) (hjb : jb < b) (LL : List ΓH) (T : List ΓH) :
    mulTape.run (jb + 2)
      ⟨6, LL, ho, Bblk b jb T⟩
      = ⟨5, List.replicate jb hy ++ (ho :: LL), hy,
          List.replicate (b - jb - 1) hw ++ ho :: T⟩ := by
  have hB : Bblk b jb T
      = hy :: (List.replicate (jb - 1) hy ++ (hw :: (List.replicate (b - jb - 1) hw ++ ho :: T))) := by
    rw [Bblk_split b jb hjb T]
    congr 1
    congr 1
    rw [← rep_cons_rep (jb - 1) hy (hw :: (List.replicate (b - jb - 1) hw ++ ho :: T))]
    congr 1
    omega
  have e1 : mulTape.run 1 (⟨6, LL, ho, Bblk b jb T⟩ : Cfg ℕ ΓH)
      = ⟨4, ho :: LL, hy, List.replicate (jb - 1) hy ++ (hw :: (List.replicate (b - jb - 1) hw ++ ho :: T))⟩ := by
    rw [hB]
    show mulTape.step _ = _
    rw [step_R 6 4 (by decide) ho ho _ hy _ mδ6_ho]
  have e2 := s4_scan jb (by omega) (ho :: LL) (List.replicate (b - jb - 1) hw ++ ho :: T)
  show mulTape.run (1 + (jb + 1)) _ = _
  rw [TM.run_add, e1, e2]
  simp only [List.cons_append]

/-- 一轮段 3：状态 `5` 左走（擦回 `hs`）回前沿 → `6`。 -/
theorem round_s3 (a b P jb : ℕ) (hjb : jb < b) (T : List ΓH) :
    mulTape.run (jb + a + P + 3)
      ⟨5, (List.replicate jb hy ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))) ++ [hz],
          hy, List.replicate (b - jb - 1) hw ++ ho :: T⟩
      = inner P 0 a (Bblk b (jb + 1) T) := by
  have hpre : ∀ x ∈ List.replicate jb hy ++
      (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))), x ≠ hz := by
    intro x hx1
    have h : x = hy ∨ x = ho ∨ x = hs ∨ x = hx ∨ x = hm := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have h := s5_back (List.replicate jb hy ++
    (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))))
    (List.replicate (b - jb - 1) hw ++ ho :: T) hpre
  have e : (List.replicate jb hy ++
      (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))).length + 1 = jb + a + P + 3 := by
    simp; omega
  rw [e] at h
  refine ⟨jb + a + P + 3 + 1, by omega, ?_⟩
  rw [show jb + a + P + 3 + 1 = (jb + a + P + 3) + 1 from rfl, TM.run_add, h]
  show mulTape.step _ = inner P 0 a (Bblk b (jb + 1) T)
  rw [step_S 5 6 (by decide) hz hz _ _ mδ5_hz]
  have hB := Bblk_succ b jb hjb T
  have hmain : (List.replicate jb hy ++
      (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))).map
        (fun x => if x = hs then hw else x) |>.reverse ++ hy ::
          List.replicate (b - jb - 1) hw ++ ho :: T
      = List.replicate P hm ++ (hx :: (List.replicate a hw ++
          (ho :: List.replicate (jb + 1) hy ++
            List.replicate (b - jb - 1) hw ++ ho :: T))) := by
    rw [rep_cons_rep jb hy (List.replicate (b - jb - 1) hw ++ ho :: T)]
    simp [List.map_append, List.map_cons, List.map_replicate, List.reverse_append,
      List.reverse_cons, List.reverse_replicate, List.append_assoc]
  unfold inner fr
  rw [hB]
  simp only [List.append_assoc] at hmain
  rw [hmain]
  simp [List.append_assoc]

/-- **`round_step`**：一轮（数掉一格 `b`、恢复 `a` 块、内层冲压 `a` 格）。 -/
theorem round_step (a b P jb : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hjb : jb < b)
    (_hP : P ≤ a * b) (T : List ΓH) :
    ∃ N, N ≤ 100 * (a * b + a + b + 2) ^ 3 ∧
      mulTape.run N (inner P a a (Bblk b jb T)) = inner (P + a) a a (Bblk b (jb + 1) T) := by
  set X := a * b + a + b + 2 with hXdef
  have hX : 1 ≤ X := by omega
  have haX : a ≤ X := by omega
  have hPX : P ≤ X := by omega
  -- 段 1：右扫到第一个 `ho`
  have e1 : ∃ n, n ≤ P + a + 2 ∧ mulTape.run n (inner P a a (Bblk b jb T))
      = ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])), ho, Bblk b jb T⟩ := by
    refine ⟨(List.replicate P hm ++ hx :: List.replicate a hs).length + 1, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
    · unfold inner fr
      simp only [show a - a = 0 from by omega, List.replicate_zero, List.nil_append]
      exact round_s1 P a (Bblk b jb T)
  rcases Nat.eq_zero_or_pos jb with hj0 | hjpos
  · -- jb = 0
    subst hj0
    have hLL : List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))
        = List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])) := rfl
    have e2 : ∃ n, n ≤ 2 ∧
        mulTape.run n ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])), ho, Bblk b 0 T⟩
        = ⟨5, ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))), hy,
            List.replicate (b - 1) hw ++ ho :: T⟩ := by
      refine ⟨2, le_refl 2, ?_⟩
      rw [show (2 : ℕ) = 2 from rfl]
      exact round_s2a b hb _ T
    have e3 : ∃ n, n ≤ a + P + 3 ∧
        mulTape.run n ⟨5, (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))) ++ [hz],
            hy, List.replicate (b - 1) hw ++ ho :: T⟩
        = inner P 0 a (Bblk b 1 T) := by
      refine ⟨_, by omega, ?_⟩
      exact round_s3 a b P 0 (by omega) T
    have e4 : ∃ n, n ≤ a * (2 * (P + a) + 6) ∧ mulTape.run n (inner P 0 a (Bblk b 1 T))
        = inner (P + a) a a (Bblk b 1 T) := by
      obtain ⟨n, hn, he⟩ := inner_loop_le P 0 a a (by omega) (Bblk b 1 T)
      exact ⟨n, by omega, he⟩
    obtain ⟨n, hbn, he⟩ := run_le_trans (run_le_trans (run_le_trans e1 e2 (by omega)) e3 (by omega)) e4 (by omega)
    refine ⟨n, ?_, he⟩
    have hprod : a * (2 * (P + a) + 6) ≤ 4 * X * X + 6 * X := by
      have h1 : 2 * (P + a) + 6 ≤ 2 * (X + X) + 6 := by omega
      have h2 := Nat.mul_le_mul haX h1
      calc a * (2 * (P + a) + 6) ≤ X * (2 * (X + X) + 6) := h2
        _ = 4 * X * X + 6 * X := by ring
    have hb : n ≤ 10 * X * X + 10 * X + 20 := by omega
    exact quad_le hX hb
  · -- jb ≥ 1，写 jb = jb' + 1
    obtain ⟨jb', rfl⟩ : ∃ jb', jb = jb' + 1 := ⟨jb - 1, by omega⟩
    have e2 : ∃ n, n ≤ jb' + 2 + 1 ∧
        mulTape.run n ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])), ho, Bblk b (jb' + 1) T⟩
        = ⟨5, (List.replicate (jb' + 1) hy ++
            (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))) ++ [hz], hy,
            List.replicate (b - (jb' + 1) - 1) hw ++ ho :: T⟩ := by
      refine ⟨jb' + 2, by omega, ?_⟩
      have h := round_s2b b (jb' + 1) (by omega)
        (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))) T
      simpa [Nat.add_sub_cancel, List.append_assoc] using h
    have e3 : ∃ n, n ≤ (jb' + 1) + a + P + 3 ∧
        mulTape.run n ⟨5, (List.replicate (jb' + 1) hy ++
            (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))) ++ [hz], hy,
            List.replicate (b - (jb' + 1) - 1) hw ++ ho :: T⟩
        = inner P 0 a (Bblk b (jb' + 1 + 1) T) := by
      refine ⟨_, by omega, ?_⟩
      exact round_s3 a b P (jb' + 1) (by omega) T
    have e4 : ∃ n, n ≤ a * (2 * (P + a) + 6) ∧ mulTape.run n (inner P 0 a (Bblk b (jb' + 1 + 1) T))
        = inner (P + a) a a (Bblk b (jb' + 1 + 1) T) := by
      obtain ⟨n, hn, he⟩ := inner_loop_le P 0 a a (by omega) (Bblk b (jb' + 1 + 1) T)
      exact ⟨n, by omega, he⟩
    obtain ⟨n, hbn, he⟩ := run_le_trans (run_le_trans (run_le_trans e1 e2 (by omega)) e3 (by omega)) e4 (by omega)
    refine ⟨n, ?_, he⟩
    have hprod : a * (2 * (P + a) + 6) ≤ 4 * X * X + 6 * X := by
      have h1 : 2 * (P + a) + 6 ≤ 2 * (X + X) + 6 := by omega
      have h2 := Nat.mul_le_mul haX h1
      calc a * (2 * (P + a) + 6) ≤ X * (2 * (X + X) + 6) := h2
        _ = 4 * X * X + 6 * X := by ring
    have hb : n ≤ 10 * X * X + 10 * X + 20 := by omega
    exact quad_le hX hb

/-! ### 7.4 终相：擦回 `b`/`a` 块、`hm ↦ hw`、留 `hx` -/

/-- **`final_phase`**：`inner (a*b) a a (Bblk b b T)` → 出口。 -/
theorem final_phase (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, N ≤ 100 * (a * b + a + b + 2) ^ 3 ∧
      mulTape.run N (inner (a * b) a a (Bblk b b T)) = exit a b T := by
  have hB : Bblk b b T = List.replicate b hy ++ (ho :: T) := by
    simp [Bblk]
  -- 段 1：右扫到第一个 `ho`
  have e1 : ∃ n, n ≤ a * b + a + 2 ∧ mulTape.run n (inner (a * b) a a (Bblk b b T))
      = ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])), ho,
          Bblk b b T⟩ := by
    refine ⟨_, by omega, ?_⟩
    unfold inner fr
    simp only [show a - a = 0 from by omega, List.replicate_zero, List.nil_append]
    exact round_s1 (a * b) a (Bblk b b T)
  -- 段 2：过 `ho` 进 4，扫 `hy^b`，撞第二个 `ho` → 8
  have e2 : ∃ n, n ≤ b + 2 ∧
      mulTape.run n ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])), ho, Bblk b b T⟩
      = ⟨8, List.replicate b hy ++
          (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ := by
    rw [hB]
    refine ⟨b + 2, by omega, ?_⟩
    have r1 : mulTape.run 1 (⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])),
        ho, List.replicate b hy ++ (ho :: T)⟩ : Cfg ℕ ΓH)
        = ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
            hy, List.replicate (b - 1) hy ++ (ho :: T)⟩ := by
      show mulTape.step _ = _
      rw [show List.replicate b hy ++ (ho :: T) = hy :: (List.replicate (b - 1) hy ++ (ho :: T)) from by
        conv_lhs => rw [show b = (b - 1) + 1 by omega]
        rw [List.replicate_succ, List.cons_append]]
      rw [step_R 6 4 (by decide) ho ho _ hy _ mδ6_ho]
    have r2 : mulTape.run (b + 1) (⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
        hy, List.replicate (b - 1) hy ++ (ho :: T)⟩ : Cfg ℕ ΓH)
        = ⟨8, List.replicate b hy ++
            (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ := by
      have hall : ∀ x ∈ hy :: List.replicate (b - 1) hy, mulδ 4 x = (4, x, Dir.right) := by
        intro x hx1
        have h : x = hy := by
          simp only [List.mem_cons, List.mem_replicate] at hx1; tauto
        subst h; decide
      have hw := walkR 4 (by decide) hy (List.replicate (b - 1) hy) ho T hall
        (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))))
      have e : (List.replicate (b - 1) hy).length + 1 = b := by simp; omega
      rw [← e, ← show b = (b - 1) + 1 from by omega]
      rw [TM.run_add, hw]
      show mulTape.run 1 _ = _
      rw [step_S 4 8 (by decide) ho ho _ _ (mδ4_other ho (by decide) (by decide))]
    rw [show b + 2 = 1 + (b + 1) from by omega, TM.run_add, r1, r2]
  -- 段 3：状态 8 左走擦除 → 停机
  have e3 : ∃ n, n ≤ a * b + a + b + 3 ∧
      mulTape.run n ⟨8, List.replicate b hy ++
          (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩
      = exit a b T := by
    have hpre : ∀ x ∈ List.replicate b hy ++
        (ho :: (List.replicate a hs ++ (hx :: List.replicate (a * b) hm))), x ≠ hz := by
      intro x hx1
      have h : x = hy ∨ x = ho ∨ x = hs ∨ x = hx ∨ x = hm := by
        simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    have h := s8_back (List.replicate b hy ++
      (ho :: (List.replicate a hs ++ (hx :: List.replicate (a * b) hm)))) ho T hpre (by decide)
    have e : (List.replicate b hy ++
        (ho :: (List.replicate a hs ++ (hx :: List.replicate (a * b) hm)))).length + 1 = a * b + a + b + 3 := by
      simp; omega
    rw [e] at h
    refine ⟨a * b + a + b + 3 + 1, by omega, ?_⟩
    rw [show a * b + a + b + 3 + 1 = (a * b + a + b + 3) + 1 from rfl, TM.run_add]
    rw [h]
    show mulTape.run 1 _ = exit a b T
    rw [step_S 8 0 (by decide) hz hz _ _ mδ8_hz]
    unfold exit
    simp [f8, List.map_append, List.map_cons, List.map_replicate, List.reverse_append,
      List.reverse_cons, List.reverse_replicate, List.append_assoc]
  have hX : 1 ≤ a * b + a + b + 2 := by omega
  obtain ⟨n12, hb12, e12⟩ := run_le_trans e1 e2 (by omega)
  obtain ⟨n3, hb3, e3'⟩ := e3
  refine ⟨n12 + n3, by omega, by rw [TM.run_add, e12, e3']⟩

/-! ### 7.5 按 `b` 的外层归纳 -/

/-- **`chain`**：从 `inner 0 0 a (Bblk b 0 T)` 跑 `k` 轮（`1 ≤ k ≤ b`）→ `inner (k*a) a a (Bblk b k T)`。 -/
theorem chain (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∀ k, 1 ≤ k → k ≤ b →
      ∃ N, N ≤ k * (100 * (a * b + a + b + 2) ^ 3) ∧
        mulTape.run N (inner 0 0 a (Bblk b 0 T)) = inner (k * a) a a (Bblk b k T) := by
  intro k
  induction k with
  | zero => intro h1 _; omega
  | succ k ih =>
    intro _ hkb
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- k = 0：第一轮
      subst hk0
      have h := round_step a b 0 0 ha hb (by omega) (by omega) T
      obtain ⟨n, hbn, he⟩ := h
      refine ⟨n, by omega, ?_⟩
      simpa [Nat.one_mul] using he
    · -- k ≥ 1：先跑 k 轮，再一轮
      obtain ⟨n1, hb1, e1⟩ := ih hkpos (by omega)
      obtain ⟨n2, hb2, e2⟩ := round_step a b (k * a) k ha hb (by omega) (by omega) T
      refine ⟨n1 + n2, by omega, ?_⟩
      rw [TM.run_add, e1, e2]
      simp only [Nat.succ_mul]

/-! ## 4. 语义实例（`decide`，先把机器跑对） -/

theorem mulTape_demo_23 :
    mulTape.run 200 (entry 2 3 []) = exit 2 3 [] := by decide

theorem mulTape_demo_14 :
    mulTape.run 200 (entry 1 4 []) = exit 1 4 [] := by decide

end MulOnTapeH
end PvsNP
