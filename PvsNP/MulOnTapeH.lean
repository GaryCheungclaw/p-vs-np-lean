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

## 当前进度（P12 全绿零 sorry：§1–§7）

* ✅ 机器定义 + 转移引理 + 入口/出口 `decide` 两例（(2,3)、(1,4) 逐字出口）；
* ✅ 走段引擎 `walkR` / `walkL`（左走可按 `f` 逐格重写，恢复/转换都靠它）；
* ✅ `inner_step` / `inner_loop_le` / `inner_loop`：内层迭代（带步数界）；
* ✅ `init_phase`（入口 → `inner 0 0 a (Bblk b 1 T)`，≤ `12X`）；
* ✅ `round_step`（一轮：数掉一格 `b`、恢复 a 块、内层冲压 `a` 格，≤ `100X^3`）；
* ✅ `final_phase`（`hy`/`hs` 擦回 `hw`、`hm` 转 `hw`、`hx` 留墙，≤ `100X^3`）；
* ✅ `chain`（按 `b` 的外层归纳，`k` 轮 ≤ `k*100X^3`）；
* ✅ `mulTape_run`（跑得到出口）、`mulTape_steps`（步数 ≤ `100X^4`）；
* ⏳ 未做：`mulTape_space`（空间 ≤ `3X` 口径）、`mulTape_noHalt`——
  见 `NOTES_P12_S7_PROGRESS.md` 末节给出的思路（增长步只有状态 1/2/7 各一类，
  需「走段不改带长」伴生引理 + `hm` 计数）。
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
  ⟨1, [], hw, List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))⟩

/-- 出口：`hz` · `hw^(a*b)` · `hx` · `hw^a` · `ho` · `hw^b` · `ho` · `T`。 -/
def exit (a b : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, [], hz, List.replicate (a * b) hw ++ (hx :: (List.replicate a hw ++
    (ho :: (List.replicate b hw ++ (ho :: T)))))⟩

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
  fr 6 (List.replicate P hm ++ (hx :: (List.replicate j hs
    ++ (List.replicate (a - j) hw ++ (ho :: B)))))

/-- 带界两段拼接（目标界显式给，`K1+K2 ≤ K` 交给 `omega`）。 -/
theorem run_le_trans {c1 c2 c3 : Cfg ℕ ΓH} {K K1 K2 : ℕ}
    (h1 : ∃ n, n ≤ K1 ∧ mulTape.run n c1 = c2)
    (h2 : ∃ n, n ≤ K2 ∧ mulTape.run n c2 = c3)
    (hK : K1 + K2 ≤ K) :
    ∃ n, n ≤ K ∧ mulTape.run n c1 = c3 := by
  obtain ⟨n1, hb1, e1⟩ := h1
  obtain ⟨n2, hb2, e2⟩ := h2
  exact ⟨n1 + n2, by omega, by rw [TM.run_add, e1, e2]⟩

/-- 两段拼接（界直接相加，无元变量）。 -/
theorem run_le_trans' {c1 c2 c3 : Cfg ℕ ΓH} {K1 K2 : ℕ}
    (h1 : ∃ n, n ≤ K1 ∧ mulTape.run n c1 = c2)
    (h2 : ∃ n, n ≤ K2 ∧ mulTape.run n c2 = c3) :
    ∃ n, n ≤ K1 + K2 ∧ mulTape.run n c1 = c3 := by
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

/-- **内层整段（带步数界）**：`k` 次迭代，总步数 `≤ k*(2*(P+k)+2*(j+k)+6)`。 -/
theorem inner_loop_le (P j k a : ℕ) (ha : a = j + k) (B : List ΓH) :
    ∃ N, N ≤ k * (2 * (P + k) + 2 * (j + k) + 6) ∧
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
    · have hn1 : n1 ≤ 2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6 := by omega
      have hn2 : n2 ≤ k * (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6) := by
        rw [← hP, ← hj]
        exact hb2
      calc n1 + n2 ≤ (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6)
            + k * (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6) :=
            Nat.add_le_add hn1 hn2
        _ = (k + 1) * (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6) := by ring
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
  have h2 : List.replicate (jb + 1) hy ++ (List.replicate (b - jb - 1) hw ++ ho :: T)
      = List.replicate jb hy ++ (hy :: (List.replicate (b - jb - 1) hw ++ ho :: T)) :=
    (rep_cons_rep jb hy (List.replicate (b - jb - 1) hw ++ ho :: T)).symm
  rw [h1, h2]

/-- `b` 块「数过 `jb` 格」的拆法：`hy^jb ++ 第一格 hw :: 剩下`。 -/
theorem Bblk_split (b jb : ℕ) (h : jb < b) (T : List ΓH) :
    Bblk b jb T
      = List.replicate jb hy ++ (hw :: (List.replicate (b - jb - 1) hw ++ ho :: T)) := by
  unfold Bblk
  have h1 : b - jb = (b - jb - 1) + 1 := by omega
  have h2 : List.replicate (b - jb) hw ++ ho :: T
      = hw :: (List.replicate (b - jb - 1) hw ++ ho :: T) := by
    conv_lhs => rw [h1]
    rw [List.replicate_succ, List.cons_append]
  rw [h2]

/-- 粗界工具：`1 ≤ X` 时线性的量也塞进 `100*X^3`。 -/
theorem le_cube {X n : ℕ} (hX : 1 ≤ X) (h : n ≤ 12 * X) : n ≤ 100 * X ^ 3 := by
  have h1 : X ≤ X ^ 3 := by
    calc X = X * 1 := by ring
      _ ≤ X * (X * X) := Nat.mul_le_mul_left X (by nlinarith)
      _ = X ^ 3 := by ring
  calc n ≤ 12 * X := h
    _ ≤ 12 * X ^ 3 := Nat.mul_le_mul_left 12 h1
    _ ≤ 100 * X ^ 3 := Nat.mul_le_mul_right _ (by omega)

/-- 粗界工具 2：二次出头的量也塞进 `100*X^3`（`1 ≤ X`）。 -/
theorem quad_le {X n : ℕ} (hX : 1 ≤ X) (h : n ≤ 10 * X * X + 10 * X + 20) :
    n ≤ 100 * X ^ 3 := by
  have hXX : X ≤ X * X := by
    calc X = X * 1 := by ring
      _ ≤ X * X := Nat.mul_le_mul_left X hX
  have h1XX : 1 ≤ X * X := le_trans hX hXX
  have h2 : 10 * X * X + 10 * X + 20 ≤ 40 * (X * X) := by nlinarith
  have h3 : X * X ≤ X ^ 3 := by
    calc X * X = X * X * 1 := by ring
      _ ≤ X * X * X := Nat.mul_le_mul_left (X * X) hX
      _ = X ^ 3 := by ring
  calc n ≤ 10 * X * X + 10 * X + 20 := h
    _ ≤ 40 * (X * X) := h2
    _ ≤ 40 * X ^ 3 := Nat.mul_le_mul_left 40 h3
    _ ≤ 100 * X ^ 3 := Nat.mul_le_mul_right (X ^ 3) (by omega)

/-! ### 7.1 单状态走段（初相/终相/一轮共用） -/

/-- 单步就是 `mulTape.step`。 -/
theorem run1 (c : Cfg ℕ ΓH) : mulTape.run 1 c = mulTape.step c := by simp [TM.run]

/-- 状态 `5` 左走的重写函数：`hs ↦ hw`。 -/
def f5 (x : ΓH) : ΓH := if x = hs then hw else x

theorem f5_hz : f5 hz = hz := by simp [f5] <;> decide
theorem f5_hw : f5 hw = hw := by simp [f5] <;> decide
theorem f5_ho : f5 ho = ho := by simp [f5] <;> decide
theorem f5_hx : f5 hx = hx := by simp [f5] <;> decide
theorem f5_hm : f5 hm = hm := by simp [f5] <;> decide
theorem f5_hy : f5 hy = hy := by simp [f5] <;> decide
theorem f5_hs : f5 hs = hw := by simp [f5] <;> decide

/-- 状态 `4` 在 `hw` 上：写 `hy`（原地），进状态 `5`。 -/
theorem s4_hw (L R : List ΓH) :
    mulTape.run 1 (⟨4, L, hw, R⟩ : Cfg ℕ ΓH) = ⟨5, L, hy, R⟩ := by
  rw [run1, step_S 4 5 (by decide) hw hy _ _ mδ4_hw]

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
  have h2 := s4_hw ((List.replicate (j - 1) hy).reverse ++ (hy :: L)) R
  have e : (List.replicate (j - 1) hy).length + 1 = j := by rw [List.length_replicate]; omega
  calc mulTape.run (j + 1) ⟨4, L, hy, List.replicate (j - 1) hy ++ (hw :: R)⟩
      = mulTape.run (((List.replicate (j - 1) hy).length + 1) + 1)
          ⟨4, L, hy, List.replicate (j - 1) hy ++ (hw :: R)⟩ := by rw [e]
    _ = mulTape.run 1 (mulTape.run ((List.replicate (j - 1) hy).length + 1)
          ⟨4, L, hy, List.replicate (j - 1) hy ++ (hw :: R)⟩) :=
        TM.run_add mulTape ((List.replicate (j - 1) hy).length + 1) 1 _
    _ = mulTape.run 1 ⟨4, (List.replicate (j - 1) hy).reverse ++ hy :: L, hw, R⟩ := by rw [h1]
    _ = ⟨5, (List.replicate (j - 1) hy).reverse ++ hy :: L, hy, R⟩ := h2
    _ = ⟨5, List.replicate j hy ++ L, hy, R⟩ := by
        have hrep : List.replicate ((j - 1) + 1) hy = List.replicate j hy := by
          congr 1; omega
        simp only [List.reverse_replicate]
        rw [rep_cons_rep, hrep]

/-- 状态 `5` 左走：`hs ↦ hw`，走回前沿（`pre` 里没有 `hz`）。 -/
theorem s5_back (pre : List ΓH) (R : List ΓH) (hpre : ∀ x ∈ pre, x ≠ hz) :
    mulTape.run (pre.length + 1) (⟨5, pre ++ [hz], hy, R⟩ : Cfg ℕ ΓH)
      = ⟨5, [], hz, (pre.map f5).reverse ++ hy :: R⟩ := by
  have hall : ∀ x ∈ pre, mulδ 5 x = (5, f5 x, Dir.left) :=
    fun x hx => mδ5_f x (hpre x hx)
  have h := walkL 5 (by decide) hz pre [] f5 hall hy R
    (mδ5_f hy (by decide))
  simpa [List.nil_append, f5_hw, f5_hx, f5_ho, f5_hy, f5_hs, f5_hm, f5_hz] using h

/-- 状态 `8` 左走的擦除函数：`hy`/`hs`/`hm` 都擦回 `hw`。 -/
def f8 (x : ΓH) : ΓH := if x = hy ∨ x = hs ∨ x = hm then hw else x

theorem f8_hz : f8 hz = hz := by simp [f8] <;> decide
theorem f8_hw : f8 hw = hw := by simp [f8] <;> decide
theorem f8_ho : f8 ho = ho := by simp [f8] <;> decide
theorem f8_hx : f8 hx = hx := by simp [f8] <;> decide
theorem f8_hy : f8 hy = hw := by simp [f8] <;> decide
theorem f8_hs : f8 hs = hw := by simp [f8] <;> decide
theorem f8_hm : f8 hm = hw := by simp [f8] <;> decide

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
      = ⟨2, [], hz, List.replicate a hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))⟩ := by
  have htape : hw :: (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))
      = List.replicate a hw ++ (ho :: (List.replicate b hw ++ (ho :: T))) := by
    have ha' : a = (a - 1) + 1 := by omega
    conv_rhs => rw [ha']
    rw [← rep_cons_self (a - 1) hw, ← List.cons_append]
  have hstep := step_L_nil 1 2 (by decide) hw hw
    (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))) (mδ1 hw)
  rw [run1]
  unfold entry
  rw [hstep]
  exact congrArg (fun X : List ΓH => (⟨2, [], hz, X⟩ : Cfg ℕ ΓH)) htape

/-- 初相段 2：状态 `2` → `3`（写 `hx`、左移）。 -/
theorem init_s1 (a b : ℕ) (T : List ΓH) :
    mulTape.run 1 ⟨2, [], hz, List.replicate a hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))⟩
      = ⟨3, [], hz, hx :: (List.replicate a hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))⟩ := by
  rw [run1]
  exact step_L_nil 2 3 (by decide) hz hx
    (List.replicate a hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))) (mδ2 hz)

/-- 初相段 3：状态 `3` 右扫 `hx hw^a` 到第一个 `ho`。 -/
theorem init_s2 (a b : ℕ) (T : List ΓH) :
    mulTape.run (a + 2)
      ⟨3, [], hz, hx :: (List.replicate a hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))⟩
      = ⟨3, List.replicate a hw ++ (hx :: (hz :: [])), ho,
          List.replicate b hw ++ (ho :: T)⟩ := by
  have hall3 : ∀ x ∈ hz :: (hx :: List.replicate a hw), mulδ 3 x = (3, x, Dir.right) := by
    intro x hx1
    have hmem : x = hz ∨ x = hx ∨ x = hw := by
      simp only [List.mem_cons, List.mem_replicate] at hx1
      tauto
    have hne : x ≠ ho := by
      rcases hmem with rfl | rfl | rfl <;> decide
    exact mδ3_skip x hne
  have h := walkR 3 (by decide) hz (hx :: List.replicate a hw) ho
    (List.replicate b hw ++ (ho :: T)) hall3 []
  have e : (hx :: List.replicate a hw).length + 1 = a + 2 := by
    rw [List.length_cons, List.length_replicate] <;> omega
  rw [← e]
  simpa [List.append_assoc, List.cons_append, List.reverse_cons, List.reverse_replicate,
    List.singleton_append, List.nil_append] using h

/-- 初相段 4：状态 `3` 过第一个 `ho`（右移）进 `4`，落在 `b` 块首格 `hw` 上。 -/
theorem init_s3 (a b : ℕ) (hb : 1 ≤ b) (T : List ΓH) :
    mulTape.run 1
      ⟨3, List.replicate a hw ++ (hx :: (hz :: [])), ho, List.replicate b hw ++ (ho :: T)⟩
      = ⟨4, ho :: (List.replicate a hw ++ (hx :: (hz :: []))), hw,
          List.replicate (b - 1) hw ++ (ho :: T)⟩ := by
  have hlist : List.replicate b hw ++ (ho :: T)
      = hw :: (List.replicate (b - 1) hw ++ (ho :: T)) := by
    conv_lhs => rw [show List.replicate b hw = List.replicate ((b - 1) + 1) hw from by
      congr 1; omega]
    rw [List.replicate_succ, List.cons_append]
  rw [run1, hlist]
  exact step_R 3 4 (by decide) ho ho _ hw _ mδ3_ho

/-- 初相段 5：状态 `4` 在 `b` 首格写 `hy`。 -/
theorem init_s4 (a b : ℕ) (hb : 1 ≤ b) (T : List ΓH) :
    mulTape.run 1
      ⟨4, ho :: (List.replicate a hw ++ (hx :: (hz :: []))), hw,
          List.replicate (b - 1) hw ++ (ho :: T)⟩
      = ⟨5, ho :: (List.replicate a hw ++ (hx :: (hz :: []))), hy,
          List.replicate (b - 1) hw ++ (ho :: T)⟩ := by
  exact s4_hw _ _

/-- 初相段 6：状态 `5` 左走回前沿（`a` 块未动）。 -/
theorem init_s5 (a b : ℕ) (T : List ΓH) :
    mulTape.run (a + 3)
      ⟨5, ho :: (List.replicate a hw ++ [hx, hz]), hy,
          List.replicate (b - 1) hw ++ (ho :: T)⟩
      = ⟨5, [], hz, hx :: (List.replicate a hw ++
          (ho :: (hy :: (List.replicate (b - 1) hw ++ (ho :: T)))))⟩ := by
  have hpre : ∀ x ∈ ho :: (List.replicate a hw ++ (hx :: [])), x ≠ hz := by
    intro x hx1
    have h : x = ho ∨ x = hw ∨ x = hx := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
    rcases h with rfl | rfl | rfl <;> decide
  have h := s5_back (ho :: (List.replicate a hw ++ (hx :: [])))
    (List.replicate (b - 1) hw ++ (ho :: T)) hpre
  have e : (ho :: (List.replicate a hw ++ (hx :: []))).length + 1 = a + 3 := by
    simp <;> omega
  rw [← e]
  simpa [List.map_cons, List.map_append, List.map_replicate, List.reverse_cons,
    List.reverse_append, List.reverse_replicate, List.singleton_append,
    List.append_assoc, List.cons_append, f5_hw, f5_hx, f5_ho, f5_hy, f5_hs,
    f5_hm, f5_hz] using h

/-- 初相段 7：状态 `5` 在前沿 → `6`（进内层起点）。 -/
theorem init_s6 (a b : ℕ) (T : List ΓH) :
    mulTape.run 1
      ⟨5, [], hz, hx :: (List.replicate a hw ++
          (ho :: (hy :: (List.replicate (b - 1) hw ++ (ho :: T)))))⟩
      = inner 0 0 a (Bblk b 1 T) := by
  have hB : Bblk b 1 T = hy :: (List.replicate (b - 1) hw ++ (ho :: T)) := Bblk_one b T
  rw [run1, step_S 5 6 (by decide) hz hz _ _ mδ5_hz]
  unfold inner fr
  rw [hB]
  simp

/-- **`init_phase`**：入口 → `inner 0 0 a (Bblk b 1 T)`。 -/
theorem init_phase (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, N ≤ 100 * (a * b + a + b + 2) ^ 3 ∧
      mulTape.run N (entry a b T) = inner 0 0 a (Bblk b 1 T) := by
  have e1 : ∃ n, n ≤ 1 ∧ mulTape.run n (entry a b T)
      = ⟨2, [], hz, List.replicate a hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))⟩ :=
    ⟨1, le_refl 1, init_s0 a b ha T⟩
  have e2 := run_le_trans' e1 ⟨1, le_refl 1, init_s1 a b T⟩
  have e3 := run_le_trans' e2 ⟨a + 2, le_refl (a + 2), init_s2 a b T⟩
  have e4 := run_le_trans' e3 ⟨1, le_refl 1, init_s3 a b hb T⟩
  have e5 := run_le_trans' e4 ⟨1, le_refl 1, init_s4 a b hb T⟩
  have e6 := run_le_trans' e5 ⟨a + 3, le_refl (a + 3), init_s5 a b T⟩
  have e7 := run_le_trans' e6 ⟨1, le_refl 1, init_s6 a b T⟩
  obtain ⟨n, hbn, he⟩ := e7
  have hX : 1 ≤ a * b + a + b + 2 := by omega
  exact ⟨n, le_cube hX (by omega), he⟩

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
  have e : (List.replicate P hm ++ (hx :: List.replicate a hs)).length + 1 = P + a + 2 := by
    simp <;> omega
  rw [← e]
  simpa [List.append_assoc, List.cons_append, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.singleton_append, List.nil_append] using h

/-- 一轮段 2（`jb = 0`）：状态 `6` 过第一个 `ho` → `4`，在 `b` 首格 `hw` 上写 `hy` → `5`。 -/
theorem round_s2a (b : ℕ) (hb : 1 ≤ b) (LL : List ΓH) (T : List ΓH) :
    mulTape.run 2
      ⟨6, LL, ho, Bblk b 0 T⟩
      = ⟨5, ho :: LL, hy, List.replicate (b - 1) hw ++ (ho :: T)⟩ := by
  have hB : Bblk b 0 T = hw :: (List.replicate (b - 1) hw ++ (ho :: T)) := by
    rw [Bblk_split b 0 (by omega) T]; simp
  have e1 : mulTape.step (⟨6, LL, ho, Bblk b 0 T⟩ : Cfg ℕ ΓH)
      = ⟨4, ho :: LL, hw, List.replicate (b - 1) hw ++ (ho :: T)⟩ := by
    rw [hB]
    exact step_R 6 4 (by decide) ho ho _ hw _ mδ6_ho
  have e2 : mulTape.step ⟨4, ho :: LL, hw, List.replicate (b - 1) hw ++ (ho :: T)⟩
      = ⟨5, ho :: LL, hy, List.replicate (b - 1) hw ++ (ho :: T)⟩ := by
    exact step_S 4 5 (by decide) hw hy _ _ mδ4_hw
  rw [show (2 : ℕ) = 1 + 1 from rfl,
    TM.run_add mulTape 1 1 ⟨6, LL, ho, Bblk b 0 T⟩, run1, run1, e1, e2]

/-- 一轮段 2（`jb ≥ 1`）：状态 `6` 过第一个 `ho` → `4`，扫 `hy^jb` 后写第 `jb+1` 格 `hy` → `5`。 -/
theorem round_s2b (b jb : ℕ) (hjb : jb < b) (hjb1 : 1 ≤ jb) (LL : List ΓH) (T : List ΓH) :
    mulTape.run (jb + 2)
      ⟨6, LL, ho, Bblk b jb T⟩
      = ⟨5, List.replicate jb hy ++ (ho :: LL), hy,
          List.replicate (b - jb - 1) hw ++ (ho :: T)⟩ := by
  have hB : Bblk b jb T
      = hy :: (List.replicate (jb - 1) hy
          ++ (hw :: (List.replicate (b - jb - 1) hw ++ (ho :: T)))) := by
    rw [Bblk_split b jb hjb T]
    have hrep : List.replicate ((jb - 1) + 1) hy = List.replicate jb hy := by
      congr 1; omega
    rw [rep_succ_append (jb - 1) hy
      (hw :: (List.replicate (b - jb - 1) hw ++ (ho :: T))), hrep]
  have e1 : mulTape.step (⟨6, LL, ho, Bblk b jb T⟩ : Cfg ℕ ΓH)
      = ⟨4, ho :: LL, hy, List.replicate (jb - 1) hy
          ++ (hw :: (List.replicate (b - jb - 1) hw ++ (ho :: T)))⟩ := by
    rw [hB]
    exact step_R 6 4 (by decide) ho ho _ hy _ mδ6_ho
  have e2 := s4_scan jb (by omega) (ho :: LL) (List.replicate (b - jb - 1) hw ++ (ho :: T))
  rw [show jb + 2 = 1 + (jb + 1) from by omega,
    TM.run_add mulTape 1 (jb + 1) ⟨6, LL, ho, Bblk b jb T⟩, run1, e1, e2]

/-- 一轮段 3：状态 `5` 左走（擦回 `hs`）回前沿 → `6`，落回内层起点。 -/
theorem round_s3 (a b P jb : ℕ) (hjb : jb < b) (T : List ΓH) :
    mulTape.run (jb + a + P + 4)
      ⟨5, (List.replicate jb hy
            ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))) ++ [hz],
          hy, List.replicate (b - jb - 1) hw ++ (ho :: T)⟩
      = inner P 0 a (Bblk b (jb + 1) T) := by
  have hpre : ∀ x ∈ List.replicate jb hy ++
      (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))), x ≠ hz := by
    intro x hx1
    have h : x = hy ∨ x = ho ∨ x = hs ∨ x = hx ∨ x = hm := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have h := s5_back (List.replicate jb hy ++
    (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))))
    (List.replicate (b - jb - 1) hw ++ (ho :: T)) hpre
  have e : (List.replicate jb hy ++
      (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))).length + 1
        = jb + a + P + 3 := by
    simp <;> omega
  have hB := Bblk_succ b jb hjb T
  calc mulTape.run (jb + a + P + 4)
        ⟨5, (List.replicate jb hy
            ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))) ++ [hz],
          hy, List.replicate (b - jb - 1) hw ++ (ho :: T)⟩
      = mulTape.run ((List.replicate jb hy ++
          (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))).length + 1 + 1)
        ⟨5, (List.replicate jb hy
            ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))) ++ [hz],
          hy, List.replicate (b - jb - 1) hw ++ (ho :: T)⟩ := by rw [e]
    _ = mulTape.run 1 (mulTape.run ((List.replicate jb hy ++
          (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))).length + 1)
        ⟨5, (List.replicate jb hy
            ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))) ++ [hz],
          hy, List.replicate (b - jb - 1) hw ++ (ho :: T)⟩) :=
        TM.run_add mulTape _ 1 _
    _ = mulTape.run 1 ⟨5, [], hz, ((List.replicate jb hy ++
          (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))).map f5).reverse
            ++ (hy :: (List.replicate (b - jb - 1) hw ++ (ho :: T)))⟩ := by rw [h]
    _ = ⟨6, [], hz, ((List.replicate jb hy ++
          (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))).map f5).reverse
            ++ (hy :: (List.replicate (b - jb - 1) hw ++ (ho :: T)))⟩ := by
        rw [run1, step_S 5 6 (by decide) hz hz _ _ mδ5_hz]
    _ = inner P 0 a (Bblk b (jb + 1) T) := by
        unfold inner fr
        simp only [show a - 0 = a from by omega, List.replicate_zero, List.nil_append]
        rw [hB]
        simp [List.map_append, List.map_cons, List.map_replicate, List.reverse_append,
          List.reverse_cons, List.reverse_replicate, List.singleton_append,
          List.append_assoc, List.cons_append, f5_hw, f5_hx, f5_ho, f5_hy,
          f5_hs, f5_hm, f5_hz]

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
    refine ⟨P + a + 2, le_refl _, ?_⟩
    unfold inner fr
    simp only [show a - a = 0 from by omega, List.replicate_zero, List.nil_append]
    simpa [List.append_assoc, List.cons_append] using round_s1 P a (Bblk b jb T)
  rcases Nat.eq_zero_or_pos jb with hj0 | hjpos
  · -- jb = 0
    subst hj0
    have e2 : ∃ n, n ≤ 2 ∧
        mulTape.run n ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])),
          ho, Bblk b 0 T⟩
        = ⟨5, ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))), hy,
            List.replicate (b - 1) hw ++ (ho :: T)⟩ :=
      ⟨2, le_refl 2, round_s2a b hb _ T⟩
    have e3 : ∃ n, n ≤ a + P + 4 ∧
        mulTape.run n ⟨5, ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))),
            hy, List.replicate (b - 1) hw ++ (ho :: T)⟩
        = inner P 0 a (Bblk b 1 T) := by
      refine ⟨a + P + 4, by omega, ?_⟩
      have hconv : (List.replicate 0 hy ++ (ho :: (List.replicate a hs
            ++ (hx :: List.replicate P hm)))) ++ [hz]
          = ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))) := by
        simp [List.append_assoc, List.cons_append]
      rw [← hconv]
      simpa using round_s3 a b P 0 (by omega) T
    have e4 : ∃ n, n ≤ a * (2 * (P + a) + 2 * (0 + a) + 6) ∧
        mulTape.run n (inner P 0 a (Bblk b 1 T)) = inner (P + a) a a (Bblk b 1 T) := by
      obtain ⟨n, hn, he⟩ := inner_loop_le P 0 a a (by omega) (Bblk b 1 T)
      exact ⟨n, by omega, by simpa using he⟩
    obtain ⟨n, hbn, he⟩ :=
      run_le_trans' (run_le_trans' (run_le_trans' e1 e2) e3) e4
    refine ⟨n, ?_, he⟩
    have hprod : a * (2 * (P + a) + 2 * (0 + a) + 6) ≤ 10 * X * X + 10 * X + 20 := by
      have h1 : 2 * (P + a) + 2 * (0 + a) + 6 ≤ 2 * (X + X) + 2 * X + 6 := by omega
      have h2 := Nat.mul_le_mul haX h1
      calc a * (2 * (P + a) + 2 * (0 + a) + 6) ≤ X * (2 * (X + X) + 2 * X + 6) := h2
        _ ≤ 10 * X * X + 10 * X + 20 := by nlinarith
    have hstep : n ≤ 10 * X * X + 10 * X + 20 := by nlinarith [hbn]
    exact quad_le hX hstep
  · -- jb ≥ 1，写 jb = jb' + 1
    obtain ⟨jb', rfl⟩ : ∃ jb', jb = jb' + 1 := ⟨jb - 1, by omega⟩
    have e2 : ∃ n, n ≤ jb' + 1 + 2 ∧
        mulTape.run n ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])),
            ho, Bblk b (jb' + 1) T⟩
        = ⟨5, List.replicate (jb' + 1) hy ++ (ho :: (List.replicate a hs
            ++ (hx :: (List.replicate P hm ++ [hz])))), hy,
            List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)⟩ := by
      refine ⟨jb' + 1 + 2, by omega, ?_⟩
      exact round_s2b b (jb' + 1) (by omega) (by omega)
        (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))) T
    have e3 : ∃ n, n ≤ (jb' + 1) + a + P + 4 ∧
        mulTape.run n ⟨5, List.replicate (jb' + 1) hy ++
            (ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])))), hy,
            List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)⟩
        = inner P 0 a (Bblk b (jb' + 1 + 1) T) := by
      refine ⟨(jb' + 1) + a + P + 4, by omega, ?_⟩
      have hconv : (List.replicate (jb' + 1) hy ++ (ho :: (List.replicate a hs
            ++ (hx :: List.replicate P hm)))) ++ [hz]
          = List.replicate (jb' + 1) hy ++ (ho :: (List.replicate a hs
            ++ (hx :: (List.replicate P hm ++ [hz])))) := by
        simp [List.append_assoc, List.cons_append]
      rw [← hconv]
      exact round_s3 a b P (jb' + 1) (by omega) T
    have e4 : ∃ n, n ≤ a * (2 * (P + a) + 2 * (0 + a) + 6) ∧
        mulTape.run n (inner P 0 a (Bblk b (jb' + 1 + 1) T))
        = inner (P + a) a a (Bblk b (jb' + 1 + 1) T) := by
      obtain ⟨n, hn, he⟩ := inner_loop_le P 0 a a (by omega) (Bblk b (jb' + 1 + 1) T)
      exact ⟨n, by omega, by simpa using he⟩
    obtain ⟨n, hbn, he⟩ :=
      run_le_trans' (run_le_trans' (run_le_trans' e1 e2) e3) e4
    refine ⟨n, ?_, he⟩
    have hprod : a * (2 * (P + a) + 2 * (0 + a) + 6) ≤ 10 * X * X + 10 * X + 20 := by
      have h1 : 2 * (P + a) + 2 * (0 + a) + 6 ≤ 2 * (X + X) + 2 * X + 6 := by omega
      have h2 := Nat.mul_le_mul haX h1
      calc a * (2 * (P + a) + 2 * (0 + a) + 6) ≤ X * (2 * (X + X) + 2 * X + 6) := h2
        _ ≤ 10 * X * X + 10 * X + 20 := by nlinarith
    have hstep : n ≤ 10 * X * X + 10 * X + 20 := by nlinarith [hbn]
    exact quad_le hX hstep

/-! ### 7.4 终相：擦回 `b`/`a` 块、`hm ↦ hw`、留 `hx` -/

/-- **`final_phase`**：`inner (a*b) a a (Bblk b b T)` → 出口。 -/
theorem final_phase (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, N ≤ 100 * (a * b + a + b + 2) ^ 3 ∧
      mulTape.run N (inner (a * b) a a (Bblk b b T)) = exit a b T := by
  have hB : Bblk b b T = List.replicate b hy ++ (ho :: T) := by
    simp [Bblk]
  -- 段 1：右扫到第一个 `ho`
  have e1 : ∃ n, n ≤ a * b + a + 2 ∧
      mulTape.run n (inner (a * b) a a (Bblk b b T))
      = ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])), ho,
          Bblk b b T⟩ := by
    refine ⟨a * b + a + 2, le_refl _, ?_⟩
    unfold inner fr
    simp only [show a - a = 0 from by omega, List.replicate_zero, List.nil_append]
    simpa [List.append_assoc, List.cons_append] using round_s1 (a * b) a (Bblk b b T)
  -- 段 2：过 `ho` 进 4，扫 `hy^b`，撞第二个 `ho` → 8
  have e2 : ∃ n, n ≤ b + 2 ∧
      mulTape.run n ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])),
          ho, Bblk b b T⟩
      = ⟨8, List.replicate b hy ++
          (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ := by
    refine ⟨b + 2, by omega, ?_⟩
    have hB2 : Bblk b b T = hy :: (List.replicate (b - 1) hy ++ (ho :: T)) := by
      rw [hB]
      conv_lhs => rw [show List.replicate b hy = List.replicate ((b - 1) + 1) hy from by
        congr 1; omega]
      rw [List.replicate_succ, List.cons_append]
    have s1 : mulTape.run 1
        ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])),
          ho, Bblk b b T⟩
        = ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
            hy, List.replicate (b - 1) hy ++ (ho :: T)⟩ := by
      rw [hB2, run1]
      exact step_R 6 4 (by decide) ho ho _ hy _ mδ6_ho
    have hall : ∀ x ∈ hy :: List.replicate (b - 1) hy, mulδ 4 x = (4, x, Dir.right) := by
      intro x hx1
      have h : x = hy := by
        simp only [List.mem_cons, List.mem_replicate] at hx1; tauto
      subst h; decide
    have hw := walkR 4 (by decide) hy (List.replicate (b - 1) hy) ho T hall
      (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))))
    have s2 : mulTape.run (b + 1)
        ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
          hy, List.replicate (b - 1) hy ++ (ho :: T)⟩
        = ⟨8, List.replicate b hy ++
            (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ := by
      have e : (List.replicate (b - 1) hy).length + 1 = b := by rw [List.length_replicate]; omega
      calc mulTape.run (b + 1)
            ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
              hy, List.replicate (b - 1) hy ++ (ho :: T)⟩
          = mulTape.run (((List.replicate (b - 1) hy).length + 1) + 1)
              ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
                hy, List.replicate (b - 1) hy ++ (ho :: T)⟩ := by rw [e]
        _ = mulTape.run 1 (mulTape.run ((List.replicate (b - 1) hy).length + 1)
              ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
                hy, List.replicate (b - 1) hy ++ (ho :: T)⟩) := TM.run_add mulTape _ 1 _
        _ = mulTape.run 1
              ⟨4, (List.replicate (b - 1) hy).reverse ++ hy ::
                  (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))),
                ho, T⟩ := by rw [hw]
        _ = ⟨8, (List.replicate (b - 1) hy).reverse ++ hy ::
                  (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))),
                ho, T⟩ := by
            rw [run1, step_S 4 8 (by decide) ho ho _ _
              (mδ4_other ho (by decide) (by decide))]
        _ = ⟨8, List.replicate b hy ++
              (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ := by
            have hrep : List.replicate ((b - 1) + 1) hy = List.replicate b hy := by
              congr 1; omega
            simp only [List.reverse_replicate]
            rw [rep_cons_rep, hrep]
    rw [show b + 2 = 1 + (b + 1) from by omega,
      TM.run_add mulTape 1 (b + 1) ⟨6, List.replicate a hs ++
        (hx :: (List.replicate (a * b) hm ++ [hz])), ho, Bblk b b T⟩, s1, s2]
  -- 段 3：状态 8 左走擦除 → 停机
  have e3 : ∃ n, n ≤ a * b + a + b + 3 + 1 ∧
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
        (ho :: (List.replicate a hs ++ (hx :: List.replicate (a * b) hm)))).length + 1
          = a * b + a + b + 3 := by
      simp <;> omega
    refine ⟨a * b + a + b + 3 + 1, by omega, ?_⟩
    have hconv : (List.replicate b hy ++ (ho :: (List.replicate a hs
          ++ (hx :: List.replicate (a * b) hm)))) ++ [hz]
        = List.replicate b hy ++ (ho :: (List.replicate a hs
          ++ (hx :: (List.replicate (a * b) hm ++ [hz])))) := by
      simp [List.append_assoc, List.cons_append]
    rw [← hconv]
    calc mulTape.run (a * b + a + b + 3 + 1)
          ⟨8, (List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))) ++ [hz], ho, T⟩
        = mulTape.run (((List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))).length + 1) + 1)
            ⟨8, (List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))) ++ [hz], ho, T⟩ := by rw [e]
      _ = mulTape.run 1 (mulTape.run ((List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))).length + 1)
            ⟨8, (List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))) ++ [hz], ho, T⟩) := TM.run_add mulTape _ 1 _
      _ = mulTape.run 1 ⟨8, [], hz, ((List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))).map f8).reverse
              ++ (f8 ho :: T)⟩ := by rw [h]
      _ = ⟨0, [], hz, ((List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))).map f8).reverse
              ++ (f8 ho :: T)⟩ := by
            rw [run1, step_S 8 0 (by decide) hz hz _ _ mδ8_hz]
      _ = exit a b T := by
            unfold exit
            simp [List.map_append, List.map_cons, List.map_replicate, List.reverse_append,
              List.reverse_cons, List.reverse_replicate, List.singleton_append,
              List.append_assoc, List.cons_append, f8_hy, f8_hs, f8_hm, f8_hx,
              f8_ho, f8_hw]
  have hX : 1 ≤ a * b + a + b + 2 := by omega
  obtain ⟨n12, hb12, e12⟩ := run_le_trans' e1 e2
  obtain ⟨n3, hb3, e3'⟩ := e3
  refine ⟨n12 + n3, le_cube hX (by omega), by rw [TM.run_add, e12, e3']⟩

/-! ### 7.5 按 `b` 的外层归纳 -/

/-- **`chain`**：从 `inner 0 0 a (Bblk b 1 T)` 跑 `k` 轮（`1 ≤ k ≤ b`）
→ `inner (k*a) a a (Bblk b k T)`。 -/
theorem chain (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∀ k, 1 ≤ k → k ≤ b →
      ∃ N, N ≤ k * (100 * (a * b + a + b + 2) ^ 3) ∧
        mulTape.run N (inner 0 0 a (Bblk b 1 T)) = inner (k * a) a a (Bblk b k T) := by
  intro k
  induction k with
  | zero => intro h1 _; omega
  | succ k ih =>
    intro _ hkb
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- k = 0：先吃光 `a` 票（第一轮的内层）
      subst hk0
      obtain ⟨n, hn, he⟩ := inner_loop_le 0 0 a a (by omega) (Bblk b 1 T)
      have hX : 1 ≤ a * b + a + b + 2 := by omega
      have haX : a ≤ a * b + a + b + 2 := by omega
      refine ⟨n, ?_, by simpa [Nat.one_mul, Nat.zero_add] using he⟩
      have hstep : n ≤ 10 * (a * b + a + b + 2) * (a * b + a + b + 2)
          + 10 * (a * b + a + b + 2) + 20 := by
        have hn' : n ≤ a * (2 * (0 + a) + 2 * (0 + a) + 6) := hn
        nlinarith
      simpa [Nat.one_mul] using quad_le hX hstep
    · -- k ≥ 1：先跑 k 轮，再跑一轮，再跑一轮
      obtain ⟨n1, hb1, e1⟩ := ih hkpos (by omega)
      obtain ⟨n2, hb2, e2⟩ := round_step a b (k * a) k ha hb (by omega)
        (by calc k * a ≤ b * a := Nat.mul_le_mul_right a (by omega)
            _ = a * b := Nat.mul_comm b a) T
      refine ⟨n1 + n2, ?_, ?_⟩
      · calc n1 + n2 ≤ k * (100 * (a * b + a + b + 2) ^ 3)
              + 100 * (a * b + a + b + 2) ^ 3 := Nat.add_le_add hb1 hb2
          _ = (k + 1) * (100 * (a * b + a + b + 2) ^ 3) := by ring
      · rw [TM.run_add, e1, e2]
        simp only [Nat.succ_mul]

/-- **`mulTape_run`**：入口跑得到出口。 -/
theorem mulTape_run (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, mulTape.run N (entry a b T) = exit a b T := by
  obtain ⟨n1, _, e1⟩ := init_phase a b ha hb T
  obtain ⟨n2, _, e2⟩ := chain a b ha hb T b hb le_rfl
  obtain ⟨n3, _, e3⟩ := final_phase a b ha hb T
  have h2 : mulTape.run n2 (inner 0 0 a (Bblk b 1 T)) = inner (a * b) a a (Bblk b b T) := by
    rw [← Nat.mul_comm b a]; exact e2
  exact ⟨n1 + (n2 + n3), by
    calc mulTape.run (n1 + (n2 + n3)) (entry a b T)
        = mulTape.run (n2 + n3) (mulTape.run n1 (entry a b T)) :=
          TM.run_add mulTape n1 (n2 + n3) (entry a b T)
      _ = mulTape.run (n2 + n3) (inner 0 0 a (Bblk b 1 T)) := by rw [e1]
      _ = mulTape.run n3 (mulTape.run n2 (inner 0 0 a (Bblk b 1 T))) :=
          TM.run_add mulTape n2 n3 (inner 0 0 a (Bblk b 1 T))
      _ = mulTape.run n3 (inner (a * b) a a (Bblk b b T)) := by rw [h2]
      _ = exit a b T := by rw [e3]⟩

/-- **`mulTape_steps`**：总步数 `≤ 100 * X^4`（`X = a*b+a+b+2`）。 -/
theorem mulTape_steps (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, N ≤ 100 * (a * b + a + b + 2) ^ 4 ∧ mulTape.run N (entry a b T) = exit a b T := by
  set X := a * b + a + b + 2 with hXdef
  have hX : 1 ≤ X := by omega
  have hbX : b + 2 ≤ X := by omega
  obtain ⟨n1, hn1, e1⟩ := init_phase a b ha hb T
  obtain ⟨n2, hn2, e2⟩ := chain a b ha hb T b hb le_rfl
  obtain ⟨n3, hn3, e3⟩ := final_phase a b ha hb T
  have hn1' : n1 ≤ 100 * X ^ 3 := hn1
  have hn2' : n2 ≤ b * (100 * X ^ 3) := hn2
  have hn3' : n3 ≤ 100 * X ^ 3 := hn3
  have h2 : mulTape.run n2 (inner 0 0 a (Bblk b 1 T)) = inner (a * b) a a (Bblk b b T) := by
    rw [← Nat.mul_comm b a]; exact e2
  refine ⟨n1 + (n2 + n3), ?_, by
    calc mulTape.run (n1 + (n2 + n3)) (entry a b T)
        = mulTape.run (n2 + n3) (mulTape.run n1 (entry a b T)) :=
          TM.run_add mulTape n1 (n2 + n3) (entry a b T)
      _ = mulTape.run (n2 + n3) (inner 0 0 a (Bblk b 1 T)) := by rw [e1]
      _ = mulTape.run n3 (mulTape.run n2 (inner 0 0 a (Bblk b 1 T))) :=
          TM.run_add mulTape n2 n3 (inner 0 0 a (Bblk b 1 T))
      _ = mulTape.run n3 (inner (a * b) a a (Bblk b b T)) := by rw [h2]
      _ = exit a b T := by rw [e3]⟩
  calc n1 + (n2 + n3) ≤ 100 * X ^ 3 + (b * (100 * X ^ 3) + 100 * X ^ 3) := by omega
    _ = (b + 2) * (100 * X ^ 3) := by ring
    _ ≤ X * (100 * X ^ 3) := Nat.mul_le_mul_right _ hbX
    _ = 100 * X ^ 4 := by ring


/-! ## 8. 空间（`C = 3`）：带子只增不减，故全程不超过出口带长 -/

open PvsNP.ChkStateH

/-- 单步 `move` 不会让带子变短（只在贴边时新开一格）。 -/
theorem cellCount_move_ge {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (s s' : Q)
    (l : List Γ) (hd w : Γ) (r : List Γ) (d : Dir) :
    cellCount (⟨s, l, hd, r⟩ : Cfg Q Γ) ≤ cellCount (M.move s' l w r d) := by
  cases d with
  | stay => simp [TM.move, cellCount]
  | left =>
    match hl : l with
    | [] => simp [TM.move, cellCount, hl] <;> try omega
    | b :: l' => simp [TM.move, cellCount, hl] <;> try omega
  | right =>
    match hr : r with
    | [] => simp [TM.move, cellCount, hr] <;> try omega
    | b :: r' => simp [TM.move, cellCount, hr] <;> try omega

/-- 一整步也不会让带子变短（停机格局是固定点）。 -/
theorem cellCount_step_ge {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    cellCount c ≤ cellCount (M.step c) := by
  by_cases hh : M.halted c
  · rw [TM.step_of_halted M hh]
  · rw [TM.step, if_neg hh]
    obtain ⟨s, a, d⟩ := M.δ c.state c.head
    simpa using cellCount_move_ge M c.state s c.left c.head a c.right d

/-- 跑任意步数都不会让带子变短。 -/
theorem cellCount_run_ge {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (n : ℕ) (c : Cfg Q Γ), cellCount c ≤ cellCount (M.run n c)
  | 0, c => le_rfl
  | n + 1, c => le_trans (cellCount_step_ge M c) (cellCount_run_ge M n (M.step c))

/-- 单调：`i ≤ n` 时第 `i` 步的带长 ≤ 第 `n` 步的带长。 -/
theorem cellCount_run_mono (c : Cfg ℕ ΓH) {i n : ℕ} (h : i ≤ n) :
    cellCount (mulTape.run i c) ≤ cellCount (mulTape.run n c) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
  have h1 := cellCount_run_ge mulTape k (mulTape.run i c)
  rw [← TM.run_add mulTape i k c] at h1
  exact h1

/-- 出口带长（显式）。 -/
theorem exit_cellCount (a b : ℕ) (T : List ΓH) :
    cellCount (exit a b T) = a * b + a + b + T.length + 4 := by
  simp [exit, cellCount]
  ring

/-- **`mulTape_space`**：全程（前 `N` 步每一步）带长 ≤ `3 * (X + |T|)`。

`X = a*b+a+b+2`。证法：带长只增不减（`cellCount_run_mono`），故全程最大值就是
出口带长 `a*b+a+b+|T|+3`，它 ≤ `3*(X+|T|)`。 -/
theorem mulTape_space (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, mulTape.run N (entry a b T) = exit a b T ∧
      ∀ i, i ≤ N →
        cellCount (mulTape.run i (entry a b T)) ≤ 3 * (a * b + a + b + 2 + T.length) := by
  obtain ⟨N, hN⟩ := mulTape_run a b ha hb T
  refine ⟨N, hN, fun i hi => ?_⟩
  calc cellCount (mulTape.run i (entry a b T))
      ≤ cellCount (mulTape.run N (entry a b T)) := cellCount_run_mono _ hi
    _ = cellCount (exit a b T) := by rw [hN]
    _ = a * b + a + b + T.length + 4 := exit_cellCount a b T
    _ ≤ 3 * (a * b + a + b + 2 + T.length) := by omega

/-! ## 4. 语义实例（`decide`，先把机器跑对） -/

theorem mulTape_demo_23 :
    mulTape.run 200 (entry 2 3 []) = exit 2 3 [] := by decide

theorem mulTape_demo_14 :
    mulTape.run 200 (entry 1 4 []) = exit 1 4 [] := by decide

end MulOnTapeH
end PvsNP
