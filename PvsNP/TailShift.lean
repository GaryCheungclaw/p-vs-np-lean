import PvsNP.EvalTail

/-!
# E19 · `tailShift`：把尾巴整体右移一格（把 terminator 位空出来）

E18 的实测账（`NOTES_E18_TAIL.md` §2）：`mulU` 的出口是 `block ++ T`（`T` 头一格顶掉了
terminator 位置），而 `roundIn` 口径要 `block ++ hz :: T`。`Cfg` 没有插入、也不许擦（`T` 首格
是 D 侧数据），所以唯一出路是**把 `T` 整体右移一格**，在最前空出 `hz` 那一格。

本文件正是那台机：

* 入口：`⟨9, blockL, t0, ts⟩`（读头停在尾巴首格，块在左边），`T = t0 :: ts`，`k = |T|`；
* 出口：`⟨0, blockL, hz, T⟩` —— 带子 = `block ++ hz :: T`，读头停在新的 `hz` 上（原相对位），
  状态 `0` 正好是 `streamEnd.start`，可以直接接力 `scan_list_tail` / `streamEndTail_run`；
* 步数：`2·|T| + 1`（走右 `|T|+1` 步边写边挪，走左 `|T|` 步回到首格）。

状态用 `ℕ` 编码（便于和主线别的 `TM ℕ ΓH` 直接拼）：
`9` = `go`、`0` = halt、`eC c j = 2 + 11j + c.val` = 携 `c`、还剩 `j` 格、
`eB j = 2 + 11j + 10` = 左行 `j` 格。

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`。未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace TailShift

open PvsNP.HeadTM3
open PvsNP.StreamEnd (streamEnd cfH_state d0_hz d1 run_one step_right step_stay step_stream)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

/-! ## 1. 状态编码 -/

/-- 从 `ℕ` 取回 `ΓH`（`n % 10`）。对 `c : ΓH` 是右逆：`toΓH c.val = c`。 -/
def toΓH (n : ℕ) : ΓH := ⟨n % 10, Nat.mod_lt _ (by decide)⟩

theorem toΓH_val (c : ΓH) : toΓH c.val = c := by
  apply Fin.ext
  simp only [toΓH]
  exact Nat.mod_eq_of_lt c.isLt

/-- 携 `c`、还剩 `j` 格的状态码。 -/
def eC (c : ΓH) (j : ℕ) : ℕ := 2 + 11 * j + c.val

/-- 左行 `j` 格的状态码。 -/
def eB (j : ℕ) : ℕ := 2 + 11 * j + 10

theorem eC_ne_zero (c : ΓH) (j : ℕ) : eC c j ≠ 0 := by unfold eC; omega

theorem eB_ne_zero (j : ℕ) : eB j ≠ 0 := by unfold eB; omega

/-! ## 2. 机器 -/

/-- 转移表。`s = 9` 是 `go`；`s = 0` 是 halt；其余按 `(s-2)%11` / `(s-2)/11` 解码
（`%11 = 10` 是左行相 `eB`，否则是携格相 `eC`）。 -/
def tsδ (k : ℕ) (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 9 then
    (if k = 0 then (0, hz, Dir.stay) else (eC g k, hz, Dir.right))
  else if s = 0 then (0, g, Dir.stay)
  else if (s - 2) % 11 = 10 then
    (if (s - 2) / 11 = 0 then (0, g, Dir.stay) else (eB ((s - 2) / 11 - 1), g, Dir.left))
  else if (s - 2) / 11 = 1 then (eB (k - 1), toΓH ((s - 2) % 11), Dir.left)
  else (eC g ((s - 2) / 11 - 1), toΓH ((s - 2) % 11), Dir.right)

/-- 尾巴右移一格机（`k = |T|`，`T` 长度必须显式给）。 -/
def tailShift (k : ℕ) : TM ℕ ΓH where
  start := 9
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := tsδ k

/-! ## 3. 单步小件 -/

theorem stepOf (k s : ℕ) (a : ΓH) (s' : ℕ) (a' : ΓH) (dd : Dir) (hs : s ≠ 0)
    (hδ : (tailShift k).δ s a = (s', a', dd)) (L r : List ΓH) :
    (tailShift k).step ⟨s, L, a, r⟩ = (tailShift k).move s' L a' r dd := by
  have hh : ¬ (tailShift k).halted ⟨s, L, a, r⟩ := by
    simp only [TM.halted, tailShift]
    simp [hs]
  unfold TM.step
  rw [if_neg hh, hδ]

theorem d_go (k : ℕ) (hk : 0 < k) (g : ΓH) :
    (tailShift k).δ 9 g = (eC g k, hz, Dir.right) := by
  change tsδ k 9 g = _
  unfold tsδ
  simp [hk.ne']

theorem d_go_zero (g : ΓH) :
    (tailShift 0).δ 9 g = (0, hz, Dir.stay) := by
  change tsδ 0 9 g = _
  unfold tsδ
  simp

theorem d_halt (k : ℕ) (g : ΓH) : (tailShift k).δ 0 g = (0, g, Dir.stay) := by
  change tsδ k 0 g = _
  unfold tsδ
  simp

theorem d_carry (k : ℕ) (c : ΓH) (j : ℕ) (hj : 2 ≤ j) (g : ΓH) :
    (tailShift k).δ (eC c j) g = (eC g (j - 1), c, Dir.right) := by
  have hcl := c.isLt
  change tsδ k (eC c j) g = _
  unfold tsδ eC
  have h1 : ¬ ((2 + 11 * j + c.val - 2) % 11 = 10) := by omega
  have h2 : ¬ ((2 + 11 * j + c.val - 2) / 11 = 1) := by omega
  have h3 : ¬ (2 + 11 * j + c.val = 9) := by omega
  have h4 : ¬ (2 + 11 * j + c.val = 0) := by omega
  have h5 : (2 + 11 * j + c.val - 2) % 11 = c.val := by omega
  have h6 : (2 + 11 * j + c.val - 2) / 11 = j := by omega
  rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2, h5, h6, toΓH_val]

theorem d_carry_one (k : ℕ) (c : ΓH) (g : ΓH) :
    (tailShift k).δ (eC c 1) g = (eB (k - 1), c, Dir.left) := by
  have hcl := c.isLt
  change tsδ k (eC c 1) g = _
  unfold tsδ eC eB
  have h3 : ¬ (2 + 11 * 1 + c.val = 9) := by omega
  have h4 : ¬ (2 + 11 * 1 + c.val = 0) := by omega
  have h1 : ¬ ((2 + 11 * 1 + c.val - 2) % 11 = 10) := by omega
  have h2 : (2 + 11 * 1 + c.val - 2) / 11 = 1 := by omega
  have h5 : (2 + 11 * 1 + c.val - 2) % 11 = c.val := by omega
  rw [if_neg h3, if_neg h4, if_neg h1, if_pos h2, h5, toΓH_val]

theorem d_back_zero (k : ℕ) (g : ΓH) : (tailShift k).δ (eB 0) g = (0, g, Dir.stay) := by
  change tsδ k (eB 0) g = _
  unfold tsδ eB
  simp

theorem d_back_succ (k : ℕ) (j : ℕ) (hj : 1 ≤ j) (g : ΓH) :
    (tailShift k).δ (eB j) g = (eB (j - 1), g, Dir.left) := by
  change tsδ k (eB j) g = _
  unfold tsδ eB
  have h1 : ¬ (2 + 11 * j + 10 = 9) := by omega
  have h2 : ¬ (2 + 11 * j + 10 = 0) := by omega
  have h3 : (2 + 11 * j + 10 - 2) % 11 = 10 := by omega
  have h4 : ¬ ((2 + 11 * j + 10 - 2) / 11 = 0) := by omega
  have h5 : (2 + 11 * j + 10 - 2) / 11 = j := by omega
  rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4, h5]

/-! ## 4. `cfS`：右带为空的空白约定（同 `cfH`，状态用 `ℕ`） -/

/-- 同 `cfH`，右带为空时读空白。 -/
def cfS (q : ℕ) (L : List ΓH) : List ΓH → Cfg ℕ ΓH
  | [] => ⟨q, L, hz, []⟩
  | a :: r => ⟨q, L, a, r⟩

theorem cfS_cons (q : ℕ) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    cfS q L (a :: r) = ⟨q, L, a, r⟩ := rfl

theorem run_one' (k : ℕ) (c : Cfg ℕ ΓH) : (tailShift k).run 1 c = (tailShift k).step c := rfl

/-- 非空表：`headD a :: tail = l`。 -/
theorem cons_headD_tail : ∀ (a : ΓH) (l : List ΓH), l ≠ [] → l.headD a :: l.tail = l
  | _, [], h => absurd rfl h
  | _, _ :: _, _ => rfl

/-! ## 5. 携格相（右行边写边挪） -/

theorem carry_run (k : ℕ) :
    ∀ (rs : List ΓH) (c x : ΓH) (Lc : List ΓH),
      (tailShift k).run (rs.length + 2) ⟨eC c (rs.length + 2), Lc, x, rs⟩
        = ⟨eB (k - 1),
            ((c :: x :: rs).take rs.length).reverse ++ Lc,
            ((c :: x :: rs).drop rs.length).headD hz,
            ((c :: x :: rs).drop rs.length).tail⟩ := by
  intro rs
  induction rs with
  | nil =>
    intro c x Lc
    show (tailShift k).run 1 ((tailShift k).step ⟨eC c 2, Lc, x, []⟩)
      = ⟨eB (k - 1), ((c :: x :: []).take 0).reverse ++ Lc,
          ((c :: x :: []).drop 0).headD hz, ((c :: x :: []).drop 0).tail⟩
    have h1 : (tailShift k).step ⟨eC c 2, Lc, x, []⟩ = ⟨eC x 1, c :: Lc, hz, []⟩ := by
      rw [stepOf k (eC c 2) x (eC x 1) c Dir.right (eC_ne_zero c 2)
        (d_carry k c 2 (by norm_num) x) Lc []]
      rfl
    have h2 : (tailShift k).step ⟨eC x 1, c :: Lc, hz, []⟩ = ⟨eB (k - 1), Lc, c, [x]⟩ := by
      rw [stepOf k (eC x 1) hz (eB (k - 1)) x Dir.left (eC_ne_zero x 1)
        (d_carry_one k x hz) (c :: Lc) []]
      rfl
    rw [h1, run_one', h2]
    simp
  | cons y ys ih =>
    intro c x Lc
    show (tailShift k).run ((y :: ys).length + 1) ((tailShift k).step ⟨eC c ((y :: ys).length + 2), Lc, x, y :: ys⟩)
      = ⟨eB (k - 1), ((c :: x :: y :: ys).take ((y :: ys).length)).reverse ++ Lc,
          ((c :: x :: y :: ys).drop ((y :: ys).length)).headD hz,
          ((c :: x :: y :: ys).drop ((y :: ys).length)).tail⟩
    have h1 : (tailShift k).step ⟨eC c ((y :: ys).length + 2), Lc, x, y :: ys⟩
        = ⟨eC x (ys.length + 2), c :: Lc, y, ys⟩ := by
      rw [show (y :: ys).length + 2 = (ys.length + 2) + 1 from rfl]
      rw [stepOf k (eC c ((ys.length + 2) + 1)) x (eC x ((ys.length + 2) + 1 - 1)) c Dir.right
        (eC_ne_zero c _) (d_carry k c ((ys.length + 2) + 1) (by omega) x) Lc (y :: ys)]
      rfl
    rw [h1]
    show (tailShift k).run (ys.length + 2) ⟨eC x (ys.length + 2), c :: Lc, y, ys⟩ = _
    rw [ih x y (c :: Lc)]
    simp [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.drop_succ_cons]

/-! ## 6. 左行相（回到首格） -/

theorem back_run (k : ℕ) :
    ∀ (pre : List ΓH) (Lt : List ΓH) (h : ΓH) (r : List ΓH) (hne : pre ≠ []),
      (tailShift k).run (pre.length + 1) ⟨eB pre.length, pre ++ Lt, h, r⟩
        = ⟨0, Lt, pre.getLast hne, pre.dropLast.reverse ++ h :: r⟩ := by
  intro pre
  induction pre with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons p ps ih =>
    intro Lt h r hne
    show (tailShift k).run ((p :: ps).length) ((tailShift k).step ⟨eB ((p :: ps).length), (p :: ps) ++ Lt, h, r⟩)
      = ⟨0, Lt, (p :: ps).getLast hne, (p :: ps).dropLast.reverse ++ h :: r⟩
    cases ps with
    | nil =>
      have h1 : (tailShift k).step ⟨eB ((p :: []).length), (p :: []) ++ Lt, h, r⟩
          = ⟨eB 0, Lt, p, h :: r⟩ := by
        rw [show (p :: []).length = 1 from rfl]
        rw [stepOf k (eB 1) h (eB (1 - 1)) h Dir.left (eB_ne_zero _)
          (d_back_succ k 1 (by omega) h) ((p :: []) ++ Lt) r]
        rfl
      have h2 : (tailShift k).step ⟨eB 0, Lt, p, h :: r⟩ = ⟨0, Lt, p, h :: r⟩ := by
        rw [stepOf k (eB 0) p 0 p Dir.stay (eB_ne_zero 0) (d_back_zero k p) Lt (h :: r)]
        rfl
      rw [h1]
      show (tailShift k).run 1 ⟨eB 0, Lt, p, h :: r⟩ = _
      rw [run_one', h2]
      simp
    | cons q qs =>
      have h1 : (tailShift k).step ⟨eB ((p :: q :: qs).length), (p :: q :: qs) ++ Lt, h, r⟩
          = ⟨eB ((q :: qs).length), (q :: qs) ++ Lt, p, h :: r⟩ := by
        rw [show (p :: q :: qs).length = (q :: qs).length + 1 from rfl]
        rw [stepOf k (eB ((q :: qs).length + 1)) h (eB ((q :: qs).length + 1 - 1)) h Dir.left
          (eB_ne_zero _) (d_back_succ k ((q :: qs).length + 1) (by omega) h)
          ((p :: q :: qs) ++ Lt) r]
        rw [show (q :: qs).length + 1 - 1 = (q :: qs).length from by omega]
        rfl
      rw [h1]
      show (tailShift k).run ((q :: qs).length + 1) ⟨eB ((q :: qs).length), (q :: qs) ++ Lt, p, h :: r⟩ = _
      rw [ih Lt p (h :: r) (List.cons_ne_nil q qs)]
      simp [List.dropLast_cons_cons, List.reverse_cons, List.append_assoc]

/-! ## 7. 主定理 -/

theorem tailShift_run (T : List ΓH) (L : List ΓH) :
    (tailShift T.length).run (2 * T.length + 1) (cfS 9 L T) = cfS 0 L (hz :: T) := by
  cases T with
  | nil =>
    show (tailShift 0).step ⟨9, L, hz, []⟩ = ⟨0, L, hz, []⟩
    rw [stepOf 0 9 hz 0 hz Dir.stay (by decide) (d_go_zero hz) L []]
    rfl
  | cons t ts =>
    cases ts with
    | nil =>
      show (tailShift 1).run 2 ((tailShift 1).step ⟨9, L, t, []⟩) = ⟨0, L, hz, [t]⟩
      have h1 : (tailShift 1).step ⟨9, L, t, []⟩ = ⟨eC t 1, hz :: L, hz, []⟩ := by
        rw [stepOf 1 9 t (eC t 1) hz Dir.right (by decide) (d_go 1 (by norm_num) t) L []]
        rfl
      have h2 : (tailShift 1).step ⟨eC t 1, hz :: L, hz, []⟩ = ⟨eB 0, L, hz, [t]⟩ := by
        rw [stepOf 1 (eC t 1) hz (eB (1 - 1)) t Dir.left (eC_ne_zero t 1)
          (d_carry_one 1 t hz) (hz :: L) []]
        rfl
      have h3 : (tailShift 1).step ⟨eB 0, L, hz, [t]⟩ = ⟨0, L, hz, [t]⟩ := by
        rw [stepOf 1 (eB 0) hz 0 hz Dir.stay (eB_ne_zero 0) (d_back_zero 1 hz) L [t]]
        rfl
      rw [h1]
      show (tailShift 1).run 1 ((tailShift 1).step ⟨eC t 1, hz :: L, hz, []⟩) = _
      rw [h2]
      show (tailShift 1).run 0 ((tailShift 1).step ⟨eB 0, L, hz, [t]⟩) = _
      rw [h3]
      rfl
    | cons hd tl =>
      set kk := tl.length + 2 with hkk
      show (tailShift kk).run (2 * kk) ((tailShift kk).step ⟨9, L, t, hd :: tl⟩)
          = ⟨0, L, hz, t :: hd :: tl⟩
      have h1 : (tailShift kk).step ⟨9, L, t, hd :: tl⟩
          = ⟨eC t kk, hz :: L, hd, tl⟩ := by
        rw [hkk]
        rw [stepOf (tl.length + 2) 9 t (eC t (tl.length + 2)) hz Dir.right (by decide)
          (d_go (tl.length + 2) (by omega) t) L (hd :: tl)]
        rfl
      rw [h1]
      rw [show 2 * kk = kk + kk from by omega]
      rw [TM.run_add (m := kk) (n := kk)]
      rw [carry_run kk tl t hd (hz :: L)]
      rw [show kk - 1
            = (((t :: hd :: tl).take tl.length).reverse ++ [hz]).length from by rw [hkk]; simp <;> omega]
      rw [show kk
            = (((t :: hd :: tl).take tl.length).reverse ++ [hz]).length + 1 from by
          rw [hkk]; simp <;> omega]
      rw [show ((t :: hd :: tl).take tl.length).reverse ++ (hz :: L)
            = (((t :: hd :: tl).take tl.length).reverse ++ [hz]) ++ L from by simp]
      have hb := back_run ((((t :: hd :: tl).take tl.length).reverse ++ [hz]).length + 1)
        (((t :: hd :: tl).take tl.length).reverse ++ [hz]) L
        (((t :: hd :: tl).drop tl.length).headD hz)
        (((t :: hd :: tl).drop tl.length).tail) (by simp)
      rw [hb]
      have hne : (t :: hd :: tl).drop tl.length ≠ [] := by
        intro h; have hl : ((t :: hd :: tl).drop tl.length).length = 2 := by simp <;> omega
        rw [h] at hl; simp at hl
      have hct := cons_headD_tail hz ((t :: hd :: tl).drop tl.length) hne
      simp only [List.dropLast_concat, List.getLast_concat, List.reverse_append,
        List.reverse_singleton, List.reverse_reverse, List.append_assoc,
        List.singleton_append, List.nil_append]
      rw [hct, List.take_append_drop]

/-! ## 8. 不停机：从任何非 `0`、非 `eB 0` 的状态出发，一步之后状态仍非 `0` -/

theorem noHalt (k : ℕ) (hk : 1 ≤ k) (s : ℕ) (g : ΓH) (hs : s ≠ 0) (hs' : s ≠ eB 0) :
    ((tailShift k).δ s g).1 ≠ 0 := by
  change (tsδ k s g).1 ≠ 0
  unfold tsδ eB eC
  have hdm := Nat.div_add_mod (s - 2) 11
  by_cases h9 : s = 9
  · rw [if_pos h9, if_neg (by omega : ¬ k = 0)]
    omega
  · rw [if_neg h9]
    by_cases h0 : s = 0
    · exact absurd h0 hs
    · rw [if_neg h0]
      by_cases hm : (s - 2) % 11 = 10
      · rw [if_pos hm]
        by_cases hq : (s - 2) / 11 = 0
        · rw [if_pos hq]
          have heq : s = eB 0 := by unfold eB; omega
          exact absurd heq hs'
        · rw [if_neg hq]
          omega
      · rw [if_neg hm]
        by_cases hq : (s - 2) / 11 = 1
        · rw [if_pos hq]
          omega
        · rw [if_neg hq]
          omega

/-! ## 9. `decide` 小例（`T` 长 0 / 1 / 2） -/

example : (tailShift 0).run (2 * 0 + 1) (cfS 9 ([] : List ΓH) []) = cfS 0 [] [hz] :=
  tailShift_run [] []

example : (tailShift 1).run (2 * 1 + 1) ⟨9, [], hw, []⟩ = ⟨0, [], hz, [hw]⟩ :=
  tailShift_run [hw] []

example : (tailShift 2).run (2 * 2 + 1) ⟨9, [], hw, [hx]⟩ = ⟨0, [], hz, [hw, hx]⟩ :=
  tailShift_run [hw, hx] []

/-! ## 10. 接上收尾相：`块 ++ T`（mulU 出口形）→ `块 ++ hz :: T` → accept -/

/-- **`tailFixThenAccept_run`**：mulU 的出口形 `⟨9, blockL, t0, ts⟩`（读头停在尾巴首格、
块在左边、状态 `9`）—— `tailShift` 把尾巴右移一格、把 `hz` 补到 terminator 位（`2|T|+1` 步），
出口状态 `0` 正好是 `streamEnd.start`，收尾相 **2 步**吃下 `hz` 接着 accept。
总步数 `2|T| + 3`，出口带子逐字 `hz :: blockL`、尾巴 `T` 原样，无附加前提。 -/
theorem tailFixThenAccept_run (L : List ΓH) (t : ΓH) (ts : List ΓH) :
    streamEnd.run 2
        ((tailShift (t :: ts).length).run (2 * (t :: ts).length + 1) ⟨9, L, t, ts⟩)
      = cfH 9 (hz :: L) (t :: ts) := by
  rw [show (⟨9, L, t, ts⟩ : Cfg ℕ ΓH) = cfS 9 L (t :: ts) from rfl, tailShift_run]
  exact PvsNP.EvalTail.scan_list_tail [] (by simp) L (t :: ts)

/-- 停放判据：`tailFixThenAccept_run` 的出口确实是接受态（`streamEnd.accept = 9`）。 -/
theorem tailFixThenAccept_halted (L : List ΓH) (t : ΓH) (ts : List ΓH) :
    streamEnd.halted
      (streamEnd.run 2
        ((tailShift (t :: ts).length).run (2 * (t :: ts).length + 1) ⟨9, L, t, ts⟩)) := by
  rw [tailFixThenAccept_run]
  exact Or.inl rfl

/-! ## 11. `seamShiftThenEval_run`：E 侧出口 →（`polyEvalTail_run`）→ accept -/

/-- **`seamShiftThenEval_run`**：`seamSh_run` 的出口正好是 `roundInT 1 (mb+1)` 的尾巴入口
（`a = 1, n = mb+1, T = hw :: r, L' = hw^{ns} ++ (hz :: L)`），接上尾巴保持迭代 + 收尾
（`polyEvalTail_run`，唯一前提 `hIter`）后一路到 accept。这就是 E18 `seamThenEval_run` 的
E19 命名版；`hIter` 的缺口由 §10 的 `tailFixThenAccept_run`（mulU 出口形 → hz 补齐 → accept）
在机器层封住。 -/
theorem seamShiftThenEval_run (ns mb : ℕ) (L r : List ΓH) (cs : List ℕ)
    (hIter : PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
        (PvsNP.EvalTail.roundInT 1 (mb + 1) (List.replicate ns hw ++ (hz :: L)) (hw :: r))
      = PvsNP.EvalTail.roundInT (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1) (mb + 1)
          (PvsNP.CoeffPerRound.hzPrefixFK (mb + 1) cs 1
            ++ (List.replicate ns hw ++ (hz :: L))) (hw :: r)) :
    streamEnd.halted
        (streamEnd.run (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
          (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
            (PvsNP.SeamShift.seamSh.run (ns + 2 * mb + 9)
              ⟨0, L, hz, List.replicate (ns + 1) hw
                ++ (List.replicate (mb + 3) hz ++ (hw :: r))⟩)))
    ∧ streamEnd.run (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
          (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
            (PvsNP.SeamShift.seamSh.run (ns + 2 * mb + 9)
              ⟨0, L, hz, List.replicate (ns + 1) hw
                ++ (List.replicate (mb + 3) hz ++ (hw :: r))⟩))
        = cfH 9 (hz :: (List.replicate (mb + 1) hw
            ++ (hx :: (List.replicate (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1) hw
                ++ (PvsNP.CoeffPerRound.hzPrefixFK (mb + 1) cs 1
                    ++ (List.replicate ns hw ++ (hz :: L))))))) (hw :: r) :=
  PvsNP.EvalTail.seamThenEval_run ns mb L r cs hIter

#print axioms carry_run
#print axioms back_run
#print axioms tailShift_run
#print axioms noHalt
#print axioms tailFixThenAccept_run
#print axioms seamShiftThenEval_run

end TailShift
end PvsNP
