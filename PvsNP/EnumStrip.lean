import PvsNP.EnumClose
import PvsNP.EnumTable

/-!
# T9 前置机 `stripTM`：把 `encInput m tab y` 剥成候选区

`EnumTable` 只做了**编码层**的字段分解（`encInput m tab y = 1^m ++ [false] ++ tab ++ y`），
没有机器去把前面那两段吃掉。本文件补这台前置机，并且先把「能做什么 / 不能做什么」量出来。

## 三条硬结论（先量后证）

1. **带长不下降**（§1）：`tapeLen (M.step c) ≥ tapeLen c`。于是从 `TM.init x` 出发，
   任何时刻的带长 `|left|+1+|right|` 都 ≥ `|x|`。
2. **所以「逐字接上 `padBlankTM` / `homeBlanks q y 1`」是不可能的**（§1 的两条不可能定理）：
   这两个入口的带长都比 `|encInput m tab y|` 小（差的是 `m+1+|tab|`）。这不是「还没造出来」，
   是**构造性不可能**：TM 的带子只增不减，`left = []` 又要求头在最左端。
3. **替代方案 = 空白不敏感接缝**（§2）：两格局若只差「远端空白」（`Padded`），
   则状态演化、停机时刻、接受/拒绝**逐位相同**。所以 `stripTM` 的出口只要与理想入口
   `Padded` 等价，整条链的**判定结论**就能一字不差地搬过去。

## §3 的机器（`stripTM T`）

`T` = 表段的一元段个数（真表取 `3·(k·m)`，见 `EnumTable.tabBits_length`）。三段：

* **计数段**：跳过 `1^m`（读 `false` 止）—— 同时**不需要知道 `m`**（读终止符就够）；
* **表段**：跳过 `T` 段一元（每段「读到 `false` 为止」），落在候选段第一位；
* **擦除**：从候选段往回走，把扫过的前缀全写成空白（`none`）；走出左端后向右扫回
  「第一个非空白」= 候选段第一位。**这一步不需要知道走了多少格**。

出口 `⟨accept, none^p, y₀, pack y.tail⟩`（`p = m+1+|tab|`）与 `homeBlanks accept y 0`
只差远端 `p-1` 格空白 ⇒ `Padded` ⇒ 后面 `padBlankTM ▸ loopTM(Bpar)` 的判断原样成立。

判据：零 sorry；公理只有 `propext / Classical.choice / Quot.sound`；`#eval` 在 §6 真跑。
-/

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

/-! ## 1. 带长单调 —— 为什么逐字对齐不可能 -/

/-- 带长：`|左文| + 1 + |右文|`（含头那一格）。 -/
def tapeLen {Q : Type} (c : Cfg Q (Option Bool)) : ℕ := c.left.length + 1 + c.right.length

/-- **一步不缩短带子**（三步方向分别看：左移/右移要么原地吞掉一格、要么在远端多写一格）。 -/
theorem step_tapeLen_le {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (c : Cfg Q (Option Bool)) : tapeLen c ≤ tapeLen (M.step c) := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted (⟨q, l, a, r⟩ : Cfg Q (Option Bool))
  · rw [TM.step, if_pos h]
  · rcases hδ : M.δ q a with ⟨s, g, d⟩
    rw [TM.step, if_neg h, hδ]
    cases d with
    | stay => simp [TM.move, tapeLen]
    | left =>
      cases l with
      | nil => simp [TM.move, tapeLen]
      | cons b l' => simp [TM.move, tapeLen]; omega
    | right =>
      cases r with
      | nil => simp [TM.move, tapeLen]
      | cons b r' => simp [TM.move, tapeLen]; omega

/-- 跑 `k` 步也不缩短（归纳）。 -/
theorem run_tapeLen_le {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (k : ℕ)
    (c : Cfg Q (Option Bool)) : tapeLen c ≤ tapeLen (M.run k c) := by
  induction k generalizing c with
  | zero => simp [TM.run]
  | succ k ih =>
    show tapeLen c ≤ tapeLen (M.run k (M.step c))
    exact le_trans (step_tapeLen_le M c) (ih (M.step c))

/-- `TM.init` 的带长 = 输入长度（输入非空时）。 -/
theorem init_tapeLen {Q : Type} (M : TM Q (Option Bool)) (b : Bool) (bs : List Bool) :
    tapeLen (M.init (b :: bs)) = bs.length + 1 := by
  simp [TM.init, tapeLen]
  omega

/-- **任何机器从 `TM.init x` 出发都跑不出比 `x` 短的带子**（`x` 非空）。 -/
theorem run_tapeLen_init {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {x : List Bool} (hx : x ≠ []) (k : ℕ) : x.length ≤ tapeLen (M.run k (M.init x)) := by
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hx
  have h1 : tapeLen (M.init (b :: bs)) = bs.length + 1 := init_tapeLen M b bs
  have h2 := run_tapeLen_le M k (M.init (b :: bs))
  rw [h1] at h2
  simpa using h2

/-- **（不可能之一）头回到最左端的出口带子不可能比输入短**：`left = []` 时
`右文长度 + 1 ≥ |x|`。`padBlankTM.init` 的入口正是这种形状，所以从编码输入出发接不上。 -/
theorem leftEmpty_rightLen {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {x : List Bool} (hx : x ≠ []) (k : ℕ) (q : Q) (a : Option Bool) (r : List (Option Bool))
    (h : M.run k (M.init x) = ⟨q, [], a, r⟩) : x.length ≤ r.length + 1 := by
  have h1 := run_tapeLen_init M hx k
  rw [h] at h1
  simp only [tapeLen, List.length_nil, Nat.zero_add] at h1
  omega

/-- `pack` 不改长度。 -/
theorem pack_length (bs : List Bool) : (pack bs).length = bs.length := by
  simp [pack]

/-- **（不可能之二）`homeBlanks q y 1`（T7 循环的入口）从编码输入出发根本到不了**。
它的带长是 `|y| + 2`，而编码输入的带长是 `m + 1 + |tab| + |y|`；只要
`2 ≤ m + tab.length` 就矛盾。**这是「带子只增不减」的构造性封锁，不是缺一台机器。** -/
theorem unreachable_loopEntry {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (m : ℕ) (tab y : List Bool) (hy : y ≠ []) (hmt : 2 ≤ m + tab.length)
    (k : ℕ) (q : Q) : M.run k (M.init (encInput m tab y)) ≠ homeBlanks q y 1 := by
  have hx : encInput m tab y ≠ [] := by
    intro h
    have h1 : (encInput m tab y).length = 0 := by rw [h]; rfl
    rw [encInput_length] at h1
    have h0 : 0 < y.length := List.length_pos_of_ne_nil hy
    omega
  intro he
  have h1 : (encInput m tab y).length ≤ tapeLen (homeBlanks q y 1) := by
    rw [← he]
    exact run_tapeLen_init M hx k
  have h2 : tapeLen (homeBlanks q y 1) = y.length + 2 := by
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hy
    simp [homeBlanks, homeAt, homeT, tapeLen, pack]
    omega
  rw [h2, encInput_length] at h1
  omega
/-- **（不可能之二·补空白机入口版）** `⟨q, [], some b, pack bs⟩`（`padBlankTM.init` 的形状）
从编码输入出发也接不上：那是「头在最左端 + 右文只有候选」，带长 `|bs|+1`。 -/
theorem unreachable_padEntry {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (m : ℕ) (hm : 1 ≤ m) (tab y : List Bool) (hy : y ≠ []) (k : ℕ) (q : Q)
    (b : Bool) (bs : List Bool) (hlen : bs.length = y.length - 1) :
    M.run k (M.init (encInput m tab y)) ≠ ⟨q, [], some b, pack bs⟩ := by
  have hx : encInput m tab y ≠ [] := by
    intro h
    have h1 : (encInput m tab y).length = 0 := by rw [h]; rfl
    rw [encInput_length] at h1
    have h0 : 0 < y.length := List.length_pos_of_ne_nil hy
    omega
  intro he
  have h1 : (encInput m tab y).length ≤ bs.length + 1 := by
    have h2 := leftEmpty_rightLen M hx k q (some b) (pack bs) he
    simpa [pack_length, hlen] using h2
  rw [encInput_length] at h1
  omega

/-! ## 2. 空白不敏感：`Padded` 等价 -/

/-- 「只在远端多几格空白」：状态、头一致，左文/右文各只差一段接在**远端**的 `none`。
这正是「物理带子一样、只是多记了几格已访问的空白」的情形。 -/
def Padded {Q : Type} (c c' : Cfg Q (Option Bool)) : Prop :=
  c'.state = c.state ∧ c'.head = c.head ∧
    ∃ p q : ℕ, c'.left = c.left ++ List.replicate p none ∧
      c'.right = c.right ++ List.replicate q none

theorem padded_refl {Q : Type} (c : Cfg Q (Option Bool)) : Padded c c :=
  ⟨rfl, rfl, 0, 0, by simp, by simp⟩

/-- 没停机时的一步展开（δ 的三元组）。 -/
theorem step_of_not_halted {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) {q : Q}
    {l : List (Option Bool)} {a : Option Bool} {r : List (Option Bool)}
    (hh : ¬M.halted (⟨q, l, a, r⟩ : Cfg Q (Option Bool))) :
    M.step (⟨q, l, a, r⟩ : Cfg Q (Option Bool)) =
      (match M.δ q a with | (s, g, d) => M.move s l g r d) := by
  conv_lhs => rw [TM.step]
  rw [if_neg hh]

/-- 一步仍然保持 `Padded`（`blank = none` 的机器；三个方向分别核）。 -/
theorem padded_step {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : Padded c c') :
    Padded (M.step c) (M.step c') := by
  obtain ⟨q, l, a, r⟩ := c
  obtain ⟨q', l', a', r'⟩ := c'
  obtain ⟨hst, hhd, p, qq, hl, hr⟩ := h
  have hst' : q' = q := hst
  have hhd' : a' = a := hhd
  have hl' : l' = l ++ List.replicate p none := hl
  have hr' : r' = r ++ List.replicate qq none := hr
  rw [hst', hhd', hl', hr']
  by_cases hh : M.halted (⟨q, l, a, r⟩ : Cfg Q (Option Bool))
  · have hh' : M.halted (⟨q, l ++ List.replicate p none, a,
        r ++ List.replicate qq none⟩ : Cfg Q (Option Bool)) := hh
    rw [TM.step_of_halted M hh, TM.step_of_halted M hh']
    exact ⟨rfl, rfl, p, qq, rfl, rfl⟩
  · have hh' : ¬M.halted (⟨q, l ++ List.replicate p none, a,
        r ++ List.replicate qq none⟩ : Cfg Q (Option Bool)) := hh
    rw [step_of_not_halted M hh, step_of_not_halted M hh']
    rcases hδ : M.δ q a with ⟨s, g, d⟩
    show Padded (M.move s l g r d) (M.move s (l ++ List.replicate p none) g
      (r ++ List.replicate qq none) d)
    cases d with
    | stay => exact ⟨rfl, rfl, p, qq, by simp [TM.move, List.replicate_succ, List.nil_append], by simp [TM.move, List.replicate_succ, List.nil_append]⟩
    | right =>
      cases r with
      | nil =>
        cases qq with
        | zero => exact ⟨rfl, rfl, p, 0, by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append], by simp [TM.move, List.replicate_succ, List.nil_append]⟩
        | succ qq' =>
          refine ⟨rfl, by simp [TM.move, hbl, List.replicate_succ, List.nil_append], p, qq', by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append], by simp [TM.move, List.replicate_succ, List.nil_append]⟩
      | cons b r' =>
        exact ⟨rfl, rfl, p, qq, by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append], by simp [TM.move, List.replicate_succ, List.nil_append]⟩
    | left =>
      cases l with
      | nil =>
        cases p with
        | zero => exact ⟨rfl, rfl, 0, qq, by simp [TM.move, List.replicate_succ, List.nil_append], by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩
        | succ p' =>
          refine ⟨rfl, by simp [TM.move, hbl, List.replicate_succ, List.nil_append], p', qq, by simp [TM.move, List.replicate_succ, List.nil_append], by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩
      | cons b l' =>
        exact ⟨rfl, rfl, p, qq, by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append], by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩

/-- 跑 `k` 步仍保持 `Padded`。 -/
theorem padded_run {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : Padded c c') (k : ℕ) :
    Padded (M.run k c) (M.run k c') := by
  induction k with
  | zero => simpa [TM.run] using h
  | succ k ih => rw [TM.run_succ, TM.run_succ]; exact padded_step M hbl ih

/-- `Padded` ⇒ 每一步之后**状态逐位相同**（判定结论可以直接搬）。 -/
theorem padded_run_state {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : Padded c c') (k : ℕ) :
    (M.run k c').state = (M.run k c).state :=
  (padded_run M hbl h k).1

/-- `Padded` ⇒ 停机时刻也一致。 -/
theorem padded_halted_iff {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : Padded c c') (k : ℕ) :
    M.halted (M.run k c') ↔ M.halted (M.run k c) := by
  have hst := padded_run_state M hbl h k
  simp only [TM.halted, hst]

/-- 左文 `[none]` 与 `none^p`（`p ≥ 1`）只差远端空白。 -/
theorem padded_home_left {Q : Type} (q : Q) (a : Option Bool) (r : List (Option Bool))
    {p : ℕ} (hp : 1 ≤ p) :
    Padded (⟨q, [none], a, r⟩ : Cfg Q (Option Bool)) ⟨q, List.replicate p none, a, r⟩ := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  exact ⟨rfl, rfl, p', 0, by simp [List.replicate_succ], by simp⟩

end EnumLoop
end PvsNP
namespace PvsNP
namespace EnumLoop

open PvsNP.Count

/-! ## 3. 剥段机 `stripTM`（边擦边走：不需要回程、不需要知道走了多远） -/

/-- 状态索引进 `Fin (T+6)`（超界饱和，用不到）。 -/
def fidx (T k : ℕ) : Fin (T + 6) := ⟨min k (T + 5), by
  have h := Nat.min_le_right k (T + 5); omega⟩

theorem fidx_val {T k : ℕ} (hk : k ≤ T + 5) : (fidx T k).val = k := Nat.min_eq_left hk

/-- **剥段机**。状态：`0` 接受、`1` 拒绝（死）、`2` 扫计数段、`5+j`（`0 ≤ j < T`）
扫第 `j+1` 段表；`3 / 4` 备用。规则一律「写空白、右移」，段尾的 `false` 顺手把计数器推一格；
第 `T` 段的 `false` 之后直接进接受态（此时头已落在候选段第一位）。 -/
def stripTM (T : ℕ) : TM (Fin (T + 6)) (Option Bool) where
  start := fidx T 2
  accept := fidx T 0
  reject := fidx T 1
  blank := none
  inp := some
  δ := fun q g =>
    if q.val = 2 then
      (if g = some true then (fidx T 2, none, Dir.right) else (fidx T 5, none, Dir.right))
    else if 5 ≤ q.val ∧ q.val < 5 + T then
      (if g = some true then (fidx T q.val, none, Dir.right)
       else (fidx T (if q.val + 1 = 5 + T then 0 else q.val + 1), none, Dir.right))
    else (fidx T q.val, g, Dir.stay)

theorem strip_blank (T : ℕ) : (stripTM T).blank = none := rfl

theorem strip_start (T : ℕ) : (stripTM T).start = fidx T 2 := rfl

theorem strip_accept (T : ℕ) : (stripTM T).accept = fidx T 0 := rfl

theorem strip_reject (T : ℕ) : (stripTM T).reject = fidx T 1 := rfl

theorem strip_accept_ne_reject (T : ℕ) : (stripTM T).accept ≠ (stripTM T).reject := by
  intro h
  have h2 := congrArg Fin.val h
  rw [strip_accept, strip_reject, fidx_val (by omega : 0 ≤ T + 5),
    fidx_val (by omega : 1 ≤ T + 5)] at h2
  omega

/-- 计数段 `2` 的规则。 -/
theorem strip_delta_count (T : ℕ) (g : Option Bool) :
    (stripTM T).δ (fidx T 2) g =
      (if g = some true then (fidx T 2, none, Dir.right) else (fidx T 5, none, Dir.right)) := by
  have hv : (fidx T 2).val = 2 := fidx_val (by omega)
  simp only [stripTM, hv]
  simp

/-- 第 `j+1` 段（`j + 1 < T`）的规则：段尾推进到下一段。 -/
theorem strip_delta_seg (T : ℕ) {j : ℕ} (hj : j + 1 < T) (g : Option Bool) :
    (stripTM T).δ (fidx T (5 + j)) g =
      (if g = some true then (fidx T (5 + j), none, Dir.right)
       else (fidx T (5 + j + 1), none, Dir.right)) := by
  have hv : (fidx T (5 + j)).val = 5 + j := fidx_val (by omega)
  have h2 : ¬(5 + j = 2) := by omega
  have hlo : 5 ≤ 5 + j := by omega
  have hhi : 5 + j < 5 + T := by omega
  have hlast : ¬(5 + j + 1 = 5 + T) := by omega
  have h3 : ¬(5 + j = 3) := by omega
  simp only [stripTM, hv]
  simp only [if_neg h2, if_neg h3, if_pos (show 5 ≤ 5 + j ∧ 5 + j < 5 + T from ⟨hlo, hhi⟩),
    if_neg hlast, if_false]

/-- 最后一段（`j + 1 = T`）的规则：段尾直接进接受态。 -/
theorem strip_delta_last (T : ℕ) {j : ℕ} (hj : j + 1 = T) (g : Option Bool) :
    (stripTM T).δ (fidx T (5 + j)) g =
      (if g = some true then (fidx T (5 + j), none, Dir.right)
       else (fidx T 0, none, Dir.right)) := by
  have hv : (fidx T (5 + j)).val = 5 + j := fidx_val (by omega)
  have h2 : ¬(5 + j = 2) := by omega
  have hlo : 5 ≤ 5 + j := by omega
  have hhi : 5 + j < 5 + T := by omega
  have hlast : 5 + j + 1 = 5 + T := by omega
  have h3 : ¬(5 + j = 3) := by omega
  simp only [stripTM, hv]
  simp only [if_neg h2, if_neg h3, if_pos (show 5 ≤ 5 + j ∧ 5 + j < 5 + T from ⟨hlo, hhi⟩),
    if_pos hlast, if_false]


/-- 一段扫描的一步：`some true` 留在 `q`，否则转 `nxt`；两支都写 `none`、右移。 -/
theorem strip_scan_step (T : ℕ) (q nxt : Fin (T + 6))
    (hacc : q ≠ (stripTM T).accept) (hrej : q ≠ (stripTM T).reject)
    (hδ : ∀ g : Option Bool,
      (stripTM T).δ q g = if g = some true then (q, none, Dir.right) else (nxt, none, Dir.right))
    (L : List (Option Bool)) (x y : Option Bool) (R : List (Option Bool)) :
    (stripTM T).step ⟨q, L, x, y :: R⟩ =
      ⟨(if x = some true then q else nxt), none :: L, y, R⟩ := by
  have hnh : ¬(stripTM T).halted (⟨q, L, x, y :: R⟩ : Cfg (Fin (T + 6)) (Option Bool)) := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [step_of_not_halted _ hnh, hδ x]
  simp only []
  by_cases hx : x = some true
  · simp only [if_pos hx, TM.move]
  · simp only [if_neg hx, TM.move]

/-- `replicate n a ++ a :: L = replicate (n+1) a ++ L`。 -/
theorem replicate_succ_append {α : Type} (n : ℕ) (a : α) (L : List α) :
    List.replicate n a ++ a :: L = List.replicate (n + 1) a ++ L := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, List.cons_append, ih]

/-- 一元段永不为空。 -/
theorem unary_ne_nil (n : ℕ) : CodeBits.unary n ≠ [] := by
  simp [CodeBits.unary]

/-- 一元段拆成「首格 + 其余」（段非空）。 -/
theorem unary_exists_cons (n : ℕ) : ∃ a as, CodeBits.unary n = a :: as := by
  cases h : CodeBits.unary n with
  | nil => exact absurd h (unary_ne_nil n)
  | cons a as => exact ⟨a, as, rfl⟩

/-- **通用「边擦边走一段一元」**：跳过一个 `1^n 0`，`n+1` 步后头落在段后一格，前段全写空白。 -/
theorem strip_seg_cons (T : ℕ) (q nxt : Fin (T + 6))
    (hacc : q ≠ (stripTM T).accept) (hrej : q ≠ (stripTM T).reject)
    (hδ : ∀ g : Option Bool,
      (stripTM T).δ q g = if g = some true then (q, none, Dir.right) else (nxt, none, Dir.right)) :
    ∀ (n : ℕ) (L : List (Option Bool)) (c : Bool) (cs : List Bool) (a : Bool) (as : List Bool),
      CodeBits.unary n = a :: as →
      (stripTM T).run (n + 1) ⟨q, L, some a, pack (as ++ c :: cs)⟩ =
        ⟨nxt, List.replicate (n + 1) none ++ L, some c, pack cs⟩ := by
  intro n
  induction n with
  | zero =>
    intro L c cs a as h
    rw [show CodeBits.unary 0 = [false] from rfl] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rw [List.nil_append, pack_cons]
    rw [show (0 : ℕ) + 1 = 1 from rfl,
      show (stripTM T).run 1 ⟨q, L, some false, some c :: pack cs⟩ =
        (stripTM T).step ⟨q, L, some false, some c :: pack cs⟩ from rfl]
    rw [strip_scan_step T q nxt hacc hrej hδ L (some false) (some c) (pack cs)]
    simp
  | succ n ih =>
    intro L c cs a as h
    have hu : CodeBits.unary (n + 1) = true :: CodeBits.unary n := by
      simp [CodeBits.unary, List.replicate_succ]
    rw [hu] at h
    obtain ⟨a0, as0, h0⟩ := unary_exists_cons n
    rw [h0] at h
    obtain ⟨ha, has⟩ := List.cons.inj h
    subst ha
    subst has
    have hstep : (stripTM T).run 1 ⟨q, L, some true, pack ((a0 :: as0) ++ c :: cs)⟩ =
        ⟨q, none :: L, some a0, pack (as0 ++ c :: cs)⟩ := by
      show (stripTM T).step ⟨q, L, some true, pack ((a0 :: as0) ++ c :: cs)⟩ = _
      rw [List.cons_append, pack_cons]
      rw [strip_scan_step T q nxt hacc hrej hδ L (some true) (some a0) (pack (as0 ++ c :: cs))]
      simp
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, TM.run_add, hstep,
      ih (none :: L) c cs a0 as0 h0]
    rw [show 1 + (n + 1) = n + 1 + 1 by omega]
    simp [replicate_succ_append]

/-- `fidx` 在「不饱和」时是单射。 -/
theorem fidx_inj {T k l : ℕ} (hk : k ≤ T + 5) (hl : l ≤ T + 5)
    (h : fidx T k = fidx T l) : k = l := by
  have h2 := congrArg Fin.val h
  rwa [fidx_val hk, fidx_val hl] at h2

/-- `fidx T (5+j)` 既不是接受态也不是拒绝态。 -/
theorem fidx_five_ne_zero (T j : ℕ) : fidx T (5 + j) ≠ fidx T 0 := by
  intro h
  have h2 := congrArg Fin.val h
  simp only [fidx] at h2
  omega

theorem fidx_five_ne_one (T j : ℕ) : fidx T (5 + j) ≠ fidx T 1 := by
  intro h
  have h2 := congrArg Fin.val h
  simp only [fidx] at h2
  omega

theorem fidx_two_ne_zero (T : ℕ) : fidx T 2 ≠ fidx T 0 := by
  intro h
  have h2 := congrArg Fin.val h
  simp only [fidx] at h2
  omega

theorem fidx_two_ne_one (T : ℕ) : fidx T 2 ≠ fidx T 1 := by
  intro h
  have h2 := congrArg Fin.val h
  simp only [fidx] at h2
  omega

theorem flatMap_unary_ne_nil : ∀ l : List ℕ, l ≠ [] → l.flatMap CodeBits.unary ≠ [] := by
  intro l hl h
  cases l with
  | nil => exact hl rfl
  | cons x xs =>
    rw [List.flatMap_cons] at h
    exact unary_ne_nil x (List.append_eq_nil_iff.1 h).1

/-- 非空段表的位串非空（拆成首格 + 其余）。 -/
theorem unary_exists_cons_flatMap (l : List ℕ) (hl : l ≠ []) :
    ∃ a as, l.flatMap CodeBits.unary = a :: as := by
  have hne := flatMap_unary_ne_nil l hl
  cases h : l.flatMap CodeBits.unary with
  | nil => exact absurd h hne
  | cons a as => exact ⟨a, as, rfl⟩

/-- **跳过整张表**：从 `5+j`（`j` 段已过）起，`l` 是剩余段（`j + |l| = T`），最后落在接受态。 -/
theorem strip_segs_run (T : ℕ) :
    ∀ (l : List ℕ) (j : ℕ), l ≠ [] → j + l.length = T →
      ∀ (L : List (Option Bool)) (c : Bool) (cs : List Bool) (a : Bool) (as : List Bool),
        l.flatMap CodeBits.unary = a :: as →
        (stripTM T).run (l.sum + l.length) ⟨fidx T (5 + j), L, some a, pack (as ++ c :: cs)⟩ =
          ⟨fidx T 0, List.replicate (l.sum + l.length) none ++ L, some c, pack cs⟩ := by
  intro l
  induction l with
  | nil => intro j hl; exact absurd rfl hl
  | cons n l' ih =>
    intro j hl hjL L c cs a as hblk
    rw [List.flatMap_cons] at hblk
    obtain ⟨a0, as0, h0⟩ := unary_exists_cons n
    rw [h0, List.cons_append] at hblk
    obtain ⟨rfl, rfl⟩ := List.cons.inj hblk
    cases l' with
    | nil =>
      have hjT : j + 1 = T := by have := hjL; simpa using this
      have hδ := strip_delta_last T hjT
      simp only [List.flatMap_nil, List.append_nil]
      rw [show (n :: ([] : List ℕ)).sum + (n :: ([] : List ℕ)).length = n + 1 by simp]
      rw [strip_seg_cons T (fidx T (5 + j)) (fidx T 0)
        (by rw [strip_accept]; exact fidx_five_ne_zero T j)
        (by rw [strip_reject]; exact fidx_five_ne_one T j) hδ n L c cs a0 as0 h0]
    | cons n2 l2' =>
      have hjT : j + 1 < T := by
        have h1 : (n :: n2 :: l2').length = 2 + l2'.length := by simp; omega
        have := hjL; rw [h1] at this; omega
      have hδ := strip_delta_seg T hjT
      obtain ⟨a1, as1, h1⟩ := unary_exists_cons_flatMap (n2 :: l2') (List.cons_ne_nil n2 l2')
      have hstep := strip_seg_cons T (fidx T (5 + j)) (fidx T (5 + j + 1))
        (by rw [strip_accept]; exact fidx_five_ne_zero T j)
        (by rw [strip_reject]; exact fidx_five_ne_one T j) hδ n L a1 (as1 ++ c :: cs) a0 as0 h0
      rw [show (n :: n2 :: l2').sum + (n :: n2 :: l2').length
          = (n + 1) + ((n2 :: l2').sum + (n2 :: l2').length) by
        simp only [List.sum_cons, List.length_cons]; ring]
      rw [TM.run_add, h1]
      have hpack : pack (as0 ++ a1 :: as1 ++ c :: cs) = pack (as0 ++ a1 :: (as1 ++ c :: cs)) := by
        exact congrArg pack (by simp)
      rw [hpack, hstep]
      rw [show (5 + j + 1 : ℕ) = 5 + (j + 1) by omega]
      rw [ih (j + 1) (List.cons_ne_nil n2 l2')
        (by simp only [List.length_cons] at hjL ⊢; omega) (List.replicate (n + 1) none ++ L)
        c cs a1 as1 h1]
      simp only [List.replicate_add, Nat.add_comm (n + 1) ((n2 :: l2').sum + (n2 :: l2').length),
        List.append_assoc]

/-! ## 4. 计数段：`1^m` 扫到终止符 -/

/-- 计数段读 `true` 的一步（写空白、右移、状态不动）。 -/
theorem strip_step_true (T : ℕ) (L : List (Option Bool)) (y : Option Bool)
    (R : List (Option Bool)) :
    (stripTM T).step (⟨fidx T 2, L, some true, y :: R⟩ : Cfg (Fin (T + 6)) (Option Bool)) =
      ⟨fidx T 2, none :: L, y, R⟩ := by
  rw [strip_scan_step T (fidx T 2) (fidx T 5) (fidx_two_ne_zero T) (fidx_two_ne_one T)
    (strip_delta_count T) L (some true) y R]
  simp

/-- 计数段读终止符 `false` 的一步（进第一段）。 -/
theorem strip_step_false (T : ℕ) (L : List (Option Bool)) (y : Option Bool)
    (R : List (Option Bool)) :
    (stripTM T).step (⟨fidx T 2, L, some false, y :: R⟩ : Cfg (Fin (T + 6)) (Option Bool)) =
      ⟨fidx T 5, none :: L, y, R⟩ := by
  rw [strip_scan_step T (fidx T 2) (fidx T 5) (fidx_two_ne_zero T) (fidx_two_ne_one T)
    (strip_delta_count T) L (some false) y R]
  simp

/-- **计数段整段**：从左端第一格 `true` 起，扫掉 `m+1` 个 `true` 和那个 `false`（共 `m+2` 步），
头落到下一段第一位；扫过的全写空白。 -/
theorem strip_count_run (T : ℕ) (L : List (Option Bool)) (m : ℕ)
    (x : Option Bool) (xs : List (Option Bool)) :
    (stripTM T).run (m + 2)
      (⟨fidx T 2, L, some true, List.replicate m (some true) ++ some false :: x :: xs⟩ :
        Cfg (Fin (T + 6)) (Option Bool)) =
      ⟨fidx T 5, List.replicate (m + 2) none ++ L, x, xs⟩ := by
  induction m generalizing L with
  | zero =>
    show (stripTM T).step ((stripTM T).step
      (⟨fidx T 2, L, some true, some false :: x :: xs⟩ : Cfg (Fin (T + 6)) (Option Bool))) =
      (⟨fidx T 5, List.replicate 2 none ++ L, x, xs⟩ : Cfg (Fin (T + 6)) (Option Bool))
    rw [strip_step_true T L (some false) (x :: xs)]
    rw [strip_step_false T (none :: L) x xs]
    simp
  | succ m ih =>
    show (stripTM T).run (m + 2)
      ((stripTM T).step (⟨fidx T 2, L, some true,
        some true :: (List.replicate m (some true) ++ some false :: x :: xs)⟩ :
        Cfg (Fin (T + 6)) (Option Bool))) = _
    rw [strip_step_true T L (some true) (List.replicate m (some true) ++ some false :: x :: xs)]
    rw [ih (none :: L)]
    rw [show (m + 1) + 2 = (m + 2) + 1 by omega]
    rw [← replicate_succ_append (m + 2) none L]

/-! ## 5. 剥段机本体：`encInput m tab y` → 候选区 -/

/-- **剥段机主定理**：从「一元 `m` 段 + 终止符 + 表段（`l` 段的编码）+ 候选 `c :: cs`」
的第一格出发，`(m+1) + (表长 + 段数)` 步后只剩候选区，头停在候选第一位，
前面全部是真实空白（带子**没有**变短——是「内容抹掉 + 头定位」）。 -/
theorem strip_encInput_run (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    (stripTM l.length).run ((m + 1) + (l.sum + l.length))
      (⟨fidx l.length 2, [], some true,
        List.replicate (m - 1) (some true) ++ some false :: some a :: (pack as ++ some c :: pack cs)⟩ :
        Cfg (Fin (l.length + 6)) (Option Bool)) =
      ⟨fidx l.length 0, List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩ := by
  have hcnt := strip_count_run (l.length) [] (m - 1) (some a) (pack as ++ some c :: pack cs)
  have hm1 : (m - 1) + 2 = m + 1 := by omega
  rw [show (m + 1) + (l.sum + l.length) = ((m - 1) + 2) + (l.sum + l.length) by omega,
    TM.run_add, hcnt, List.append_nil]
  have hpk : pack as ++ some c :: pack cs = pack (as ++ c :: cs) := by
    rw [pack_append, pack_cons]
  rw [hpk]
  have hsegs := strip_segs_run (l.length) l 0 hl (by simp : 0 + l.length = l.length)
    (List.replicate ((m - 1) + 2) none) c cs a as htab
  rw [hsegs]
  refine congrArg (fun L' => (⟨fidx l.length 0, L', some c, pack cs⟩ :
    Cfg (Fin (l.length + 6)) (Option Bool))) ?_
  rw [hm1, Nat.add_comm (m + 1) (l.sum + l.length),
    List.replicate_add (l.sum + l.length) (m + 1), List.replicate_add l.sum l.length]

/-- `TM.init` 落到剥段机入口（带子逐字对齐：`init` 的右文就是 `pack` 出来的格子）。 -/
theorem strip_init_eq (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (a : Bool) (as : List Bool)
    (c : Bool) (cs : List Bool) (htab : l.flatMap CodeBits.unary = a :: as) :
    (stripTM l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)) =
      (⟨fidx l.length 2, [], some true,
        List.replicate (m - 1) (some true) ++ some false ::
          some a :: (pack as ++ some c :: pack cs)⟩ : Cfg (Fin (l.length + 6)) (Option Bool)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [encInput_segments, htab]
  simp only [stripTM, TM.init, List.replicate_succ, List.cons_append, List.map_append,
    List.map_cons, List.map_nil, List.map_replicate, List.nil_append, pack_append, pack_cons,
    pack, Nat.add_sub_cancel, List.append_assoc, List.singleton_append]

/-- **剥段机从 `TM.init (encInput …)` 真跑**（不是从「理想入口」假设的）。 -/
theorem strip_init_run (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    (stripTM l.length).run ((m + 1) + (l.sum + l.length))
      ((stripTM l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs))) =
      ⟨fidx l.length 0, List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩ := by
  rw [strip_init_eq m hm l a as c cs htab]
  exact strip_encInput_run m hm l hl a as c cs htab

/-- **接缝**：出口只是「左端多 `K` 格真空白」，与理想入口 `⟨accept, [], some c, pack cs⟩`
`Padded` 等价 —— 判定结论可以整段搬过去（`padded_run_state` / `padded_halted_iff`）。 -/
theorem strip_exit_padded (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    Padded (⟨fidx l.length 0, [], some c, pack cs⟩ : Cfg (Fin (l.length + 6)) (Option Bool))
      ((stripTM l.length).run ((m + 1) + (l.sum + l.length))
        ((stripTM l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))) := by
  rw [strip_init_run m hm l hl a as c cs htab]
  refine ⟨rfl, rfl, (m + 1) + (l.sum + l.length), 0, by simp, by simp⟩

/-! ## 6. 真跑（`#eval`）：`m = 1`、`m = 2` -/

/-- 看形状用：`(状态值, 左文长度, 头符号, 右文)`。 -/
def probe {Q : Type} (v : Q → ℕ) (c : Cfg Q (Option Bool)) :
    ℕ × ℕ × Option Bool × List (Option Bool) :=
  (v c.state, c.left.length, c.head, c.right)

/- m = 1、表段 `[1]`（`tab = 1,0`）、候选 `[true]`：应落在接受态、左文 4 格空白、头在 `some true`。 -/
#eval (let l : List ℕ := [1]
       let tab := l.flatMap CodeBits.unary
       let M := stripTM l.length
       let out := M.run ((1 + 1) + (l.sum + l.length)) (M.init (encInput 1 tab [true]))
       (probe Fin.val out, decide (M.halted out), M.accept.val))

/- m = 2、表段 `[1,0]`（`tab = 1,0,0`）、候选 `[false,true]`：左文 6 格空白、头在 `some false`、
右文 `[some true]`。 -/
#eval (let l : List ℕ := [1, 0]
       let tab := l.flatMap CodeBits.unary
       let M := stripTM l.length
       let out := M.run ((2 + 1) + (l.sum + l.length)) (M.init (encInput 2 tab [false, true]))
       (probe Fin.val out, decide (M.halted out), M.accept.val))

/-! ## 7. 接缝：出口 = `closeTM` 入口的「多几格远端空白」版 -/

/-- 剥段机出口那条带子，喂给 `closeTM` 就是「`init (c :: cs)` 再往左多 `K` 格真实空白」。
`closeTM B` 的空白是 `none`，于是 `padded_run` 说：从这条带子跑，**每一步的状态**
与从理想入口 `init (c :: cs)` 跑**逐位相同** —— 判定结论原样搬过去。 -/
theorem strip_handoff_padded {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (l : List ℕ) (c : Bool) (cs : List Bool) :
    Padded ((closeTM B).init (c :: cs))
      (⟨(closeTM B).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) := by
  refine ⟨rfl, rfl, (m + 1) + (l.sum + l.length), 0, ?_, ?_⟩
  · simp [closeTM, TM.seq, TM.init, padBlankTM]
  · simp [closeTM, TM.seq, TM.init, pack, padBlankTM]

/-- **判定搬运**：`closeTM B` 从理想入口跑 `N` 步到状态 `s`，则从剥段机出口那条
（多 `K` 格远端空白的）带子跑同样 `N` 步，状态也是 `s`。**这一步不需要重做任何计算。** -/
theorem strip_exit_run_state {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (hbl : (closeTM B).blank = none)
    (m : ℕ) (l : List ℕ) (c : Bool) (cs : List Bool) (N : ℕ) :
    ((closeTM B).run N
        ⟨(closeTM B).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩).state =
      ((closeTM B).run N ((closeTM B).init (c :: cs))).state := by
  exact padded_run_state (closeTM B) hbl (strip_handoff_padded B m l c cs) N

/-! ## 8 中途不停机：剥段机在自己那 `K` 步里从不落 accept / reject

`TM.seq` 的 `seq_run_inl` 要求前段在这 `K` 步里**中途不停机**。这里用一条最省事的论证：
`stripTM` 每一步都「写空白 + 右移一格」，所以第 `i` 步时左文长度**最多** `i`；而一旦中途
落进停机态，格局就冻住，于是第 `K` 步的左文长度也 ≤ `i < K` —— 但 §5 已算出第 `K` 步
左文恰好 `K` 格空白。矛盾。

（`left.length` 的上界不需要「不停机」前提：停机时一步也不走，`+0 ≤ +1`。这正是这条
论证比「状态值恒 ≥ 2」的逐段归纳短的原因。） -/

/-- 任意机器一步之后，左文长度最多 +1（右移 +1；左移/原地不会更长）。 -/
theorem move_left_le {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) : (M.move s l a r d).left.length ≤ l.length + 1 := by
  cases d with
  | stay => simp [TM.move]
  | left => cases l <;> simp [TM.move] <;> omega
  | right => cases r <;> simp [TM.move] <;> omega

/-- 一步：左文长度最多 +1（停机时一步不走，更 ≤）。 -/
theorem step_left_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).left.length ≤ c.left.length + 1 := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · rw [TM.step_of_halted M h]; omega
  · rw [TM.step, if_neg h]
    obtain ⟨s, g, d, hδ⟩ : ∃ s g d, M.δ q a = (s, g, d) := ⟨_, _, _, rfl⟩
    rw [hδ]
    exact move_left_le M s l g r d

/-- 跑 `i` 步：左文长度最多 +`i`。 -/
theorem run_left_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (i : ℕ) (c : Cfg Q Γ) :
    (M.run i c).left.length ≤ c.left.length + i := by
  induction i generalizing c with
  | zero => simp [TM.run]
  | succ i ih =>
    exact le_trans (ih (M.step c)) (by have := step_left_le M c; omega)

/-- `TM.init` 的左文是空的。 -/
theorem init_left_length {Q Γ : Type} (M : TM Q Γ) (x : List Bool) :
    (M.init x).left.length = 0 := by
  cases x <;> rfl

/-- **剥段机的中途不停机（安全半句）**：`K = (m+1)+(Σ段+段数)` 步之前从不落 accept/reject。 -/
theorem strip_nonhalt (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∀ j < (m + 1) + (l.sum + l.length),
      ((stripTM l.length).run j
          ((stripTM l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).state
        ≠ (stripTM l.length).accept ∧
      ((stripTM l.length).run j
          ((stripTM l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).state
        ≠ (stripTM l.length).reject := by
  intro j hj
  set c₀ : Cfg (Fin (l.length + 6)) (Option Bool) :=
    (stripTM l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)) with hc₀
  have hK : (stripTM l.length).run ((m + 1) + (l.sum + l.length)) c₀
      = ⟨fidx l.length 0, List.replicate ((m + 1) + (l.sum + l.length)) none, some c,
          pack cs⟩ := by
    rw [hc₀]; exact strip_init_run m hm l hl a as c cs htab
  have hlenK : ((stripTM l.length).run ((m + 1) + (l.sum + l.length)) c₀).left.length
      = (m + 1) + (l.sum + l.length) := by
    rw [hK]; simp
  have hlenj : ((stripTM l.length).run j c₀).left.length ≤ j := by
    have h := run_left_le (stripTM l.length) j c₀
    rw [hc₀, init_left_length] at h
    simpa using h
  suffices hmain : ∀ s, ((stripTM l.length).run j c₀).state = s →
      s ≠ (stripTM l.length).accept ∧ s ≠ (stripTM l.length).reject by
    exact ⟨fun h => (hmain _ h).1 rfl, fun h => (hmain _ h).2 rfl⟩
  rintro s hs
  constructor
  · intro hacc
    have hst : (stripTM l.length).run ((m + 1) + (l.sum + l.length)) c₀
        = (stripTM l.length).run j c₀ := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_lt hj)
      rw [hk, TM.run_add]
      exact TM.run_of_halted (stripTM l.length) (Or.inl (hs.trans hacc)) k
    have h2 : (m + 1) + (l.sum + l.length)
        = ((stripTM l.length).run j c₀).left.length := by
      rw [← hlenK, hst]
    omega
  · intro hrej
    have hst : (stripTM l.length).run ((m + 1) + (l.sum + l.length)) c₀
        = (stripTM l.length).run j c₀ := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_lt hj)
      rw [hk, TM.run_add]
      exact TM.run_of_halted (stripTM l.length) (Or.inr (hs.trans hrej)) k
    have h2 : (m + 1) + (l.sum + l.length)
        = ((stripTM l.length).run j c₀).left.length := by
      rw [← hlenK, hst]
    omega

/-! ## 9 复合机 `stripTM ▸ closeTM B`

`TM.seq` 只要求两段**同一个带字母表**（这里都是 `Option Bool`），状态空间各自独立，所以
直接能拼：`stripCloseTM B T = (stripTM T).seq (closeTM B)`，状态类型
`Fin (T+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))`。剥段机接受后原地把带子交给 `closeTM B.start`；
那条带子是「左侧多 `K` 格真实空白」的理想入口，所以后半段的判定结论由 §2 的
`padded_run_state`（已证）原样搬过去 —— **不需要重做任何计算**。 -/

/-- 复合机：剥段 ▸（补空白 ▸ 枚举）。 -/
def stripCloseTM {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (T : ℕ) :
    TM (Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool) :=
  (stripTM T).seq (closeTM B)

/-- 右半段推进（**不需要**「不停机」前提：后段自己停机后两边都冻住，同步性照旧）。 -/
theorem seq_run_inr_any {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ Γ) (N : TM Q₂ Γ) (hbl : M.blank = N.blank) (c : Cfg Q₂ Γ) (s : ℕ) :
    (M.seq N).run s ⟨Sum.inr c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inr (N.run s c).state, (N.run s c).left, (N.run s c).head, (N.run s c).right⟩ := by
  induction s generalizing c with
  | zero => rfl
  | succ s ih =>
    rw [TM.run_succ (M := M.seq N) s, ih, TM.run_succ (M := N) s]
    by_cases hacc : (N.run s c).state = N.accept
    · have hC : (M.seq N).halted
          ⟨Sum.inr (N.run s c).state, (N.run s c).left, (N.run s c).head, (N.run s c).right⟩ :=
        Or.inl (by rw [hacc]; rfl)
      rw [TM.step_of_halted (M.seq N) hC, TM.step_of_halted N (Or.inl hacc)]
    · by_cases hrej : (N.run s c).state = N.reject
      · have hC : (M.seq N).halted
            ⟨Sum.inr (N.run s c).state, (N.run s c).left, (N.run s c).head, (N.run s c).right⟩ :=
          Or.inr (by rw [hrej]; rfl)
        rw [TM.step_of_halted (M.seq N) hC, TM.step_of_halted N (Or.inr hrej)]
      · rw [TM.seq_step_inr M N hacc hrej hbl]

/-- 剥段那 `K` 步之后的形状（交接前一刻）：还在左半边、状态是剥段机的接受态。 -/
theorem stripClose_run_K {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ((stripTM l.length).seq (closeTM B)).run ((m + 1) + (l.sum + l.length))
      (((stripTM l.length).seq (closeTM B)).init
        (encInput m (l.flatMap CodeBits.unary) (c :: cs))) =
      ⟨Sum.inl (fidx l.length 0),
        List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩ := by
  rw [TM.seq_run_inl (stripTM l.length) (closeTM B)
    (encInput m (l.flatMap CodeBits.unary) (c :: cs))
    ((m + 1) + (l.sum + l.length)) (strip_nonhalt m hm l hl a as c cs htab),
    strip_init_run m hm l hl a as c cs htab]

/-- **复合机步数账**：`K` 步剥段 + `1` 步交接 + `N` 步枚举 = `K+1+N`。
终点是「`closeTM B` 从**理想入口**跑 `N` 步」的形状，只是包在 `Sum.inr` 里。 -/
theorem stripClose_run {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (N : ℕ) :
    (stripCloseTM B l.length).run (((m + 1) + (l.sum + l.length)) + 1 + N)
        ((stripCloseTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs))) =
      ⟨Sum.inr ((closeTM B).run N ⟨(closeTM B).start,
            List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩).state,
        ((closeTM B).run N ⟨(closeTM B).start,
            List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩).left,
        ((closeTM B).run N ⟨(closeTM B).start,
            List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩).head,
        ((closeTM B).run N ⟨(closeTM B).start,
            List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩).right⟩ := by
  simp only [stripCloseTM]
  have hhandoff : ((stripTM l.length).seq (closeTM B)).run
      (((m + 1) + (l.sum + l.length)) + 1)
      (((stripTM l.length).seq (closeTM B)).init
        (encInput m (l.flatMap CodeBits.unary) (c :: cs))) =
      ⟨Sum.inr (closeTM B).start,
        List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩ := by
    rw [TM.run_succ (M := (stripTM l.length).seq (closeTM B)) ((m + 1) + (l.sum + l.length)),
      stripClose_run_K B m hm l hl a as c cs htab, ← strip_accept,
      TM.seq_step_accept (stripTM l.length) (closeTM B) _ _ _]
  rw [show ((m + 1) + (l.sum + l.length)) + 1 + N
      = (((m + 1) + (l.sum + l.length)) + 1) + N by omega, TM.run_add, hhandoff]
  exact seq_run_inr_any (stripTM l.length) (closeTM B) rfl
    ⟨(closeTM B).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩ N

/-- **判定搬运**：复合机 `K+1+N` 步后的状态 = 「`closeTM B` 从理想入口 `init (c :: cs)`
跑 `N` 步」的状态（包一层 `Sum.inr`）。中间那段 `Padded` 空白由 §2 消掉。 -/
theorem stripClose_run_state {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (N : ℕ) :
    ((stripCloseTM B l.length).run (((m + 1) + (l.sum + l.length)) + 1 + N)
      ((stripCloseTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).state
      = Sum.inr ((closeTM B).run N ((closeTM B).init (c :: cs))).state := by
  rw [stripClose_run B m hm l hl a as c cs htab N]
  exact congrArg Sum.inr (strip_exit_run_state B rfl m l c cs N)

/-- **整条链接受搬运**：`closeTM B` 从理想入口 `N` 步后接受 ⇒ 复合机从编码输入
`K+1+N` 步后接受。（`stripTM` 的带子改造、`closeTM` 的全部计算都原样继承。） -/
theorem stripClose_accepts {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (N : ℕ)
    (hacc : ((closeTM B).run N ((closeTM B).init (c :: cs))).state = (closeTM B).accept) :
    ((stripCloseTM B l.length).run (((m + 1) + (l.sum + l.length)) + 1 + N)
      ((stripCloseTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).state
      = (stripCloseTM B l.length).accept := by
  rw [stripClose_run_state B m hm l hl a as c cs htab N, hacc]
  rfl

/-- **整条链拒绝搬运**（同一条，换个落点）。 -/
theorem stripClose_rejects {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (N : ℕ)
    (hrej : ((closeTM B).run N ((closeTM B).init (c :: cs))).state = (closeTM B).reject) :
    ((stripCloseTM B l.length).run (((m + 1) + (l.sum + l.length)) + 1 + N)
      ((stripCloseTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).state
      = (stripCloseTM B l.length).reject := by
  rw [stripClose_run_state B m hm l hl a as c cs htab N, hrej]
  rfl

/-- **复合机的安全半句**：剥段那段（`K` 步内）复合机绝不停机（状态一直在左半边）。 -/
theorem stripClose_safe {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∀ j < (m + 1) + (l.sum + l.length),
      ¬(stripCloseTM B l.length).halted
        ((stripCloseTM B l.length).run j
          ((stripCloseTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))) := by
  intro j hj
  simp only [stripCloseTM]
  rw [TM.seq_run_inl (stripTM l.length) (closeTM B)
    (encInput m (l.flatMap CodeBits.unary) (c :: cs)) j
    (fun i hi => strip_nonhalt m hm l hl a as c cs htab i (by omega))]
  simp [TM.halted, TM.seq]

/-- **复合机的安全半句（含第 `K` 步）**：剥段段连“交接触发那一步”在内都不停机
（状态一直在左半边，而复合机的 accept/reject 都在右半边）。 -/
theorem stripClose_safe_le {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∀ j ≤ (m + 1) + (l.sum + l.length),
      ¬(stripCloseTM B l.length).halted
        ((stripCloseTM B l.length).run j
          ((stripCloseTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))) := by
  intro j hj
  rcases lt_or_eq_of_le hj with hlt | heq
  · exact stripClose_safe B m hm l hl a as c cs htab j hlt
  · rw [heq]
    simp only [stripCloseTM]
    rw [stripClose_run_K B m hm l hl a as c cs htab]
    simp [TM.halted, TM.seq]

/-! ## 10 `#eval`：复合机真跑（`m = 1` / `m = 2`）

剥段机本体在 §6 已经跑过；这里跑**复合机**（`stripTM ▸ closeTM demoB`），看交接那一刻的
形状和步数。`demoB` 是最简内层机（原地不动、直接接受），只为让 `Qb` 落地。 -/

/-- 演示用最简内层机：一步不走、直接接受。 -/
def demoB : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q g => (q, g, Dir.stay)

/- m = 1、表段 `[1]`、候选 `[true]`：走完 `K+1 = 5` 步应落在 `Sum.inr (Sum.inl 0)`
   （= `closeTM` 的 `start`，即补空白机入口），左文 4 格真空白，头在 `some true`。 -/
#eval (let l : List ℕ := [1]
       let tab := l.flatMap CodeBits.unary
       let M := stripCloseTM demoB l.length
       let out := M.run ((1 + 1) + (l.sum + l.length) + 1) (M.init (encInput 1 tab [true]))
       (repr out.state, out.left.length, out.head, out.right))

/- m = 2、表段 `[1,0]`、候选 `[false,true]`：`K+1 = 8` 步后 `Sum.inr (Sum.inl 0)`，
   左文 6 格空白，头在 `some false`，右文 `[some true]`。 -/
#eval (let l : List ℕ := [1, 0]
       let tab := l.flatMap CodeBits.unary
       let M := stripCloseTM demoB l.length
       let out := M.run ((2 + 1) + (l.sum + l.length) + 1) (M.init (encInput 2 tab [false, true]))
       (repr out.state, out.left.length, out.head, out.right))

/-! ## 11. 自查（公理审计） -/

#print axioms run_tapeLen_le
#print axioms strip_count_run
#print axioms strip_encInput_run
#print axioms strip_init_run
#print axioms strip_exit_padded
#print axioms strip_handoff_padded
#print axioms strip_exit_run_state
#print axioms strip_nonhalt
#print axioms stripClose_run
#print axioms stripClose_run_state
#print axioms stripClose_accepts
#print axioms stripClose_rejects
#print axioms stripClose_safe
#print axioms stripClose_safe_le

end EnumLoop
end PvsNP
