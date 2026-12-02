import PvsNP.TuringMachine

/-!
# L5c：穷举外壳 ① — 二进制进位机 `incTM`

切片语言 `∃ y, |y| = q(|x|) ∧ M 接受 y` 靠穷举 `y`：写 `y` → 跑 → 擦掉 → 进位 → 下一个。
本文件只做其中的**进位**这一件：带上一段固定的 `N` 格工作区，把二进制数 `+1`；
全部是 `1` 时（溢出）写成全 `0` 并进 `reject`，否则进 `accept`（这里是 `done`）。

## 机器

* 状态数 `k = 4`：`scan`（走到最右端）、`carry`（从最低位往左加一）、`done`、`boom`。
* 字母表 `Γ = Option Bool`（3 个符号）：`none` = 空白，`some false` = `0`，`some true` = `1`；
  输入嵌入 `inp b = some b`。
* 约定：**右端是最低位**（即输入列表 `b₀ … b_{N-1}` 从高到低，`b_{N-1}` 是最低位）。

## 口径

* 步数：`scan` 走 `N` 步越过末端，`1` 步退回最低位，`carry` 每格 `1` 步（全 `1` 时
  额外 `1` 步发现溢出）⇒ 总共 `N + 1 + carrySteps r ≤ 2N + 2`。
* 空间：`cells c = |c.left| + |c.right|`（不含读头那一格），全程 `≤ N + 1`。
* 回读：`readBits c` = 整条带子按从左到右取出符号、丢掉空白 —— 结果就是工作区的位
  串（从高到低）。

本文件零 sorry、零 `native_decide`。公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EnumTM

/-! ## 1. 机器定义 -/

/-- 带符号：`none` 空白 / `some false` = `0` / `some true` = `1`。 -/
abbrev Sym : Type := Option Bool

/-- 四个状态：扫描到右端、进位、接受（停机）、拒绝（停机，溢出）。 -/
inductive IncSt where
  | scan
  | carry
  | done
  | boom
  deriving DecidableEq, Repr

/-- 转移函数。`scan` 一路右移直到空白；`carry` 从最低位往左加一。 -/
def incδ : IncSt → Sym → IncSt × Sym × Dir
  | .scan, none => (.carry, none, .left)
  | .scan, some b => (.scan, some b, .right)
  | .carry, none => (.boom, none, .stay)
  | .carry, some false => (.done, some true, .stay)
  | .carry, some true => (.carry, some false, .left)
  | .done, a => (.done, a, .stay)
  | .boom, a => (.boom, a, .stay)

/-- 二进制进位机。 -/
def incTM : TM IncSt Sym where
  start := .scan
  accept := .done
  reject := .boom
  blank := none
  inp := some
  δ := incδ

/-! ## 2. 停机状态判定与单步化简 -/

theorem scan_not_halted (L : List Sym) (a : Sym) (R : List Sym) :
    ¬ incTM.halted ⟨.scan, L, a, R⟩ := by
  show ¬ ((⟨.scan, L, a, R⟩ : Cfg IncSt Sym).state = incTM.accept ∨
        (⟨.scan, L, a, R⟩ : Cfg IncSt Sym).state = incTM.reject)
  simp only [incTM]
  rintro (h | h) <;> exact absurd h (by decide)

theorem carry_not_halted (L : List Sym) (a : Sym) (R : List Sym) :
    ¬ incTM.halted ⟨.carry, L, a, R⟩ := by
  show ¬ ((⟨.carry, L, a, R⟩ : Cfg IncSt Sym).state = incTM.accept ∨
        (⟨.carry, L, a, R⟩ : Cfg IncSt Sym).state = incTM.reject)
  simp only [incTM]
  rintro (h | h) <;> exact absurd h (by decide)

theorem done_halted (L : List Sym) (a : Sym) (R : List Sym) :
    incTM.halted ⟨.done, L, a, R⟩ := by
  show (⟨.done, L, a, R⟩ : Cfg IncSt Sym).state = incTM.accept ∨
      (⟨.done, L, a, R⟩ : Cfg IncSt Sym).state = incTM.reject
  simp [incTM]

theorem boom_halted (L : List Sym) (a : Sym) (R : List Sym) :
    incTM.halted ⟨.boom, L, a, R⟩ := by
  show (⟨.boom, L, a, R⟩ : Cfg IncSt Sym).state = incTM.accept ∨
      (⟨.boom, L, a, R⟩ : Cfg IncSt Sym).state = incTM.reject
  simp [incTM]

/-- `scan` 读到非空白符号：保留该符号、状态不变、右移。 -/
theorem step_scan_some (L : List Sym) (a : Sym) (ha : a ≠ none) (R : List Sym) :
    incTM.step ⟨.scan, L, a, R⟩ = ⟨.scan, a :: L, R.headD none, R.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (scan_not_halted L a R)]
  cases R with
  | nil => cases a <;> first | rfl | exact absurd rfl ha
  | cons r rs => cases a <;> first | rfl | exact absurd rfl ha

/-- `scan` 读到空白（末端）：退一步，进入 `carry`。 -/
theorem step_scan_blank (L : List Sym) :
    incTM.step ⟨.scan, L, none, []⟩ = ⟨.carry, L.tail, L.headD none, [none]⟩ := by
  unfold TM.step
  rw [ite_eq_right (scan_not_halted L none [])]
  cases L with
  | nil => rfl
  | cons p ps => rfl

/-- `carry` 读到 `0`：写 `1`，接受，停机。 -/
theorem step_carry_false (L : List Sym) (R : List Sym) :
    incTM.step ⟨.carry, L, some false, R⟩ = ⟨.done, L, some true, R⟩ := by
  unfold TM.step
  rw [ite_eq_right (carry_not_halted L (some false) R)]
  rfl

/-- `carry` 读到 `1`：写 `0`，左移，继续进位。 -/
theorem step_carry_true (L : List Sym) (R : List Sym) :
    incTM.step ⟨.carry, L, some true, R⟩ =
      ⟨.carry, L.tail, L.headD none, some false :: R⟩ := by
  unfold TM.step
  rw [ite_eq_right (carry_not_halted L (some true) R)]
  cases L with
  | nil => rfl
  | cons p ps => rfl

/-- `carry` 读到空白（已越过最高位）：溢出，进 `boom`。 -/
theorem step_carry_blank (L : List Sym) (R : List Sym) :
    incTM.step ⟨.carry, L, none, R⟩ = ⟨.boom, L, none, R⟩ := by
  unfold TM.step
  rw [ite_eq_right (carry_not_halted L none R)]
  rfl

/-! ## 3. 扫描相位：走到最右端再退回最低位 -/

/-- 从 `⟨scan, L, a, t⟩`（`a` 非空白）出发，`t.length + 1` 步后停在末端空白上，
左带累积为 `(a :: t).reverse ++ L`。 -/
theorem scan_spec (a : Sym) (ha : a ≠ none) (t : List Sym)
    (htall : ∀ g ∈ t, g ≠ none) (L : List Sym) :
    incTM.run (t.length + 1) ⟨.scan, L, a, t⟩ =
      ⟨.scan, (a :: t).reverse ++ L, none, []⟩ := by
  induction t generalizing L a with
  | nil =>
    show incTM.step ⟨.scan, L, a, []⟩ = ⟨.scan, [a].reverse ++ L, none, []⟩
    rw [step_scan_some L a ha []]
    simp
  | cons c cs ih =>
    have hc : c ≠ none := htall c (by simp)
    have hcs : ∀ g ∈ cs, g ≠ none := fun g hg => htall g (by simp [hg])
    show incTM.run (cs.length + 1) (incTM.step ⟨.scan, L, a, c :: cs⟩)
      = ⟨.scan, (a :: c :: cs).reverse ++ L, none, []⟩
    rw [step_scan_some L a ha (c :: cs)]
    rw [show (c :: cs).headD (none : Sym) = c from rfl, show (c :: cs).tail = cs from rfl]
    rw [ih c hc hcs (a :: L)]
    simp [List.reverse_cons, List.append_assoc]

/-! ## 4. 进位相位 -/

/-- 进位步数：`1` 步收尾 + 开头连续 `1` 的个数。 -/
def carrySteps : List Sym → ℕ
  | [] => 1
  | none :: _ => 1
  | some false :: _ => 1
  | some true :: t => 1 + carrySteps t

/-- 进位终局（结构递归）。 -/
def carryFin : List Sym → List Sym → Cfg IncSt Sym
  | [], suf => ⟨.boom, [], none, suf⟩
  | none :: t, suf => ⟨.boom, t, none, suf⟩
  | some false :: t, suf => ⟨.done, t, some true, suf⟩
  | some true :: t, suf => carryFin t (some false :: suf)

theorem carrySteps_le (p : List Sym) : carrySteps p ≤ p.length + 1 := by
  induction p with
  | nil => simp [carrySteps]
  | cons a t ih =>
    cases a with
    | none => simp [carrySteps]
    | some b =>
      cases b with
      | false => simp [carrySteps]
      | true => simp [carrySteps]; omega

/-- 进位相位（显式表头版本）：从 `⟨carry, rest, a, suf⟩` 出发，`carrySteps (a::rest)` 步后
到达 `carryFin (a :: rest) suf`。 -/
theorem carry_spec_cons (a : Sym) (ha : a ≠ none) (rest : List Sym)
    (hall : ∀ g ∈ rest, g ≠ none) (suf : List Sym) :
    incTM.run (carrySteps (a :: rest)) ⟨.carry, rest, a, suf⟩ =
      carryFin (a :: rest) suf := by
  induction rest generalizing a suf with
  | nil =>
    cases a with
    | none => exact absurd rfl ha
    | some b =>
      cases b with
      | false =>
        show incTM.step ⟨.carry, [], some false, suf⟩ = carryFin [some false] suf
        rw [step_carry_false]
        rfl
      | true =>
        rw [show carrySteps [some true] = 1 + carrySteps ([] : List Sym) from rfl]
        rw [TM.run_add]
        rw [show incTM.run 1 ⟨.carry, [], some true, suf⟩
            = incTM.step ⟨.carry, [], some true, suf⟩ from rfl]
        rw [step_carry_true]
        rw [show incTM.run (carrySteps ([] : List Sym))
              ⟨.carry, ([] : List Sym).tail, ([] : List Sym).headD none, some false :: suf⟩
            = incTM.step ⟨.carry, [], none, some false :: suf⟩ from rfl]
        rw [step_carry_blank]
        rfl
  | cons c cs ih =>
    have hc : c ≠ none := hall c (by simp)
    have hcs : ∀ g ∈ cs, g ≠ none := fun g hg => hall g (by simp [hg])
    cases a with
    | none => exact absurd rfl ha
    | some b =>
      cases b with
      | false =>
        show incTM.step ⟨.carry, c :: cs, some false, suf⟩
          = carryFin (some false :: c :: cs) suf
        rw [step_carry_false]
        rfl
      | true =>
        rw [show carrySteps (some true :: c :: cs) = 1 + carrySteps (c :: cs) from rfl]
        rw [TM.run_add]
        rw [show incTM.run 1 ⟨.carry, c :: cs, some true, suf⟩
            = incTM.step ⟨.carry, c :: cs, some true, suf⟩ from rfl]
        rw [step_carry_true]
        rw [show (c :: cs).headD (none : Sym) = c from rfl, show (c :: cs).tail = cs from rfl]
        rw [ih c hc hcs (some false :: suf)]
        rfl

/-- 进位相位（`p` 的头部版本）。 -/
theorem carry_spec (p : List Sym) (hp : p ≠ []) (hall : ∀ g ∈ p, g ≠ none)
    (suf : List Sym) :
    incTM.run (carrySteps p) ⟨.carry, p.tail, p.headD none, suf⟩ = carryFin p suf := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a rest =>
    have ha : a ≠ none := hall a (by simp)
    have hrest : ∀ g ∈ rest, g ≠ none := fun g hg => hall g (by simp [hg])
    exact carry_spec_cons a ha rest hrest suf

/-! ## 5. 回读：整条带子丢掉空白 -/

/-- 整条带子（从左到右，最高位在前）。 -/
def tape (c : Cfg IncSt Sym) : List Sym := c.left.reverse ++ c.head :: c.right

/-- 回读工作区位串（丢掉空白）；对合法终局恰好是 `N` 位。 -/
def readBits (c : Cfg IncSt Sym) : List Bool := (tape c).filterMap id

/-- 访问格数（不含读头那一格）。 -/
def cells (c : Cfg IncSt Sym) : ℕ := c.left.length + c.right.length

theorem filterMap_id_nil : ([] : List Sym).filterMap id = ([] : List Bool) := rfl

theorem filterMap_id_singleton_none : ([none] : List Sym).filterMap id = ([] : List Bool) := rfl

theorem filterMap_id_some (b : Bool) (t : List Sym) :
    (some b :: t).filterMap id = b :: t.filterMap id := rfl

theorem filterMap_id_none (t : List Sym) :
    (none :: t).filterMap id = t.filterMap id := rfl

theorem filterMap_id_append (x y : List Sym) :
    (x ++ y).filterMap id = x.filterMap id ++ y.filterMap id := by
  induction x with
  | nil => rw [List.nil_append, filterMap_id_nil, List.nil_append]
  | cons a t ih =>
    cases a with
    | none =>
      rw [List.cons_append, filterMap_id_none, ih, filterMap_id_none]
    | some b =>
      rw [List.cons_append, filterMap_id_some, ih, filterMap_id_some, List.cons_append]

theorem filterMap_id_reverse (l : List Sym) :
    l.reverse.filterMap id = (l.filterMap id).reverse := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases a with
    | none =>
      rw [List.reverse_cons, filterMap_id_append, filterMap_id_singleton_none,
        List.append_nil, ih, filterMap_id_none]
    | some b =>
      rw [List.reverse_cons, filterMap_id_append,
        show ([some b] : List Sym).filterMap id = [b] from rfl,
        show (some b :: t).filterMap id = b :: t.filterMap id from rfl, ih,
        List.reverse_cons]

theorem filterMap_replicate_false (k : ℕ) :
    (List.replicate k (some false)).filterMap id = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, filterMap_id_some, ih]; rfl

/-! ## 6. 终局回读 -/

/-- 进位在带符号层面的效果（`p` 为最低位在前的位串）。 -/
def incΓ : List Sym → List Sym
  | [] => []
  | none :: t => none :: t
  | some false :: t => some true :: t
  | some true :: t => some false :: incΓ t

/-- 回读 `carryFin` 的终局。 -/
theorem readBits_carryFin (p : List Sym) (hall : ∀ g ∈ p, g ≠ none) (k : ℕ) :
    readBits (carryFin p (List.replicate k (some false) ++ [none])) =
      ((incΓ p).filterMap id).reverse ++ List.replicate k false := by
  induction p generalizing k with
  | nil =>
    show (List.replicate k (some false) ++ [none]).filterMap id
      = ((incΓ []).filterMap id).reverse ++ List.replicate k false
    rw [show incΓ ([] : List Sym) = [] from rfl, filterMap_id_nil, List.reverse_nil,
      List.nil_append, filterMap_id_append, filterMap_replicate_false,
      filterMap_id_singleton_none, List.append_nil]
  | cons a t ih =>
    have ha : a ≠ none := hall a (by simp)
    have ht : ∀ g ∈ t, g ≠ none := fun g hg => hall g (by simp [hg])
    cases a with
    | none => exact absurd rfl ha
    | some b =>
      cases b with
      | false =>
        show (t.reverse ++ (some true :: (List.replicate k (some false) ++ [none]))).filterMap id
          = ((incΓ (some false :: t)).filterMap id).reverse ++ List.replicate k false
        rw [show incΓ (some false :: t) = some true :: t from rfl, filterMap_id_some]
        rw [filterMap_id_append, filterMap_id_some]
        rw [filterMap_id_append, filterMap_replicate_false, filterMap_id_singleton_none]
        rw [filterMap_id_reverse, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.append_nil]
      | true =>
        show readBits
            (carryFin t (some false :: (List.replicate k (some false) ++ [none])))
          = ((incΓ (some true :: t)).filterMap id).reverse ++ List.replicate k false
        rw [show some false :: (List.replicate k (some false) ++ [none])
            = List.replicate (k + 1) (some false) ++ [none] by
          rw [List.replicate_succ]; rfl]
        rw [ih ht (k + 1)]
        show ((incΓ t).filterMap id).reverse ++ List.replicate (k + 1) false
          = ((incΓ (some true :: t)).filterMap id).reverse ++ List.replicate k false
        rw [show incΓ (some true :: t) = some false :: incΓ t from rfl,
          filterMap_id_some, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.replicate_succ]

/-! ## 7. 布尔层面的规格 -/

/-- 位串（最低位在前）的数值。 -/
def valL : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * valL t

/-- 位串（最高位在前）的数值。 -/
def valM (l : List Bool) : ℕ := valL l.reverse

/-- 布尔层面的进位（最低位在前，不带溢出标志）。 -/
def incL : List Bool → List Bool
  | [] => []
  | false :: t => true :: t
  | true :: t => false :: incL t

/-- 带溢出标志的进位：`(溢出?, 结果)`。 -/
def incBits : List Bool → Bool × List Bool
  | [] => (true, [])
  | false :: t => (false, true :: t)
  | true :: t => ((incBits t).1, false :: (incBits t).2)

theorem valL_lt (l : List Bool) : valL l < 2 ^ l.length := by
  induction l with
  | nil => simp [valL]
  | cons b t ih =>
    have h : 2 ^ (t.length + 1) = 2 * 2 ^ t.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [show (b :: t).length = t.length + 1 by simp, h]
    cases b <;> simp [valL] <;> omega

theorem all_cons_iff (b : Bool) (t : List Bool) :
    (b :: t).all id = true ↔ b = true ∧ t.all id = true := by
  cases b with
  | false => simp [List.all]
  | true => simp [List.all]

theorem valL_all_of (l : List Bool) (h : valL l + 1 = 2 ^ l.length) : l.all id = true := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hpow : 2 ^ (t.length + 1) = 2 * 2 ^ t.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    cases b with
    | false =>
      simp only [valL, Bool.false_eq_true, ite_false, Nat.zero_add] at h
      rw [show (false :: t).length = t.length + 1 by simp] at h
      rw [hpow] at h
      have := valL_lt t
      omega
    | true =>
      simp only [valL, ite_true] at h
      rw [all_cons_iff]
      refine ⟨rfl, ih ?_⟩
      rw [show (true :: t).length = t.length + 1 by simp] at h
      rw [hpow] at h
      omega

theorem valL_all_true (l : List Bool) (h : l.all id = true) : valL l + 1 = 2 ^ l.length := by
  induction l with
  | nil => simp [valL]
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := (all_cons_iff b t).mp h
    subst hb
    have ih' := ih ht
    have hpow : 2 ^ (t.length + 1) = 2 * 2 ^ t.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [show (true :: t).length = t.length + 1 by simp, hpow]
    simp [valL]
    omega

theorem incL_all_false (l : List Bool) (h : l.all id = true) :
    incL l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := (all_cons_iff b t).mp h
    subst hb
    rw [show (true :: t).length = t.length + 1 by simp, List.replicate_succ]
    simp [incL, ih ht]

theorem valL_replicate_false (k : ℕ) : valL (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [valL, ih]

theorem valL_incL (l : List Bool) :
    valL (incL l) + (if l.all id then 2 ^ l.length else 0) = valL l + 1 := by
  induction l with
  | nil => simp [valL, incL]
  | cons b t ih =>
    cases b with
    | false =>
      show valL (true :: t) + (if (false :: t).all id then 2 ^ (t.length+1) else 0)
        = valL (false :: t) + 1
      show (1 + 2 * valL t) + (if false then 2 ^ (t.length+1) else 0)
        = (0 + 2 * valL t) + 1
      rw [ite_eq_right (by decide : ¬ ((false : Bool) = true))]
      omega
    | true =>
      show valL (false :: incL t) + (if (true :: t).all id then 2 ^ (t.length+1) else 0)
        = valL (true :: t) + 1
      have hpow : 2 ^ (t.length + 1) = 2 * 2 ^ t.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      show (0 + 2 * valL (incL t)) + (if t.all id then 2 * 2 ^ t.length else 0)
        = (1 + 2 * valL t) + 1
      by_cases hh : t.all id
      · rw [ite_eq_left hh] at ih ⊢
        omega
      · rw [ite_eq_right hh] at ih ⊢
        omega

theorem valL_incL_mod (l : List Bool) : valL (incL l) = (valL l + 1) % 2 ^ l.length := by
  have hlt := valL_lt l
  by_cases h : l.all id
  · have hv := valL_all_true l h
    rw [incL_all_false l h, valL_replicate_false, hv, Nat.mod_self]
  · have hv : valL (incL l) = valL l + 1 := by
      have := valL_incL l
      simp [h] at this
      omega
    have hne : valL l + 1 ≠ 2 ^ l.length := fun heq => h (valL_all_of l heq)
    have hlt' : valL l + 1 < 2 ^ l.length := by omega
    rw [hv, Nat.mod_eq_of_lt hlt']

theorem incBits_snd (l : List Bool) : (incBits l).2 = incL l := by
  induction l with
  | nil => rfl
  | cons b t ih => cases b <;> simp [incBits, incL, ih]

theorem incBits_len (l : List Bool) : (incBits l).2.length = l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => cases b <;> simp [incBits, ih]

/-! ## 8. 布尔列表 ↔ 带符号列表 -/

theorem readΓ_map_some (q : List Bool) : (q.map some).filterMap id = q := by
  induction q with
  | nil => rfl
  | cons b t ih => rw [List.map_cons, filterMap_id_some, ih]

theorem incΓ_map_some (q : List Bool) : incΓ (q.map some) = (incL q).map some := by
  induction q with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false =>
      show some true :: t.map some = (incL (false :: t)).map some
      rw [show incL (false :: t) = true :: t from rfl, List.map_cons]
    | true =>
      show some false :: incΓ (t.map some) = (incL (true :: t)).map some
      rw [ih, show incL (true :: t) = false :: incL t from rfl, List.map_cons]

/-! ## 9. 总装：`incTM` 在 `2N+2` 步内完成 -/

theorem map_some_ne_none (q : List Bool) : ∀ g ∈ q.map some, g ≠ none := by
  intro g hg
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
  simp

/-- 精确步数版本：`N + 1 + carrySteps r` 步后到达 `carryFin`。 -/
theorem incTM_run_exact (l : List Bool) (hne : l ≠ []) :
    incTM.run (l.length + (1 + carrySteps (l.map some).reverse)) (incTM.init l) =
      carryFin (l.map some).reverse [none] := by
  obtain ⟨b, bs, rfl⟩ : ∃ b bs, l = b :: bs := by
    cases l with
    | nil => exact absurd rfl hne
    | cons b bs => exact ⟨b, bs, rfl⟩
  have hrne : ((b :: bs).map some).reverse ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
  simp only [show incTM.init (b :: bs) = ⟨.scan, [], some b, bs.map some⟩ from rfl]
  rw [show (b :: bs).length = (bs.map some).length + 1 by simp]
  rw [TM.run_add]
  rw [scan_spec (some b) (by simp) (bs.map some) (map_some_ne_none bs) []]
  rw [show (some b :: bs.map some).reverse ++ ([] : List Sym) = ((b :: bs).map some).reverse
      from by rw [List.append_nil]; rfl]
  rw [TM.run_add]
  rw [show incTM.run 1 ⟨.scan, ((b :: bs).map some).reverse, none, []⟩
      = incTM.step ⟨.scan, ((b :: bs).map some).reverse, none, []⟩ from rfl]
  rw [step_scan_blank]
  exact carry_spec ((b :: bs).map some).reverse hrne
    (by intro g hg; exact map_some_ne_none _ g (List.mem_reverse.mp hg)) [none]

/-- 任何 `carryFin` 都停机。 -/
theorem carryFin_halted (p : List Sym) (suf : List Sym) : incTM.halted (carryFin p suf) := by
  induction p generalizing suf with
  | nil => exact boom_halted [] none suf
  | cons a t ih =>
    cases a with
    | none => exact boom_halted t none suf
    | some b =>
      cases b with
      | false => exact done_halted t (some true) suf
      | true => exact ih (some false :: suf)

/-- 统一上界版本：`2N + 2` 步后正好停在进位终局。 -/
theorem incTM_run (l : List Bool) (hne : l ≠ []) :
    incTM.run (2 * l.length + 2) (incTM.init l) =
      carryFin (l.map some).reverse [none] := by
  have hhalt : incTM.halted (carryFin (l.map some).reverse [none]) :=
    carryFin_halted _ _
  have hle : l.length + (1 + carrySteps (l.map some).reverse) ≤ 2 * l.length + 2 := by
    have := carrySteps_le (l.map some).reverse
    simp at this ⊢
    omega
  have hw : incTM.haltsWithin l (l.length + (1 + carrySteps (l.map some).reverse)) := by
    show incTM.halted (incTM.run (l.length + (1 + carrySteps (l.map some).reverse))
      (incTM.init l))
    rw [incTM_run_exact l hne]
    exact hhalt
  rw [← incTM_run_exact l hne]
  exact TM.run_stable incTM (x := l) hw hle

/-! ## 10. 规格定理 -/

/-- 终局状态：全 `1` → `boom`（溢出），否则 `done`。 -/
theorem carryFin_state (q : List Bool) (suf : List Sym) :
    (carryFin (q.map some) suf).state = if q.all id then IncSt.boom else IncSt.done := by
  induction q generalizing suf with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false => rfl
    | true =>
      show (carryFin (t.map some) (some false :: suf)).state
        = if t.all id then IncSt.boom else IncSt.done
      exact ih (some false :: suf)

theorem inc_state (l : List Bool) (hne : l ≠ []) :
    (incTM.run (2 * l.length + 2) (incTM.init l)).state =
      if (l.reverse).all id then IncSt.boom else IncSt.done := by
  rw [incTM_run l hne]
  rw [show (l.map some).reverse = (l.reverse).map some by simp]
  rw [carryFin_state]

theorem inc_read (l : List Bool) (hne : l ≠ []) :
    readBits (incTM.run (2 * l.length + 2) (incTM.init l)) =
      (incL l.reverse).reverse := by
  rw [incTM_run l hne]
  rw [show (l.map some).reverse = (l.reverse).map some by simp]
  rw [show ([none] : List Sym) = List.replicate 0 (some false) ++ [none] from rfl]
  rw [readBits_carryFin _ (map_some_ne_none _) 0]
  rw [incΓ_map_some, readΓ_map_some]
  exact List.append_nil _

/-- **主规格**：`N` 位二进制数 `l`（最高位在前）加一后，工作区 = `(l+1) mod 2^N`，
溢出标志 = 全 `1`。 -/
theorem inc_spec (l : List Bool) (hne : l ≠ []) :
    readBits (incTM.run (2 * l.length + 2) (incTM.init l)) = (incL l.reverse).reverse ∧
    valM (readBits (incTM.run (2 * l.length + 2) (incTM.init l))) =
      (valM l + 1) % 2 ^ l.length ∧
    (incTM.run (2 * l.length + 2) (incTM.init l)).state =
      (if (l.reverse).all id then IncSt.boom else IncSt.done) := by
  refine ⟨inc_read l hne, ?_, inc_state l hne⟩
  rw [inc_read l hne]
  show valL ((incL l.reverse).reverse).reverse = _
  rw [List.reverse_reverse]
  show valL (incL l.reverse) = (valL l.reverse + 1) % 2 ^ l.length
  rw [valL_incL_mod]
  rw [show (l.reverse).length = l.length by simp]

/-- 数值版：加一取模。 -/
theorem inc_spec_val (l : List Bool) (hne : l ≠ []) :
    valM (readBits (incTM.run (2 * l.length + 2) (incTM.init l))) =
      (valM l + 1) % 2 ^ l.length :=
  (inc_spec l hne).2.1

/-- 溢出 ⇔ 数值是 `2^N - 1`。 -/
theorem inc_overflow_iff (l : List Bool) :
    (l.reverse).all id = true ↔ valM l = 2 ^ l.length - 1 := by
  constructor
  · intro h
    have := valL_all_true l.reverse h
    simp only [List.length_reverse] at this
    show valL l.reverse = 2 ^ l.length - 1
    omega
  · intro h
    apply valL_all_of
    show valL l.reverse + 1 = 2 ^ l.reverse.length
    have h' : valL l.reverse = 2 ^ l.length - 1 := h
    rw [h', show l.reverse.length = l.length by simp]
    have hpos : 0 < 2 ^ l.length := Nat.two_pow_pos l.length
    omega

/-- **步数界**：`2N + 2` 步（常数 2）。 -/
theorem inc_steps_le (l : List Bool) :
    l.length + (1 + carrySteps (l.map some).reverse) ≤ 2 * l.length + 2 := by
  have := carrySteps_le (l.map some).reverse
  simp at this ⊢
  omega

/-- 进位终局的访问格数上界（无空白的工作区，`≤ p.length + |suf|`）。 -/
theorem cells_carryFin_le (p : List Sym) (hall : ∀ g ∈ p, g ≠ none) (suf : List Sym) :
    cells (carryFin p suf) ≤ p.length + suf.length := by
  induction p generalizing suf with
  | nil => simp [carryFin, cells]
  | cons a t ih =>
    cases a with
    | none => exact absurd rfl (hall none (by simp))
    | some b =>
      cases b with
      | false => simp [carryFin, cells]
      | true =>
        show cells (carryFin t (some false :: suf)) ≤ (t.length + 1) + suf.length
        have := ih (fun g hg => hall g (by simp [hg])) (some false :: suf)
        simp only [List.length_cons] at this
        omega

/-- **空间界**：访问格 `≤ N + 1`（只碰工作区 + 末端一个空白）。 -/
theorem inc_cells_le (l : List Bool) (hne : l ≠ []) :
    cells (incTM.run (2 * l.length + 2) (incTM.init l)) ≤ l.length + 1 := by
  rw [incTM_run l hne]
  have h := cells_carryFin_le ((l.map some).reverse)
    (by intro g hg; exact map_some_ne_none l g (List.mem_reverse.mp hg)) [none]
  rw [List.length_reverse, List.length_map] at h
  simpa using h

/-- **溢出后工作区全 `0`**。 -/
theorem inc_idempotent_overflow (l : List Bool) (hne : l ≠ [])
    (h : (l.reverse).all id = true) :
    readBits (incTM.run (2 * l.length + 2) (incTM.init l)) =
      List.replicate l.length false := by
  rw [inc_read l hne, incL_all_false _ h]
  simp

/-- 溢出时状态是 `boom`。 -/
theorem inc_overflow_state (l : List Bool) (hne : l ≠ [])
    (h : (l.reverse).all id = true) :
    (incTM.run (2 * l.length + 2) (incTM.init l)).state = IncSt.boom := by
  rw [inc_state l hne, ite_eq_left h]

/-- 不溢出时状态是 `done`。 -/
theorem inc_no_overflow_state (l : List Bool) (hne : l ≠ [])
    (h : ¬ (l.reverse).all id = true) :
    (incTM.run (2 * l.length + 2) (incTM.init l)).state = IncSt.done := by
  rw [inc_state l hne, ite_eq_right h]

/-! ## 11. 小测（`decide` 直接跑） -/

example : readBits (incTM.run (2 * 3 + 2) (incTM.init [true, false, true])) =
    [true, true, false] := by decide

example : (incTM.run (2 * 3 + 2) (incTM.init [true, false, true])).state = IncSt.done := by decide

example : readBits (incTM.run (2 * 2 + 2) (incTM.init [true, true])) = [false, false] := by decide

example : (incTM.run (2 * 2 + 2) (incTM.init [true, true])).state = IncSt.boom := by decide

end EnumTM
end PvsNP
