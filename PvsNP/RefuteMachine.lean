/-
  PvsNP/RefuteMachine.lean — M1h：接口加硬第二刀，把成本**绑到机器上**

  ## 上一轮的漏洞（M1g，`PvsNP/RefuteHardened.lean`）

  `PolyRefute` 的 `cost : Nat → Nat` 是**自由字段**：任何软接口都能挂
  `cost ≡ 0` 装扮成多项式时间接口（`poly_cost_is_free`），于是那一刀在
  接口层面是空的。根因很简单：**成本是填出来的，不是算出来的**。

  ## 这一轮的做法

  1. `RefuteMachine`：字段只有「真实机器 `M`」「终止性 `halts`」「输出解码
     `decodes`」——**没有 cost 字段**。
  2. `stepsOf` / `costOf`：成本 = `Nat.find (halts x)`，即**第一次停机的时刻**，
     完全由 `run` 决定。任何「改字段」都不能改它。
  3. `cost_not_free`：同一转移函数（同一 `M`）下，无论换哪组 `halts` /
     `decodes`，`costOf` 逐点相等。这就是「成本不可伪造」的形式化。
  4. `poly_cost_honest`：`(∃e ∀n, costOf R n ≤ n^e+e) ↔ (∃e ∀n, 机器在 n^e+e
     步内停机)`。多项式成本与真实步数上界是**同一件事的两种说法**，不是
     另加的一条假设。
  5. 具体机器 `scanR`（扫到空白就停）：`costOf scanR n = n + 1` 机检，
     `#eval` 得 n=3 → 4、n=4 → 5。
  6. 诚实边界（两条）：
     (a) 机器层面成本诚实，但**便宜 ≠ 正确**：`idleR`（start = accept）
         成本恒 0，却什么也算不出来（`decodes ≡ none`）。
     (b) 接口层面仍是空的：`PolyRefute` 依旧能挂任意常数 cost
         （`cost_field_free`）；`SuccinctRefutationConcrete` / `hRed`
         里**根本没有机器或成本的位置**，所以本文件不宣称接上了 `hRed`。
     结论：**加硬的成本约束对当前接口无影响，因为接口根本没有用到成本**；
     要让它有影响，必须新增「解码 = 反驳函数」的实现关系（本文件不假装它存在）。

  ## 纪律
  零 sorry / 零 admit / 零新增 axiom；只依赖 `PvsNP.RefuteHardened`（进而
  `PvsNP.WilliamsHardened`）与 `Mathlib.Tactic`。
-/

import PvsNP.RefuteHardened
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace PvsNP
namespace RefuteMachine

open TM RefuteHardened

/-! ## §1 标准输入族与 `RefuteMachine` -/

/-- 标准输入族：`n` 个 `false`（`costOf` 只在 `stdInput n` 上取值）。 -/
def stdInput (n : Nat) : List Bool := List.replicate n false

/-- **机器版反驳器**。字段只有机器本身、终止性、输出解码；
    **没有 `cost` 字段** —— 成本由 §2 从 `run` 算出来。 -/
structure RefuteMachine (k m : Nat) where
  M : TM (Fin k) (Fin m)
  halts : ∀ x : List Bool, ∃ t, M.halted (M.run t (M.init x))
  decodes : Cfg (Fin k) (Fin m) → Option (List Bool)

/-! ## §2 成本由 `run` 定义 -/

/-- 实际步数：第一次停机的时刻。 -/
def stepsOf {k m : Nat} (M : TM (Fin k) (Fin m))
    (h : ∀ x : List Bool, ∃ t, M.halted (M.run t (M.init x))) (x : List Bool) : Nat :=
  Nat.find (h x)

/-- 成本：在标准输入 `stdInput n` 上的第一次停机时刻。 -/
def costOf {k m : Nat} (R : RefuteMachine k m) (n : Nat) : Nat :=
  stepsOf R.M R.halts (stdInput n)

theorem stepsOf_eq_find {k m : Nat} (M : TM (Fin k) (Fin m))
    (h : ∀ x, ∃ t, M.halted (M.run t (M.init x))) (x : List Bool) :
    stepsOf M h x = Nat.find (h x) := rfl

/-- `costOf` 真的是一段会停机的运行（不是纸面数字）。 -/
theorem stepsOf_spec {k m : Nat} (M : TM (Fin k) (Fin m))
    (h : ∀ x, ∃ t, M.halted (M.run t (M.init x))) (x : List Bool) :
    M.haltsWithin x (stepsOf M h x) := by
  unfold stepsOf TM.haltsWithin
  exact Nat.find_spec (h x)

/-- **成本只由转移函数决定**（证明无关）：`halts` 的证明换一个，步数不变。 -/
theorem stepsOf_congr {k m : Nat} (M : TM (Fin k) (Fin m))
    (h₁ h₂ : ∀ x, ∃ t, M.halted (M.run t (M.init x))) (x : List Bool) :
    stepsOf M h₁ x = stepsOf M h₂ x := by
  unfold stepsOf
  exact congrArg Nat.find (Subsingleton.elim _ _)

/-- **主定理 `cost_not_free`**：同一台机器、同一个 `M`，怎么改 `halts` /
    `decodes` 字段都改不了成本。自由字段的漏洞在这里被堵死。 -/
theorem cost_not_free {k m : Nat} (M : TM (Fin k) (Fin m))
    (h₁ h₂ : ∀ x, ∃ t, M.halted (M.run t (M.init x)))
    (d₁ d₂ : Cfg (Fin k) (Fin m) → Option (List Bool)) (n : Nat) :
    costOf (k := k) (m := m) ⟨M, h₁, d₁⟩ n = costOf ⟨M, h₂, d₂⟩ n :=
  stepsOf_congr M h₁ h₂ (stdInput n)

/-- 两台机器只要转移函数相同，成本就相同。 -/
theorem cost_not_free' {k m : Nat} (R₁ R₂ : RefuteMachine k m) (hM : R₁.M = R₂.M)
    (n : Nat) : costOf R₁ n = costOf R₂ n := by
  obtain ⟨M₁, h₁, d₁⟩ := R₁
  obtain ⟨M₂, h₂, d₂⟩ := R₂
  simp only at hM
  subst hM
  exact stepsOf_congr M₁ h₁ h₂ (stdInput n)

/-- 步数单调：`t` 步内停机 ⇒ 更晚时刻也停机。 -/
theorem haltsWithin_mono {k m : Nat} {M : TM (Fin k) (Fin m)} {x : List Bool} {t t' : Nat}
    (h : M.haltsWithin x t) (hle : t ≤ t') : M.haltsWithin x t' := by
  unfold TM.haltsWithin at *
  rw [TM.run_stable M h hle]
  exact h

/-- **`poly_cost_honest`**：多项式成本 ⇔ 存在真实的「多项式步数内停机」证据。
    两个方向都用 `Nat.find` 的规范/最小性证，不是新假设。 -/
theorem poly_cost_honest {k m : Nat} (R : RefuteMachine k m) :
    (∃ e : Nat, ∀ n : Nat, costOf R n ≤ n ^ e + e) ↔
      (∃ e : Nat, ∀ n : Nat, R.M.haltsWithin (stdInput n) (n ^ e + e)) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun n => haltsWithin_mono (stepsOf_spec R.M R.halts (stdInput n)) (he n)⟩
  · rintro ⟨e, he⟩
    exact ⟨e, fun n => Nat.find_min' (R.halts (stdInput n)) (he n)⟩

/-! ## §3 对照：`PolyRefute.cost` 仍然自由（接口层面的诚实记账） -/

/-- 任意常数都不超过某个 `n^e + e`。 -/
theorem const_poly (c : Nat) : ∃ e : Nat, ∀ n : Nat, c ≤ n ^ e + e := by
  refine ⟨c + 1, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · have h1 : 1 ≤ n ^ (c + 1) := Nat.one_le_pow _ _ h
    omega

/-- **接口层面的对比**：软接口仍能挂任意常数 cost —— 与 `cost_not_free`
    相反，`PolyRefute.cost` 是填出来的。 -/
theorem cost_field_free (F : RefuteFn) (c : Nat) :
    ∃ P : PolyRefute, P.refute = F.refute ∧ P.cost = fun _ => c := by
  obtain ⟨e, he⟩ := const_poly c
  exact ⟨⟨F, fun _ => c, ⟨e, he⟩⟩, rfl, rfl⟩

/-! ## §4 具体机器 `scanR`：成本 `n + 1`，`#eval` 可算

  状态：`0` 扫描、`1` 接受、`2` 拒绝（`start = 0`，`accept = 1`）。
  转移：读到空白 → 接受；否则右移一格。 -/

def scanM : TM (Fin 3) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 2
  δ := fun _ a => if a = 0 then (1, a, Dir.stay) else (0, a, Dir.right)

/-- `xs` 的头符号（空表时为空白）。 -/
def headSym : List Bool → Fin 3
  | [] => 0
  | b :: _ => if b then 1 else 2

theorem headSym_cons (b : Bool) (bs : List Bool) : headSym (b :: bs) = scanM.inp b := rfl

theorem inp_ne_blank (b : Bool) : scanM.inp b ≠ 0 := by
  show (if b then (1 : Fin 3) else 2) ≠ 0
  split <;> decide

theorem not_halted_zero (L : List (Fin 3)) (a : Fin 3) (r : List (Fin 3)) :
    ¬ scanM.halted ⟨(0 : Fin 3), L, a, r⟩ := by
  unfold TM.halted
  show ¬((0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2)
  decide

theorem delta_ne (a : Fin 3) (ha : a ≠ 0) : scanM.δ 0 a = (0, a, Dir.right) := by
  show (if a = 0 then ((1 : Fin 3), a, Dir.stay) else (0, a, Dir.right)) = (0, a, Dir.right)
  rw [if_neg ha]

theorem delta_blank : scanM.δ 0 (0 : Fin 3) = ((1 : Fin 3), 0, Dir.stay) := by
  show (if (0 : Fin 3) = 0 then ((1 : Fin 3), 0, Dir.stay) else (0, 0, Dir.right)) = _
  rw [if_pos rfl]

/-- 一步（非空输入）：右移，头格记入左带，新头是剩余输入的头。 -/
theorem scan_step (L : List (Fin 3)) (b : Bool) (bs : List Bool) :
    scanM.step ⟨(0 : Fin 3), L, headSym (b :: bs), bs.map scanM.inp⟩
      = ⟨0, headSym (b :: bs) :: L, headSym bs, bs.tail.map scanM.inp⟩ := by
  have hb : scanM.inp b ≠ 0 := inp_ne_blank b
  rw [show headSym (b :: bs) = scanM.inp b from rfl]
  conv_lhs => rw [TM.step]
  rw [if_neg (not_halted_zero L (scanM.inp b) (bs.map scanM.inp))]
  rw [delta_ne (scanM.inp b) hb]
  cases bs with
  | nil => rfl
  | cons c cs => rfl

/-- 主引理：跑 `k ≤ |xs|` 步后的完整闭式。 -/
theorem scan_run_aux :
    ∀ (k : Nat) (L : List (Fin 3)) (xs : List Bool), k ≤ xs.length →
      scanM.run k ⟨(0 : Fin 3), L, headSym xs, xs.tail.map scanM.inp⟩
        = ⟨0, (xs.take k).reverse.map scanM.inp ++ L, headSym (xs.drop k),
            (xs.drop k).tail.map scanM.inp⟩ := by
  intro k
  induction k with
  | zero =>
    intro L xs _
    cases xs with
    | nil => rfl
    | cons b bs => rfl
  | succ k ih =>
    intro L xs hk
    cases xs with
    | nil => simp at hk
    | cons b bs =>
      have hk' : k ≤ bs.length := by simpa using hk
      show scanM.run k (scanM.step ⟨(0 : Fin 3), L, headSym (b :: bs),
        bs.map scanM.inp⟩) = _
      rw [scan_step L b bs, ih (headSym (b :: bs) :: L) bs hk']
      simp only [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
        List.map_append, List.map_cons, List.append_assoc, List.cons_append,
        List.nil_append, headSym_cons, List.map_nil]

theorem init_eq (xs : List Bool) :
    scanM.init xs = ⟨(0 : Fin 3), [], headSym xs, xs.tail.map scanM.inp⟩ := by
  cases xs with
  | nil => rfl
  | cons b bs => rfl

theorem scan_run_full (xs : List Bool) :
    scanM.run xs.length (scanM.init xs) = ⟨(0 : Fin 3), xs.reverse.map scanM.inp, 0, []⟩ := by
  rw [init_eq, scan_run_aux xs.length [] xs (Nat.le_refl _)]
  simp [headSym]

theorem step_blank (L : List (Fin 3)) :
    scanM.step ⟨(0 : Fin 3), L, 0, []⟩ = ⟨(1 : Fin 3), L, 0, []⟩ := by
  conv_lhs => rw [TM.step]
  rw [if_neg (not_halted_zero L 0 [])]
  show scanM.move (scanM.δ 0 0).1 L (scanM.δ 0 0).2.1 [] (scanM.δ 0 0).2.2 = _
  rw [delta_blank]
  rfl

theorem scan_halts_eq (xs : List Bool) :
    scanM.run (xs.length + 1) (scanM.init xs)
      = ⟨(1 : Fin 3), xs.reverse.map scanM.inp, 0, []⟩ := by
  rw [TM.run_add scanM xs.length 1 (scanM.init xs), scan_run_full]
  show scanM.step ⟨(0 : Fin 3), xs.reverse.map scanM.inp, 0, []⟩ = _
  rw [step_blank]

theorem scan_halts : ∀ xs : List Bool, ∃ t, scanM.halted (scanM.run t (scanM.init xs)) := by
  intro xs
  exact ⟨xs.length + 1, by rw [scan_halts_eq]; exact Or.inl rfl⟩

/-- 到 `|xs|` 步为止都没停（状态仍是 `0`）。 -/
theorem scan_not_halted (xs : List Bool) : ∀ t ≤ xs.length,
    ¬ scanM.halted (scanM.run t (scanM.init xs)) := by
  intro t ht
  rw [init_eq, scan_run_aux t [] xs ht]
  exact not_halted_zero _ _ _

/-- 具体机器实例（解码器恒 `none`；见 §6 的诚实说明）。 -/
def scanR : RefuteMachine 3 3 where
  M := scanM
  halts := scan_halts
  decodes := fun _ => none

/-- **成本闭式**：`costOf scanR n = n + 1`。 -/
theorem scan_cost (n : Nat) : costOf scanR n = n + 1 := by
  have hlen : (stdInput n).length = n := by simp [stdInput]
  have hspec : scanM.haltsWithin (stdInput n) (Nat.find (scanR.halts (stdInput n))) := by
    unfold TM.haltsWithin
    exact Nat.find_spec (scanR.halts (stdInput n))
  have hmin : ¬ scanM.haltsWithin (stdInput n) n := by
    unfold TM.haltsWithin
    exact scan_not_halted (stdInput n) n (by rw [hlen])
  have hupper : Nat.find (scanR.halts (stdInput n)) ≤ n + 1 := by
    apply Nat.find_min'
    change scanM.haltsWithin (stdInput n) (n + 1)
    unfold TM.haltsWithin
    rw [show n + 1 = (stdInput n).length + 1 by rw [hlen]]
    rw [scan_halts_eq]
    exact Or.inl rfl
  have hlower : n + 1 ≤ Nat.find (scanR.halts (stdInput n)) := by
    by_contra hcon
    rw [Nat.not_le] at hcon
    have hle : Nat.find (scanR.halts (stdInput n)) ≤ n := by omega
    exact hmin (haltsWithin_mono hspec hle)
  unfold costOf
  rw [stepsOf_eq_find]
  omega

theorem scan_cost_poly : ∃ e : Nat, ∀ n : Nat, costOf scanR n ≤ n ^ e + e :=
  ⟨1, fun n => by rw [scan_cost]; simp⟩

/-! ## §5 诚实边界（一）：便宜 ≠ 正确

  `idleR` 的起始态就是接受态 ⇒ **0 步停机**，成本恒 `0`；但解码器恒 `none`。
  `costOf` 只是资源度量，不是正确性。 -/

def idleM : TM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

theorem idle_init_halted (x : List Bool) : idleM.halted (idleM.init x) := by
  unfold TM.halted TM.init
  cases x with
  | nil => exact Or.inl rfl
  | cons b bs => exact Or.inl rfl

theorem idle_halts : ∀ x : List Bool, ∃ t, idleM.halted (idleM.run t (idleM.init x)) :=
  fun x => ⟨0, idle_init_halted x⟩

/-- 0 步停机、什么都不算的机器。 -/
def idleR : RefuteMachine 1 1 where
  M := idleM
  halts := idle_halts
  decodes := fun _ => none

theorem idle_cost (n : Nat) : costOf idleR n = 0 := by
  have h0 : Nat.find (idleR.halts (stdInput n)) ≤ 0 :=
    Nat.find_min' _ (idle_init_halted (stdInput n))
  unfold costOf
  rw [stepsOf_eq_find]
  omega

/-- 成本确实不同：`costOf idleR 3 = 0 ≠ 4 = costOf scanR 3`。 -/
theorem idle_cost_ne_scan : costOf idleR 3 ≠ costOf scanR 3 := by
  rw [idle_cost, scan_cost]
  decide

/-! ## §6 诚实边界（二）：接口层面这一刀仍然落空 -/
/-- `PolyRefute → RefuteFn` 在 `refute` 函数上仍然满射：加不加 cost 字段，
    可用实例集合不变，且总能挂 `cost ≡ 0`（`RefuteHardened.poly_cost_is_free`
    的显式形状）。 -/
theorem interface_hardening_still_vacuous (F : RefuteFn) :
    ∃ P : PolyRefute, P.refute = F.refute ∧ P.cost = fun _ => 0 :=
  cost_field_free F 0

theorem interface_hardening_still_vacuous' :
    ¬ (∃ R : RefuteFn, ∀ P : PolyRefute, P.refute ≠ R.refute) :=
  old_refute_insufficient_false

/-! ### `#eval`：`costOf` 在具体机器上的值 -/
#eval costOf scanR 3
#eval costOf scanR 4
#eval costOf idleR 3

end RefuteMachine
end PvsNP
