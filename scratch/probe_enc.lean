import PvsNP.EnumLoop

set_option maxRecDepth 100000

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 多项式时间界包装（给 T9） -/

/-- **试完 ⇒ 拒绝（多项式形）**：内层机每候选 ≤ `b` 步、且 `b + 2m + 7 ≤ C·m^D`，
则走完 `2^m` 个候选只需 ≤ `2^m · (C·m^D)` 步。 -/
theorem loop_none_poly (B : TM Qb (Option Bool)) (hblank : B.blank = none) (b m C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩ ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  obtain ⟨K, hK, hrun, hsafe⟩ := loop_none B hblank b m hacc
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlin : b + 1 + (m + 1) ≤ b + 2 * m + 7 := by omega
  have hexp : 2 ^ m * (b + 2 * m + 7)
      = (2 ^ m - 1) * (b + 2 * m + 7) + (b + 2 * m + 7) := by
    have := Nat.sub_add_cancel hpos
    calc 2 ^ m * (b + 2 * m + 7)
        = ((2 ^ m - 1) + 1) * (b + 2 * m + 7) := by rw [Nat.sub_add_cancel hpos]
      _ = (2 ^ m - 1) * (b + 2 * m + 7) + 1 * (b + 2 * m + 7) := by ring
      _ = (2 ^ m - 1) * (b + 2 * m + 7) + (b + 2 * m + 7) := by ring
  have hmono : 2 ^ m * (b + 2 * m + 7) ≤ 2 ^ m * (C * m ^ D) := by
    exact Nat.mul_le_mul_left _ hb
  refine ⟨K, ?_, hrun, hsafe⟩
  omega

/-- **找到即接受（多项式形）**：第 `k₀` 个候选被拒（`k₀ < 2^m`），则 ≤ `2^m · (C·m^D)` 步内接受。 -/
theorem loop_found_poly (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (b m C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = homeAt (Sum.inr 4) s₀ ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  obtain ⟨K, hK, hrun, hsafe'⟩ := loop_found B hblank hne b m hacc hs₀ ht hbody hsafe
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlin : b + 1 ≤ b + 2 * m + 7 := by omega
  refine ⟨K, ?_, hrun, hsafe'⟩
  have h1 : k₀ * (b + 2 * m + 7) + (b + 2 * m + 7) = (k₀ + 1) * (b + 2 * m + 7) := by ring
  have h2 : k₀ + 1 ≤ 2 ^ m := by omega
  have h3 : (k₀ + 1) * (b + 2 * m + 7) ≤ 2 ^ m * (b + 2 * m + 7) :=
    Nat.mul_le_mul_right _ h2
  have h4 : 2 ^ m * (b + 2 * m + 7) ≤ 2 ^ m * (C * m ^ D) :=
    Nat.mul_le_mul_left _ hb
  omega

/-! ## 输入编码：`m` + 表 + 候选 → 位串 -/

/-- `m` 的一元编码 + 终止符 `false`。 -/
def encM (m : ℕ) : List Bool := List.replicate m true ++ [false]

/-- 输入编码：`m` 的一元段，然后表，然后候选区。 -/
def encInput (m : ℕ) (tab y : List Bool) : List Bool := encM m ++ tab ++ y

/-- 读一元段：读 `k` 个 `true` 后遇 `false`，返回 `(k, 剩下)`。 -/
def decM : ℕ → List Bool → Option (ℕ × List Bool)
  | k, [] => none
  | k, b :: bs => if b then decM (k + 1) bs else some (k, bs)

theorem decM_encM : ∀ (k m : ℕ) (rest : List Bool),
    decM k (List.replicate m true ++ false :: rest) = some (k + m, rest)
  | k, 0, rest => by simp [decM]
  | k, m + 1, rest => by
    rw [List.replicate_succ, List.cons_append]
    simp only [decM, if_true]
    rw [decM_encM (k + 1) m rest]
    rw [show k + 1 + m = k + (m + 1) by omega]

/-- 解码输入串：先读一元段得 `m`，再把剩下的尾部按「最后 `m` 位是候选」切开。 -/
def decInput (x : List Bool) : Option (ℕ × List Bool × List Bool) :=
  match decM 0 x with
  | none => none
  | some (m, rest) =>
    if m ≤ rest.length then
      some (m, rest.take (rest.length - m), rest.drop (rest.length - m))
    else none

/-- 一元段开头的串：解出来是 `m` + 尾部切两半。 -/
theorem decInput_unary (m : ℕ) (rest : List Bool) (hle : m ≤ rest.length) :
    decInput (List.replicate m true ++ false :: rest)
      = some (m, rest.take (rest.length - m), rest.drop (rest.length - m)) := by
  simp only [decInput, decM_encM, Nat.zero_add, if_pos hle]

/-- 编码 → 解码 往返（候选区长度 `m` 时）。 -/
theorem decInput_encInput (m : ℕ) (tab y : List Bool) (hy : y.length = m) :
    decInput (encInput m tab y) = some (m, tab, y) := by
  have hu : encInput m tab y = List.replicate m true ++ false :: (tab ++ y) := by
    simp [encInput, encM]
  rw [hu, decInput_unary m (tab ++ y) (by simp [List.length_append, hy])]
  have hlen : (tab ++ y).length - m = tab.length := by
    simp [List.length_append, hy]
  rw [hlen]
  simp

/-- 编码长度（线性，T9 的步数账要用）。 -/
theorem encInput_length (m : ℕ) (tab y : List Bool) :
    (encInput m tab y).length = m + 1 + tab.length + y.length := by
  simp [encInput, encM, List.length_append]
  omega

/-- 编码是单射（同一 `m` 下）。 -/
theorem encInput_inj {m m' : ℕ} {tab tab' y y' : List Bool}
    (hy : y.length = m) (hy' : y'.length = m')
    (h : encInput m tab y = encInput m' tab' y') : m = m' ∧ tab = tab' ∧ y = y' := by
  have hc : some (m, tab, y) = some (m', tab', y') := by
    rw [← decInput_encInput m tab y hy, h, decInput_encInput m' tab' y' hy']
  have := Option.some.inj hc
  injection this with h1 h2
  injection h2 with h3 h4
  exact ⟨h1, h3, h4⟩

/-! ## 与 `TM.init` 对齐 -/

/-- 带子内容（左文反序 + 头 + 右文）。 -/
def tapeContent {Q Γ : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- `init` 的带子内容就是输入串（`inp` 逐字映射）。 -/
theorem tapeContent_init_cons {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (b : Bool) (bs : List Bool) :
    tapeContent (M.init (b :: bs)) = (b :: bs).map M.inp := by
  simp [tapeContent, TM.init]

/-- 本机（`inp = some`）的初始带子内容就是 `pack x`。 -/
theorem tapeContent_init_loop (B : TM Qb (Option Bool)) (b : Bool) (bs : List Bool) :
    tapeContent ((loopTM B).init (b :: bs)) = pack (b :: bs) := by
  rw [show pack (b :: bs) = (b :: bs).map some from rfl]
  exact tapeContent_init_cons (loopTM B) b bs

/-- 「在家」格局读出来的正是候选位串（前面多一格空白）。 -/
theorem homeAt_read (q : Qb) (b : Bool) (rest : List Bool) :
    tapeContent (homeAt (Sum.inl q : Qb ⊕ Fin 6) (b :: rest)) = none :: pack (b :: rest) := by
  simp [tapeContent, homeAt, homeT]

/-- `TM.init` 的左文恒为空。 -/
theorem init_left_nil (B : TM Qb (Option Bool)) (x : List Bool) :
    ((loopTM B).init x).left = [] := by cases x <;> rfl

/-- 「在家」格局的左文恒为 `[none]`（头左边紧挨一格空白）。 -/
theorem homeAt_left (q : Qb) (bs : List Bool) :
    (homeAt (Sum.inl q : Qb ⊕ Fin 6) bs).left = [none] := by
  cases bs <;> rfl

/-- **硬事实：`TM.init` 永远到不了「在家」形状**（差那一格空白）。
所以输入串落成「在家」形状必须靠一段前置机（`NOTES_T7_loop.md` 里的 `initWork`）。 -/
theorem init_ne_home (B : TM Qb (Option Bool)) (x : List Bool) (bs : List Bool) :
    (loopTM B).init x ≠ homeAt (Sum.inl B.start : Qb ⊕ Fin 6) bs := by
  intro h
  have hl := congrArg Cfg.left h
  rw [init_left_nil, homeAt_left] at hl
  exact (by simp : ([] : List (Option Bool)) ≠ [none]) hl

end EnumLoop
end PvsNP
