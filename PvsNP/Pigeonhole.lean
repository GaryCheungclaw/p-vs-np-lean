import PvsNP.BudgetMono

/-!
# 配置计数（鸽笼引理的地基）

「空间 `S` 内的格局数 ≤ `configCount k m S`」是时间桥的全部依据。这个文件把编码的地基打牢：

* `tapeOf c`：`left`（倒过来）`+ head + right` 拼成一条带子，长度**正好**是 `c.space`
* `pad l`：长度 ≤ `S` 的带子 → `Fin S → Option (Fin m)`（超界给 `none`，正好对上 `(m+1)^S`）
* `eq_of_pad`：长度相同 + 补零函数相同 ⇒ 带子相同
* `cfg_ext`：状态相同 + `left` 长度相同 + 带子相同 ⇒ 配置相同（分割位置由长度定死）

判据：`lake env lean PvsNP/Pigeonhole.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

variable {k m S : ℕ}

/-- 左半倒过来 + 头 + 右半 = 一条带子。 -/
def tapeOf (c : Cfg (Fin k) (Fin m)) : List (Fin m) :=
  c.left.reverse ++ c.head :: c.right

/-- 带子长度正好是空间。 -/
@[simp] theorem tapeOf_length (c : Cfg (Fin k) (Fin m)) :
    (tapeOf c).length = c.space := by
  simp only [tapeOf, Cfg.space, List.length_append, List.length_reverse, List.length_cons]
  omega

/-- 补位编码：第 `i` 格取第 `i` 个符号，超界给 `none`。 -/
def pad (l : List (Fin m)) (n : ℕ) : Fin n → Option (Fin m) :=
  fun i => l[i.val]?

/-- **`pad` 单射**：两条长度不超过 `n` 的带子，补位函数相同 ⇒ 列表相同。 -/
theorem eq_of_pad {l₁ l₂ : List (Fin m)} {n : ℕ}
    (h1 : l₁.length ≤ n) (h2 : l₂.length ≤ n) (hp : pad l₁ n = pad l₂ n) : l₁ = l₂ := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have h := congrFun hp ⟨i, hi⟩
    simpa [pad] using h
  · rw [List.getElem?_eq_none (le_trans h1 (by omega)),
      List.getElem?_eq_none (le_trans h2 (by omega))]

/-- 去掉「左半 + 头」正好剩右半。 -/
theorem drop_shift {α : Type} (x y : List α) (c : α) :
    (x ++ c :: y).drop (x.length + 1) = y := by
  induction x with
  | nil => rfl
  | cons z x ih =>
    show (z :: (x ++ c :: y)).drop (x.length + 1 + 1) = y
    rw [List.drop_succ_cons]
    exact ih

/-- **配置还原**：状态 + `left` 长度 + 带子 ⇒ 整个配置（分割位置由长度定死）。 -/
theorem cfg_ext {c c' : Cfg (Fin k) (Fin m)} (hst : c.state = c'.state)
    (hlen : c.left.length = c'.left.length) (htape : tapeOf c = tapeOf c') : c = c' := by
  obtain ⟨s, l, a, r⟩ := c
  obtain ⟨s', l', a', r'⟩ := c'
  simp only at hst hlen htape
  subst hst
  have hrev : l.reverse = l'.reverse := by
    have h := congrArg (List.take l.length) htape
    simpa [tapeOf, List.take_left, hlen] using h
  have hl : l = l' := by
    have := congrArg List.reverse hrev
    simpa using this
  have hrest : a :: r = a' :: r' := by
    have h := htape
    simp only [tapeOf] at h
    rw [hrev] at h
    exact List.append_cancel_left h
  simp only [List.cons.injEq] at hrest
  obtain ⟨ha, hr⟩ := hrest
  rw [hl, ha, hr]

/-- **配置编码**：状态 + (`left` 长度，补位后的带子)。 -/
def encode (c : Cfg (Fin k) (Fin m)) (h : c.space ≤ S) :
    Fin k × (Fin (S + 1) × (Fin S → Option (Fin m))) :=
  (c.state, ⟨c.left.length, by
    have : c.left.length ≤ c.space := by simp [Cfg.space]; omega
    omega⟩, pad (tapeOf c) S)

/-- 编码单射：空间够的配置一个不丢地塞进有限元组。 -/
theorem encode_injective :
    Function.Injective (fun p : {c : Cfg (Fin k) (Fin m) // c.space ≤ S} =>
      encode p.1 p.2) := by
  rintro ⟨c, hc⟩ ⟨c', hc'⟩ heq
  simp only [encode, Prod.mk.injEq] at heq
  obtain ⟨hst, hleft, hpad⟩ := heq
  have hlen : c.left.length = c'.left.length := congrArg Fin.val hleft
  have htape : tapeOf c = tapeOf c' := by
    refine eq_of_pad ?_ ?_ hpad
    · rw [tapeOf_length]; exact hc
    · rw [tapeOf_length]; exact hc'
  have : c = c' := cfg_ext hst hlen htape
  subst this
  rfl

/-- 空间 `S` 内的配置是有限集（借编码单射）。 -/
noncomputable instance fintypeCfgLe : Fintype {c : Cfg (Fin k) (Fin m) // c.space ≤ S} :=
  Fintype.ofInjective (fun p => encode p.1 p.2) encode_injective

/-- **计数主引理**：空间 `S` 内的配置数不超过 `configCount k m S`。 -/
theorem card_cfg_le :
    Fintype.card {c : Cfg (Fin k) (Fin m) // c.space ≤ S} ≤ configCount k m S := by
  have hle : Fintype.card {c : Cfg (Fin k) (Fin m) // c.space ≤ S} ≤
      Fintype.card (Fin k × (Fin (S + 1) × (Fin S → Option (Fin m)))) :=
    Fintype.card_le_of_injective _ encode_injective
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_option] at hle
  calc Fintype.card {c : Cfg (Fin k) (Fin m) // c.space ≤ S}
      ≤ k * ((S + 1) * (m + 1) ^ S) := hle
    _ = k * (S + 1) * (m + 1) ^ S := by ring
    _ ≤ configCount k m S := by
        unfold configCount
        omega

end PvsNP

#print axioms PvsNP.tapeOf_length
#print axioms PvsNP.eq_of_pad
#print axioms PvsNP.cfg_ext
#print axioms PvsNP.card_cfg_le
