import PvsNP.CodeOracle

/-!
# 机器代码的编码层（SpaceDecider 路线 · 路 B，第二部分）

在 `PvsNP.CodeOracle` 的一元自定界原语之上，把一台 `SpaceDecider` 编码成位串：

```
codeBits s z S =
   |S+1| 0  |len z+1| 0  z  |k+1| 0  |m+1| 0  |d+1| 0
   |start+1| 0  |accept+1| 0  |reject+1| 0  |blank+1| 0
   |inp false +1| 0  |inp true +1| 0
   <表：k*m 个三元组 (q', g', dir)，行主序>
```

交付：`tableList`（`List.ofFn` over `Fin (k*m)`，行主序）、`tableList_getElem`、
`chunk3` 往返、`tableList_*`（按位置取项；**没有**做整表单射）、`codeBits` + **`codeBits_inj`**、`codeOracle` +
`codeOracle_codeBits`。

判据：零报错、无 sorryAx。
-/

namespace PvsNP
open CodeBits

/-! ## 1. 转移表 → 平铺自然数列表 -/

/-- 方向编码成 `ℕ`（只要求单射）。 -/
def dirCode : Dir → ℕ
  | .left => 0
  | .right => 1
  | .stay => 2

theorem dirCode_inj {c c' : Dir} (h : dirCode c = dirCode c') : c = c' := by
  cases c <;> cases c' <;> simp_all [dirCode]

/-- 表项（用自然数索引，越界时给 0）：`(目标状态, 目标字符, 方向)`。 -/
def δNat (s : SpaceDecider) (q g : ℕ) : ℕ × ℕ × ℕ :=
  if h : q < s.k ∧ g < s.m then
    let c := s.M.δ ⟨q, h.1⟩ ⟨g, h.2⟩
    (c.1.val, c.2.1.val, dirCode c.2.2)
  else (0, 0, 0)

/-- 第 `i` 个表项（行主序：`q := i / m`，`g := i % m`）。 -/
def tableFn (s : SpaceDecider) (i : Fin (s.k * s.m)) : ℕ × ℕ × ℕ :=
  δNat s (i.val / s.m) (i.val % s.m)

/-- 转移表（`k*m` 项，行主序）。 -/
def tableList (s : SpaceDecider) : List (ℕ × ℕ × ℕ) := List.ofFn (tableFn s)

/-- 转移表的平铺形式（每项三段）。 -/
def tableFlat (s : SpaceDecider) : List ℕ :=
  (tableList s).flatMap (fun p => [p.1, p.2.1, p.2.2])

/-- 每三个一组切开。 -/
def chunk3 : List ℕ → List (ℕ × ℕ × ℕ)
  | a :: b :: c :: r => (a, b, c) :: chunk3 r
  | _ => []

theorem tableList_length (s : SpaceDecider) : (tableList s).length = s.k * s.m := by
  simp [tableList]

/-- **行主序取表**：第 `q*m+g` 项就是 `(δ q g)` 的三段编码。 -/
theorem tableList_getElem (s : SpaceDecider) (q : Fin s.k) (g : Fin s.m)
    (hlt : q.val * s.m + g.val < s.k * s.m) :
    (tableList s)[q.val * s.m + g.val]? =
      some ((s.M.δ q g).1.val, (s.M.δ q g).2.1.val, dirCode (s.M.δ q g).2.2) := by
  have hv1 : (q.val * s.m + g.val) / s.m = q.val := idx_div g.isLt
  have hv2 : (q.val * s.m + g.val) % s.m = g.val := idx_mod g.isLt
  rw [tableList, List.getElem?_ofFn, dif_pos hlt]
  show some (δNat s ((q.val * s.m + g.val) / s.m) ((q.val * s.m + g.val) % s.m)) = _
  rw [hv1, hv2, δNat, dif_pos ⟨q.isLt, g.isLt⟩]

theorem flatTriple_length (l : List (ℕ × ℕ × ℕ)) :
    (l.flatMap (fun p => [p.1, p.2.1, p.2.2])).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [ih, Nat.mul_succ]

theorem chunk3_flatTriple (l : List (ℕ × ℕ × ℕ)) :
    chunk3 (l.flatMap (fun p => [p.1, p.2.1, p.2.2])) = l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b, c⟩ := p
    simp [chunk3, ih]

theorem tableFlat_length (s : SpaceDecider) :
    (tableFlat s).length = 3 * (s.k * s.m) := by
  rw [tableFlat, flatTriple_length, tableList_length]

theorem chunk3_tableFlat (s : SpaceDecider) : chunk3 (tableFlat s) = tableList s := by
  rw [tableFlat]
  exact chunk3_flatTriple _


/-! ## 3. 整串编码 -/

/-- 机器 + 输入 + 空间预算 → 位串。 -/
def codeBits (s : SpaceDecider) (z : List Bool) (S : ℕ) : List Bool :=
  CodeBits.unary S ++ CodeBits.unary z.length ++ z
    ++ CodeBits.unary s.k ++ CodeBits.unary s.m ++ CodeBits.unary s.d
    ++ CodeBits.unary s.M.start.val ++ CodeBits.unary s.M.accept.val ++ CodeBits.unary s.M.reject.val
    ++ CodeBits.unary s.M.blank.val ++ CodeBits.unary (s.M.inp false).val ++ CodeBits.unary (s.M.inp true).val
    ++ encNats (tableFlat s)

theorem fin_eq_of_val_eq {n : ℕ} {a b : Fin n} (h : a.val = b.val) : a = b := Fin.ext h

/-- **转移表的点值注入**：表串相同 ⇒ 转移函数逐点相同。 -/
theorem table_delta_eq {k m : ℕ} {M M' : TM (Fin k) (Fin m)} {d d' : ℕ}
    (h : encNats (tableFlat ⟨k, m, M, d⟩) = encNats (tableFlat ⟨k, m, M', d'⟩)) :
    M.δ = M'.δ := by
  have hlen : (tableFlat (⟨k, m, M, d⟩ : SpaceDecider)).length =
      (tableFlat (⟨k, m, M', d'⟩ : SpaceDecider)).length := by
    rw [tableFlat_length, tableFlat_length]
  have h' : encNats (tableFlat (⟨k, m, M, d⟩ : SpaceDecider)) ++ [] =
      encNats (tableFlat (⟨k, m, M', d'⟩ : SpaceDecider)) ++ [] := by simpa using h
  obtain ⟨hTF, -⟩ := encNats_inj hlen h'
  have hTL : tableList (⟨k, m, M, d⟩ : SpaceDecider) = tableList (⟨k, m, M', d'⟩ : SpaceDecider) := by
    have := congrArg chunk3 hTF
    simpa [chunk3_tableFlat] using this
  funext q g
  have hlt : q.val * m + g.val < k * m := idx_lt q.isLt g.isLt
  have e1 := tableList_getElem (⟨k, m, M, d⟩ : SpaceDecider) q g hlt
  have e2 := tableList_getElem (⟨k, m, M', d'⟩ : SpaceDecider) q g hlt
  rw [hTL] at e1
  have htrip : ((M.δ q g).1.val, (M.δ q g).2.1.val, dirCode (M.δ q g).2.2)
      = ((M'.δ q g).1.val, (M'.δ q g).2.1.val, dirCode (M'.δ q g).2.2) :=
    Option.some.inj (e1.symm.trans e2)
  have ha : (M.δ q g).1.val = (M'.δ q g).1.val := congrArg Prod.fst htrip
  have hb : (M.δ q g).2.1.val = (M'.δ q g).2.1.val := congrArg (fun p => p.2.1) htrip
  have hc : dirCode (M.δ q g).2.2 = dirCode (M'.δ q g).2.2 := congrArg (fun p => p.2.2) htrip
  have hq : M.δ q g = M'.δ q g := by
    refine Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (dirCode_inj hc))
  exact hq


/-- 剥掉一段任意位串（长度已知）。 -/
theorem peel_list {z z' r r' : List Bool} (hlen : z.length = z'.length)
    (h : z ++ r = z' ++ r') : z = z' ∧ r = r' := by
  have hz : z = z' := by
    have ht := congrArg (fun l => l.take z.length) h
    have h1 : (z ++ r).take z.length = z := by
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have h2 : (z' ++ r').take z.length = z' := by
      rw [List.take_append_of_le_length hlen.le, List.take_of_length_le hlen.ge]
    rw [h1, h2] at ht
    exact ht
  subst hz
  exact ⟨rfl, List.append_cancel_left h⟩

theorem codeBits_inj {s s' : SpaceDecider} {z z' : List Bool} {S S' : ℕ}
    (h : codeBits s z S = codeBits s' z' S') : s = s' ∧ z = z' ∧ S = S' := by
  obtain ⟨k, m, M, d⟩ := s
  obtain ⟨k', m', M', d'⟩ := s'
  simp only [codeBits] at h
  simp only [List.append_assoc] at h
  obtain ⟨hS, h⟩ := unary_inj_cons h
  obtain ⟨hlen, h⟩ := unary_inj_cons h
  obtain ⟨hz, h⟩ := peel_list hlen h
  obtain ⟨hk, h⟩ := unary_inj_cons h
  obtain ⟨hm, h⟩ := unary_inj_cons h
  obtain ⟨hd, h⟩ := unary_inj_cons h
  obtain ⟨hst, h⟩ := unary_inj_cons h
  obtain ⟨hac, h⟩ := unary_inj_cons h
  obtain ⟨hrj, h⟩ := unary_inj_cons h
  obtain ⟨hbl, h⟩ := unary_inj_cons h
  obtain ⟨hif, h⟩ := unary_inj_cons h
  obtain ⟨hit, h⟩ := unary_inj_cons h
  subst hk
  subst hm
  subst hd
  have htab : encNats (tableFlat (⟨k, m, M, d⟩ : SpaceDecider)) =
      encNats (tableFlat (⟨k, m, M', d⟩ : SpaceDecider)) := h
  have hδ : M.δ = M'.δ := table_delta_eq (d := d) (d' := d) htab
  have hinp : M.inp = M'.inp := by
    funext b
    cases b
    · exact Fin.ext hif
    · exact Fin.ext hit
  have hM : M = M' := by
    have := (TM.mk.injEq M.start M.accept M.reject M.blank M.inp M.δ
      M'.start M'.accept M'.reject M'.blank M'.inp M'.δ).mpr
      ⟨Fin.ext hst, Fin.ext hac, Fin.ext hrj, Fin.ext hbl, hinp, hδ⟩
    exact this
  subst hM
  exact ⟨rfl, hz, hS⟩


/-! ## 4. oracle -/

/-- 「存在某个 `(s, z, S)` 编码成 `w`，且在那个空间预算内接受」。 -/
noncomputable def codeOracle (w : List Bool) : Bool :=
  @decide (∃ s : SpaceDecider, ∃ z : List Bool, ∃ S : ℕ,
    w = codeBits s z S ∧ acceptsInSpace s.M z S = true) (Classical.propDecidable _)

/-- **在编码串上 oracle 就等于机器本身**。 -/
theorem codeOracle_codeBits (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    codeOracle (codeBits s z S) = true ↔ acceptsInSpace s.M z S = true := by
  classical
  constructor
  · intro h
    have hex := of_decide_eq_true (by simpa [codeOracle] using h)
    obtain ⟨s', z', S', heq, hacc⟩ := hex
    obtain ⟨hs, hz, hS⟩ := codeBits_inj heq
    subst hs; subst hz; subst hS
    exact hacc
  · intro hacc
    exact decide_eq_true ⟨s, z, S, rfl, hacc⟩

#print axioms PvsNP.tableList_getElem
#print axioms PvsNP.chunk3_tableFlat
#print axioms PvsNP.table_delta_eq
#print axioms PvsNP.codeBits_inj
#print axioms PvsNP.codeOracle_codeBits

end PvsNP
