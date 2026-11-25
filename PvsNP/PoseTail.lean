import PvsNP.PoseTM
import PvsNP.PrepTM
import PvsNP.Chain1

/-!
# 带「左端余量空白」的落位变体

`bitsEmitOTM` 跑完时，左边の表是 `块.reverse ++ [0]`：最远端多一格**余量空白**
（`rw` 段在左端推出来的）。于是「左移一格再回卷到块首」时，左表里就夹着这格空白：

* `rw_back_tail`：从「读头在块内、左表 = `l₀ ++ [0]`」一路左走，撞到余量空白停；
* `rwToStart_run_tail`：再右移一格 → 读头落在块首、左表 `[0]`、右表 = 块尾 + 原右表；
* `scan_run_tail`：`prep` 的扫描段允许右表尾多一格空白（那格会变成新的读头）；
* `prep_run_one_blank_tail`：于是 `prep` 的落位变体照样得到 `# 1^{|x|} _`，且右表仍是空的。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace PoseProof

variable (A : List Bool → Bool)

/-- 回卷段（左表尾多一格余量空白）：走到那格空白为止、进「右移」态。 -/
theorem rw_back_tail (l₀ : List Γ₅) (hnz : ∀ h ∈ l₀, h ≠ 0) {g : Γ₅} (hg : g ≠ 0)
    (r : List Γ₅) (buf : List Bool) :
    rwToStartOTM.orun A (l₀.length + 2) ⟨⟨⟨0, by decide⟩, l₀ ++ [0], g, r⟩, buf⟩ =
      ⟨⟨⟨1, by decide⟩, [], 0, l₀.reverse ++ g :: r⟩, buf⟩ := by
  induction l₀ generalizing g r with
  | nil =>
    simp only [List.nil_append]
    rw [show ([] : List Γ₅).length + 2 = 1 + 1 from rfl, OTM.orun_add,
      rw_left_cons A 0 [] hg r buf, rw_stop A [] (g :: r) buf]
    rfl
  | cons b l' ih =>
    have hbnz : b ≠ 0 := hnz b (by simp)
    have htnz : ∀ h ∈ l', h ≠ 0 := fun h hh => hnz h (by simp [hh])
    rw [show (b :: l').length + 2 = 1 + (l'.length + 2) from by
        rw [List.length_cons]; omega,
      OTM.orun_add, List.cons_append, rw_left_cons A b (l' ++ [0]) hg r buf,
      ih htnz (g := b) hbnz (g :: r)]
    congr 1
    simp [List.reverse_cons, List.append_assoc]

/-- **回卷到块首（余量空白版）**：读头在块内、左表 = `l₀ ++ [0]`、
右表 = `r` → 读头落在块首、左表 `[0]`、右表 = 块尾 + `r`。 -/
theorem rwToStart_run_tail (l₀ : List Γ₅) (hnz : ∀ h ∈ l₀, h ≠ 0) {g : Γ₅} (hg : g ≠ 0)
    (r : List Γ₅) (buf : List Bool) :
    rwToStartOTM.orun A ((l₀.length + 2) + 1) ⟨⟨⟨0, by decide⟩, l₀ ++ [0], g, r⟩, buf⟩ =
      ⟨⟨⟨2, by decide⟩, [0], (l₀.reverse ++ [g]).headD 0,
        (l₀.reverse ++ [g]).tail ++ r⟩, buf⟩ := by
  rw [OTM.orun_add, rw_back_tail A l₀ hnz hg r buf]
  have hb := rw_begin A (l₀.reverse ++ g :: r) buf
  rw [hb]
  have hassoc : l₀.reverse ++ g :: r = (l₀.reverse ++ [g]) ++ r := by simp
  rw [hassoc, headD_append_of_ne 0 (by simp), List.tail_append_of_ne_nil (by simp)]

end PoseProof

namespace PrepProof

/-- 扫描段（右表尾多一格空白）：那格空白会变成新的读头，结果右表仍是空。 -/
theorem scan_run_tail (ys : List Γ₅) (hne : ys ≠ []) (hn : ∀ g ∈ ys, g ≠ 0) (acc : List Γ₅) :
    prepTM.run ys.length ⟨⟨2, by decide⟩, acc, ys.headD 0, ys.tail ++ [0]⟩ =
      ⟨⟨2, by decide⟩, List.replicate ys.length c1 ++ acc, 0, []⟩ := by
  revert acc
  induction ys with
  | nil => intro acc; exact absurd rfl hne
  | cons g t ih =>
    intro acc
    have hg : g ≠ (0 : Γ₅) := hn g (by simp)
    have htnz : ∀ h ∈ t, h ≠ 0 := fun h hh => hn h (by simp [hh])
    simp only [List.headD_cons, List.tail_cons]
    rw [show (g :: t).length = 1 + t.length from by rw [List.length_cons]; omega,
      TM.run_add, step_scan hg acc (t ++ [0])]
    by_cases ht : t = []
    · subst ht
      simp only [List.nil_append, List.headD_cons, List.tail_cons]
      simp [TM.run]
    · have hhead : (t ++ [0]).headD 0 = t.headD 0 := by
        cases t with
        | nil => exact absurd rfl ht
        | cons a s => rfl
      have htail : (t ++ [0]).tail = t.tail ++ [0] := List.tail_append_of_ne_nil ht
      rw [hhead, htail, ih ht htnz (c1 :: acc), replicate_cons_append]
      simp [List.length_cons]
      omega

/-- **`prep` 主结论（余量空白版）**：位块 `x`、左表 `[0]`、右表尾多一格空白 →
`1^{|x|} #`，右表空的。 -/
theorem prep_run_one_blank_tail (ys : List Γ₅) (hne : ys ≠ []) (hn : ∀ g ∈ ys, g ≠ 0) :
    ∃ k : ℕ, prepTM.run k ⟨⟨0, by decide⟩, [0], ys.headD 0, ys.tail ++ [0]⟩ =
      ⟨⟨3, by decide⟩, List.replicate ys.length c1 ++ [cH], 0, []⟩ := by
  cases ys with
  | nil => exact absurd rfl hne
  | cons g t =>
    have hg : g ≠ (0 : Γ₅) := hn g (by simp)
    simp only [List.headD_cons, List.tail_cons]
    refine ⟨(2 + (g :: t).length) + 1, ?_⟩
    rw [TM.run_add (M := prepTM) (2 + (g :: t).length) 1 _]
    have hmid : prepTM.run (2 + (g :: t).length) ⟨⟨0, by decide⟩, [0], g, t ++ [0]⟩
        = ⟨⟨2, by decide⟩, List.replicate (g :: t).length c1 ++ [cH], 0, []⟩ := by
      rw [show 2 + (g :: t).length = 2 + (t.length + 1) from rfl,
        TM.run_add (M := prepTM) 2 (t.length + 1) _, step_prep_blank hg (t ++ [0])]
      exact scan_run_tail (g :: t) (by simp) hn [cH]
    rw [hmid, step_done]

end PrepProof

end PvsNP

#print axioms PvsNP.PoseProof.rw_back_tail
#print axioms PvsNP.PoseProof.rwToStart_run_tail
#print axioms PvsNP.PrepProof.scan_run_tail
#print axioms PvsNP.PrepProof.prep_run_one_blank_tail
