import PvsNP.WriteEntryRun

/-!
# L7an · 表项回写机 `writeEntryV3TM` 的整段 `run` 定理

交接卡：`CARD_L7an_收表项回写.md`。只 import `WriteEntryRun`（进而 `WriteEntryV3TM`），不改旧文件。

## 路线（照卡 §2 的三步）

1. `take_succ_cons`：`take` 的拆分（`take_succ_last'` 的 `++` 形态），供跳段归纳用；
2. `skip_run_le` / `skip_first_accept`：`skipTM` 前缀不变式（`t ≤ N` 时状态恰 `sqSt N t`），
   给出 `seqTM_run` 要的**首次 accept** 假设 `hfirst`；
3. `writeEntryV3_run_gen` + 表项版 `writeEntryV3_run` / `writeEntryV3_tape`：
   `(N+1)+1+(k+1)` 步，`fieldTape_setAt` 三段式。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteEntryFull

open PvsNP.TapeV3 PvsNP.SeqTM

abbrev Γ : Type := Option V3Sym

/-! ## 1. `take` 拆分 -/

/-- `take (m+1) = take m ++ [xs[m]]`（`m` 在界内）。 -/
theorem take_succ_cons {α : Type} (xs : List α) (m : ℕ) (h : m < xs.length) :
    xs.take (m + 1) = xs.take m ++ [xs[m]] :=
  (WriteEntryRun.take_succ_last' xs m h).symm

/-! ## 2. 带面符号「都好」：`≠ none`、`≠ some endSt` -/

theorem some_ne_none' {s : V3Sym} : (some s : Γ) ≠ none := by simp

theorem b_ne_endSt (i : ℕ) : (V3Sym.b i : V3Sym) ≠ V3Sym.endSt := by
  intro h; cases h

theorem sep_ne_endSt : (V3Sym.sep : V3Sym) ≠ V3Sym.endSt := by
  intro h; cases h

theorem some_ne_endSt_of {s : V3Sym} (h : s ≠ V3Sym.endSt) :
    (some s : Γ) ≠ some V3Sym.endSt := by
  intro hh
  exact h (by simpa using hh)

theorem mem_cell_sym {k n : ℕ} {s : V3Sym} (hs : s ∈ cell k n) :
    (∃ i, s = V3Sym.b i) ∨ s = V3Sym.sep := by
  rcases List.mem_append.mp (show s ∈ blk k n ++ [V3Sym.sep] from hs) with h | h
  · left
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    exact ⟨i, hi.symm⟩
  · right
    simpa using h

/-- 字段面里的每个符号都是 `some _` 且不是 `some endSt`。 -/
theorem good_fieldTape (k : ℕ) (l : List ℕ) :
    ∀ x ∈ List.map some (WriteEntryV3TM.fieldTape k l),
      x ≠ none ∧ x ≠ some V3Sym.endSt := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  have hcell : (∃ i, s = V3Sym.b i) ∨ s = V3Sym.sep := by
    obtain ⟨c, hc, hsc⟩ := List.mem_flatten.mp hs
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hc
    exact mem_cell_sym hsc
  refine ⟨some_ne_none', ?_⟩
  rcases hcell with ⟨i, rfl⟩ | rfl
  · exact some_ne_endSt_of (b_ne_endSt i)
  · exact some_ne_endSt_of sep_ne_endSt

/-- 位块（`Γ` 版）里的每个符号也是好的。 -/
theorem good_blkΓ (k n : ℕ) :
    ∀ x ∈ WriteEntryRun.blkΓ k n, x ≠ none ∧ x ≠ some V3Sym.endSt := by
  intro x hx
  obtain ⟨i, rfl⟩ := WriteEntryRun.blkΓ_mem hx
  exact ⟨some_ne_none', some_ne_endSt_of (b_ne_endSt i)⟩

theorem good_append {l₁ l₂ : List Γ}
    (h₁ : ∀ x ∈ l₁, x ≠ none ∧ x ≠ some V3Sym.endSt)
    (h₂ : ∀ x ∈ l₂, x ≠ none ∧ x ≠ some V3Sym.endSt) :
    ∀ x ∈ l₁ ++ l₂, x ≠ none ∧ x ≠ some V3Sym.endSt := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  exacts [h₁ x h, h₂ x h]

/-! ## 3. 跳段前缀不变式 -/

/-- 从起点右移 `t` 步（`t ≤ |pre|`）后的精确配置：已吃 `pre.take t`，读头在 `pre[t]`。 -/
theorem skip_run_le (N : ℕ) (pre : List Γ) (hpre : pre.length ≤ N) (hne : pre ≠ [])
    (hgood : ∀ x ∈ pre, x ≠ none ∧ x ≠ some V3Sym.endSt)
    (l : List Γ) (y : Γ) (rest : List Γ) :
    ∀ t ≤ pre.length,
      (SkipN.skipTM N).run t ⟨SkipN.sqSt N 0, l, pre.headD none, pre.tail ++ y :: rest⟩
        = ⟨SkipN.sqSt N t, (pre.take t).reverse ++ l,
            (pre.drop t ++ y :: rest).headD none, (pre.drop t ++ y :: rest).tail⟩ := by
  intro t
  induction t with
  | zero =>
    intro _
    cases pre with
    | nil => exact absurd rfl hne
    | cons a B => rfl
  | succ t ih =>
    intro ht
    have ht' : t ≤ pre.length := by omega
    have hlt : t < pre.length := by omega
    have hs : t < N := by omega
    have hd : pre.drop t = pre[t]'(hlt) :: pre.drop (t + 1) :=
      List.drop_eq_getElem_cons hlt
    have hmem : pre[t]'(hlt) ∈ pre := List.getElem_mem hlt
    have hZ : pre.drop t ++ y :: rest
        = pre[t]'(hlt) :: (pre.drop (t + 1) ++ y :: rest) := by
      rw [hd, List.cons_append]
    rw [(SkipN.skipTM N).run_add t 1, ih ht']
    rw [hZ]
    simp only [List.headD_cons, List.tail_cons]
    rw [show (SkipN.skipTM N).run 1
          ⟨SkipN.sqSt N t, (pre.take t).reverse ++ l, pre[t]'(hlt),
            pre.drop (t + 1) ++ y :: rest⟩
        = (SkipN.skipTM N).step
          ⟨SkipN.sqSt N t, (pre.take t).reverse ++ l, pre[t]'(hlt),
            pre.drop (t + 1) ++ y :: rest⟩ from rfl]
    rw [SkipN.step_go (N := N) (s := t) hs ((pre.take t).reverse ++ l) (pre[t]'(hlt))
      (pre.drop (t + 1) ++ y :: rest) (hgood _ hmem).1 (hgood _ hmem).2]
    have htake : pre[t]'(hlt) :: ((pre.take t).reverse ++ l)
        = (pre.take (t + 1)).reverse ++ l := by
      rw [take_succ_cons pre t hlt, List.reverse_append]
      simp
    rw [htake]

/-- **首次 accept**：`skipTM N` 从起点出发，前 `N` 步（严格小于 `N+1`）都还没进 accept。 -/
theorem skip_first_accept (N : ℕ) (pre : List Γ) (hpre : pre.length = N) (hne : pre ≠ [])
    (hgood : ∀ x ∈ pre, x ≠ none ∧ x ≠ some V3Sym.endSt)
    (l : List Γ) (y : Γ) (rest : List Γ) :
    ∀ t < N + 1,
      ((SkipN.skipTM N).run t ⟨SkipN.sqSt N 0, l, pre.headD none, pre.tail ++ y :: rest⟩).state
        ≠ (SkipN.skipTM N).accept := by
  intro t ht
  have hle : t ≤ pre.length := by omega
  rw [skip_run_le N pre (by omega) hne hgood l y rest t hle]
  intro hc
  have h1 : SkipN.sqSt N t = SkipN.sqSt N (N + 1) := hc
  have h2 := congrArg Fin.val h1
  rw [SkipN.sqSt_val (by omega), SkipN.sqSt_val (by omega)] at h2
  omega

/-! ## 4. 机器级主定理（`W` 任意、`|W| = j*(k+1)`） -/

/-- **整段 run**：跳 `N = j*(k+1)+k` 格（`N+1` 步）→ 交接 1 步 → 写 `k` 位（`k+1` 步），
共 `(N+1)+1+(k+1)` 步。读头落在第 `j` 格最低位，`accept`。 -/
theorem writeEntryV3_run_gen (k j v : ℕ) (hk : 1 ≤ k) (W : List Γ)
    (hw : W.length = j * (k + 1)) (o : ℕ) (L₀ R : List Γ)
    (hgoodW : ∀ x ∈ W ++ WriteEntryRun.blkΓ k o, x ≠ none ∧ x ≠ some V3Sym.endSt) :
    (WriteEntryV3TM.writeEntryV3TM k j v).run (j * (k + 1) + k + 1 + 1 + (k + 1))
      ⟨Sum.inl (SkipN.skipTM (j * (k + 1) + k)).start, L₀,
        (W ++ WriteEntryRun.blkΓ k o).headD none,
        (W ++ WriteEntryRun.blkΓ k o).tail ++ some V3Sym.sep :: R⟩
    = ⟨Sum.inr (WriteEntryV3TM.accS k),
        W.reverse ++ L₀,
        some (V3Sym.b (v % 2)),
        (WriteEntryRun.blkΓ k v).tail ++ some V3Sym.sep :: R⟩ := by
  set N := j * (k + 1) + k with hN
  generalize hpre : (W ++ WriteEntryRun.blkΓ k o) = pre
  have hlen : pre.length = N := by
    rw [← hpre, List.length_append, WriteEntryRun.blkΓ_length, hw, hN]
  have hpre_ne : pre ≠ [] := by
    intro h
    have h2 := congrArg List.length h
    rw [← hpre, List.length_append, WriteEntryRun.blkΓ_length] at h2
    simp at h2
    omega
  cases pre with
  | nil => exact absurd rfl hpre_ne
  | cons a B =>
  have hg' : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt := by
    rw [← hpre]; exact hgoodW
  show (WriteEntryV3TM.writeEntryV3TM k j v).run (N + 1 + 1 + (k + 1))
      ⟨Sum.inl (SkipN.skipTM N).start, L₀, a, B ++ some V3Sym.sep :: R⟩
    = ⟨Sum.inr (WriteEntryV3TM.accS k),
        W.reverse ++ L₀,
        some (V3Sym.b (v % 2)),
        (WriteEntryRun.blkΓ k v).tail ++ some V3Sym.sep :: R⟩
  have hne : (SkipN.skipTM N).accept ≠ (SkipN.skipTM N).reject := by
    show SkipN.sqSt N (N + 1) ≠ SkipN.sqSt N (N + 2)
    intro h
    have h2 := congrArg Fin.val h
    rw [SkipN.sqSt_val (by omega), SkipN.sqSt_val (by omega)] at h2
    omega
  have h1 : (SkipN.skipTM N).run (N + 1)
      ⟨SkipN.sqSt N 0, L₀, a, B ++ some V3Sym.sep :: R⟩
      = ⟨SkipN.sqSt N (N + 1), (a :: B).reverse ++ L₀, some V3Sym.sep, R⟩ :=
    SkipN.skipN_run N L₀ a B (some V3Sym.sep) R hlen hg'
  have hfirst := skip_first_accept N (a :: B) hlen (by simp) hg' L₀ (some V3Sym.sep) R
  have hmain := SeqTM.seqTM_run (M₁ := SkipN.skipTM N) (M₂ := WriteEntryV3TM.writeTM k v)
    (Γ := Γ) (by rfl) (WriteEntryV3TM.writeTM_wf k v) hne
    (⟨SkipN.sqSt N 0, L₀, a, B ++ some V3Sym.sep :: R⟩ : Cfg (Fin (N + 3)) Γ)
    (N + 1) (k + 1)
    (⟨SkipN.sqSt N (N + 1), (a :: B).reverse ++ L₀, some V3Sym.sep, R⟩ :
      Cfg (Fin (N + 3)) Γ) h1 rfl hfirst
  change (SeqTM.seqTM (SkipN.skipTM N) (WriteEntryV3TM.writeTM k v)).run
      (N + 1 + 1 + (k + 1))
      ⟨Sum.inl (SkipN.skipTM N).start, L₀, a, B ++ some V3Sym.sep :: R⟩
    = ⟨Sum.inr (WriteEntryV3TM.accS k), W.reverse ++ L₀,
        some (V3Sym.b (v % 2)),
        (WriteEntryRun.blkΓ k v).tail ++ some V3Sym.sep :: R⟩
  rw [show (⟨Sum.inl (SkipN.skipTM N).start, L₀, a, B ++ some V3Sym.sep :: R⟩ :
        Cfg (Fin (N + 3) ⊕ WriteEntryV3TM.Q k) Γ)
      = SeqTM.mapState Sum.inl
        (⟨SkipN.sqSt N 0, L₀, a, B ++ some V3Sym.sep :: R⟩ : Cfg (Fin (N + 3)) Γ) from rfl,
    hmain]
  rw [← hpre, List.reverse_append, List.append_assoc,
    show (WriteEntryV3TM.writeTM k v).start = WriteEntryV3TM.scanS k from rfl,
    WriteEntryRun.writeTM_sep_run k v hk (W.reverse ++ L₀) R o]
  rfl


end WriteEntryFull
end PvsNP

#print axioms PvsNP.WriteEntryFull.writeEntryV3_run_gen
