import PvsNP.WriteEntryV3TM

/-!
# L7ai · 写段整段定理 `writeTM_sep_run`（接 `writeTM` 的交接点）

接 `CARD_L7ai_表项回写续.md` 与 `20548a2` 的交接点。只 import `WriteEntryV3TM`，不改它。

## 内容

1. 补上上一轮卡住的算术引理：`take_succ_last'`（= `List.take_concat_get` 的 `++ [·]` 形态）；
2. `blkΓ`（位符号串的 `Γ` 版）及其长度 / 成员 / 取项 / `drop` 引理；
3. 单步引理：`step_ws_left`（非末位，写一位并左移）、`step_ws_stay`（末位，写后 stay）；
4. 写段不变式 `run_bits`：从第 `j` 格 `sep` 起恰 `s+1` 步后带面形态；
5. `writeTM_sep_run`：恰 `k+1` 步，带面 = `前段 ++ cell k v ++ 后段`（左栈写法：
   左栈 `(blkΓ k o).reverse ++ L₀`，跑完左栈恰为 `L₀`）。

判据：零 sorry / admit / 新 axiom / native_decide。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteEntryRun

open PvsNP.TapeV3 PvsNP.SeqTM PvsNP.WriteEntryV3TM

abbrev Γ : Type := Option V3Sym

/-! ## 1. 算术引理（上一轮的卡点） -/

/-- `take m ++ [l[m]] = take (m+1)`（`m` 在界内）。上一轮卡在这条与 `headOpt`/`tail` 的对接。 -/
theorem take_succ_last' {α : Type} (xs : List α) (m : ℕ) (h : m < xs.length) :
    xs.take m ++ [xs[m]] = xs.take (m + 1) := by
  rw [← List.concat_eq_append]
  exact List.take_concat_get (l := xs) h

/-! ## 2. `Γ` 版位符号串 -/

/-- 位符号串（`blk` 包进 `some`）。 -/
def blkΓ (k n : ℕ) : List Γ := (blk k n).map some

theorem blkΓ_length (k n : ℕ) : (blkΓ k n).length = k := by
  simp [blkΓ, blk_length]

theorem blkΓ_mem {k n : ℕ} {a : Γ} (ha : a ∈ blkΓ k n) : ∃ m, a = some (V3Sym.b m) := by
  simp only [blkΓ, blk, List.mem_map] at ha
  obtain ⟨s, ⟨m, _, rfl⟩, rfl⟩ := ha
  exact ⟨m, rfl⟩

theorem blkΓ_get {k n i : ℕ} (hi : i < k) :
    (blkΓ k n)[i]'(by simpa [blkΓ_length] using hi) = some (V3Sym.b (n / 2 ^ i % 2)) := by
  simp only [blkΓ, List.getElem_map]
  simp [blk, bits]

theorem blkΓ_drop_eq {k v s : ℕ} (hs : s < k) :
    (blkΓ k v).drop s = some (V3Sym.b (v / 2 ^ s % 2)) :: (blkΓ k v).drop (s + 1) := by
  have h := List.drop_eq_getElem_cons (l := blkΓ k v) (i := s) (by simpa [blkΓ_length] using hs)
  rw [h, blkΓ_get hs]

theorem blkΓ_drop_nil {k v : ℕ} : (blkΓ k v).drop k = [] :=
  List.drop_eq_nil_of_le (by simp [blkΓ_length])

/-- 状态移位：`bump k (i+1)` 就是 `wsS k (i+1)`（`i+1 < k`）。 -/
theorem bump_eq_wsS {k i : ℕ} (hi : i + 1 < k) : bump k (i + 1) = wsS k (i + 1) hi := by
  rw [bump_succ hi]
  apply Fin.ext
  simp [wsS]

/-! ## 3. 单步引理 -/

/-- 非末位：读到 `b n`，写 `v` 的第 `k-(i+1)` 位，左移。 -/
theorem step_ws_left {k v i : ℕ} (hi : i < k) (hlt : i + 1 < k)
    (L R : List Γ) (n : ℕ) :
    (writeTM k v).step ⟨wsS k i hi, L, some (V3Sym.b n), R⟩
      = ⟨wsS k (i + 1) hlt, L.tail, headOpt L,
          bitSym (v / 2 ^ (k - (i + 1)) % 2) :: R⟩ := by
  rw [SeqTM.step_def, ite_eq_right (not_halted_write (v := v) hi _ _ _)]
  simp only [writeTM]
  rw [δ_bit hi (n := n), ite_eq_left hlt, bump_eq_wsS hlt]
  simp only [TM.move]
  exact move_left (writeTM k v) rfl (wsS k (i + 1) hlt)
    (some (V3Sym.b n) :: L) R (bitSym (v / 2 ^ (k - (i + 1)) % 2))

/-- 末位（`i+1 = k`）：写最低位后 `stay`，进 accept。 -/
theorem step_ws_stay {k v i : ℕ} (hi : i < k) (hge : ¬ i + 1 < k)
    (L R : List Γ) (n : ℕ) :
    (writeTM k v).step ⟨wsS k i hi, L, some (V3Sym.b n), R⟩
      = ⟨accS k, L, bitSym (v / 2 ^ (k - (i + 1)) % 2), R⟩ := by
  rw [SeqTM.step_def, ite_eq_right (not_halted_write (v := v) hi _ _ _)]
  simp only [writeTM]
  rw [δ_bit hi (n := n), ite_eq_right hge, bump_last hi hge, TM.move]

/-! ## 4. 写段不变式 -/

/-- 从 `sep` 起、写 `s` 位之后的带面形态（`s < k`）。 -/
theorem run_bits (k v o : ℕ) (L₀ R : List Γ) :
    ∀ (s : ℕ) (hs : s < k),
      (writeTM k v).run (s + 1)
        ⟨scanS k, (blkΓ k o).reverse ++ L₀, some V3Sym.sep, R⟩
      = ⟨wsS k s hs, (blkΓ k o).reverse.drop (s + 1) ++ L₀,
          headOpt ((blkΓ k o).reverse.drop s),
          (blkΓ k v).drop (k - s) ++ some V3Sym.sep :: R⟩ := by
  intro s
  induction s with
  | zero =>
    intro hs
    have hk : 0 < k := hs
    obtain ⟨a, rev1, hrev⟩ : ∃ a t, (blkΓ k o).reverse = a :: t := by
      cases h : (blkΓ k o).reverse with
      | nil =>
        have hl := congrArg List.length h
        simp [blkΓ_length] at hl
        omega
      | cons a t => exact ⟨a, t, rfl⟩
    rw [TM.run_succ]
    rw [show (writeTM k v).run 0
        ⟨scanS k, (blkΓ k o).reverse ++ L₀, some V3Sym.sep, R⟩
        = ⟨scanS k, (blkΓ k o).reverse ++ L₀, some V3Sym.sep, R⟩ from rfl]
    rw [SeqTM.step_def, ite_eq_right (not_halted_scan (v := v) rfl _ _ _)]
    simp only [writeTM]
    rw [δ_sep (q := scanS k) (k := k) (v := v) rfl]
    rw [hrev, List.cons_append]
    simp only [TM.move]
    simp [wsS, blkΓ_drop_nil, headOpt]
  | succ s ih =>
    intro hs
    have hs' : s < k := by omega
    rw [show s + 1 + 1 = (s + 1) + 1 from rfl, TM.run_succ, ih hs']
    have hslen : s < (blkΓ k o).reverse.length := by
      simpa [List.length_reverse, blkΓ_length] using hs'
    have hdrop : (blkΓ k o).reverse.drop s
        = (blkΓ k o).reverse[s] :: (blkΓ k o).reverse.drop (s + 1) :=
      List.drop_eq_getElem_cons hslen
    have hmem : (blkΓ k o).reverse[s] ∈ blkΓ k o := by
      rw [← List.mem_reverse]
      exact List.getElem_mem hslen
    obtain ⟨n, hn⟩ := blkΓ_mem hmem
    rw [hdrop, hn]
    simp only [headOpt]
    rw [step_ws_left hs' hs (L := (blkΓ k o).reverse.drop (s + 1) ++ L₀)
      (R := (blkΓ k v).drop (k - s) ++ some V3Sym.sep :: R) (n := n)]
    have hlen1 : s + 1 < (blkΓ k o).reverse.length := by
      simpa [List.length_reverse, blkΓ_length] using hs
    have hd1 : (blkΓ k o).reverse.drop (s + 1)
        = (blkΓ k o).reverse[s + 1] :: (blkΓ k o).reverse.drop (s + 2) :=
      List.drop_eq_getElem_cons hlen1
    rw [hd1, List.cons_append]
    simp only [List.tail_cons, headOpt]
    rw [show k - s = (k - (s + 1)) + 1 from by omega]
    rw [blkΓ_drop_eq (k := k) (v := v) (show k - (s + 1) < k by omega)]
    rfl

/-! ## 5. 主定理：`k+1` 步、带面 = `前段 ++ cell k v ++ 后段` -/

/-- **写段整段定理**：从第 `j` 格 `sep` 起（左栈 = 该格 `k` 位反序 ++ 前段），恰 `k+1` 步后
左栈 = 前段，读头落在第 `j` 格最低位（值 `v % 2`），右侧 = 新格其余位 ++ `sep` ++ 后段。 -/
theorem writeTM_sep_run (k v : ℕ) (hk : 1 ≤ k) (L₀ R : List Γ) (o : ℕ) :
    (writeTM k v).run (k + 1)
        ⟨scanS k, (blkΓ k o).reverse ++ L₀, some V3Sym.sep, R⟩
      = ⟨accS k, L₀, some (V3Sym.b (v % 2)),
          (blkΓ k v).tail ++ some V3Sym.sep :: R⟩ := by
  have hkm : k - 1 < k := by omega
  have hk1 := run_bits k v o L₀ R (k - 1) hkm
  rw [show k - 1 + 1 = k from by omega] at hk1
  rw [(writeTM k v).run_add k 1, hk1]
  rw [show (blkΓ k o).reverse.drop k = [] from by
    simp [List.length_reverse, blkΓ_length]]
  simp only [List.nil_append]
  have hlen : k - 1 < (blkΓ k o).reverse.length := by
    simpa [List.length_reverse, blkΓ_length] using hkm
  have hd : (blkΓ k o).reverse.drop (k - 1)
      = (blkΓ k o).reverse[k - 1] :: (blkΓ k o).reverse.drop k := by
    have h := List.drop_eq_getElem_cons hlen
    rwa [show k - 1 + 1 = k from by omega] at h
  have hmem : (blkΓ k o).reverse[k - 1] ∈ blkΓ k o := by
    rw [← List.mem_reverse]
    exact List.getElem_mem hlen
  obtain ⟨n, hn⟩ := blkΓ_mem hmem
  rw [hd, hn]
  simp only [headOpt]
  rw [show k - (k - 1) = 1 from by omega]
  rw [TM.run_succ]
  rw [show (writeTM k v).run 0
      ⟨wsS k (k - 1) hkm, L₀, some (V3Sym.b n),
        (blkΓ k v).drop 1 ++ some V3Sym.sep :: R⟩
      = ⟨wsS k (k - 1) hkm, L₀, some (V3Sym.b n),
          (blkΓ k v).drop 1 ++ some V3Sym.sep :: R⟩ from rfl]
  rw [step_ws_stay hkm (by omega)
    (L := L₀) (R := (blkΓ k v).drop 1 ++ some V3Sym.sep :: R) (n := n)]
  rw [show k - ((k - 1) + 1) = 0 from by omega]
  simp [bitSym, List.drop_one]

end WriteEntryRun
end PvsNP

#print axioms PvsNP.WriteEntryRun.take_succ_last'
#print axioms PvsNP.WriteEntryRun.blkΓ_drop_eq
#print axioms PvsNP.WriteEntryRun.step_ws_left
#print axioms PvsNP.WriteEntryRun.step_ws_stay
#print axioms PvsNP.WriteEntryRun.run_bits
#print axioms PvsNP.WriteEntryRun.writeTM_sep_run
