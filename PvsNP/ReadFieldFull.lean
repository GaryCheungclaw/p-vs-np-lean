import PvsNP.ReadFieldV3TM
import PvsNP.ReadFieldRead
import PvsNP.SeqTM

/-!
# L7ac · 读字段整机 `readFieldV3TM`：跳段 + 读段

把 L7u 的 `SkipN.skipTM`（右移，落格尾 `sep`）与 L7w 的 `ReadFieldRead.readBlkCntTM`
（从 `sep` 向左 Horner 读 `k` 位）用 `seqTM` 串起来：

`readFieldV3TM k j = seqTM (skipTM (j*(k+1)+k)) (readBlkCntTM k)`

步数：`(N+1) + 1 + (k+1)`，`N = j*(k+1)+k`（跳段含 accept 一步、交接一步、读段 `k+1`）。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`。
-/

set_option autoImplicit false
set_option linter.dupNamespace false

open PvsNP.TapeV3 PvsNP.SeqTM

namespace PvsNP
namespace ReadFieldFull

abbrev Γ : Type := ReadFieldRead.Γ

/-- 通用带面（读头左反序 + 读头 + 右）。 -/
def tape {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 跳到第 `j` 格尾部所需右移格数：`j` 整格 + 格内 `k` 位。 -/
def N (k j : ℕ) : ℕ := j * (k + 1) + k

/-- **读字段整机**：先跳 `N k j` 格落在第 `j` 格的 `sep`，再左读该格 `k` 位。 -/
def readFieldV3TM (k j : ℕ) : TM (Fin (N k j + 3) ⊕ ReadFieldRead.Q k) Γ :=
  seqTM (SkipN.skipTM (N k j)) (ReadFieldRead.readBlkCntTM k)

/-- `mkQ k (k*2^k) = acceptS k`。 -/
theorem mkQ_accept (k : ℕ) : ReadFieldRead.mkQ k (k * 2 ^ k) = ReadFieldRead.acceptS k := by
  have h : k * 2 ^ k < k * 2 ^ k + 2 := by omega
  rw [ReadFieldRead.mkQ_eq h]
  exact Fin.ext rfl

/-- `mkQ k (k*2^k+1) = rejectS k`。 -/
theorem mkQ_reject (k : ℕ) :
    ReadFieldRead.mkQ k (k * 2 ^ k + 1) = ReadFieldRead.rejectS k := by
  have h : k * 2 ^ k + 1 < k * 2 ^ k + 2 := by omega
  rw [ReadFieldRead.mkQ_eq h]
  exact Fin.ext rfl

/-- 读段满足 `WF`（第二台的前提）。 -/
theorem wf_readBlkCnt (k : ℕ) : SeqTM.WF (ReadFieldRead.readBlkCntTM k) := by
  intro q a hq
  rcases hq with hq | hq
  · subst hq
    show (ReadFieldRead.readBlkCntTM k).δ (ReadFieldRead.acceptS k) a
      = (ReadFieldRead.acceptS k, a, Dir.stay)
    have hv : (ReadFieldRead.acceptS k).val = k * 2 ^ k := rfl
    simp only [ReadFieldRead.readBlkCntTM]
    rw [hv]
    show (ReadFieldRead.mkQ k (ReadFieldRead.rdδ k (k * 2 ^ k) a).1,
        (ReadFieldRead.rdδ k (k * 2 ^ k) a).2.1,
        (ReadFieldRead.rdδ k (k * 2 ^ k) a).2.2)
      = (ReadFieldRead.acceptS k, a, Dir.stay)
    simp [ReadFieldRead.rdδ, mkQ_accept]
  · subst hq
    show (ReadFieldRead.readBlkCntTM k).δ (ReadFieldRead.rejectS k) a
      = (ReadFieldRead.rejectS k, a, Dir.stay)
    have hv : (ReadFieldRead.rejectS k).val = k * 2 ^ k + 1 := rfl
    simp only [ReadFieldRead.readBlkCntTM]
    rw [hv]
    show (ReadFieldRead.mkQ k (ReadFieldRead.rdδ k (k * 2 ^ k + 1) a).1,
        (ReadFieldRead.rdδ k (k * 2 ^ k + 1) a).2.1,
        (ReadFieldRead.rdδ k (k * 2 ^ k + 1) a).2.2)
      = (ReadFieldRead.rejectS k, a, Dir.stay)
    simp [ReadFieldRead.rdδ, mkQ_reject]

/-- `skipTM` 的 accept / reject 不同（交接前提）。 -/
theorem skip_accept_ne_reject (n : ℕ) :
    (SkipN.skipTM n).accept ≠ (SkipN.skipTM n).reject := by
  intro h
  have hv := congrArg Fin.val h
  have h1 : (SkipN.skipTM n).accept.val = n + 1 := by
    show (SkipN.sqSt n (n + 1)).val = n + 1
    exact SkipN.sqSt_val (by omega)
  have h2 : (SkipN.skipTM n).reject.val = n + 2 := by
    show (SkipN.sqSt n (n + 2)).val = n + 2
    exact SkipN.sqSt_val (by omega)
  omega

/-- 读段主定理的「任意左上下文」形式：从 `blk` 反序（前面接 `pre`）起读，
恰 `k+1` 步，读头落在 `pre` 的首格，左上下文变成 `pre.tail`。 -/
theorem readBlkCnt_run_pre (k n : ℕ) (hk : 1 ≤ k)
    (pre0 : Γ) (prest R : List Γ) :
    (ReadFieldRead.readBlkCntTM k).run (k + 1)
        ⟨ReadFieldRead.startS k,
          (blk k n).reverse.map some ++ (pre0 :: prest), some V3Sym.sep, R⟩
      = ⟨ReadFieldRead.acceptS k, prest, pre0,
          (blk k n).map some ++ (some V3Sym.sep :: R)⟩ :=
  ReadFieldRead.readBlkCnt_run k n hk pre0 prest R

/-- **整机主定理**（带 `hfirst`：跳段在 `N+1` 步前未进 accept）。

起点：`a :: B` 是项首起的前 `N` 枚符号；`vs` 是前 `j` 格的值，第 `j` 格值 `v`。
出口：状态 = 读段 accept，带面不变；读头落在读段开始前的左邻格上（`pre` 的首格）。 -/
theorem readFieldV3_run (k j v : ℕ) (hk : 1 ≤ k)
    (vs : List ℕ) (_hlenvs : vs.length = j)
    (l0 : Γ) (L' : List Γ) (a : Γ) (B rest : List Γ)
    (p0 : Γ) (prest : List Γ)
    (hlen : (a :: B).length = N k j)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt)
    (_hsplit : (a :: B) = (cells k vs).map some ++ (blk k v).map some)
    (hpre : (a :: B).reverse ++ (l0 :: L')
      = (blk k v).reverse.map some ++ (p0 :: prest))
    (hfirst : ∀ m < N k j + 1,
      ((SkipN.skipTM (N k j)).run m
        (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ some V3Sym.sep :: rest))).state
        ≠ (SkipN.skipTM (N k j)).accept) :
    (readFieldV3TM k j).run (N k j + 1 + 1 + (k + 1))
        (mapState Sum.inl
          (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ some V3Sym.sep :: rest)))
      = mapState Sum.inr
          ⟨ReadFieldRead.acceptS k, prest, p0,
            (blk k v).map some ++ (some V3Sym.sep :: rest)⟩ := by
  let c : Cfg (Fin (N k j + 3)) Γ :=
    SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ some V3Sym.sep :: rest)
  let c₁ : Cfg (Fin (N k j + 3)) Γ :=
    SkipN.cfgAt (N k j) (N k j + 1) ((a :: B).reverse ++ (l0 :: L')) (some V3Sym.sep) rest
  have h1 : (SkipN.skipTM (N k j)).run (N k j + 1) c = c₁ :=
    SkipN.skipN_run (N k j) (l0 :: L') a B (some V3Sym.sep) rest hlen hgood
  have hmain := SeqTM.seqTM_run
    (M₁ := SkipN.skipTM (N k j)) (M₂ := ReadFieldRead.readBlkCntTM k)
    (by rfl) (wf_readBlkCnt k) (skip_accept_ne_reject (N k j))
    c (N k j + 1) (k + 1) c₁ h1 rfl hfirst
  simp only [readFieldV3TM]
  rw [hmain]
  have hread := ReadFieldRead.readBlkCnt_run k v hk p0 prest rest
  dsimp only [c₁, SkipN.cfgAt]
  rw [hpre]
  change @Eq (Cfg (Fin (N k j + 3) ⊕ ReadFieldRead.Q k) ReadFieldRead.Γ) _ _
  exact congrArg (mapState Sum.inr) hread

/-- **带面逐格不变**（接受路线）。 -/
theorem readFieldV3_tape_eq (k j v : ℕ) (hk : 1 ≤ k)
    (vs : List ℕ) (_hlenvs : vs.length = j)
    (l0 : Γ) (L' : List Γ) (a : Γ) (B rest : List Γ)
    (p0 : Γ) (prest : List Γ)
    (hlen : (a :: B).length = N k j)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt)
    (_hsplit : (a :: B) = (cells k vs).map some ++ (blk k v).map some)
    (hpre : (a :: B).reverse ++ (l0 :: L')
      = (blk k v).reverse.map some ++ (p0 :: prest))
    (hfirst : ∀ m < N k j + 1,
      ((SkipN.skipTM (N k j)).run m
        (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ some V3Sym.sep :: rest))).state
        ≠ (SkipN.skipTM (N k j)).accept) :
    tape ((readFieldV3TM k j).run (N k j + 1 + 1 + (k + 1))
        (mapState Sum.inl
          (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ some V3Sym.sep :: rest))))
      = tape
          (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ some V3Sym.sep :: rest)) := by
  rw [readFieldV3_run k j v hk vs _hlenvs l0 L' a B rest p0 prest hlen hgood _hsplit hpre hfirst]
  simp only [tape, mapState, SkipN.cfgAt]
  have hrev := congrArg List.reverse hpre
  simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.map_reverse] at hrev
  have hgoal : prest.reverse ++ p0 :: (List.map some (blk k v) ++ some V3Sym.sep :: rest)
      = (l0 :: L').reverse ++ a :: (B ++ some V3Sym.sep :: rest) := by
    simpa only [List.singleton_append, List.append_assoc, List.cons_append, List.reverse_nil,
      List.nil_append, List.append_nil, List.reverse_cons] using
      (congrArg (fun t => t ++ some V3Sym.sep :: rest) hrev).symm
  exact hgoal

/-- **reject 版（带 `hfirst` 前提）**：与 `readFieldV3_reject` 同结论，前提显式。 -/
theorem readFieldV3_reject' (k j : ℕ) (l0 : Γ) (L' : List Γ)
    (a : Γ) (B : List Γ) (c : Γ) (T : List Γ)
    (hlen : (a :: B).length < N k j)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt)
    (hbad : c = none ∨ c = some V3Sym.endSt)
    (hfirst : ∀ m < (a :: B).length + 1,
      ((SkipN.skipTM (N k j)).run m
        (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ c :: T))).state
        ≠ (SkipN.skipTM (N k j)).accept) :
    (readFieldV3TM k j).halted
        ((readFieldV3TM k j).run ((a :: B).length + 1)
          (mapState Sum.inl
            (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ c :: T)))) ∧
      (readFieldV3TM k j).run ((a :: B).length + 1)
          (mapState Sum.inl
            (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ c :: T)))
        = mapState Sum.inl
            (SkipN.cfgAt (N k j) (N k j + 2) ((a :: B).reverse ++ (l0 :: L')) c T) := by
  have hrej : (SkipN.skipTM (N k j)).run ((a :: B).length + 1)
      (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ c :: T))
      = SkipN.cfgAt (N k j) (N k j + 2) ((a :: B).reverse ++ (l0 :: L')) c T :=
    SkipN.skipN_reject (N k j) (l0 :: L') a B c T hlen hgood hbad
  obtain ⟨hh, heq⟩ := SeqTM.seqTM_reject (M₁ := SkipN.skipTM (N k j))
    (M₂ := ReadFieldRead.readBlkCntTM k) (by rfl)
    (SkipN.cfgAt (N k j) 0 (l0 :: L') a (B ++ c :: T)) ((a :: B).length + 1)
    hfirst (by rw [hrej]; rfl)
  rw [hrej] at heq
  exact ⟨hh, heq⟩

/-! ## decide 小测：`k = 2`、`j = 2`（读第 2 格 `q'`），值 `v = 3`（位串 `11`，非回文） -/

/-- 前两格值 `[1,2]`、目标 `v = 3`；跳段 `N = 8`，总步数 `8+1+1+3 = 13`。 -/
example :
    let vs : List ℕ := [1, 2]
    let v : ℕ := 3
    let tape : List Γ := ((cells 2 vs).map some) ++ ((blk 2 v).map some) ++ [some V3Sym.sep]
    let a : Γ := tape.headD none
    let B : List Γ := tape.tail
    (readFieldV3TM 2 2).run 13
        (mapState Sum.inl (SkipN.cfgAt 8 0 [] a B))
      = mapState Sum.inr
          ⟨ReadFieldRead.acceptS 2,
            ((cells 2 vs).reverse.map some).tail,
            ((cells 2 vs).reverse.map some).headD none,
            (blk 2 3).map some ++ [some V3Sym.sep]⟩ := by
  decide

/-! ## 公理检查 -/

#print axioms mkQ_accept
#print axioms wf_readBlkCnt
#print axioms readFieldV3_run
#print axioms readFieldV3_tape_eq
#print axioms readFieldV3_reject'

end ReadFieldFull
end PvsNP
