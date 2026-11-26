import PvsNP.CodeOracleRoute
import PvsNP.Chain6

/-!
# `codeOracle` 路线 · 第二块：打印机器

给定一台 `SpaceDecider s`，造一台**多项式时间 / 多项式空间**的 `OTM`：它把

    codeQuery s x S = unary |x| ++ x ++ unary S ++ codeTail s

打进查询缓冲（`S` 是带子上 pad 块的长度，`≥ |x|^d + d`），然后问 oracle。
机器本体 = 仓库已有的八段查询链 `queryChainOTM (s.d+1)`（它已经会打「长度前缀 + x + 一元 pad」）
**再串一段常数尾发射器** `codeEmitOTM (codeTail s)`。

接力点正好：`queryChainOTM` 停在询问态时，缓冲 = `unary |x| ++ x ++ unary S`，
发射器接着把 `codeTail s` 写进去。`oseq` 的 `ask` 取后一台的 `ask`，
所以整台机器的询问态 = 代码尾刚写完的那一刻。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

open Polynomial

/-! ## 3. 常数尾发射器 -/

/-- **常数发射器**：状态 `j` 发第 `j` 位（`Dir.stay`，不动带子），`|C|` 步后进询问态。

状态：`0..|C|-1` 发射、`|C|` 询问、`|C|+1` 接受、`|C|+2` 拒绝。 -/
def codeEmitOTM (C : List Bool) : OTM (Fin (C.length + 3)) Γ₅ where
  start := ⟨0, by omega⟩
  accept := ⟨C.length + 1, by omega⟩
  reject := ⟨C.length + 2, by omega⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  ask := ⟨C.length, by omega⟩
  yes := ⟨C.length + 1, by omega⟩
  no := ⟨C.length + 2, by omega⟩
  wr := fun q _ => C[q.val]?
  δ := fun q g =>
    if h : q.val < C.length then (⟨q.val + 1, by omega⟩, g, Dir.stay)
    else (q, g, Dir.stay)

/-- **单步**：状态 `j`、`j < |C|` ⇒ 带子不动、状态 `j+1`、缓冲多一位 `C[j]`。 -/
theorem codeEmit_step (C : List Bool) (A : List Bool → Bool) (j : ℕ) (hj : j < C.length)
    (pre : List Bool) (l : List Γ₅) (a : Γ₅) (r : List Γ₅) :
    (codeEmitOTM C).ostep A
      (⟨⟨⟨j, by omega⟩, l, a, r⟩, pre⟩ : OCfg (Fin (C.length + 3)) Γ₅) =
      (⟨⟨⟨j + 1, by omega⟩, l, a, r⟩, pre ++ [C[j]'hj]⟩ :
        OCfg (Fin (C.length + 3)) Γ₅) := by
  have hnh : ¬ (codeEmitOTM C).toTM.halted (⟨⟨j, by omega⟩, l, a, r⟩ : Cfg _ Γ₅) := by
    rintro (h | h)
    · have hv : j = C.length + 1 := by
        have := congrArg Fin.val h
        simp only [codeEmitOTM, Fin.val_mk] at this
        omega
      omega
    · have hv : j = C.length + 2 := by
        have := congrArg Fin.val h
        simp only [codeEmitOTM, Fin.val_mk] at this
        omega
      omega
  have hne : (⟨j, by omega⟩ : Fin (C.length + 3)) ≠ (codeEmitOTM C).ask := by
    intro h
    have hv : j = C.length := by
      have := congrArg Fin.val h
      simp only [codeEmitOTM, Fin.val_mk] at this
      omega
    omega
  have hwr : (codeEmitOTM C).wr (⟨j, by omega⟩ : Fin (C.length + 3)) a = some (C[j]'hj) := by
    show C[(⟨j, by omega⟩ : Fin (C.length + 3)).val]? = some (C[j]'hj)
    exact List.getElem?_eq_getElem hj
  have hδ : (codeEmitOTM C).δ (⟨j, by omega⟩ : Fin (C.length + 3)) a
      = ((⟨j + 1, by omega⟩ : Fin (C.length + 3)), a, Dir.stay) := by
    show (if h : (⟨j, by omega⟩ : Fin (C.length + 3)).val < C.length then _ else _) = _
    exact dif_pos hj
  simp only [OTM.ostep, OTM.plain, if_neg hnh, hne, ite_false, hδ, hwr, TM.step, TM.move, Option.toList_some]

/-- **整段**：从状态 `j` 跑 `t` 步（`j + t ≤ |C|`）⇒ 状态 `j+t`、带子不动、缓冲多 `t` 位。 -/
theorem codeEmit_run_aux (C : List Bool) (A : List Bool → Bool) :
    ∀ (t j : ℕ) (hj : j + t ≤ C.length) (pre : List Bool)
      (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
    (codeEmitOTM C).orun A t
        (⟨⟨⟨j, by omega⟩, l, a, r⟩, pre⟩ : OCfg (Fin (C.length + 3)) Γ₅) =
      (⟨⟨⟨j + t, by omega⟩, l, a, r⟩, pre ++ (C.drop j).take t⟩ :
        OCfg (Fin (C.length + 3)) Γ₅) := by
  intro t
  induction t with
  | zero =>
    intro j hj pre l a r
    simp only [OTM.orun, Nat.add_zero, List.take_zero, List.append_nil]
  | succ t ih =>
    intro j hj pre l a r
    have hjlt : j < C.length := by omega
    show (codeEmitOTM C).orun A t
        ((codeEmitOTM C).ostep A
          (⟨⟨⟨j, by omega⟩, l, a, r⟩, pre⟩ : OCfg (Fin (C.length + 3)) Γ₅)) = _
    rw [codeEmit_step C A j hjlt pre l a r]
    have hdrop : C.drop j = C[j]'hjlt :: C.drop (j + 1) := List.drop_eq_getElem_cons hjlt
    have htake : (C.drop j).take (t + 1) = C[j]'hjlt :: (C.drop (j + 1)).take t := by
      rw [hdrop, List.take_succ_cons]
    rw [ih (j + 1) (by omega) (pre ++ [C[j]'hjlt]) l a r, htake]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.append_assoc,
      List.singleton_append]

/-- **发射整段**：从起点跑 `|C|` 步 ⇒ 询问态、带子不动、缓冲 = `pre ++ C`。 -/
theorem codeEmit_run (C : List Bool) (A : List Bool → Bool) (pre : List Bool)
    (l : List Γ₅) (a : Γ₅) (r : List Γ₅) :
    (codeEmitOTM C).orun A C.length
        (⟨⟨(codeEmitOTM C).start, l, a, r⟩, pre⟩ : OCfg (Fin (C.length + 3)) Γ₅) =
      (⟨⟨(codeEmitOTM C).ask, l, a, r⟩, pre ++ C⟩ : OCfg (Fin (C.length + 3)) Γ₅) := by
  have h := codeEmit_run_aux C A C.length 0 (by omega) pre l a r
  simpa [codeEmitOTM, List.drop_zero, List.take_of_length_le (Nat.le_refl C.length)]
    using h

/-! ## 4. 空间预算单调（本路线唯一的「预算可以调大」件） -/

/-- **空间调大不改结论**：`runInSpace S t c = some c'`、`S ≤ S'` ⇒ `runInSpace S' t c = some c'`。 -/
theorem TM.runInSpace_some_mono_space {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    {S S' t : ℕ} (hSS : S ≤ S') {c c' : Cfg Q Γ} (h : M.runInSpace S t c = some c') :
    M.runInSpace S' t c = some c' := by
  induction t generalizing c with
  | zero =>
    rw [TM.runInSpace] at h ⊢
    by_cases hc : c.space ≤ S
    · rw [if_pos hc] at h; rw [if_pos (le_trans hc hSS)]; exact h
    · rw [if_neg hc] at h; exact absurd h (by simp)
  | succ t ih =>
    rw [TM.runInSpace] at h ⊢
    by_cases hc : c.space ≤ S
    · by_cases hh : M.halted c
      · rw [if_pos hc, if_pos hh] at h
        rw [if_pos (le_trans hc hSS), if_pos hh]
        exact h
      · rw [if_pos hc, if_neg hh] at h
        rw [if_pos (le_trans hc hSS), if_neg hh]
        exact ih h
    · rw [if_neg hc] at h; exact absurd h (by simp)

/-- **`acceptsInSpace` 对预算单调**：小预算接受 ⇒ 大预算也接受。 -/
theorem acceptsInSpace_mono_space {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {S S' : ℕ} (hSS : S ≤ S') (h : acceptsInSpace M x S = true) :
    acceptsInSpace M x S' = true := by
  unfold acceptsInSpace at h ⊢
  unfold TM.acceptsInSpaceBound at h
  cases hrs : M.runInSpace S (configCount k m S) (M.init x) with
  | none =>
    rw [hrs] at h
    exact absurd h (by simp)
  | some c =>
    rw [hrs] at h
    have hacc : c.state = M.accept := of_decide_eq_true h
    have hmono : M.runInSpace S' (configCount k m S) (M.init x) = some c :=
      TM.runInSpace_some_mono_space M hSS hrs
    have hhalt : M.halted c := Or.inl hacc
    have hle : configCount k m S ≤ configCount k m S' := configCount_mono hSS
    rw [acceptsInSpaceBound_mono_time M x hmono hhalt hle]
    unfold TM.acceptsInSpaceBound
    rw [hmono]
    simp only [hacc]
    simp

end PvsNP

#print axioms PvsNP.codeEmit_run
#print axioms PvsNP.acceptsInSpace_mono_space
