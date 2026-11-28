import PvsNP.DecodeSym

/-!
# D1b 头格符号解码机 `decSymTM` · 主规格与安全

`decSymTM` 本体与四段相引理在 `PvsNP/DecodeSym.lean`；本文件给主规格
（`decSym_run_nil` / `decSym_run_snoc` / 统一版 `decSym_run` / 交接卡形状
`decSym_run_cellsH`）、安全 `decSym_safe`（外循环 `hsafeR` 用）与端到端 `decide` 实测。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace DecodeSym

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.ClosedSafe

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-! ## 9. 主规格：`vsL` 为空 -/

theorem decSym_run_nil (W q n' v : ℕ) (L tn : List ΓH) :
    (decSymTM W).run (2*(n'+q+2) + 2*v + 8)
      ⟨StS.s0, L, hs, segA q n' ++ (hs :: (List.replicate (v+1) ho ++ (hx :: tn)))⟩
    = ⟨StS.symsel v, L, hs,
        segA q n' ++ (hs :: (List.replicate (v+1) ho ++ (hx :: tn)))⟩ := by
  -- `ho^(v+1) = ho^v ++ [ho]`
  have hrep : List.replicate (v+1) ho ++ (hx :: tn)
      = List.replicate v ho ++ (ho :: (hx :: tn)) := (rep_cons_append v ho (hx :: tn)).symm
  -- 第 1+2 段走的那段（物理序）：`segA' ++ [hs] ++ ho^v`
  set A'' : List ΓH := (List.replicate (q+1) ho ++ List.replicate n' hz) ++ [hs]
    ++ List.replicate v ho with hA''
  have hxne : hx ∉ A'' := by
    intro h
    rw [hA''] at h
    rcases List.mem_append.mp h with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · exact hx_ne_ho (List.eq_of_mem_replicate h3)
        · exact hx_ne_hz (List.eq_of_mem_replicate h3)
      · exact hx_ne_hs (List.mem_singleton.mp h2)
    · exact hx_ne_ho (List.eq_of_mem_replicate h1)
  have htape : hz :: (A'' ++ (ho :: (hx :: tn)))
      = segA q n' ++ (hs :: (List.replicate (v+1) ho ++ (hx :: tn))) := by
    rw [hrep, hA'']
    simp only [segA, List.cons_append, List.append_assoc, List.nil_append, List.singleton_append]
  have h1 := p12_run W L tn A'' hxne
  rw [htape] at h1
  -- 数数：左带 `ho^v ++ (hs :: Lrest)`
  set Lrest : List ΓH := (List.replicate n' hz).reverse
    ++ ((List.replicate (q+1) ho).reverse ++ (hz :: hs :: L)) with hLrest
  have hrev : A''.reverse = List.replicate v ho
      ++ (hs :: ((List.replicate n' hz).reverse ++ (List.replicate (q+1) ho).reverse)) := by
    rw [hA'']
    simp [List.reverse_append, List.reverse_replicate, List.reverse_singleton, List.append_assoc]
  have hsplit : A''.reverse ++ (hz :: hs :: L) = List.replicate v ho ++ (hs :: Lrest) := by
    rw [hrev, hLrest]
    simp only [List.cons_append, List.append_assoc]
  have h2 := cntL v W 0 Lrest (hx :: tn) hs hs_ne_ho'
  rw [← hsplit] at h2
  -- 回墙
  have hleft : Lrest = (segA q n').reverse ++ (hs :: L) := by
    rw [hLrest]
    simp only [segA, List.reverse_cons, List.reverse_append, List.reverse_replicate,
      List.cons_append, List.append_assoc, List.nil_append]
  rw [hleft] at h2
  have h3 := hsToWall (segA q n') W v L (List.replicate (v+1) ho ++ (hx :: tn))
    (segA_notMem_hs q n')
  rw [Nat.zero_add] at h2
  -- 拼
  have hLs : (segA q n').length = n' + q + 2 := segA_length q n'
  have hM : 2*(n'+q+2) + 2*v + 8
      = (A''.length + 4) + ((v + 2) + ((segA q n').length + 2)) := by
    rw [hA'']
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      List.length_replicate, List.length_reverse]
    omega
  rw [hM, TM.run_add, h1, TM.run_add, h2, h3]

/-! ## 10. 主规格：`vsL` 非空（表在 `headcell` 前面还有一格串） -/

theorem decSym_run_snoc (W q n' v : ℕ) (L : List ΓH) (P' tn : List ΓH)
    (hPs : hs ∉ P') (hPx : hx ∉ P') :
    (decSymTM W).run (2*(n'+q+2) + 2*(P'.length+1) + 2*v + 8)
      ⟨StS.s0, L, hs, segA q n'
          ++ (hs :: (P' ++ (hz :: (List.replicate (v+1) ho ++ (hx :: tn)))))⟩
    = ⟨StS.symsel v, L, hs, segA q n'
          ++ (hs :: (P' ++ (hz :: (List.replicate (v+1) ho ++ (hx :: tn)))))⟩ := by
  have hrep : List.replicate (v+1) ho ++ (hx :: tn)
      = List.replicate v ho ++ (ho :: (hx :: tn)) := (rep_cons_append v ho (hx :: tn)).symm
  set A'' : List ΓH := (List.replicate (q+1) ho ++ List.replicate n' hz) ++ [hs]
    ++ P' ++ [hz] ++ List.replicate v ho with hA''
  have hxne : hx ∉ A'' := by
    intro h
    rw [hA''] at h
    rcases List.mem_append.mp h with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · rcases List.mem_append.mp h3 with h4 | h4
          · rcases List.mem_append.mp h4 with h5 | h5
            · exact hx_ne_ho (List.eq_of_mem_replicate h5)
            · exact hx_ne_hz (List.eq_of_mem_replicate h5)
          · exact hx_ne_hs (List.mem_singleton.mp h4)
        · exact hPx h3
      · exact hx_ne_hz (List.mem_singleton.mp h2)
    · exact hx_ne_ho (List.eq_of_mem_replicate h1)
  have htape : hz :: (A'' ++ (ho :: (hx :: tn)))
      = segA q n' ++ (hs :: (P' ++ (hz :: (List.replicate (v+1) ho ++ (hx :: tn))))) := by
    rw [hrep, hA'']
    simp only [segA, List.cons_append, List.append_assoc, List.nil_append,
      List.singleton_append]
  have h1 := p12_run W L tn A'' hxne
  rw [htape] at h1
  -- 数数
  set Lrest : List ΓH := P'.reverse
    ++ (hs :: ((List.replicate n' hz).reverse ++ ((List.replicate (q+1) ho).reverse
      ++ (hz :: hs :: L)))) with hLrest
  have hrev : A''.reverse = List.replicate v ho ++ (hz :: (P'.reverse
      ++ (hs :: ((List.replicate n' hz).reverse ++ (List.replicate (q+1) ho).reverse)))) := by
    rw [hA'']
    simp [List.reverse_append, List.reverse_replicate, List.reverse_singleton, List.append_assoc]
  have hsplit : A''.reverse ++ (hz :: hs :: L) = List.replicate v ho ++ (hz :: Lrest) := by
    rw [hrev, hLrest]
    simp only [List.cons_append, List.append_assoc]
  have h2 := cntL v W 0 Lrest (hx :: tn) hz hz_ne_ho
  rw [← hsplit] at h2
  rw [Nat.zero_add] at h2
  -- 跳过分隔墙
  have hLs0 : segA q n' = hz :: ((List.replicate (q+1) ho ++ List.replicate n' hz)) := rfl
  have hleft : Lrest = P'.reverse ++ (hs :: ((segA q n').reverse ++ (hs :: L))) := by
    rw [hLrest, hLs0]
    simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate,
      List.cons_append, List.append_assoc, List.nil_append]
  rw [hleft] at h2
  have hPs' : hs ∉ P'.reverse := fun h => hPs (List.mem_reverse.mp h)
  have hz_ne_hs' : hz ≠ hs := fun h => hs_ne_hz h.symm
  have h3 := sepToHs P'.reverse W v hz ((segA q n').reverse ++ (hs :: L))
    (List.replicate (v+1) ho ++ (hx :: tn)) hPs' hz_ne_hs'
  rw [List.reverse_reverse] at h3
  -- 回墙
  have h4 := hsToWall (segA q n') W v L
    (P' ++ (hz :: (List.replicate (v+1) ho ++ (hx :: tn)))) (segA_notMem_hs q n')
  have hLs : (segA q n').length = n' + q + 2 := segA_length q n'
  have hM : 2*(n'+q+2) + 2*(P'.length+1) + 2*v + 8
      = (A''.length + 4) + ((v + 2) + ((P'.reverse.length + 1) + ((segA q n').length + 2))) := by
    rw [hA'']
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      List.length_replicate, List.length_reverse]
    omega
  rw [hM, TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h4]

/-! ## 11. 统一主规格（步数闭式 `2(n'+q+2) + 2|B| + 2v + 8`） -/

/-- **头格符号解码（统一版）**：`B` 是 `headcell` 之前的整段格串，要求它要么空、
要么以 `hz` 收尾（`cellsH vsL` 恒满足）。`2(n'+q+2) + 2|B| + 2v + 8` 步后状态 `symsel v`，
带子一字不动、读头回墙。 -/
theorem decSym_run (W q n' v : ℕ) (L tn : List ΓH) (B : List ΓH)
    (hB : B = [] ∨ ∃ B', B = B' ++ [hz]) (hns : hs ∉ B) (hnx : hx ∉ B) :
    (decSymTM W).run (2*(n'+q+2) + 2*B.length + 2*v + 8)
      ⟨StS.s0, L, hs, segA q n' ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn))))⟩
    = ⟨StS.symsel v, L, hs,
        segA q n' ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn))))⟩ := by
  rcases hB with rfl | ⟨B', rfl⟩
  · simpa using decSym_run_nil W q n' v L tn
  · have hPs : hs ∉ B' := fun h => hns (by simp [h])
    have hPx : hx ∉ B' := fun h => hnx (by simp [h])
    have h := decSym_run_snoc W q n' v L B' tn hPs hPx
    simpa [List.length_append] using h

/-! ## 12. 交接卡上的形状：`table = cellsH vsL ++ headcellH v ++ cellsH vsR ++ hm :: rest` -/

theorem decSym_run_cellsH (W q n' v : ℕ) (L : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH) :
    (decSymTM W).run (2*(n'+q+2) + 2*(cellsH vsL).length + 2*v + 8)
      ⟨StS.s0, L, hs, segA q n' ++ (hs :: (cellsH vsL
          ++ (headcellH v ++ (cellsH vsR ++ (hm :: rest)))))⟩
    = ⟨StS.symsel v, L, hs, segA q n' ++ (hs :: (cellsH vsL
          ++ (headcellH v ++ (cellsH vsR ++ (hm :: rest)))))⟩ := by
  have hnn : ∀ u : ℕ, hx ∉ cellH u := hx_notMem_cellH
  rcases List.eq_nil_or_concat' vsL with rfl | ⟨Vs, u, rfl⟩
  · simpa [headcellH, cellsH] using
      decSym_run_nil W q n' v L (cellsH vsR ++ (hm :: rest))
  · have hc : cellsH (Vs ++ [u]) = cellsH Vs ++ cellH u := cellsH_concat Vs u
    have hns : hs ∉ cellsH Vs ++ List.replicate (u+1) ho := by
      simp only [List.mem_append, not_or]
      exact ⟨hs_notMem_cellsH Vs,
        fun h => hs_ne_ho' (List.eq_of_mem_replicate h)⟩
    have hnx : hx ∉ cellsH Vs ++ List.replicate (u+1) ho := by
      simp only [List.mem_append, not_or]
      exact ⟨hx_notMem_cellsH Vs, fun h => hx_ne_ho (List.eq_of_mem_replicate h)⟩
    have h := decSym_run_snoc W q n' v L (cellsH Vs ++ List.replicate (u+1) ho)
      (cellsH vsR ++ (hm :: rest)) hns hnx
    have hlen : (cellsH Vs ++ List.replicate (u+1) ho).length + 1
        = (cellsH (Vs ++ [u])).length := by
      rw [hc]
      simp only [cellH, List.length_append, List.length_replicate, List.length_singleton]
      omega
    have htape : cellsH (Vs ++ [u]) ++ (headcellH v ++ (cellsH vsR ++ (hm :: rest)))
        = (cellsH Vs ++ List.replicate (u+1) ho)
          ++ (hz :: (List.replicate (v+1) ho ++ (hx :: (cellsH vsR ++ (hm :: rest))))) := by
      rw [hc]; simp [headcellH, cellH, List.append_assoc]
    rw [← hlen, htape]
    exact h

/-! ## 13. 安全：整个 `M` 步内既不停机也不进 `fail` -/

/-- 安全谓词：`go2` / `cnt` / `sep` / `goW` / `symsel` 之外一律不算。 -/
def GoodP : StS → Prop
  | .go2 => True
  | .cnt _ => True
  | .sep _ => True
  | .goW _ => True
  | .symsel _ => True
  | _ => False

theorem GoodP_ne {s : StS} (h : GoodP s) : s ≠ StS.halt ∧ s ≠ StS.fail := by
  cases s <;> simp_all [GoodP]

theorem GoodP_closed (W : ℕ) (s : StS) (g : ΓH) (h : GoodP s) :
    GoodP ((decSymTM W).δ s g).1 := by
  cases s with
  | go2 =>
    by_cases hg : g = hx
    · simp [decSymTM, dsδ, hg, GoodP]
    · simp [decSymTM, dsδ, hg, GoodP]
  | cnt c =>
    by_cases hg : g = ho
    · simp [decSymTM, dsδ, hg, GoodP]
    · simp [decSymTM, dsδ, hg, GoodP]
  | sep i =>
    by_cases hg : g = hs
    · simp [decSymTM, dsδ, hg, GoodP]
    · simp [decSymTM, dsδ, hg, GoodP]
  | goW i =>
    by_cases hg : g = hs
    · simp [decSymTM, dsδ, hg, GoodP]
    · simp [decSymTM, dsδ, hg, GoodP]
  | symsel v => simp [decSymTM, dsδ, GoodP]
  | halt => simp [GoodP] at h
  | s0 => simp [GoodP] at h
  | fail => simp [GoodP] at h

theorem decSym_safe (W q n' v : ℕ) (L tn : List ΓH) (B : List ΓH)
    (hB : B = [] ∨ ∃ B', B = B' ++ [hz]) (hns : hs ∉ B) (hnx : hx ∉ B) :
    ∀ j < 2*(n'+q+2) + 2*B.length + 2*v + 8,
      ((decSymTM W).run j
        ⟨StS.s0, L, hs, segA q n' ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn))))⟩).state
        ≠ StS.halt
      ∧ ((decSymTM W).run j
        ⟨StS.s0, L, hs, segA q n' ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn))))⟩).state
        ≠ StS.fail := by
  intro j hj
  have htape : segA q n' ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn))))
      = hz :: ((List.replicate (q+1) ho ++ List.replicate n' hz)
          ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn))))) := rfl
  have h1 : (decSymTM W).run 1
      ⟨StS.s0, L, hs, segA q n' ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn))))⟩
      = ⟨StS.go2, hs :: L, hz, (List.replicate (q+1) ho ++ List.replicate n' hz)
          ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn))))⟩ := by
    rw [htape, stepOf (decSymTM W) StS.s0 StS.go2 hs hs Dir.right
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dS0 W hs) L
        (hz :: ((List.replicate (q+1) ho ++ List.replicate n' hz)
          ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn)))))),
      mvRight]
  cases j with
  | zero => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | succ j1 =>
    cases j1 with
    | zero =>
      rw [h1]
      exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    | succ k =>
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega,
        TM.run_add (M := decSymTM W) 1 (k + 1), h1]
      have hgood : GoodP ((decSymTM W).run (k + 1) ⟨StS.go2, hs :: L, hz,
          (List.replicate (q+1) ho ++ List.replicate n' hz)
            ++ (hs :: (B ++ (List.replicate (v+1) ho ++ (hx :: tn))))⟩).state :=
        closed_invariant (decSymTM W) GoodP (GoodP_closed W)
          (fun s h => (GoodP_ne h).1) (fun s h => (GoodP_ne h).1) (k + 1) _
          (by simp [GoodP])
      exact ⟨(GoodP_ne hgood).1, (GoodP_ne hgood).2⟩

/-! ## 14. 端到端实测（`decide`） -/

-- `v = 0`：头格 `ho hx`，无数格子（`vsL = []`），`q = 0`、`n' = 1`
example : (decSymTM 3).run 14 ⟨StS.s0, [], hs, [hz, ho, hz, hs, ho, hx]⟩
    = ⟨StS.symsel 0, [], hs, [hz, ho, hz, hs, ho, hx]⟩ := by decide
-- `v = 2`：头格 `ho ho ho hx`，`symsel` 里是 `2`（不是 `3`）
example : (decSymTM 3).run 18 ⟨StS.s0, [], hs, [hz, ho, hz, hs, ho, ho, ho, hx]⟩
    = ⟨StS.symsel 2, [], hs, [hz, ho, hz, hs, ho, ho, ho, hx]⟩ := by decide
-- `vsL = [0]`（一格 `ho hz`）、`v = 1`：`b = 2`，步数 `6 + 4 + 2 + 8 = 20`
example : (decSymTM 3).run 20 ⟨StS.s0, [], hs, [hz, ho, hz, hs, ho, hz, ho, ho, hx]⟩
    = ⟨StS.symsel 1, [], hs, [hz, ho, hz, hs, ho, hz, ho, ho, hx]⟩ := by decide
-- 交接口实测：`cellsH [1] ++ headcellH 0 ++ hm :: []`，左带非空
example : (decSymTM 3).run 20
      ⟨StS.s0, [ho], hs, [hz, ho, hz, hs, ho, ho, hz, ho, hx, hm]⟩
    = ⟨StS.symsel 0, [ho], hs, [hz, ho, hz, hs, ho, ho, hz, ho, hx, hm]⟩ := by decide

#print axioms PvsNP.DecodeSym.p12_run
#print axioms PvsNP.DecodeSym.cntL
#print axioms PvsNP.DecodeSym.sepToHs
#print axioms PvsNP.DecodeSym.hsToWall
#print axioms PvsNP.DecodeSym.decSym_run_nil
#print axioms PvsNP.DecodeSym.decSym_run_snoc
#print axioms PvsNP.DecodeSym.decSym_run
#print axioms PvsNP.DecodeSym.decSym_run_cellsH
#print axioms PvsNP.DecodeSym.decSym_safe

end DecodeSym
end PvsNP
