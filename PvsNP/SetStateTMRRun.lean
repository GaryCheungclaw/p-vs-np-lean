import PvsNP.SetStateTMR

/-!
# S7c1 改状态段（镜像）：运行规格与安全

`SetStateTMR.lean` 造机 + 通用引理；这里证分段格局、主规格 `setStateR_run`、
停机前一步 `setStateR_run_prev`、安全 `setStateR_safe`，以及三条 `decide` 端到端实测。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SetStateR

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000


/-! ## 5. 分段格局 -/

/-- 七段（起点 `⟨s0, L1, hs, hz :: (ho^(q+1) ++ (hz^n ++ cells))⟩`）：

1. `s0`（1 步）；2. `tail`（1 步）；3. `erase`（`q+2`）；4. `back`（`q+4`）；
5. `seek 0`（1 步）；6. `wr`（`q'+1`）；7. `wr 0`（1 步）；8. `home`（`q'+3`）。
总共 `2q + 2q' + 14`。 -/
theorem setStateR_segments (q q' n : ℕ) (hn1 : 1 ≤ n) (L1 cells : List ΓH)
    (hnq : q' + 1 ≤ q + n) :
    (setStateTMR q').run 1
        ⟨StR.s0, L1, hs, hz :: (List.replicate (q+1) ho ++ (List.replicate n hz ++ cells))⟩
      = ⟨StR.tail, hs :: L1, hz, List.replicate (q+1) ho ++ (List.replicate n hz ++ cells)⟩
    ∧ (setStateTMR q').run 1
      ⟨StR.tail, hs :: L1, hz, List.replicate (q+1) ho ++ (List.replicate n hz ++ cells)⟩
      = ⟨StR.erase, hz :: hs :: L1, ho,
          List.replicate q ho ++ (List.replicate n hz ++ cells)⟩
    ∧ (setStateTMR q').run (q + 2)
      ⟨StR.erase, hz :: hs :: L1, ho, List.replicate q ho ++ (List.replicate n hz ++ cells)⟩
      = ⟨StR.back, List.replicate (q+2) hz ++ (hs :: L1), hz,
          List.replicate (n - 1) hz ++ cells⟩
    ∧ (setStateTMR q').run (q + 4)
      ⟨StR.back, List.replicate (q+2) hz ++ (hs :: L1), hz, List.replicate (n - 1) hz ++ cells⟩
      = ⟨StR.seek 0, hs :: L1, hz, List.replicate (q + n + 1) hz ++ cells⟩
    ∧ (setStateTMR q').run 1
      ⟨StR.seek 0, hs :: L1, hz, List.replicate (q + n + 1) hz ++ cells⟩
      = ⟨StR.wr (q'+1), hz :: hs :: L1, hz, List.replicate (q + n) hz ++ cells⟩
    ∧ (setStateTMR q').run (q' + 1)
      ⟨StR.wr (q'+1), hz :: hs :: L1, hz, List.replicate (q + n) hz ++ cells⟩
      = ⟨StR.wr 0, List.replicate (q'+1) ho ++ (hz :: hs :: L1), hz,
          List.replicate (q + n - (q'+1)) hz ++ cells⟩
    ∧ (setStateTMR q').run 1
      ⟨StR.wr 0, List.replicate (q'+1) ho ++ (hz :: hs :: L1), hz,
          List.replicate (q + n - (q'+1)) hz ++ cells⟩
      = ⟨StR.home, List.replicate q' ho ++ (hz :: hs :: L1), ho,
          hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)⟩
    ∧ (setStateTMR q').run (q' + 3)
      ⟨StR.home, List.replicate q' ho ++ (hz :: hs :: L1), ho,
          hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)⟩
      = ⟨StR.halt, L1, hs,
          hz :: (List.replicate (q'+1) ho ++ (List.replicate (q + n - q') hz ++ cells))⟩ := by
  have hnpos : 0 < n := by omega
  have hsplit : List.replicate n hz = hz :: List.replicate (n - 1) hz := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hnpos]
    rw [List.replicate_succ]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) s0：写回 + 右移
    rw [stepOf (setStateTMR q') StR.s0 StR.tail hs hs Dir.right
        (ne_accept q' StR.s0 (by intro h; cases h)) (ne_reject q' StR.s0 (by intro h; cases h))
        (dS0 q') L1 (hz :: (List.replicate (q+1) ho ++ (List.replicate n hz ++ cells))), mvRight]
  · -- (2) tail：写 hz + 右移
    have hsh : List.replicate (q+1) ho = ho :: List.replicate q ho := List.replicate_succ
    rw [show List.replicate (q+1) ho ++ (List.replicate n hz ++ cells)
          = ho :: (List.replicate q ho ++ (List.replicate n hz ++ cells)) from by
        rw [hsh, List.cons_append],
      stepOf (setStateTMR q') StR.tail StR.erase hz hz Dir.right
        (ne_accept q' StR.tail (by intro h; cases h)) (ne_reject q' StR.tail (by intro h; cases h))
        (dTail q') (hs :: L1) (ho :: (List.replicate q ho ++ (List.replicate n hz ++ cells))),
      mvRight]
  · -- (3) erase：q+1 个 ho → hz，撞 hz 停
    rw [show q + 2 = (List.replicate q ho).length + 2 from by simp,
      show List.replicate q ho ++ (List.replicate n hz ++ cells)
          = List.replicate q ho ++ (hz :: (List.replicate (n - 1) hz ++ cells)) from by
        rw [hsplit, List.cons_append],
      eraseRight (setStateTMR q') hz hz StR.erase StR.back
        (ne_accept q' StR.erase (by intro h; cases h)) (ne_reject q' StR.erase (by intro h; cases h))
        (fun g hg => dEraseOther q' g hg) (dEraseStop q')
        (List.replicate q ho) (SetStateTM.notMem_replicate_of_ne hz_ne_ho q) ho ho_ne_hz
        (hz :: hs :: L1) (List.replicate (n - 1) hz ++ cells),
      List.length_replicate]
    have hconv : List.replicate (q+2) hz ++ (hs :: L1)
        = List.replicate (q+1) hz ++ (hz :: hs :: L1) := by
      rw [show q + 2 = q + 1 + 1 from by omega, List.replicate_succ', List.append_assoc,
        List.singleton_append]
    rw [hconv]
  · -- (4) back：左行撞 hs，末步右移
    rw [show q + 4 = (List.replicate (q+2) hz).length + 2 from by simp,
      walkHomeLDir (setStateTMR q') hs StR.back (StR.seek 0) hs Dir.right
        (ne_accept q' StR.back (by intro h; cases h)) (ne_reject q' StR.back (by intro h; cases h))
        (fun g hg => dBackOther q' g hg) (dBackWall q')
        (List.replicate (q+2) hz) (SetStateTM.notMem_replicate_of_ne hs_ne_hz (q+2))
        hz hz_ne_hs L1 (List.replicate (n - 1) hz ++ cells),
      show (List.replicate (q+2) hz).reverse ++ (hz :: (List.replicate (n - 1) hz ++ cells))
          = hz :: (List.replicate (q+1) hz ++ (hz :: (List.replicate (n - 1) hz ++ cells))) from by
        rw [List.reverse_replicate, List.replicate_succ, List.cons_append],
      mvRight]
    congr 1
    have ein : hz :: (List.replicate (n - 1) hz ++ cells) = List.replicate n hz ++ cells := by
      rw [← List.cons_append, ← hsplit]
    rw [ein, ← List.append_assoc, ← List.replicate_add,
      show q + 1 + n = q + n + 1 from by omega]
  · -- (5) seek 0：右移一格跨过段尾
    rw [show List.replicate (q + n + 1) hz ++ cells
          = hz :: (List.replicate (q + n) hz ++ cells) from by
        rw [show q + n + 1 = (q + n) + 1 from by omega, List.replicate_succ,
          List.cons_append],
      stepOf (setStateTMR q') (StR.seek 0) (StR.wr (q'+1)) hz hz Dir.right
        (ne_accept q' (StR.seek 0) (by intro h; cases h))
        (ne_reject q' (StR.seek 0) (by intro h; cases h))
        (dSeekZero q' hz) (hs :: L1) (hz :: (List.replicate (q + n) hz ++ cells)),
      mvRight]
  · -- (6) wr：右行写 q'+1 个 ho
    have hsplit2 : List.replicate (q + n) hz
        = List.replicate q' hz ++ (hz :: List.replicate (q + n - (q'+1)) hz) := by
      conv_lhs => rw [show q + n = (q'+1) + (q + n - (q'+1)) from by omega]
      rw [List.replicate_add,
        show List.replicate (q'+1) hz = List.replicate q' hz ++ [hz] from List.replicate_succ',
        List.append_assoc, List.singleton_append]
    rw [show List.replicate (q + n) hz ++ cells
          = List.replicate q' hz
            ++ (hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)) from by
        rw [hsplit2, List.append_assoc, List.cons_append],
      writeR (setStateTMR q') ho StR.wr
        (fun c hc => ne_accept q' (StR.wr c) (by intro h; cases h))
        (fun c hc => ne_reject q' (StR.wr c) (by intro h; cases h))
        (fun c g hc => dWrPos q' c (by omega) g)
        (q'+1) (by omega) (List.replicate q' hz) (by simp) (hz :: hs :: L1) hz hz
        (List.replicate (q + n - (q'+1)) hz ++ cells)]
  · -- (7) wr 0：左移一格
    rw [show List.replicate (q'+1) ho ++ (hz :: hs :: L1)
          = ho :: (List.replicate q' ho ++ (hz :: hs :: L1)) from by
        rw [List.replicate_succ, List.cons_append],
      stepOf (setStateTMR q') (StR.wr 0) StR.home hz hz Dir.left
        (ne_accept q' (StR.wr 0) (by intro h; cases h))
        (ne_reject q' (StR.wr 0) (by intro h; cases h))
        (dWrZero q' hz) (ho :: (List.replicate q' ho ++ (hz :: hs :: L1)))
        (List.replicate (q + n - (q'+1)) hz ++ cells),
      mvLeft]
  · -- (8) home：左行撞 hs，halt
    have hA : hs ∉ (List.replicate q' ho ++ [hz]) := by
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h1
      · exact SetStateTM.notMem_replicate_of_ne hs_ne_ho q' h1
      · rw [List.mem_singleton] at h1
        exact hz_ne_hs h1.symm
    have hL : List.replicate q' ho ++ (hz :: hs :: L1)
        = (List.replicate q' ho ++ [hz]) ++ hs :: L1 := by
      rw [List.append_assoc]
      rfl
    rw [hL, show q' + 3 = (List.replicate q' ho ++ [hz]).length + 2 from by simp,
      walkHomeL (setStateTMR q') hs StR.home StR.halt
        (ne_accept q' StR.home (by intro h; cases h)) (ne_reject q' StR.home (by intro h; cases h))
        (fun g hg => dHomeOther q' g hg) (dHomeWall q')
        (List.replicate q' ho ++ [hz]) hA ho ho_ne_hs L1
        (hz :: (List.replicate (q + n - (q'+1)) hz ++ cells))]
    congr 1
    rw [show (List.replicate q' ho ++ [hz]).reverse = hz :: List.replicate q' ho from by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.reverse_replicate],
      List.cons_append]
    have e2 : List.replicate q' ho
          ++ (ho :: (hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)))
        = List.replicate (q'+1) ho
          ++ (hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)) := by
      rw [show List.replicate (q'+1) ho = List.replicate q' ho ++ [ho] from List.replicate_succ',
        List.append_assoc, List.singleton_append]
    rw [e2]
    have e3 : hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)
        = List.replicate (q + n - q') hz ++ cells := by
      rw [← List.cons_append, ← List.replicate_succ,
        show q + n - (q'+1) + 1 = q + n - q' from by omega]
    rw [e3]

/-! ## 6. 主规格 -/

/-- **改状态段（镜像）**：右带 `hz :: (ho^(q+1) ++ (BL ++ cells))` 改成
`hz :: (ho^(q'+1) ++ (hz^(|BL|+q−q') ++ cells))`；左带 `L1` **原样不动**，起终点都在 `hs`。

前提：`BL` 全 `hz`、`|BL| ≥ q'+1`（写新段要的空位）。步数闭式 `2q + 2q' + 14`。 -/
theorem setStateR_run (q q' : ℕ) (L1 BL cells : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : q' + 1 ≤ BL.length) :
    (setStateTMR q').run (2*q + 2*q' + 14)
      ⟨StR.s0, L1, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ cells))⟩
    = ⟨StR.halt, L1, hs,
        hz :: (List.replicate (q'+1) ho
          ++ (List.replicate (BL.length + q - q') hz ++ cells))⟩ := by
  set n := BL.length with hn
  have hBl : BL = List.replicate n hz := by simpa [hn] using SetStateTM.eq_replicate_of_forall hl
  have hn1 : 1 ≤ n := by omega
  have hnq : q' + 1 ≤ q + n := by omega
  rw [hBl]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := setStateR_segments q q' n hn1 L1 cells hnq
  rw [show 2*q + 2*q' + 14
      = 1 + (1 + ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 3))))))) from by omega,
    TM.run_add (M := setStateTMR q') 1
      (1 + ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 3))))))),
    h1,
    TM.run_add (M := setStateTMR q') 1
      ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 3)))))),
    h2,
    TM.run_add (M := setStateTMR q') (q + 2) ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 3))))),
    h3,
    TM.run_add (M := setStateTMR q') (q + 4) (1 + ((q' + 1) + (1 + (q' + 3)))),
    h4,
    TM.run_add (M := setStateTMR q') 1 ((q' + 1) + (1 + (q' + 3))),
    h5,
    TM.run_add (M := setStateTMR q') (q' + 1) (1 + (q' + 3)),
    h6,
    TM.run_add (M := setStateTMR q') 1 (q' + 3),
    h7, h8]
  congr 1
  rw [show q + n - q' = n + q - q' from by omega]

/-! ## 7. 安全：停机之前状态一直不是 `halt` -/

/-- **停机前一步**：`2q + 2q' + 13` 步后状态仍是 `home`、读头正好落在 `hs` 上。 -/
theorem setStateR_run_prev (q q' : ℕ) (L1 BL cells : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : q' + 1 ≤ BL.length) :
    (setStateTMR q').run (2*q + 2*q' + 13)
      ⟨StR.s0, L1, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ cells))⟩
    = ⟨StR.home, L1, hs,
        hz :: (List.replicate (q'+1) ho
          ++ (List.replicate (BL.length + q - q') hz ++ cells))⟩ := by
  set n := BL.length with hn
  have hBl : BL = List.replicate n hz := by simpa [hn] using SetStateTM.eq_replicate_of_forall hl
  have hn1 : 1 ≤ n := by omega
  have hnq : q' + 1 ≤ q + n := by omega
  rw [hBl]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := setStateR_segments q q' n hn1 L1 cells hnq
  -- home 相的前 `q'+2` 步（不打最后一步）
  have hA : hs ∉ (List.replicate q' ho ++ [hz]) := by
    intro hmem
    rcases List.mem_append.mp hmem with h1' | h1'
    · exact SetStateTM.notMem_replicate_of_ne hs_ne_ho q' h1'
    · rw [List.mem_singleton] at h1'
      exact hz_ne_hs h1'.symm
  have hL : List.replicate q' ho ++ (hz :: hs :: L1)
      = (List.replicate q' ho ++ [hz]) ++ hs :: L1 := by
    rw [List.append_assoc]
    rfl
  have h8' : (setStateTMR q').run (q' + 2)
      ⟨StR.home, List.replicate q' ho ++ (hz :: hs :: L1), ho,
          hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)⟩
      = ⟨StR.home, L1, hs,
          hz :: (List.replicate (q'+1) ho ++ (List.replicate (q + n - q') hz ++ cells))⟩ := by
    rw [hL, show q' + 2 = (List.replicate q' ho ++ [hz]).length + 1 from by simp,
      walkPrefixL (setStateTMR q') hs StR.home
        (ne_accept q' StR.home (by intro h; cases h))
        (ne_reject q' StR.home (by intro h; cases h))
        (fun g hg => dHomeOther q' g hg) (List.replicate q' ho ++ [hz]) hA ho ho_ne_hs L1
        (hz :: (List.replicate (q + n - (q'+1)) hz ++ cells))]
    congr 1
    rw [show (List.replicate q' ho ++ [hz]).reverse = hz :: List.replicate q' ho from by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.reverse_replicate],
      List.cons_append]
    have e2 : List.replicate q' ho
          ++ (ho :: (hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)))
        = List.replicate (q'+1) ho
          ++ (hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)) := by
      rw [show List.replicate (q'+1) ho = List.replicate q' ho ++ [ho] from List.replicate_succ',
        List.append_assoc, List.singleton_append]
    rw [e2]
    have e3 : hz :: (List.replicate (q + n - (q'+1)) hz ++ cells)
        = List.replicate (q + n - q') hz ++ cells := by
      rw [← List.cons_append, ← List.replicate_succ,
        show q + n - (q'+1) + 1 = q + n - q' from by omega]
    rw [e3]
  rw [show 2*q + 2*q' + 13
      = 1 + (1 + ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 2))))))) from by omega,
    TM.run_add (M := setStateTMR q') 1
      (1 + ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 2))))))),
    h1,
    TM.run_add (M := setStateTMR q') 1
      ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 2)))))),
    h2,
    TM.run_add (M := setStateTMR q') (q + 2) ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 2))))),
    h3,
    TM.run_add (M := setStateTMR q') (q + 4) (1 + ((q' + 1) + (1 + (q' + 2)))),
    h4,
    TM.run_add (M := setStateTMR q') 1 ((q' + 1) + (1 + (q' + 2))),
    h5,
    TM.run_add (M := setStateTMR q') (q' + 1) (1 + (q' + 2)),
    h6,
    TM.run_add (M := setStateTMR q') 1 (q' + 2),
    h7, h8']
  congr 1
  rw [show q + n - q' = n + q - q' from by omega]

/-- **`setStateTMR` 的安全引理**：`2q+2q'+14` 步之内（不含第 `2q+2q'+14` 步）状态一直不是 `halt`。 -/
theorem setStateR_safe (q q' : ℕ) (L1 BL cells : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : q' + 1 ≤ BL.length) :
    ∀ j < 2*q + 2*q' + 14,
      ((setStateTMR q').run j
        ⟨StR.s0, L1, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ cells))⟩).state
        ≠ StR.halt := by
  intro j hj
  have hprev := setStateR_run_prev q q' L1 BL cells hl hlen
  have hnh : ¬ (setStateTMR q').halted
      ((setStateTMR q').run (2*q + 2*q' + 13)
        ⟨StR.s0, L1, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ cells))⟩) := by
    rw [hprev]
    simp [TM.halted, setStateTMR]
  have hle : j ≤ 2*q + 2*q' + 13 := by omega
  exact fun h => TM.not_halted_run_le (setStateTMR q') hle hnh (Or.inl h)

/-! ## 8. 端到端实测（`decide`） -/

/-- `q = q' = 0`、`BL = [hz]`、`cells = []`：段长不变、带子原样。 -/
example : (setStateTMR 0).run 14 ⟨StR.s0, [], hs, [hz, ho, hz]⟩
    = ⟨StR.halt, [], hs, [hz, ho, hz]⟩ := by decide

/-- `q = 1, q' = 0`、`BL = [hz,hz]`、`cells = []`：段收缩一格，空位并进右方 `hz` 区。 -/
example : (setStateTMR 0).run 16 ⟨StR.s0, [], hs, [hz, ho, ho, hz, hz]⟩
    = ⟨StR.halt, [], hs, [hz, ho, hz, hz, hz]⟩ := by decide

/-- `q = 0, q' = 1`、`BL = [hz,hz]`、`cells = []`：段伸长一格，吃掉右方一格 `hz`。 -/
example : (setStateTMR 1).run 16 ⟨StR.s0, [], hs, [hz, ho, hz, hz]⟩
    = ⟨StR.halt, [], hs, [hz, ho, ho, hz]⟩ := by decide


end SetStateR
end PvsNP

#print axioms PvsNP.SetStateR.setStateR_segments
#print axioms PvsNP.SetStateR.setStateR_run
#print axioms PvsNP.SetStateR.setStateR_run_prev
#print axioms PvsNP.SetStateR.setStateR_safe
