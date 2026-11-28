import PvsNP.SetSegTM

/-!
# D2a 改状态段（镜像·状态带计数）：运行规格与安全

`SetSegTM.lean` 造机 + 转移表引理；这里证分段格局、主规格 `setSeg_run`、
停机前一步 `setSeg_run_prev`、安全 `setSeg_safe`，以及三条 `decide` 端到端实测。

一台固定机器处理任意目标 `c`；步数闭式 `2q + 2c + 14`。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SetSeg

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000


/-! ## 4. 分段格局 -/

/-- 七段（起点 `⟨s0 c, L1, hs, hz :: (ho^(q+1) ++ (hz^n ++ cells))⟩`）：

1. `s0`（1 步）；2. `tail`（1 步）；3. `erase`（`q+2`）；4. `back`（`q+4`）；
5. `seek`（1 步）；6. `wr`（`c+1`）；7. `wr`（1 步）；8. `home`（`c+3`）。
总共 `2q + 2c + 14`。 -/
theorem setSeg_segments (q c n : ℕ) (hn1 : 1 ≤ n) (L1 cells : List ΓH)
    (hnq : c + 1 ≤ q + n) :
    setSegTM.run 1
        ⟨StSeg.s0 c, L1, hs, hz :: (List.replicate (q+1) ho ++ (List.replicate n hz ++ cells))⟩
      = ⟨StSeg.tail c, hs :: L1, hz, List.replicate (q+1) ho ++ (List.replicate n hz ++ cells)⟩
    ∧ setSegTM.run 1
      ⟨StSeg.tail c, hs :: L1, hz, List.replicate (q+1) ho ++ (List.replicate n hz ++ cells)⟩
      = ⟨StSeg.erase c, hz :: hs :: L1, ho,
          List.replicate q ho ++ (List.replicate n hz ++ cells)⟩
    ∧ setSegTM.run (q + 2)
      ⟨StSeg.erase c, hz :: hs :: L1, ho, List.replicate q ho ++ (List.replicate n hz ++ cells)⟩
      = ⟨StSeg.back c, List.replicate (q+2) hz ++ (hs :: L1), hz,
          List.replicate (n - 1) hz ++ cells⟩
    ∧ setSegTM.run (q + 4)
      ⟨StSeg.back c, List.replicate (q+2) hz ++ (hs :: L1), hz, List.replicate (n - 1) hz ++ cells⟩
      = ⟨StSeg.seek c, hs :: L1, hz, List.replicate (q + n + 1) hz ++ cells⟩
    ∧ setSegTM.run 1
      ⟨StSeg.seek c, hs :: L1, hz, List.replicate (q + n + 1) hz ++ cells⟩
      = ⟨StSeg.wr c (c+1), hz :: hs :: L1, hz, List.replicate (q + n) hz ++ cells⟩
    ∧ setSegTM.run (c + 1)
      ⟨StSeg.wr c (c+1), hz :: hs :: L1, hz, List.replicate (q + n) hz ++ cells⟩
      = ⟨StSeg.wr c 0, List.replicate (c+1) ho ++ (hz :: hs :: L1), hz,
          List.replicate (q + n - (c+1)) hz ++ cells⟩
    ∧ setSegTM.run 1
      ⟨StSeg.wr c 0, List.replicate (c+1) ho ++ (hz :: hs :: L1), hz,
          List.replicate (q + n - (c+1)) hz ++ cells⟩
      = ⟨StSeg.home c, List.replicate c ho ++ (hz :: hs :: L1), ho,
          hz :: (List.replicate (q + n - (c+1)) hz ++ cells)⟩
    ∧ setSegTM.run (c + 3)
      ⟨StSeg.home c, List.replicate c ho ++ (hz :: hs :: L1), ho,
          hz :: (List.replicate (q + n - (c+1)) hz ++ cells)⟩
      = ⟨StSeg.halt, L1, hs,
          hz :: (List.replicate (c+1) ho ++ (List.replicate (q + n - c) hz ++ cells))⟩ := by
  have hnpos : 0 < n := by omega
  have hsplit : List.replicate n hz = hz :: List.replicate (n - 1) hz := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hnpos]
    rw [List.replicate_succ]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) s0：写回 + 右移
    rw [stepOf setSegTM (StSeg.s0 c) (StSeg.tail c) hs hs Dir.right
        (ne_accept (StSeg.s0 c) (by intro h; cases h))
        (ne_reject (StSeg.s0 c) (by intro h; cases h))
        (dS0 c) L1 (hz :: (List.replicate (q+1) ho ++ (List.replicate n hz ++ cells))), mvRight]
  · -- (2) tail：写 hz + 右移
    have hsh : List.replicate (q+1) ho = ho :: List.replicate q ho := List.replicate_succ
    rw [show List.replicate (q+1) ho ++ (List.replicate n hz ++ cells)
          = ho :: (List.replicate q ho ++ (List.replicate n hz ++ cells)) from by
        rw [hsh, List.cons_append],
      stepOf setSegTM (StSeg.tail c) (StSeg.erase c) hz hz Dir.right
        (ne_accept (StSeg.tail c) (by intro h; cases h))
        (ne_reject (StSeg.tail c) (by intro h; cases h))
        (dTail c) (hs :: L1) (ho :: (List.replicate q ho ++ (List.replicate n hz ++ cells))),
      mvRight]
  · -- (3) erase：q+1 个 ho → hz，撞 hz 停
    rw [show q + 2 = (List.replicate q ho).length + 2 from by simp,
      show List.replicate q ho ++ (List.replicate n hz ++ cells)
          = List.replicate q ho ++ (hz :: (List.replicate (n - 1) hz ++ cells)) from by
        rw [hsplit, List.cons_append],
      PvsNP.SetStateR.eraseRight setSegTM hz hz (StSeg.erase c) (StSeg.back c)
        (ne_accept (StSeg.erase c) (by intro h; cases h))
        (ne_reject (StSeg.erase c) (by intro h; cases h))
        (fun g hg => dEraseOther c g hg) (dEraseStop c)
        (List.replicate q ho) (PvsNP.SetStateTM.notMem_replicate_of_ne hz_ne_ho q) ho ho_ne_hz
        (hz :: hs :: L1) (List.replicate (n - 1) hz ++ cells),
      List.length_replicate]
    have hconv : List.replicate (q+2) hz ++ (hs :: L1)
        = List.replicate (q+1) hz ++ (hz :: hs :: L1) := by
      rw [show q + 2 = q + 1 + 1 from by omega, List.replicate_succ', List.append_assoc,
        List.singleton_append]
    rw [hconv]
  · -- (4) back：左行撞 hs，末步右移
    rw [show q + 4 = (List.replicate (q+2) hz).length + 2 from by simp,
      PvsNP.SetStateR.walkHomeLDir setSegTM hs (StSeg.back c) (StSeg.seek c) hs Dir.right
        (ne_accept (StSeg.back c) (by intro h; cases h))
        (ne_reject (StSeg.back c) (by intro h; cases h))
        (fun g hg => dBackOther c g hg) (dBackWall c)
        (List.replicate (q+2) hz) (PvsNP.SetStateTM.notMem_replicate_of_ne hs_ne_hz (q+2))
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
  · -- (5) seek：右移一格跨过段尾
    rw [show List.replicate (q + n + 1) hz ++ cells
          = hz :: (List.replicate (q + n) hz ++ cells) from by
        rw [show q + n + 1 = (q + n) + 1 from by omega, List.replicate_succ,
          List.cons_append],
      stepOf setSegTM (StSeg.seek c) (StSeg.wr c (c+1)) hz hz Dir.right
        (ne_accept (StSeg.seek c) (by intro h; cases h))
        (ne_reject (StSeg.seek c) (by intro h; cases h))
        (dSeek c hz) (hs :: L1) (hz :: (List.replicate (q + n) hz ++ cells)),
      mvRight]
  · -- (6) wr：右行写 c+1 个 ho
    have hsplit2 : List.replicate (q + n) hz
        = List.replicate c hz ++ (hz :: List.replicate (q + n - (c+1)) hz) := by
      conv_lhs => rw [show q + n = (c+1) + (q + n - (c+1)) from by omega]
      rw [List.replicate_add,
        show List.replicate (c+1) hz = List.replicate c hz ++ [hz] from List.replicate_succ',
        List.append_assoc, List.singleton_append]
    rw [show List.replicate (q + n) hz ++ cells
          = List.replicate c hz
            ++ (hz :: (List.replicate (q + n - (c+1)) hz ++ cells)) from by
        rw [hsplit2, List.append_assoc, List.cons_append],
      writeR setSegTM ho (fun i => StSeg.wr c i)
        (fun i hi => ne_accept (StSeg.wr c i) (by intro h; cases h))
        (fun i hi => ne_reject (StSeg.wr c i) (by intro h; cases h))
        (fun i g hi => dWrPos c i (by omega) g)
        (c+1) (by omega) (List.replicate c hz) (by simp) (hz :: hs :: L1) hz hz
        (List.replicate (q + n - (c+1)) hz ++ cells)]
  · -- (7) wr 0：左移一格
    rw [show List.replicate (c+1) ho ++ (hz :: hs :: L1)
          = ho :: (List.replicate c ho ++ (hz :: hs :: L1)) from by
        rw [List.replicate_succ, List.cons_append],
      stepOf setSegTM (StSeg.wr c 0) (StSeg.home c) hz hz Dir.left
        (ne_accept (StSeg.wr c 0) (by intro h; cases h))
        (ne_reject (StSeg.wr c 0) (by intro h; cases h))
        (dWrZero c hz) (ho :: (List.replicate c ho ++ (hz :: hs :: L1)))
        (List.replicate (q + n - (c+1)) hz ++ cells),
      mvLeft]
  · -- (8) home：左行撞 hs，halt
    have hA : hs ∉ (List.replicate c ho ++ [hz]) := by
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h1
      · exact PvsNP.SetStateTM.notMem_replicate_of_ne hs_ne_ho c h1
      · rw [List.mem_singleton] at h1
        exact hz_ne_hs h1.symm
    have hL : List.replicate c ho ++ (hz :: hs :: L1)
        = (List.replicate c ho ++ [hz]) ++ hs :: L1 := by
      rw [List.append_assoc]
      rfl
    rw [hL, show c + 3 = (List.replicate c ho ++ [hz]).length + 2 from by simp,
      walkHomeL setSegTM hs (StSeg.home c) StSeg.halt
        (ne_accept (StSeg.home c) (by intro h; cases h))
        (ne_reject (StSeg.home c) (by intro h; cases h))
        (fun g hg => dHomeOther c g hg) (dHomeWall c)
        (List.replicate c ho ++ [hz]) hA ho ho_ne_hs L1
        (hz :: (List.replicate (q + n - (c+1)) hz ++ cells))]
    congr 1
    rw [show (List.replicate c ho ++ [hz]).reverse = hz :: List.replicate c ho from by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.reverse_replicate],
      List.cons_append]
    have e2 : List.replicate c ho
          ++ (ho :: (hz :: (List.replicate (q + n - (c+1)) hz ++ cells)))
        = List.replicate (c+1) ho
          ++ (hz :: (List.replicate (q + n - (c+1)) hz ++ cells)) := by
      rw [show List.replicate (c+1) ho = List.replicate c ho ++ [ho] from List.replicate_succ',
        List.append_assoc, List.singleton_append]
    rw [e2]
    have e3 : hz :: (List.replicate (q + n - (c+1)) hz ++ cells)
        = List.replicate (q + n - c) hz ++ cells := by
      rw [← List.cons_append, ← List.replicate_succ,
        show q + n - (c+1) + 1 = q + n - c from by omega]
    rw [e3]

/-! ## 5. 主规格 -/

/-- **改状态段（状态带计数）**：右带 `hz :: (ho^(q+1) ++ (BL ++ cells))` 改成
`hz :: (ho^(c+1) ++ (hz^(|BL|+q−c) ++ cells))`；左带 `L1` **原样不动**，起终点都在 `hs`。
**一台固定机器**，目标长度 `c` 从入口状态读。

前提：`BL` 全 `hz`、`|BL| ≥ c+1`（写新段要的空位）。步数闭式 `2q + 2c + 14`。 -/
theorem setSeg_run (q c : ℕ) (L1 BL cells : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : c + 1 ≤ BL.length) :
    setSegTM.run (2*q + 2*c + 14)
      ⟨StSeg.s0 c, L1, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ cells))⟩
    = ⟨StSeg.halt, L1, hs,
        hz :: (List.replicate (c+1) ho
          ++ (List.replicate (BL.length + q - c) hz ++ cells))⟩ := by
  set n := BL.length with hn
  have hBl : BL = List.replicate n hz := by simpa [hn] using PvsNP.SetStateTM.eq_replicate_of_forall hl
  have hn1 : 1 ≤ n := by omega
  have hnq : c + 1 ≤ q + n := by omega
  rw [hBl]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := setSeg_segments q c n hn1 L1 cells hnq
  rw [show 2*q + 2*c + 14
      = 1 + (1 + ((q + 2) + ((q + 4) + (1 + ((c + 1) + (1 + (c + 3))))))) from by omega,
    TM.run_add (M := setSegTM) 1
      (1 + ((q + 2) + ((q + 4) + (1 + ((c + 1) + (1 + (c + 3))))))),
    h1,
    TM.run_add (M := setSegTM) 1
      ((q + 2) + ((q + 4) + (1 + ((c + 1) + (1 + (c + 3)))))),
    h2,
    TM.run_add (M := setSegTM) (q + 2) ((q + 4) + (1 + ((c + 1) + (1 + (c + 3))))),
    h3,
    TM.run_add (M := setSegTM) (q + 4) (1 + ((c + 1) + (1 + (c + 3)))),
    h4,
    TM.run_add (M := setSegTM) 1 ((c + 1) + (1 + (c + 3))),
    h5,
    TM.run_add (M := setSegTM) (c + 1) (1 + (c + 3)),
    h6,
    TM.run_add (M := setSegTM) 1 (c + 3),
    h7, h8]
  congr 1
  rw [show q + n - c = n + q - c from by omega]

/-! ## 6. 安全：停机之前状态一直不是 `halt` -/

/-- **停机前一步**：`2q + 2c + 13` 步后状态仍是 `home c`、读头正好落在 `hs` 上。 -/
theorem setSeg_run_prev (q c : ℕ) (L1 BL cells : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : c + 1 ≤ BL.length) :
    setSegTM.run (2*q + 2*c + 13)
      ⟨StSeg.s0 c, L1, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ cells))⟩
    = ⟨StSeg.home c, L1, hs,
        hz :: (List.replicate (c+1) ho
          ++ (List.replicate (BL.length + q - c) hz ++ cells))⟩ := by
  set n := BL.length with hn
  have hBl : BL = List.replicate n hz := by simpa [hn] using PvsNP.SetStateTM.eq_replicate_of_forall hl
  have hn1 : 1 ≤ n := by omega
  have hnq : c + 1 ≤ q + n := by omega
  rw [hBl]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := setSeg_segments q c n hn1 L1 cells hnq
  -- home 相的前 `c+2` 步（不打最后一步）
  have hA : hs ∉ (List.replicate c ho ++ [hz]) := by
    intro hmem
    rcases List.mem_append.mp hmem with h1' | h1'
    · exact PvsNP.SetStateTM.notMem_replicate_of_ne hs_ne_ho c h1'
    · rw [List.mem_singleton] at h1'
      exact hz_ne_hs h1'.symm
  have hL : List.replicate c ho ++ (hz :: hs :: L1)
      = (List.replicate c ho ++ [hz]) ++ hs :: L1 := by
    rw [List.append_assoc]
    rfl
  have h8' : setSegTM.run (c + 2)
      ⟨StSeg.home c, List.replicate c ho ++ (hz :: hs :: L1), ho,
          hz :: (List.replicate (q + n - (c+1)) hz ++ cells)⟩
      = ⟨StSeg.home c, L1, hs,
          hz :: (List.replicate (c+1) ho ++ (List.replicate (q + n - c) hz ++ cells))⟩ := by
    rw [hL, show c + 2 = (List.replicate c ho ++ [hz]).length + 1 from by simp,
      PvsNP.SetStateR.walkPrefixL setSegTM hs (StSeg.home c)
        (ne_accept (StSeg.home c) (by intro h; cases h))
        (ne_reject (StSeg.home c) (by intro h; cases h))
        (fun g hg => dHomeOther c g hg) (List.replicate c ho ++ [hz]) hA ho ho_ne_hs L1
        (hz :: (List.replicate (q + n - (c+1)) hz ++ cells))]
    congr 1
    rw [show (List.replicate c ho ++ [hz]).reverse = hz :: List.replicate c ho from by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.reverse_replicate],
      List.cons_append]
    have e2 : List.replicate c ho
          ++ (ho :: (hz :: (List.replicate (q + n - (c+1)) hz ++ cells)))
        = List.replicate (c+1) ho
          ++ (hz :: (List.replicate (q + n - (c+1)) hz ++ cells)) := by
      rw [show List.replicate (c+1) ho = List.replicate c ho ++ [ho] from List.replicate_succ',
        List.append_assoc, List.singleton_append]
    rw [e2]
    have e3 : hz :: (List.replicate (q + n - (c+1)) hz ++ cells)
        = List.replicate (q + n - c) hz ++ cells := by
      rw [← List.cons_append, ← List.replicate_succ,
        show q + n - (c+1) + 1 = q + n - c from by omega]
    rw [e3]
  rw [show 2*q + 2*c + 13
      = 1 + (1 + ((q + 2) + ((q + 4) + (1 + ((c + 1) + (1 + (c + 2))))))) from by omega,
    TM.run_add (M := setSegTM) 1
      (1 + ((q + 2) + ((q + 4) + (1 + ((c + 1) + (1 + (c + 2))))))),
    h1,
    TM.run_add (M := setSegTM) 1
      ((q + 2) + ((q + 4) + (1 + ((c + 1) + (1 + (c + 2)))))),
    h2,
    TM.run_add (M := setSegTM) (q + 2) ((q + 4) + (1 + ((c + 1) + (1 + (c + 2))))),
    h3,
    TM.run_add (M := setSegTM) (q + 4) (1 + ((c + 1) + (1 + (c + 2)))),
    h4,
    TM.run_add (M := setSegTM) 1 ((c + 1) + (1 + (c + 2))),
    h5,
    TM.run_add (M := setSegTM) (c + 1) (1 + (c + 2)),
    h6,
    TM.run_add (M := setSegTM) 1 (c + 2),
    h7, h8']
  congr 1
  rw [show q + n - c = n + q - c from by omega]

/-- **`setSegTM` 的安全引理**：`2q+2c+14` 步之内（不含第 `2q+2c+14` 步）状态一直不是 `halt`。 -/
theorem setSeg_safe (q c : ℕ) (L1 BL cells : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : c + 1 ≤ BL.length) :
    ∀ j < 2*q + 2*c + 14,
      (setSegTM.run j
        ⟨StSeg.s0 c, L1, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ cells))⟩).state
        ≠ StSeg.halt := by
  intro j hj
  have hprev := setSeg_run_prev q c L1 BL cells hl hlen
  have hnh : ¬ setSegTM.halted
      (setSegTM.run (2*q + 2*c + 13)
        ⟨StSeg.s0 c, L1, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ cells))⟩) := by
    rw [hprev]
    simp [TM.halted, setSegTM]
  have hle : j ≤ 2*q + 2*c + 13 := by omega
  exact fun h => TM.not_halted_run_le setSegTM hle hnh (Or.inl h)

/-! ## 7. 端到端实测（`decide`） -/

/-- `q = c = 0`、`BL = [hz]`、`cells = []`：段长不变、带子原样。 -/
example : setSegTM.run 14 ⟨StSeg.s0 0, [], hs, [hz, ho, hz]⟩
    = ⟨StSeg.halt, [], hs, [hz, ho, hz]⟩ := by decide

/-- `q = 1, c = 0`、`BL = [hz,hz]`、`cells = []`：段收缩一格，空位并进右方 `hz` 区。 -/
example : setSegTM.run 16 ⟨StSeg.s0 0, [], hs, [hz, ho, ho, hz, hz]⟩
    = ⟨StSeg.halt, [], hs, [hz, ho, hz, hz, hz]⟩ := by decide

/-- `q = 0, c = 1`、`BL = [hz,hz]`、`cells = []`：段伸长一格，吃掉右方一格 `hz`。 -/
example : setSegTM.run 16 ⟨StSeg.s0 1, [], hs, [hz, ho, hz, hz]⟩
    = ⟨StSeg.halt, [], hs, [hz, ho, ho, hz]⟩ := by decide


end SetSeg
end PvsNP

#print axioms PvsNP.SetSeg.setSeg_segments
#print axioms PvsNP.SetSeg.setSeg_run
#print axioms PvsNP.SetSeg.setSeg_run_prev
#print axioms PvsNP.SetSeg.setSeg_safe
