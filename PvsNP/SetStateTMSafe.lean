import PvsNP.SetStateTM
import PvsNP.ClosedSafe
import PvsNP.RunSafe

/-!
# S7a 改状态段：安全（不停机）引理

七相里**只有** `home` 读到 `hs` 才进 `halt`，所以：

1. `closed_invariant`：通用闭集归纳（`P` 对 `δ` 封闭、不含 accept/reject ⇒ 任意步后仍在 `P`）；
2. `setState_run_prev`：`setState_run` 的分段链复制到**停机前一步**（`2q+2q'+13` 步），
   终点是 `home` 相停在 `hs` 上（状态 `home`，还没读 `hs`）；
3. 于是该步没停机，再用 `TM.not_halted_run_le` 倒推所有 `j` 都没停机。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SetStateTM

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 右行「走到某个字形上」的前缀引理 -/

/-- **右行前缀**：每步原样写回并右移，右带 `A₁ ++ μ :: A₂`（`μ ∉ A₁`）、读头 `x ≠ μ`，
`|A₁| + 1` 步正好停在 `μ` 上（状态、符号都不变）。 -/
theorem walkPrefix {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (μ : ΓH) (s : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ μ → M.δ s g = (s, g, Dir.right)) :
    ∀ (A₁ : List ΓH), μ ∉ A₁ → ∀ (A₂ L : List ΓH) (x : ΓH), x ≠ μ →
      M.run (A₁.length + 1) ⟨s, L, x, A₁ ++ μ :: A₂⟩
        = ⟨s, A₁.reverse ++ (x :: L), μ, A₂⟩
  | [], _, A₂, L, x, hx => by
    simp only [List.nil_append, List.length_nil, List.reverse_nil]
    rw [show (0 : ℕ) + 1 = 1 from rfl,
      stepOf M s s x x Dir.right hne hne' (hstep x hx) L (μ :: A₂), mvRight]
  | a :: A', hA, A₂, L, x, hx => by
    have ha : a ≠ μ := fun h => hA (by simp [h])
    have hA' : μ ∉ A' := fun h => hA (by simp [h])
    simp only [List.cons_append, List.length_cons]
    rw [show A'.length + 1 + 1 = 1 + (A'.length + 1) from by omega,
      TM.run_add (M := M) 1 (A'.length + 1),
      stepOf M s s x x Dir.right hne hne' (hstep x hx) L (a :: (A' ++ μ :: A₂)), mvRight,
      walkPrefix M μ s hne hne' hstep A' hA' A₂ (x :: L) a ha,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 2. 停机前一步的格局（`setState_run` 分段链的前 7 段照抄） -/

/-- **改状态段跑到停机前一步**：`2q + 2q' + 13` 步后停在 `home` 相、读头正好落在
`hs` 上（状态 `home`，还没读 `hs`）。左带与 `setState_run` 的终点一致。 -/
theorem setState_run_prev (q q' : ℕ) (BL : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : q' + 1 ≤ BL.length) (cells : List ΓH) :
    (setStateTM q').run (2*q + 2*q' + 13)
      ⟨St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs, cells⟩
    = ⟨St.home, hz :: (List.replicate (q'+1) ho ++ List.replicate (BL.length + q - q') hz),
        hs, cells⟩ := by
  -- 把 BL 归一成 hz^|BL|
  set n := BL.length with hn
  have hBl : BL = List.replicate n hz := by simpa [hn] using eq_replicate_of_forall hl
  have hn1 : 1 ≤ n := by omega
  rw [hBl]
  -- 输入左带展开
  have hL0 : List.reverse (List.replicate n hz ++ List.replicate (q+1) ho ++ [hz])
      = hz :: (List.replicate (q+1) ho ++ List.replicate n hz) := by
    simp [List.reverse_append, List.reverse_replicate]
  -- (1) hs 上写回 + 左移
  have h1 : (setStateTM q').run 1
      ⟨St.s0, List.reverse (List.replicate n hz ++ List.replicate (q+1) ho ++ [hz]), hs, cells⟩
      = ⟨St.tail, List.replicate (q+1) ho ++ List.replicate n hz, hz, hs :: cells⟩ := by
    rw [hL0,
      stepOf (setStateTM q') St.s0 St.tail hs hs Dir.left
        (ne_accept q' St.s0 (by intro h; cases h)) (ne_reject q' St.s0 (by intro h; cases h))
        (dS0 q') (hz :: (List.replicate (q+1) ho ++ List.replicate n hz)) cells,
      mvLeft]
  -- (2) 段尾 hz → 最右 ho
  have h2 : (setStateTM q').run 1
      ⟨St.tail, List.replicate (q+1) ho ++ List.replicate n hz, hz, hs :: cells⟩
      = ⟨St.erase, List.replicate q ho ++ List.replicate n hz, ho, hz :: hs :: cells⟩ := by
    have hsh : List.replicate (q+1) ho = ho :: List.replicate q ho := by
      rw [show q + 1 = q + 1 from rfl, List.replicate_succ]
    rw [show List.replicate (q+1) ho ++ List.replicate n hz
          = ho :: (List.replicate q ho ++ List.replicate n hz) from by rw [hsh]; rfl,
      stepOf (setStateTM q') St.tail St.erase hz hz Dir.left
        (ne_accept q' St.tail (by intro h; cases h)) (ne_reject q' St.tail (by intro h; cases h))
        (dTail q') (ho :: (List.replicate q ho ++ List.replicate n hz)) (hs :: cells),
      mvLeft]
  -- (3) 擦除 q+1 个 ho
  have h3 : (setStateTM q').run (q + 2)
      ⟨St.erase, List.replicate q ho ++ List.replicate n hz, ho, hz :: hs :: cells⟩
      = ⟨St.back, List.replicate (n - 1) hz, hz,
          List.replicate (q+1) hz ++ (hz :: hs :: cells)⟩ := by
    have hsplit : List.replicate n hz = hz :: List.replicate (n - 1) hz := by
      have hnpos : 0 < n := by omega
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hnpos]
      rw [List.replicate_succ]
      simp
    rw [show q + 2 = (List.replicate q ho).length + 2 from by simp,
      show List.replicate q ho ++ List.replicate n hz
          = List.replicate q ho ++ (hz :: List.replicate (n - 1) hz) from by rw [hsplit],
      eraseLeft (setStateTM q') hz hz St.erase St.back
        (ne_accept q' St.erase (by intro h; cases h)) (ne_reject q' St.erase (by intro h; cases h))
        (fun g hg => dEraseOther q' g hg) (dEraseStop q')
        (List.replicate q ho) (notMem_replicate_of_ne hz_ne_ho q) ho ho_ne_hz
        (List.replicate (n - 1) hz) (hz :: hs :: cells)]
    simp only [List.length_replicate]
  -- (4) 右行撞 hs
  have h4 : (setStateTM q').run (q + 4)
      ⟨St.back, List.replicate (n - 1) hz, hz, List.replicate (q+1) hz ++ (hz :: hs :: cells)⟩
      = ⟨St.seek 0, List.replicate (q + n + 1) hz, hz, hs :: cells⟩ := by
    have hsh : List.replicate (q+1) hz ++ (hz :: hs :: cells)
        = List.replicate (q+2) hz ++ hs :: cells := by
      simp [show q + 2 = q + 1 + 1 from by omega, List.replicate_succ', List.append_assoc]
    have hrep2 : hz :: List.replicate (n - 1) hz = List.replicate n hz := by
      have hnpos : 0 < n := by omega
      rw [← Nat.succ_pred_eq_of_pos hnpos, List.replicate_succ]
      rfl
    rw [show q + 4 = (List.replicate (q+2) hz).length + 2 from by simp,
      hsh,
      walkHit (setStateTM q') hs St.back (St.seek 0) hs Dir.left
        (ne_accept q' St.back (by intro h; cases h)) (ne_reject q' St.back (by intro h; cases h))
        (fun g hg => dBackOther q' g hg) (dBackWall q')
        (List.replicate (q+2) hz) (notMem_replicate_of_ne hs_ne_hz (q+2))
        hz hz_ne_hs (List.replicate (n - 1) hz) cells]
    rw [show (List.replicate (q+2) hz).reverse = hz :: List.replicate (q+1) hz from by
        rw [List.reverse_replicate, List.replicate_succ]]
    simp only [List.cons_append]
    rw [mvLeft]
    rw [hrep2, ← List.replicate_add, show q + 1 + n = q + n + 1 from by omega]
  -- (5) 左移一格（跨过段尾）
  have h5 : (setStateTM q').run 1
      ⟨St.seek 0, List.replicate (q + n + 1) hz, hz, hs :: cells⟩
      = ⟨St.wr (q'+1), List.replicate (q + n) hz, hz, hz :: hs :: cells⟩ := by
    rw [show List.replicate (q + n + 1) hz = hz :: List.replicate (q + n) hz from by
        rw [show q + n + 1 = (q + n) + 1 from by omega, List.replicate_succ],
      stepOf (setStateTM q') (St.seek 0) (St.wr (q'+1)) hz hz Dir.left
        (ne_accept q' (St.seek 0) (by intro h; cases h)) (ne_reject q' (St.seek 0) (by intro h; cases h))
        (dSeekZero q' hz) (hz :: List.replicate (q + n) hz) (hs :: cells),
      mvLeft]
  -- (6) 左行写 q'+1 个 ho
  have h6 : (setStateTM q').run (q' + 1)
      ⟨St.wr (q'+1), List.replicate (q + n) hz, hz, hz :: hs :: cells⟩
      = ⟨St.wr 0, List.replicate (q + n - (q'+1)) hz, hz,
          List.replicate (q'+1) ho ++ (hz :: hs :: cells)⟩ := by
    have hsplit : List.replicate (q + n) hz
        = List.replicate q' hz ++ (hz :: List.replicate (q + n - (q'+1)) hz) := by
      conv_lhs => rw [show q + n = (q'+1) + (q + n - (q'+1)) from by omega]
      rw [List.replicate_add,
        show List.replicate (q'+1) hz = List.replicate q' hz ++ [hz] from by
          rw [show q' + 1 = q' + 1 from rfl, List.replicate_succ'],
        List.append_assoc, List.singleton_append]
    rw [hsplit,
      writeLσ (setStateTM q') ho St.wr
        (fun c hc => ne_accept q' (St.wr c) (by intro h; cases h))
        (fun c hc => ne_reject q' (St.wr c) (by intro h; cases h))
        (fun c g hc => dWrPos q' c (by omega) g)
        (q'+1) (by omega) (List.replicate q' hz) (by simp) hz
        (List.replicate (q + n - (q'+1)) hz) (hz :: hs :: cells) hz]
  -- (7) wr 0 右移
  have h7 : (setStateTM q').run 1
      ⟨St.wr 0, List.replicate (q + n - (q'+1)) hz, hz,
          List.replicate (q'+1) ho ++ (hz :: hs :: cells)⟩
      = ⟨St.home, hz :: List.replicate (q + n - (q'+1)) hz, ho,
          List.replicate q' ho ++ (hz :: hs :: cells)⟩ := by
    have hsh : List.replicate (q'+1) ho = ho :: List.replicate q' ho := by
      rw [show q' + 1 = q' + 1 from rfl, List.replicate_succ]
    rw [show List.replicate (q'+1) ho ++ (hz :: hs :: cells)
          = ho :: (List.replicate q' ho ++ (hz :: hs :: cells)) from by rw [hsh]; rfl,
      stepOf (setStateTM q') (St.wr 0) St.home hz hz Dir.right
        (ne_accept q' (St.wr 0) (by intro h; cases h)) (ne_reject q' (St.wr 0) (by intro h; cases h))
        (dWrZero q' hz) (List.replicate (q + n - (q'+1)) hz)
        (ho :: (List.replicate q' ho ++ (hz :: hs :: cells))),
      mvRight]
  -- (8) home 相：走 q'+2 步正好停在 hs 上（状态仍是 home）
  have h8 : (setStateTM q').run (q' + 2)
      ⟨St.home, hz :: List.replicate (q + n - (q'+1)) hz, ho,
          List.replicate q' ho ++ (hz :: hs :: cells)⟩
      = ⟨St.home, hz :: (List.replicate (q'+1) ho ++ List.replicate (q + n - q') hz),
          hs, cells⟩ := by
    have hA : hs ∉ (List.replicate q' ho ++ [hz]) := by
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h1
      · exact notMem_replicate_of_ne hs_ne_ho q' h1
      · rw [List.mem_singleton] at h1
        exact hz_ne_hs h1.symm
    have hL : List.replicate q' ho ++ (hz :: hs :: cells)
        = (List.replicate q' ho ++ [hz]) ++ hs :: cells := by
      rw [List.append_assoc]
      rfl
    rw [hL, show q' + 2 = (List.replicate q' ho ++ [hz]).length + 1 from by simp,
      walkPrefix (setStateTM q') hs St.home
        (ne_accept q' St.home (by intro h; cases h)) (ne_reject q' St.home (by intro h; cases h))
        (fun g hg => dHomeOther q' g hg) (List.replicate q' ho ++ [hz]) hA cells
        (hz :: List.replicate (q + n - (q'+1)) hz) ho ho_ne_hs]
    have hho : List.replicate (q'+1) ho = List.replicate q' ho ++ [ho] :=
      List.replicate_succ'
    have hhz : List.replicate (q + n - q') hz
        = hz :: List.replicate (q + n - (q' + 1)) hz := by
      rw [show q + n - q' = (q + n - (q' + 1)) + 1 from by omega, List.replicate_succ]
    congr 1
    rw [hho, hhz, List.reverse_append, List.reverse_replicate, List.reverse_singleton,
      List.singleton_append, List.cons_append, List.append_assoc, List.singleton_append]
  -- 拼步数
  rw [show 2*q + 2*q' + 13
      = 1 + (1 + ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 2))))))) from by omega,
    TM.run_add (M := setStateTM q') 1
      (1 + ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 2))))))),
    h1, TM.run_add (M := setStateTM q') 1
      ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 2)))))),
    h2, TM.run_add (M := setStateTM q') (q + 2) ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 2))))),
    h3, TM.run_add (M := setStateTM q') (q + 4) (1 + ((q' + 1) + (1 + (q' + 2)))),
    h4, TM.run_add (M := setStateTM q') 1 ((q' + 1) + (1 + (q' + 2))),
    h5, TM.run_add (M := setStateTM q') (q' + 1) (1 + (q' + 2)),
    h6, TM.run_add (M := setStateTM q') 1 (q' + 2), h7, h8]
  simp only [show q + n - q' = n + q - q' from by omega]

/-! ## 3. 安全：停机之前状态一直不是 `halt` -/

/-- **`setStateTM` 的安全引理**：`2q+2q'+14` 步之内（不含第 `2q+2q'+14` 步）状态一直不是 `halt`。 -/
theorem setState_safe (q q' : ℕ) (BL : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : q' + 1 ≤ BL.length) (cells : List ΓH) :
    ∀ j < 2*q + 2*q' + 14,
      ((setStateTM q').run j
        ⟨St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs, cells⟩).state
        ≠ St.halt := by
  intro j hj
  have hprev := setState_run_prev q q' BL hl hlen cells
  have hnh : ¬ (setStateTM q').halted
      ((setStateTM q').run (2*q + 2*q' + 13)
        ⟨St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs, cells⟩) := by
    rw [hprev]
    simp [TM.halted, setStateTM]
  have hle : j ≤ 2*q + 2*q' + 13 := by omega
  exact fun h => TM.not_halted_run_le (setStateTM q') hle hnh (Or.inl h)

end SetStateTM
end PvsNP

#print axioms PvsNP.SetStateTM.walkPrefix
#print axioms PvsNP.SetStateTM.setState_run_prev
#print axioms PvsNP.SetStateTM.setState_safe
