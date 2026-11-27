import PvsNP.SetStateTMWalk

/-!
# S5 改状态段：`setStateTM`

按 `NOTES_S5_LAYOUT.md`：状态段 `ho^(q+1) hz`（紧贴左墙 `hs`）改成 `ho^(q'+1) hz`。
段长可变，所以「擦干净再写」。起点、终点都在 `hs`，S6 直接接。

```
… hz^|BL| | ho^(q+1) hz | hs | 格数组 | hm | …
```

七相：`.s0`（hs 上，左移）→ `.tail`（段尾 hz）→ `.erase`（左行擦 ho，撞 hz 停）
→ `.back`（右行撞 hs）→ `.seek c`（左移两格，跨过段尾）→ `.wr c`（左行写 c 个 ho）
→ `.home`（右行撞 hs，halt）。

主规格步数：**`2q + 2q' + 16`**。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SetStateTM

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 基本不等式与列表工具 -/

theorem hs_ne_hz : hs ≠ hz := by decide
theorem hz_ne_hs : hz ≠ hs := fun h => hs_ne_hz h.symm
theorem ho_ne_hz : ho ≠ hz := by decide
theorem hz_ne_ho : hz ≠ ho := fun h => ho_ne_hz h.symm
theorem ho_ne_hs : ho ≠ hs := by decide
theorem hs_ne_ho : hs ≠ ho := fun h => ho_ne_hs h.symm

/-- `a ≠ b` ⇒ `a` 不在 `b` 的 `replicate` 里。 -/
theorem notMem_replicate_of_ne {a b : ΓH} (h : a ≠ b) :
    ∀ n : ℕ, a ∉ List.replicate n b
  | 0, hmem => by simp at hmem
  | k + 1, hmem => by
    rw [List.replicate_succ] at hmem
    rcases List.mem_cons.mp hmem with h1 | h1
    · exact h h1
    · exact notMem_replicate_of_ne h k h1

/-- `replicate n a ++ (a :: l) = a :: (replicate n a ++ l)`。 -/
theorem replicate_cons_append (n : ℕ) (a : ΓH) (l : List ΓH) :
    List.replicate n a ++ (a :: l) = a :: (List.replicate n a ++ l) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [List.cons_append]
    rw [ih]

/-! ## 2. 机器 -/

/-- 状态：七相 + 写计数。`halt` = accept = reject。 -/
inductive St : Type where
  | halt
  | s0
  | tail
  | erase
  | back
  | seek (c : ℕ)
  | wr (c : ℕ)
  | home
  deriving DecidableEq

/-- 转移表（只依赖 `q'`：旧段长靠带子自适应）。 -/
def ssδ (q' : ℕ) : St → ΓH → St × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .s0, g => if g = hs then (.tail, hs, Dir.left) else (.tail, g, Dir.left)
  | .tail, _ => (.erase, hz, Dir.left)
  | .erase, g => if g = hz then (.back, hz, Dir.stay) else (.erase, hz, Dir.left)
  | .back, g => if g = hs then (.seek 0, hs, Dir.left) else (.back, g, Dir.right)
  | .seek c, g => if c = 0 then (.wr (q'+1), g, Dir.left) else (.seek (c-1), g, Dir.left)
  | .wr c, g => if c = 0 then (.home, g, Dir.right) else (.wr (c-1), ho, Dir.left)
  | .home, g => if g = hs then (.halt, hs, Dir.stay) else (.home, g, Dir.right)

/-- 改状态段机。 -/
def setStateTM (q' : ℕ) : TM St ΓH where
  start := .s0
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := ssδ q'

/-! ## 3. 转移表引理 -/

theorem dS0 (q' : ℕ) : (setStateTM q').δ St.s0 hs = (St.tail, hs, Dir.left) := by
  simp [setStateTM, ssδ]

theorem dTail (q' : ℕ) : (setStateTM q').δ St.tail hz = (St.erase, hz, Dir.left) := by
  simp [setStateTM, ssδ]

theorem dEraseStop (q' : ℕ) : (setStateTM q').δ St.erase hz = (St.back, hz, Dir.stay) := by
  simp [setStateTM, ssδ]

theorem dEraseOther (q' : ℕ) (g : ΓH) (h : g ≠ hz) :
    (setStateTM q').δ St.erase g = (St.erase, hz, Dir.left) := by
  simp [setStateTM, ssδ, h]

theorem dBackWall (q' : ℕ) : (setStateTM q').δ St.back hs = (St.seek 0, hs, Dir.left) := by
  simp [setStateTM, ssδ]

theorem dBackOther (q' : ℕ) (g : ΓH) (h : g ≠ hs) :
    (setStateTM q').δ St.back g = (St.back, g, Dir.right) := by
  simp [setStateTM, ssδ, h]

theorem dSeekPos (q' : ℕ) (c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    (setStateTM q').δ (St.seek c) g = (St.seek (c-1), g, Dir.left) := by
  simp [setStateTM, ssδ, hc]

theorem dSeekZero (q' : ℕ) (g : ΓH) :
    (setStateTM q').δ (St.seek 0) g = (St.wr (q'+1), g, Dir.left) := by
  simp [setStateTM, ssδ]

theorem dWrPos (q' : ℕ) (c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    (setStateTM q').δ (St.wr c) g = (St.wr (c-1), ho, Dir.left) := by
  simp [setStateTM, ssδ, hc]

theorem dWrZero (q' : ℕ) (g : ΓH) :
    (setStateTM q').δ (St.wr 0) g = (St.home, g, Dir.right) := by
  simp [setStateTM, ssδ]

theorem dHomeWall (q' : ℕ) : (setStateTM q').δ St.home hs = (St.halt, hs, Dir.stay) := by
  simp [setStateTM, ssδ]

theorem dHomeOther (q' : ℕ) (g : ΓH) (h : g ≠ hs) :
    (setStateTM q').δ St.home g = (St.home, g, Dir.right) := by
  simp [setStateTM, ssδ, h]

/-- 除 `halt` 外都不是接受态。 -/
theorem ne_accept (q' : ℕ) (s : St) (h : s ≠ St.halt) : s ≠ (setStateTM q').accept := by
  rw [show (setStateTM q').accept = St.halt from rfl]
  exact h

theorem ne_reject (q' : ℕ) (s : St) (h : s ≠ St.halt) : s ≠ (setStateTM q').reject := by
  rw [show (setStateTM q').reject = St.halt from rfl]
  exact h

/-! ## 4. 主规格 -/

/-- **改状态段**：把 `BL ++ ho^(q+1) ++ [hz] ++ hs` 改成
`hz^(|BL|+q−q') ++ ho^(q'+1) ++ [hz] ++ hs`，起点终点都在 `hs`。

前提：`BL` 全 `hz`、`|BL| ≥ q'+1`（写新段要的空位，S6 摆带子的义务）。

步数闭式 `2q + 2q' + 14`。 -/
theorem setState_run (q q' : ℕ) (BL : List ΓH) (hl : ∀ b ∈ BL, b = hz)
    (hlen : q' + 1 ≤ BL.length) (cells : List ΓH) :
    (setStateTM q').run (2*q + 2*q' + 14)
      ⟨St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs, cells⟩
    = ⟨St.halt, List.reverse (List.replicate (BL.length + q - q') hz
        ++ List.replicate (q'+1) ho ++ [hz]), hs, cells⟩ := by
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
  -- (8) 回墙
  have h8 : (setStateTM q').run (q' + 3)
      ⟨St.home, hz :: List.replicate (q + n - (q'+1)) hz, ho,
          List.replicate q' ho ++ (hz :: hs :: cells)⟩
      = ⟨St.halt, hz :: (List.replicate (q'+1) ho
          ++ List.replicate (q + n - q') hz), hs, cells⟩ := by
    have hA : List.replicate q' ho ++ (hz :: hs :: cells)
        = (List.replicate q' ho ++ [hz]) ++ hs :: cells := by
      rw [List.append_assoc]
      rfl
    have hLneq : hz :: List.replicate (q + n - (q'+1)) hz = List.replicate (q + n - q') hz := by
      rw [show q + n - q' = (q + n - (q'+1)) + 1 from by omega, List.replicate_succ]
    rw [hLneq,
      show q' + 3 = (List.replicate q' ho ++ [hz]).length + 2 from by
        rw [List.length_append, List.length_replicate, List.length_singleton],
      hA,
      walkHit (setStateTM q') hs St.home St.halt hs Dir.stay
        (ne_accept q' St.home (by intro h; cases h)) (ne_reject q' St.home (by intro h; cases h))
        (fun g hg => dHomeOther q' g hg) (dHomeWall q')
        (List.replicate q' ho ++ [hz]) (by
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h1
          · exact notMem_replicate_of_ne hs_ne_ho q' h1
          · rw [List.mem_singleton] at h1
            exact hz_ne_hs h1.symm)
        ho ho_ne_hs (List.replicate (q + n - q') hz) cells,
      mvStay]
    -- 左带形状整理
    simp [List.reverse_append, List.reverse_replicate, List.replicate_succ,
      List.append_assoc, List.cons_append, List.replicate_add, replicate_cons_append]
  -- 拼步数
  rw [show 2*q + 2*q' + 14
      = 1 + (1 + ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 3))))))) from by omega,
    TM.run_add (M := setStateTM q') 1 (1 + ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 3))))))),
    h1,
    TM.run_add (M := setStateTM q') 1 ((q + 2) + ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 3)))))),
    h2,
    TM.run_add (M := setStateTM q') (q + 2) ((q + 4) + (1 + ((q' + 1) + (1 + (q' + 3))))),
    h3,
    TM.run_add (M := setStateTM q') (q + 4) (1 + ((q' + 1) + (1 + (q' + 3)))),
    h4,
    TM.run_add (M := setStateTM q') 1 ((q' + 1) + (1 + (q' + 3))),
    h5,
    TM.run_add (M := setStateTM q') (q' + 1) (1 + (q' + 3)),
    h6,
    TM.run_add (M := setStateTM q') 1 (q' + 3),
    h7, h8]
  -- 目标左带整理
  congr 1
  rw [List.reverse_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.reverse_replicate, List.reverse_replicate,
    show q + BL.length - q' = BL.length + q - q' from by omega,
    List.replicate_succ, List.cons_append]

end SetStateTM
end PvsNP

#print axioms PvsNP.SetStateTM.notMem_replicate_of_ne
#print axioms PvsNP.SetStateTM.setState_run
