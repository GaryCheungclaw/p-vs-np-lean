import PvsNP.DecodeSym

/-!
# D1b2 头格符号解码机（定宽版）`decSymWTM`

和 D1b 的 `decSymTM` 语义相同——读出当前头格的值 `v`、带子一字不动、读头回墙——
但表格格子的编码换成 `ApplyTM` 的**定宽**格式（`roundTM2` 的唯一口径）：

```
格 (v)   = hz  :: ho^(v+1) ++ hz^(W−v−2)
头格 (v) = hhd :: ho^(v+1) ++ hz^(W−v−2)      -- hhd = 6 在格首
```

所以标记在头格的**开头**，扫描方向与 D1b 相反：D1b 撞 `hx`（格尾）后左数 `ho`，
这里撞 `hhd`（格首）后**右数** `ho`（正是 `cbody` 的 `ho` 游程），走到填充 `hz` 收。

四段：

| 相 | 动作 | 步数 |
|---|---|---|
| `s0 → go2` | 写回 `hs`、右移（落到 `hz`） | 1 |
| `go2` | 右行撞 `hhd`（`hs`/`hz`/`ho` 全路过），写 `hhd` 右移进格体 | `\|A''\| + 2` |
| `cnt c` | 右行数 `ho`，撞非 `ho` 停 → `back (c−1)` | `v + 2` |
| `back i` | 左行撞分隔墙 `hs`（停在它上面） | `\|A\| + 1` |
| `goW i` | 跨过分隔墙，再左行撞墙 `hs` 停 | `\|segA\| + 2` |

总步数 `2(n'+q+2) + 2|B| + 2v + 10`。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace DecodeSymW

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.ClosedSafe

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-! ## 1. 字母表不等式 -/

theorem hz_ne_hhd' : hz ≠ hhd := hhd_ne_hz.symm
theorem hm_ne_ho' : hm ≠ ho := ho_ne_hm.symm
theorem hm_ne_hs' : hm ≠ hs := hs_ne_hm.symm
theorem hm_ne_hhd' : hm ≠ hhd := by decide
theorem hhd_ne_hm' : hhd ≠ hm := hm_ne_hhd'.symm

/-! ## 2. 状态与转移表 -/

/-- `s0`（入口）→ `go2`（右行撞 `hhd`）→ `cnt c`（右数 `ho`）→ `back i`（左行撞分隔墙）
→ `goW i`（跨分隔墙回墙）→ `symsel v`。`halt` = accept = reject。 -/
inductive StW : Type where
  | halt
  | s0
  | go2
  | cnt (c : ℕ)
  | back (i : ℕ)
  | goW (i : ℕ)
  | symsel (v : ℕ)
  | fail
  deriving DecidableEq

/-- 转移表。`cnt` 数出 `v+1` 个 `ho`，出口取 `c−1 = v`。 -/
def dwδ : StW → ΓH → StW × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .s0, g => (.go2, hs, Dir.right)
  | .go2, g => if g = hhd then (.cnt 0, hhd, Dir.right) else (.go2, g, Dir.right)
  | .cnt c, g => if g = ho then (.cnt (c+1), ho, Dir.right) else (.back (c-1), g, Dir.stay)
  | .back i, g => if g = hs then (.goW i, hs, Dir.left) else (.back i, g, Dir.left)
  | .goW i, g => if g = hs then (.symsel i, hs, Dir.stay) else (.goW i, g, Dir.left)
  | .symsel v, g => (.symsel v, g, Dir.stay)
  | .fail, g => (.fail, g, Dir.stay)

/-- 定宽头格符号解码机。 -/
def decSymWTM (W : ℕ) : TM StW ΓH where
  start := .s0
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := dwδ

/-! ## 3. 转移表引理 -/

theorem dS0 (W : ℕ) (g : ΓH) : (decSymWTM W).δ StW.s0 g = (StW.go2, hs, Dir.right) := by
  simp [decSymWTM, dwδ]

theorem dGo2Hit (W : ℕ) : (decSymWTM W).δ StW.go2 hhd = (StW.cnt 0, hhd, Dir.right) := by
  simp [decSymWTM, dwδ]

theorem dGo2Other (W : ℕ) (g : ΓH) (h : g ≠ hhd) :
    (decSymWTM W).δ StW.go2 g = (StW.go2, g, Dir.right) := by
  simp [decSymWTM, dwδ, h]

theorem dCntHo (W : ℕ) (c : ℕ) :
    (decSymWTM W).δ (StW.cnt c) ho = (StW.cnt (c+1), ho, Dir.right) := by
  simp [decSymWTM, dwδ]

theorem dCntOther (W : ℕ) (c : ℕ) (g : ΓH) (h : g ≠ ho) :
    (decSymWTM W).δ (StW.cnt c) g = (StW.back (c-1), g, Dir.stay) := by
  simp [decSymWTM, dwδ, h]

theorem dBackHs (W : ℕ) (i : ℕ) : (decSymWTM W).δ (StW.back i) hs = (StW.goW i, hs, Dir.left) := by
  simp [decSymWTM, dwδ]

theorem dBackOther (W : ℕ) (i : ℕ) (g : ΓH) (h : g ≠ hs) :
    (decSymWTM W).δ (StW.back i) g = (StW.back i, g, Dir.left) := by
  simp [decSymWTM, dwδ, h]

theorem dGoWHs (W : ℕ) (i : ℕ) : (decSymWTM W).δ (StW.goW i) hs = (StW.symsel i, hs, Dir.stay) := by
  simp [decSymWTM, dwδ]

theorem dGoWOther (W : ℕ) (i : ℕ) (g : ΓH) (h : g ≠ hs) :
    (decSymWTM W).δ (StW.goW i) g = (StW.goW i, g, Dir.left) := by
  simp [decSymWTM, dwδ, h]

theorem ne_accept (W : ℕ) {s : StW} (h : s ≠ StW.halt) : s ≠ (decSymWTM W).accept := h
theorem ne_reject (W : ℕ) {s : StW} (h : s ≠ StW.halt) : s ≠ (decSymWTM W).reject := h

/-! ## 4. 第 1+2 段：从墙右行撞 `hhd`，写回并右移进格体 -/

/-- **扫到头标**：`s0` 一步写回 `hs` 落到 `hz`，随后 `go2` 右行（`hs` 只是路过），
读 `hhd` 时右移一步站到格体第一个 `ho` 上。`|A''| + 3` 步。 -/
theorem scanHhd (W : ℕ) (L : List ΓH) (A'' : List ΓH) (t0 : ΓH) (t1 : List ΓH)
    (hA : hhd ∉ A'') :
    (decSymWTM W).run (A''.length + 3)
      ⟨StW.s0, L, hs, hz :: (A'' ++ (hhd :: (t0 :: t1)))⟩
    = ⟨StW.cnt 0, hhd :: (A''.reverse ++ (hz :: hs :: L)), t0, t1⟩ := by
  have h1 : (decSymWTM W).run 1
      ⟨StW.s0, L, hs, hz :: (A'' ++ (hhd :: (t0 :: t1)))⟩
      = ⟨StW.go2, hs :: L, hz, A'' ++ (hhd :: (t0 :: t1))⟩ := by
    rw [stepOf (decSymWTM W) StW.s0 StW.go2 hs hs Dir.right
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dS0 W hs) L (hz :: (A'' ++ (hhd :: (t0 :: t1)))), mvRight]
  rw [show A''.length + 3 = 1 + (A''.length + 2) from by omega,
    TM.run_add (M := decSymWTM W) 1 (A''.length + 2), h1,
    walkHit (decSymWTM W) hhd StW.go2 (StW.cnt 0) hhd Dir.right
      (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
      (fun g hg => dGo2Other W g hg) (dGo2Hit W) A'' hA hz hz_ne_hhd' (hs :: L)
      (t0 :: t1),
    mvRight]

/-! ## 5. 第 3 段：右行数 `ho` -/

/-- **数数相**：读头在 `ho` 上、右带 `ho^m ++ (b :: u)`（`b ≠ ho`）。
`m + 2` 步后读头停在 `b` 上、状态 `back (c + m)`——数出 `m+1` 个 `ho`，出口取 `c+m`。 -/
theorem cntR (W : ℕ) (c₀ : ℕ) : ∀ (m : ℕ) (Lw : List ΓH) (b : ΓH) (u : List ΓH), b ≠ ho →
    (decSymWTM W).run (m + 2) ⟨StW.cnt c₀, Lw, ho, List.replicate m ho ++ (b :: u)⟩
    = ⟨StW.back (c₀ + m), List.replicate (m+1) ho ++ Lw, b, u⟩
  | 0, Lw, b, u, hb => by
    show (decSymWTM W).run 2 ⟨StW.cnt c₀, Lw, ho, b :: u⟩
      = ⟨StW.back c₀, ho :: Lw, b, u⟩
    rw [show 2 = 1 + 1 from rfl, TM.run_add (M := decSymWTM W) 1 1,
      stepOf (decSymWTM W) (StW.cnt c₀) (StW.cnt (c₀+1)) ho ho Dir.right
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dCntHo W c₀) Lw (b :: u), mvRight,
      stepOf (decSymWTM W) (StW.cnt (c₀+1)) (StW.back ((c₀+1)-1)) b b Dir.stay
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dCntOther W (c₀+1) b hb) (ho :: Lw) u, mvStay,
      show (c₀+1)-1 = c₀ from by omega]
  | m+1, Lw, b, u, hb => by
    have hrec := cntR W (c₀+1) m (ho :: Lw) b u hb
    rw [show m + 1 + 2 = 1 + (m + 2) from by omega,
      TM.run_add (M := decSymWTM W) 1 (m + 2),
      show List.replicate (m + 1) ho ++ (b :: u) = ho :: (List.replicate m ho ++ (b :: u))
        from rep_succ_append m ho (b :: u),
      stepOf (decSymWTM W) (StW.cnt c₀) (StW.cnt (c₀+1)) ho ho Dir.right
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dCntHo W c₀) Lw (ho :: (List.replicate m ho ++ (b :: u))), mvRight,
      hrec, rep_cons_append (m + 1) ho Lw]
    rw [show c₀ + 1 + m = c₀ + (m + 1) from by omega]

/-! ## 6. 第 4a 段：左行撞分隔墙 -/

/-- **左行到分隔墙**：读头在 `x` 上、左带 `A ++ (hs :: C)`（`hs ∉ A`、`x ≠ hs`）。
`|A| + 1` 步后读头停在分隔墙 `hs` 上（状态 `back i` 不变），左带 `C`。 -/
theorem backToSep : ∀ (A : List ΓH) (W : ℕ) (i : ℕ),
    ∀ (x : ΓH) (C t : List ΓH), hs ∉ A → x ≠ hs →
      (decSymWTM W).run (A.length + 1) ⟨StW.back i, A ++ (hs :: C), x, t⟩
      = ⟨StW.back i, C, hs, A.reverse ++ (x :: t)⟩
  | [], W, i, x, C, t, _, hx => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0:ℕ) + 1 = 1 from rfl,
      stepOf (decSymWTM W) (StW.back i) (StW.back i) x x Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dBackOther W i x hx) (hs :: C) t, mvLeft]
  | a :: A', W, i, x, C, t, hA, hx => by
    have ha : a ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    rw [show (a :: A').length + 1 = 1 + (A'.length + 1) from by
        simp only [List.length_cons]; omega,
      TM.run_add (M := decSymWTM W) 1 (A'.length + 1),
      show (a :: A') ++ (hs :: C) = a :: (A' ++ (hs :: C)) from List.cons_append,
      stepOf (decSymWTM W) (StW.back i) (StW.back i) x x Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dBackOther W i x hx) (a :: (A' ++ (hs :: C))) t, mvLeft,
      backToSep A' W i a C (x :: t) hA' ha,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 7. 第 4b 段：从分隔墙左行撞墙 -/

/-- **回墙**：读头在分隔墙 `hs` 上、左带 `S^rev ++ (hs :: L)`（`hs ∉ S`）。
`|S| + 2` 步后读头停在墙 `hs` 上、状态 `symsel i`。 -/
theorem hsToWall (S : List ΓH) (W : ℕ) (i : ℕ) (L t : List ΓH) (hS : hs ∉ S) :
    (decSymWTM W).run (S.length + 2) ⟨StW.back i, S.reverse ++ (hs :: L), hs, t⟩
      = ⟨StW.symsel i, L, hs, S ++ (hs :: t)⟩ := by
  rcases List.eq_nil_or_concat' S with rfl | ⟨S', y, rfl⟩
  · rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, TM.run_add (M := decSymWTM W) 1 1,
      show ([] : List ΓH).reverse ++ (hs :: L) = hs :: L from by simp,
      stepOf (decSymWTM W) (StW.back i) (StW.goW i) hs hs Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dBackHs W i) (hs :: L) t, mvLeft,
      stepOf (decSymWTM W) (StW.goW i) (StW.symsel i) hs hs Dir.stay
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dGoWHs W i) L (hs :: t), mvStay,
      List.nil_append]
  · have hS' : hs ∉ S' := fun h => hS (by simp [h])
    have hy : y ≠ hs := fun h => hS (by simp [h])
    rw [show (S' ++ [y]).length + 2 = 1 + (S'.reverse.length + 2) from by
        simp only [List.length_append, List.length_singleton, List.length_reverse]; omega,
      TM.run_add (M := decSymWTM W) 1 (S'.reverse.length + 2),
      show (S' ++ [y]).reverse ++ (hs :: L) = y :: (S'.reverse ++ (hs :: L)) from by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons_append],
      stepOf (decSymWTM W) (StW.back i) (StW.goW i) hs hs Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dBackHs W i) (y :: (S'.reverse ++ (hs :: L))) t, mvLeft,
      walkHomeL (decSymWTM W) hs (StW.goW i) (StW.symsel i)
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (fun g hg => dGoWOther W i g hg) (dGoWHs W i) S'.reverse
        (fun h => hS' (List.mem_reverse.mp h)) y hy L (hs :: t)]
    simp only [List.reverse_reverse, List.append_assoc, List.cons_append, List.nil_append]

/-! ## 8. 主规格（物理形） -/

/-- **主规格（物理形）**：带子 `segA q n' ‖ hs ‖ B ‖ hhd ‖ ho^(v+1) ‖ b ‖ u`，
`hhd ∉ B`、`hs ∉ B`、`b ≠ ho`、`b ≠ hs`。`2(n'+q+2) + 2|B| + 2v + 10` 步后状态 `symsel v`、
带子一字不动、读头回墙。 -/
theorem decSymW_core (W q n' v : ℕ) (L : List ΓH) (B : List ΓH) (b : ΓH) (u : List ΓH)
    (hBx : hhd ∉ B) (hBs : hs ∉ B) (hbho : b ≠ ho) (hbhs : b ≠ hs) :
    (decSymWTM W).run (2*(n'+q+2) + 2*B.length + 2*v + 10)
      ⟨StW.s0, L, hs, segA q n'
          ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩
    = ⟨StW.symsel v, L, hs, segA q n'
          ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩ := by
  have hrep : List.replicate (v+1) ho ++ (b :: u)
      = ho :: (List.replicate v ho ++ (b :: u)) := rep_succ_append v ho (b :: u)
  set A'' : List ΓH := (List.replicate (q+1) ho ++ List.replicate n' hz) ++ [hs] ++ B
    with hA''
  have hxne : hhd ∉ A'' := by
    intro h
    rw [hA''] at h
    rcases List.mem_append.mp h with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · exact hhd_ne_ho (List.eq_of_mem_replicate h3)
        · exact hhd_ne_hz (List.eq_of_mem_replicate h3)
      · exact hhd_ne_hs (List.mem_singleton.mp h2)
    · exact hBx h1
  have htape : hz :: (A'' ++ (hhd :: (ho :: (List.replicate v ho ++ (b :: u)))))
      = segA q n'
          ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u))))) := by
    rw [← hrep, hA'']
    simp only [segA, List.cons_append, List.append_assoc, List.nil_append,
      List.singleton_append]
  have h1 := scanHhd W L A'' ho (List.replicate v ho ++ (b :: u)) hxne
  rw [htape] at h1
  -- 数数
  have hArev : A''.reverse = B.reverse
      ++ ([hs] ++ ((List.replicate n' hz).reverse ++ (List.replicate (q+1) ho).reverse)) := by
    rw [hA'']
    simp only [List.reverse_append, List.reverse_replicate, List.reverse_singleton,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp
  set Lw : List ΓH := hhd :: (A''.reverse ++ (hz :: hs :: L)) with hLw
  have h2 := cntR W 0 v Lw b u hbho
  rw [Nat.zero_add] at h2
  -- 左带拆成 `Ablk ++ (hs :: C)`
  set Ablk : List ΓH := List.replicate (v+1) ho ++ (hhd :: B.reverse) with hAblk
  set C : List ΓH := (List.replicate n' hz).reverse
    ++ ((List.replicate (q+1) ho).reverse ++ (hz :: hs :: L)) with hC
  have hsplit : List.replicate (v+1) ho ++ Lw = Ablk ++ (hs :: C) := by
    rw [hLw, hAblk, hC, hArev]
    simp only [List.cons_append, List.singleton_append, List.append_assoc, List.nil_append]
  have hAblk_hs : hs ∉ Ablk := by
    rw [hAblk]
    intro h
    rcases List.mem_append.mp h with h1 | h1
    · exact hs_ne_ho (List.eq_of_mem_replicate h1)
    · rcases List.mem_cons.mp h1 with h1 | h1
      · exact hs_ne_hhd h1
      · exact hBs (List.mem_reverse.mp h1)
  have h3 := backToSep Ablk W v b C u hAblk_hs hbhs
  have hCeq : C = (segA q n').reverse ++ (hs :: L) := by
    rw [hC, show segA q n' = hz :: ((List.replicate (q+1) ho) ++ List.replicate n' hz) from rfl]
    simp only [List.reverse_cons, List.reverse_append, List.append_assoc,
      List.singleton_append, List.nil_append]
  have hAbrev : Ablk.reverse ++ (b :: u)
      = B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u))) := by
    rw [hAblk, List.reverse_append, List.reverse_cons, List.reverse_reverse,
      List.reverse_replicate]
    simp only [List.cons_append, List.singleton_append, List.append_assoc, List.nil_append]
  have h4 := hsToWall (segA q n') W v L
    (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))) (segA_notMem_hs q n')
  have hM : 2*(n'+q+2) + 2*B.length + 2*v + 10
      = (A''.length + 3) + ((v + 2) + ((Ablk.length + 1) + ((segA q n').length + 2))) := by
    rw [hA'', hAblk]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      List.length_replicate, List.length_reverse, segA_length]
    omega
  rw [hM, TM.run_add, h1, TM.run_add, h2, hsplit, TM.run_add, h3, hCeq, hAbrev, h4]

/-! ## 9. 交接卡形状：`cellsOf W vsL ++ headcell W v ++ …` -/

/-- 定宽格的填充段 `hz^(W−v−2) ++ tail` 能拆出一个非 `ho`、非 `hs` 的首符号。 -/
theorem pad_decomp (W v : ℕ) (hW : v + 2 ≤ W) (vsR : List ℕ) (rest : List ΓH) :
    ∃ b u, List.replicate (W - (v+2)) hz ++ (cellsOf W vsR ++ hm :: rest) = b :: u
      ∧ b ≠ ho ∧ b ≠ hs := by
  rcases Nat.eq_zero_or_pos (W - (v+2)) with h0 | hpos
  · rw [h0]; simp only [List.replicate_zero, List.nil_append]
    rcases vsR with _ | ⟨u0, us⟩
    · exact ⟨hm, rest, rfl, hm_ne_ho', hm_ne_hs'⟩
    · exact ⟨hz, cbody W u0 ++ (cellsOf W us ++ hm :: rest), by
        simp [cellsOf, cell], hz_ne_ho, hs_ne_hz.symm⟩
  · obtain ⟨k, hk⟩ : ∃ k, W - (v+2) = k + 1 := ⟨W - (v+2) - 1, by omega⟩
    refine ⟨hz, List.replicate k hz ++ (cellsOf W vsR ++ hm :: rest), ?_, hz_ne_ho,
      hs_ne_hz.symm⟩
    rw [hk, List.replicate_succ]
    rfl

/-- **主规格（交接卡形状）**：`2(n'+q+2) + 2|cellsOf W vsL| + 2v + 10` 步后读到 `v`、
带子原样、读头回墙。 -/
theorem decSymW_run (W q n' v : ℕ) (L : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH)
    (hW : v + 2 ≤ W) :
    (decSymWTM W).run (2*(n'+q+2) + 2*(cellsOf W vsL).length + 2*v + 10)
      ⟨StW.s0, L, hs, segA q n' ++ (hs :: (cellsOf W vsL
          ++ (headcell W v ++ (cellsOf W vsR ++ (hm :: rest)))))⟩
    = ⟨StW.symsel v, L, hs, segA q n' ++ (hs :: (cellsOf W vsL
          ++ (headcell W v ++ (cellsOf W vsR ++ (hm :: rest)))))⟩ := by
  obtain ⟨b, u, heq, hbho, hbhs⟩ := pad_decomp W v hW vsR rest
  have hcell : headcell W v ++ (cellsOf W vsR ++ hm :: rest)
      = hhd :: (List.replicate (v+1) ho ++ (b :: u)) := by
    simp only [headcell, cbody, List.cons_append, List.append_assoc]
    rw [heq]
  have hcore := decSymW_core W q n' v L (cellsOf W vsL) b u
    (hhd_notMem_cellsOf W vsL) (hs_notMem_cellsOf W vsL) hbho hbhs
  rw [hcell]
  exact hcore

/-! ## 10. 安全 -/

/-- 安全谓词：`go2` / `cnt` / `back` / `goW` / `symsel` 之外一律不算。 -/
def GoodP : StW → Prop
  | .go2 => True
  | .cnt _ => True
  | .back _ => True
  | .goW _ => True
  | .symsel _ => True
  | _ => False

theorem GoodP_ne {s : StW} (h : GoodP s) : s ≠ StW.halt ∧ s ≠ StW.fail := by
  cases s <;> simp_all [GoodP]

theorem GoodP_closed (W : ℕ) (s : StW) (g : ΓH) (h : GoodP s) :
    GoodP ((decSymWTM W).δ s g).1 := by
  cases s with
  | go2 =>
    by_cases hg : g = hhd
    · simp [decSymWTM, dwδ, hg, GoodP]
    · simp [decSymWTM, dwδ, hg, GoodP]
  | cnt c =>
    by_cases hg : g = ho
    · simp [decSymWTM, dwδ, hg, GoodP]
    · simp [decSymWTM, dwδ, hg, GoodP]
  | back i =>
    by_cases hg : g = hs
    · simp [decSymWTM, dwδ, hg, GoodP]
    · simp [decSymWTM, dwδ, hg, GoodP]
  | goW i =>
    by_cases hg : g = hs
    · simp [decSymWTM, dwδ, hg, GoodP]
    · simp [decSymWTM, dwδ, hg, GoodP]
  | symsel v => simp [decSymWTM, dwδ, GoodP]
  | halt => simp [GoodP] at h
  | s0 => simp [GoodP] at h
  | fail => simp [GoodP] at h

theorem decSymW_safe (W q n' v : ℕ) (L : List ΓH) (B : List ΓH) (b : ΓH) (u : List ΓH) :
    ∀ j < 2*(n'+q+2) + 2*B.length + 2*v + 10,
      ((decSymWTM W).run j
        ⟨StW.s0, L, hs, segA q n'
          ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩).state
        ≠ StW.halt
      ∧ ((decSymWTM W).run j
        ⟨StW.s0, L, hs, segA q n'
          ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩).state
        ≠ StW.fail := by
  intro j hj
  have htape : segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))
      = hz :: ((List.replicate (q+1) ho ++ List.replicate n' hz)
          ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))) := rfl
  have h1 : (decSymWTM W).run 1
      ⟨StW.s0, L, hs, segA q n'
        ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩
      = ⟨StW.go2, hs :: L, hz, (List.replicate (q+1) ho ++ List.replicate n' hz)
          ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩ := by
    rw [htape, stepOf (decSymWTM W) StW.s0 StW.go2 hs hs Dir.right
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dS0 W hs) L
        (hz :: ((List.replicate (q+1) ho ++ List.replicate n' hz)
          ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u))))))),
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
        TM.run_add (M := decSymWTM W) 1 (k + 1), h1]
      have hgood : GoodP ((decSymWTM W).run (k + 1) ⟨StW.go2, hs :: L, hz,
          (List.replicate (q+1) ho ++ List.replicate n' hz)
            ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩).state :=
        closed_invariant (decSymWTM W) GoodP (GoodP_closed W)
          (fun s h => (GoodP_ne h).1) (fun s h => (GoodP_ne h).1) (k + 1) _
          (by simp [GoodP])
      exact ⟨(GoodP_ne hgood).1, (GoodP_ne hgood).2⟩

/-! ## 11. 端到端实测（`decide`） -/

-- `W=4, q=0, n'=1, v=0`：头格 `hhd ho hz hz`，无左格。`2·3 + 0 + 0 + 10 = 16`
example : (decSymWTM 4).run 16
      ⟨StW.s0, [], hs, [hz, ho, hz, hs, hhd, ho, hz, hz, hm]⟩
    = ⟨StW.symsel 0, [], hs, [hz, ho, hz, hs, hhd, ho, hz, hz, hm]⟩ := by decide
-- `v=2`：头格 `hhd ho ho ho`（`hz` 填充 0 位），出口 `symsel 2`（不是 3）
example : (decSymWTM 4).run 20
      ⟨StW.s0, [], hs, [hz, ho, hz, hs, hhd, ho, ho, ho, hm]⟩
    = ⟨StW.symsel 2, [], hs, [hz, ho, hz, hs, hhd, ho, ho, ho, hm]⟩ := by decide
-- `vsL = [0]`（一格 `hz ho hz hz`）、`v=0`：`2·3 + 2·4 + 0 + 10 = 24`
example : (decSymWTM 4).run 24
      ⟨StW.s0, [], hs, [hz, ho, hz, hs, hz, ho, hz, hz, hhd, ho, hz, hz, hm]⟩
    = ⟨StW.symsel 0, [], hs, [hz, ho, hz, hs, hz, ho, hz, hz, hhd, ho, hz, hz, hm]⟩ := by decide
-- `vsL = [0]`（一格 `hz ho hz hz`）、`v=1`：`2·3 + 2·4 + 2 + 10 = 26`
example : (decSymWTM 4).run 26
      ⟨StW.s0, [], hs, [hz, ho, hz, hs, hz, ho, hz, hz, hhd, ho, ho, hz, hm]⟩
    = ⟨StW.symsel 1, [], hs, [hz, ho, hz, hs, hz, ho, hz, hz, hhd, ho, ho, hz, hm]⟩ := by decide
-- 左带非空也必须原样：`vsL = [0]`、`v=2`、`L = [ho]`，`2·3 + 8 + 4 + 10 = 28`
example : (decSymWTM 4).run 28
      ⟨StW.s0, [ho], hs, [hz, ho, hz, hs, hz, ho, hz, hz, hhd, ho, ho, ho, hm]⟩
    = ⟨StW.symsel 2, [ho], hs, [hz, ho, hz, hs, hz, ho, hz, hz, hhd, ho, ho, ho, hm]⟩ := by decide

#print axioms PvsNP.DecodeSymW.scanHhd
#print axioms PvsNP.DecodeSymW.cntR
#print axioms PvsNP.DecodeSymW.backToSep
#print axioms PvsNP.DecodeSymW.hsToWall
#print axioms PvsNP.DecodeSymW.decSymW_core
#print axioms PvsNP.DecodeSymW.pad_decomp
#print axioms PvsNP.DecodeSymW.decSymW_run
#print axioms PvsNP.DecodeSymW.decSymW_safe

end DecodeSymW
end PvsNP
