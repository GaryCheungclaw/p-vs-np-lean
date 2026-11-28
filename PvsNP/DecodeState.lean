import PvsNP.SetStateTMR
import PvsNP.ClosedSafe

/-!
# D1a 状态段解码机 `decStTM`

外循环（`roundTM2` 那类）每轮结束要**读回**状态段 `ho^(q+1)`，把控制状态置成 `sel q`
好接下一块。本文件造这台纯读机：右带 `hz :: (ho^(q+1) ++ (b :: rest))`（`b ≠ ho`），
读头起终点都在墙 `hs` 上，**带子一字不动**，只把控制状态从 `s0` 变成 `sel q`。

```
左带 L（任意，原样不动） ‖ hs(读头) ‖ hz ‖ ho^(q+1) ‖ b ++ rest
```

四相：

| 相 | 动作 | 步数 |
|---|---|---|
| `s0` | 写回 `hs`、右移（落到 `hz` 上） | 1 |
| `skip` | 跨过分隔 `hz`、右移（落到首个 `ho` 上） | 1 |
| `cnt c` | 遇 `ho` 数一、右移；遇非 `ho` 停住 → `back c`（此时 `c = q+1`） | `q+2` |
| `back c` | 左行撞 `hs` 停住 → `sel (c−1)`（此时 `c−1 = q`） | `q+4` |

总步数 `2q + 8`。`sel i` 里的数：`cnt` 数出来的是 `q+1`，`back` 撞墙时取 `c − 1 = q`，
所以出口状态是 `sel q` 而**不是** `sel (q+1)`。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace DecodeSt

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SetStateR
open PvsNP.ClosedSafe

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-! ## 1. 字母表不等式 -/

theorem hs_ne_ho' : hs ≠ ho := hs_ne_ho

/-! ## 2. 状态与转移表 -/

/-- 状态：入口 `s0` → 跨分隔 `skip` → 数数 `cnt c` → 回走 `back c` → 出口 `sel i`。
`halt` = accept = reject；`fail` 是形状不对的兜底（正确前提下不可达）。 -/
inductive St : Type where
  | halt
  | s0
  | skip
  | cnt (c : ℕ)
  | back (c : ℕ)
  | sel (i : ℕ)
  | fail
  deriving DecidableEq

/-- 转移表。 -/
def decδ : St → ΓH → St × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .s0, g => (.skip, hs, Dir.right)
  | .skip, g => if g = hz then (.cnt 0, hz, Dir.right) else (.fail, g, Dir.stay)
  | .cnt c, g => if g = ho then (.cnt (c+1), ho, Dir.right) else (.back c, g, Dir.stay)
  | .back c, g => if g = hs then (.sel (c-1), hs, Dir.stay) else (.back c, g, Dir.left)
  | .sel i, g => (.sel i, g, Dir.stay)
  | .fail, g => (.fail, g, Dir.stay)
/-- 状态段解码机。 -/
def decStTM : TM St ΓH where
  start := .s0
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := decδ

/-! ## 3. 转移表引理 -/

theorem dS0 (g : ΓH) : (decStTM).δ St.s0 g = (St.skip, hs, Dir.right) := by
  simp [decStTM, decδ]
theorem dSkipHz : (decStTM).δ St.skip hz = (St.cnt 0, hz, Dir.right) := by
  simp [decStTM, decδ]
theorem dCntHo (c : ℕ) : (decStTM).δ (St.cnt c) ho = (St.cnt (c+1), ho, Dir.right) := by
  simp [decStTM, decδ]
theorem dCntOther (c : ℕ) (g : ΓH) (h : g ≠ ho) :
    (decStTM).δ (St.cnt c) g = (St.back c, g, Dir.stay) := by
  simp [decStTM, decδ, h]

theorem dBackWall (c : ℕ) : (decStTM).δ (St.back c) hs = (St.sel (c-1), hs, Dir.stay) := by
  simp [decStTM, decδ]

theorem dBackOther (c : ℕ) (g : ΓH) (h : g ≠ hs) :
    (decStTM).δ (St.back c) g = (St.back c, g, Dir.left) := by
  simp [decStTM, decδ, h]

/-- 除 `halt` 外都不是接受/拒绝态。 -/
theorem ne_accept {s : St} (h : s ≠ St.halt) : s ≠ (decStTM).accept := by
  rw [show (decStTM).accept = St.halt from rfl]; exact h
theorem ne_reject {s : St} (h : s ≠ St.halt) : s ≠ (decStTM).reject := by
  rw [show (decStTM).reject = St.halt from rfl]; exact h

/-! ## 4. 数数相：右行数 `ho`，遇非 `ho` 停住 -/

/-- **数数相**：读头在首个 `ho` 上，右带还剩 `m` 个 `ho` 再接 `b :: t`（`b ≠ ho`），
即本段一共 `m + 1` 个 `ho`。`m + 2` 步后读头停在 `b` 上，状态 `back (c + m + 1)`
——数出来的正是段长 `m + 1 = q+1`。带子原样（`ho^(m+1)` 全留在左边）。 -/
theorem cntWalk : ∀ (m : ℕ),
    ∀ (c : ℕ) (L t : List ΓH) (b : ΓH), b ≠ ho →
      (decStTM).run (m + 2) ⟨St.cnt c, L, ho, List.replicate m ho ++ (b :: t)⟩
        = ⟨St.back (c + m + 1), List.replicate (m + 1) ho ++ L, b, t⟩
  | 0, c, L, t, b, hb => by
    show (decStTM).run 2 ⟨St.cnt c, L, ho, b :: t⟩ = ⟨St.back (c+1), ho :: L, b, t⟩
    rw [TM.run_add (M := decStTM) 1 1,
      stepOf decStTM (St.cnt c) (St.cnt (c+1)) ho ho Dir.right
        (ne_accept (by intro h; cases h)) (ne_reject (by intro h; cases h))
        (dCntHo c) L (b :: t), mvRight,
      stepOf decStTM (St.cnt (c+1)) (St.back (c+1)) b b Dir.stay
        (ne_accept (by intro h; cases h)) (ne_reject (by intro h; cases h))
        (dCntOther (c+1) b hb) (ho :: L) t, mvStay]
  | m + 1, c, L, t, b, hb => by
    have hrec := cntWalk m (c+1) (ho :: L) t b hb
    rw [show m + 1 + 2 = 1 + (m + 2) from by omega,
      TM.run_add (M := decStTM) 1 (m + 2),
      show List.replicate (m + 1) ho ++ (b :: t)
          = ho :: (List.replicate m ho ++ (b :: t)) from by
        rw [List.replicate_succ, List.cons_append],
      stepOf decStTM (St.cnt c) (St.cnt (c+1)) ho ho Dir.right
        (ne_accept (by intro h; cases h)) (ne_reject (by intro h; cases h))
        (dCntHo c) L (ho :: (List.replicate m ho ++ (b :: t))), mvRight,
      hrec,
      rep_cons_append (m + 1) ho L]
    rw [show c + 1 + m + 1 = c + (m + 1) + 1 from by omega]

/-! ## 5. 安全：数完/回走期间状态只在 `cnt` / `back` / `sel` 里 -/

/-- 安全谓词：`cnt` / `back` / `sel` 三族之外一律不算。 -/
def GoodP : St → Prop
  | .cnt _ => True
  | .back _ => True
  | .sel _ => True
  | _ => False
theorem GoodP_ne {s : St} (h : GoodP s) : s ≠ St.halt ∧ s ≠ St.fail := by
  cases s <;> simp_all [GoodP]
/-- `GoodP` 对 `δ` 封闭。 -/
theorem GoodP_closed (s : St) (g : ΓH) (h : GoodP s) : GoodP ((decStTM).δ s g).1 := by
  cases s with
  | cnt c =>
    by_cases hg : g = ho
    · simp [decStTM, decδ, hg, GoodP]
    · simp [decStTM, decδ, hg, GoodP]
  | back c =>
    by_cases hg : g = hs
    · simp [decStTM, decδ, hg, GoodP]
    · simp [decStTM, decδ, hg, GoodP]
  | sel i => simp [decStTM, decδ, GoodP]
  | halt => simp [GoodP] at h
  | s0 => simp [GoodP] at h
  | skip => simp [GoodP] at h
  | fail => simp [GoodP] at h

/-! ## 6. 主规格 -/

/-- **状态段解码**：读头在墙 `hs` 上、右带 `hz :: (ho^(q+1) ++ (b :: rest))`（`b ≠ ho`）。
`2q + 8` 步后状态变 `sel q`，**带子一字不动**、读头仍在 `hs`，左带 `L` 原样。 -/
theorem decSt_run (q : ℕ) (L : List ΓH) (b : ΓH) (hb : b ≠ ho) (hbs : b ≠ hs) (t : List ΓH) :
    (decStTM).run (2*q + 8)
      ⟨St.s0, L, hs, hz :: (List.replicate (q + 1) ho ++ (b :: t))⟩
    = ⟨St.sel q, L, hs, hz :: (List.replicate (q + 1) ho ++ (b :: t))⟩ := by
  -- 四段的闭式
  have h1 : (decStTM).run 1
      ⟨St.s0, L, hs, hz :: (List.replicate (q + 1) ho ++ (b :: t))⟩
      = ⟨St.skip, hs :: L, hz, List.replicate (q + 1) ho ++ (b :: t)⟩ := by
    rw [stepOf decStTM St.s0 St.skip hs hs Dir.right
        (ne_accept (by intro h; cases h)) (ne_reject (by intro h; cases h))
        (dS0 hs) L (hz :: (List.replicate (q + 1) ho ++ (b :: t))), mvRight]
  have h2 : (decStTM).run 1
      ⟨St.skip, hs :: L, hz, List.replicate (q + 1) ho ++ (b :: t)⟩
      = ⟨St.cnt 0, hz :: hs :: L, ho, List.replicate q ho ++ (b :: t)⟩ := by
    rw [show List.replicate (q + 1) ho ++ (b :: t)
          = ho :: (List.replicate q ho ++ (b :: t)) from by
        rw [List.replicate_succ, List.cons_append],
      stepOf decStTM St.skip (St.cnt 0) hz hz Dir.right
        (ne_accept (by intro h; cases h)) (ne_reject (by intro h; cases h))
        (dSkipHz) (hs :: L) (ho :: (List.replicate q ho ++ (b :: t))), mvRight]
  have h3 : (decStTM).run (q + 2)
      ⟨St.cnt 0, hz :: hs :: L, ho, List.replicate q ho ++ (b :: t)⟩
      = ⟨St.back (0 + q + 1), List.replicate (q + 1) ho ++ (hz :: hs :: L), b, t⟩ := by
    exact cntWalk q 0 (hz :: hs :: L) t b hb
  have hA : hs ∉ (List.replicate (q + 1) ho ++ [hz]) := by
    intro hmem
    rcases List.mem_append.mp hmem with h1' | h1'
    · exact SetStateTM.notMem_replicate_of_ne hs_ne_ho' (q + 1) h1'
    · rw [List.mem_singleton] at h1'
      exact hs_ne_hz h1'
  have hLsplit : List.replicate (q + 1) ho ++ (hz :: hs :: L)
      = (List.replicate (q + 1) ho ++ [hz]) ++ (hs :: L) := by
    rw [List.append_assoc]
    rfl
  have h4 : (decStTM).run (q + 4)
      ⟨St.back (0 + q + 1), (List.replicate (q + 1) ho ++ [hz]) ++ (hs :: L), b, t⟩
      = ⟨St.sel ((0 + q + 1) - 1), L, hs,
          (List.replicate (q + 1) ho ++ [hz]).reverse ++ (b :: t)⟩ := by
    have hlen : (List.replicate (q + 1) ho ++ [hz]).length + 2 = q + 4 := by simp
    rw [← hlen,
      walkHomeLDir decStTM hs (St.back (0 + q + 1)) (St.sel ((0 + q + 1) - 1)) hs Dir.stay
        (ne_accept (by intro h; cases h)) (ne_reject (by intro h; cases h))
        (fun g hg => dBackOther (0 + q + 1) g hg) (dBackWall (0 + q + 1))
        (List.replicate (q + 1) ho ++ [hz]) hA b hbs L t,
      mvStay]
  -- 拼起来
  rw [show 2*q + 8 = 1 + (1 + ((q + 2) + (q + 4))) from by omega,
    TM.run_add (M := decStTM) 1 (1 + ((q + 2) + (q + 4))),
    h1,
    TM.run_add (M := decStTM) 1 ((q + 2) + (q + 4)),
    h2,
    TM.run_add (M := decStTM) (q + 2) (q + 4),
    h3, hLsplit, h4]
  -- 收尾：`sel ((0+(q+1))−1) = sel q`，右带复原
  have hsub : (0 + q + 1) - 1 = q := by omega
  have hrev : (List.replicate (q + 1) ho ++ [hz]).reverse ++ (b :: t)
      = hz :: (List.replicate (q + 1) ho ++ (b :: t)) := by
    rw [List.reverse_append, List.reverse_replicate, List.reverse_singleton,
      List.singleton_append, List.cons_append]
  rw [hsub, hrev]

/-- `BL = hz^n`（`n ≥ 1`）时的实用版：`Q` 段后接 `n` 个空白 + `rest`。 -/
theorem decSt_run_bl (q n : ℕ) (hn : 1 ≤ n) (L : List ΓH) (rest : List ΓH) :
    (decStTM).run (2*q + 8)
      ⟨St.s0, L, hs, hz :: (List.replicate (q + 1) ho
        ++ (List.replicate n hz ++ rest))⟩
    = ⟨St.sel q, L, hs, hz :: (List.replicate (q + 1) ho
        ++ (List.replicate n hz ++ rest))⟩ := by
  have hbl : List.replicate n hz ++ rest = hz :: (List.replicate (n - 1) hz ++ rest) := by
    conv_lhs => rw [show n = (n - 1) + 1 from by omega, List.replicate_succ]
    rw [List.cons_append]
  rw [hbl, decSt_run q L hz hz_ne_ho hz_ne_hs (List.replicate (n - 1) hz ++ rest), ← hbl]

/-! ## 7. 安全：`2q + 8` 步内既不停机也不进 `fail` -/

theorem decSt_safe (q : ℕ) (L : List ΓH) (b : ΓH) (hb : b ≠ ho) (hbs : b ≠ hs)
    (t : List ΓH) :
    ∀ j < 2*q + 8,
      ((decStTM).run j ⟨St.s0, L, hs, hz :: (List.replicate (q + 1) ho ++ (b :: t))⟩).state
        ≠ St.halt
      ∧ ((decStTM).run j ⟨St.s0, L, hs, hz :: (List.replicate (q + 1) ho ++ (b :: t))⟩).state
        ≠ St.fail := by
  intro j hj
  cases j with
  | zero => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | succ j1 =>
    cases j1 with
    | zero =>
      -- 第 1 步：状态 `skip`
      have h1 : (decStTM).run 1
          ⟨St.s0, L, hs, hz :: (List.replicate (q + 1) ho ++ (b :: t))⟩
          = ⟨St.skip, hs :: L, hz, List.replicate (q + 1) ho ++ (b :: t)⟩ := by
        rw [stepOf decStTM St.s0 St.skip hs hs Dir.right
            (ne_accept (by intro h; cases h)) (ne_reject (by intro h; cases h))
            (dS0 hs) L (hz :: (List.replicate (q + 1) ho ++ (b :: t))), mvRight]
      rw [h1]
      exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    | succ k =>
      -- 第 2 步之后：状态永远在 `cnt` / `back` / `sel` 里（闭集归纳）
      have h2 : (decStTM).run 2
          ⟨St.s0, L, hs, hz :: (List.replicate (q + 1) ho ++ (b :: t))⟩
          = ⟨St.cnt 0, hz :: hs :: L, ho, List.replicate q ho ++ (b :: t)⟩ := by
        rw [show 2 = 1 + 1 from rfl, TM.run_add (M := decStTM) 1 1,
          stepOf decStTM St.s0 St.skip hs hs Dir.right
            (ne_accept (by intro h; cases h)) (ne_reject (by intro h; cases h))
            (dS0 hs) L (hz :: (List.replicate (q + 1) ho ++ (b :: t))), mvRight,
          show List.replicate (q + 1) ho ++ (b :: t)
              = ho :: (List.replicate q ho ++ (b :: t)) from by
            rw [List.replicate_succ, List.cons_append],
          stepOf decStTM St.skip (St.cnt 0) hz hz Dir.right
            (ne_accept (by intro h; cases h)) (ne_reject (by intro h; cases h))
            (dSkipHz) (hs :: L) (ho :: (List.replicate q ho ++ (b :: t))), mvRight]
      rw [show k + 1 + 1 = 2 + k from by omega, TM.run_add (M := decStTM) 2 k, h2]
      have hgood : GoodP ((decStTM).run k
          ⟨St.cnt 0, hz :: hs :: L, ho, List.replicate q ho ++ (b :: t)⟩).state :=
        closed_invariant decStTM GoodP GoodP_closed
          (fun s h => (GoodP_ne h).1) (fun s h => (GoodP_ne h).1) k _ (by simp [GoodP])
      exact ⟨(GoodP_ne hgood).1, (GoodP_ne hgood).2⟩

/-! ## 8. 端到端实测（`decide`）：`q = 0 / 1 / 3` → `sel 0 / 1 / 3`，带子全原样 -/

example : (decStTM).run 8 ⟨St.s0, [], hs, [hz, ho, hz]⟩
    = ⟨St.sel 0, [], hs, [hz, ho, hz]⟩ := by decide
example : (decStTM).run 10 ⟨St.s0, [ho], hs, [hz, ho, ho, hz]⟩
    = ⟨St.sel 1, [ho], hs, [hz, ho, ho, hz]⟩ := by decide
example : (decStTM).run 14 ⟨St.s0, [], hs, [hz, ho, ho, ho, ho, hz]⟩
    = ⟨St.sel 3, [], hs, [hz, ho, ho, ho, ho, hz]⟩ := by decide

end DecodeSt
end PvsNP

#print axioms PvsNP.DecodeSt.cntWalk
#print axioms PvsNP.DecodeSt.decSt_run
#print axioms PvsNP.DecodeSt.decSt_run_bl
#print axioms PvsNP.DecodeSt.decSt_safe
