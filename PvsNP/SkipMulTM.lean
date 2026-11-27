import PvsNP.SkipDynTM

/-!
# G5o：乘法计数器跳项机 `skipMulTM`（把 `q*m+g` 并进计数相）

查表要跳过 `idx = q*m+g` 个表项。`ArithTM.mulTM` 在带上算乘法，产物是分块
`(hw^b z)^a`，接不进 `SkipDynTM` 的单块计数器（缺口见 `NOTES_G5N_PROGRESS.md`）。
本文件把乘法**并进计数相**，绕开那台「摊平」适配机：

* 计数器带上写成 `(hw^m z)^q ++ hw^g z`（`m` = 表宽 = 符号数，`q` = 当前状态号，`g` = 当前符号号）；
* 计数相每读一个 `hw`，状态加 **3**（不是加 1），每读一个分隔 `z`，状态不变但同样擦成 `hx`；
* 于是计完数状态正好是 `2*(3*(q*m+g)) + 1`，即「还要跳多少**块**」；
* 表项是三个 `hw^v z` 块，所以跳完 `3*(q*m+g)` 块正好落在目标项第一格，直接交给
  `Read3TM.read3TM`（它把三块 `hw` 改写成 `o`，喂下游复制机）。

计数相两种擦除都写 `hx`，所以擦痕区仍是连成一条的 `hx`，回程 `crossGen` 与 `SkipDynTM`
一模一样，不用改。跳项相多一条「`hw` 是项体，右移不减计数」（`dB_hw`），因为表项是
`hw` 编码；`z` 仍是唯一的减计数符号。

## 几何（物理带子，左→右）

```
L0ᵣ  hctr | hw^m z | hw^m z | ... | hw^g z | 项 0 | 项 1 | ...
                                          ^读头（计数器最后一格，恒为 z）
```

左带（最近优先）= `cntRev q m g ++ hctr :: L0`，其中
`cntRev q m g = hw^g ++ hz :: ((hw^m ++ [hz])^q)`（就是计数器格子的逆序）。

## 步数（精确）

`N = |cntRev q m g| = g + 1 + q*(m+1)` 个计数器格（不含读头那格），

`2N + 3 + skipSteps (tbl.take (3*(q*m+g)))`
= `2*(g+1+q*(m+1)) + 3 + (tbl.take (3*(q*m+g))).sum + 3*(q*m+g)`。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound`（`Classical.choice` 未用）。
-/

set_option autoImplicit false

namespace PvsNP
namespace SkipMul

open PvsNP.HeadTM3
open PvsNP.SkipTM (skipSteps skipSteps_cons segs_take_drop tapeBits_cfH_append)
open PvsNP.SkipDyn (hctr hctr_ne_hw hctr_ne_hz)

set_option maxHeartbeats 1000000

/-! ## 1. `hw` 格计数与块编码 -/

/-- 带子里 `hw` 格的个数。 -/
def nH (l : List ΓH) : ℕ := (l.filter (fun g => g = hw)).length

theorem nH_append (l₁ l₂ : List ΓH) : nH (l₁ ++ l₂) = nH l₁ + nH l₂ := by
  show ((l₁ ++ l₂).filter (fun g => g = hw)).length
    = (l₁.filter (fun g => g = hw)).length + (l₂.filter (fun g => g = hw)).length
  rw [List.filter_append, List.length_append]

theorem nH_single_hw : nH [hw] = 1 := by decide

theorem nH_single_hz : nH [hz] = 0 := by decide

theorem nH_cons_hz (l : List ΓH) : nH (hz :: l) = nH l := by
  simp [nH, hz_ne_hw]

theorem nH_rep (v : ℕ) : nH (List.replicate v hw) = v := by
  show ((List.replicate v hw).filter (fun g => g = hw)).length = v
  induction v with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.filter_cons]
    simp [ih]

/-- 表项块：`hw^v z`。表项三个字段，一项就是三个这样的块。 -/
def blk (v : ℕ) : List ΓH := List.replicate v hw ++ [hz]

theorem nH_blk (v : ℕ) : nH (blk v) = v := by
  rw [blk, nH_append, nH_rep, nH_single_hz, Nat.add_zero]

theorem length_blk (v : ℕ) : (blk v).length = v + 1 := by
  simp [blk]

/-- 表（`hw` 编码）：每项一行值 `hw^v z`。 -/
def segsH (tbl : List ℕ) : List ΓH :=
  tbl.foldr (fun v acc => List.replicate v hw ++ hz :: acc) []

theorem segsH_cons (v : ℕ) (vs : List ℕ) :
    segsH (v :: vs) = List.replicate v hw ++ hz :: segsH vs := by
  simp [segsH]

theorem segsH_nil : segsH [] = [] := rfl

theorem nH_segsH : ∀ (tbl : List ℕ), nH (segsH tbl) = tbl.sum
  | [] => rfl
  | v :: vs => by
    rw [segsH_cons, nH_append, nH_rep, nH_cons_hz, nH_segsH vs, List.sum_cons]

theorem segsH_append : ∀ (a b : List ℕ), segsH (a ++ b) = segsH a ++ segsH b
  | [], b => by simp [segsH]
  | v :: vs, b => by
    rw [List.cons_append, segsH_cons, segsH_cons, segsH_append vs b, List.append_assoc,
      List.cons_append]

theorem segsH_take_drop (tbl : List ℕ) (k : ℕ) :
    segsH tbl = segsH (tbl.take k) ++ segsH (tbl.drop k) := by
  rw [← segsH_append, List.take_append_drop]

theorem segsH_rev_cons (v : ℕ) (vs : List ℕ) (L : List ΓH) :
    (segsH vs).reverse ++ (hz :: (List.replicate v hw ++ L))
      = (segsH (v :: vs)).reverse ++ L := by
  rw [segsH_cons, List.reverse_append, List.reverse_cons]
  simp [List.append_assoc]

theorem blk_mem (v : ℕ) : ∀ x ∈ blk v, x = hw ∨ x = hz := by
  intro x hx
  rw [blk, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with ⟨-, rfl⟩ | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## 2. 计数器（最近优先形态） -/

/-- 计数器格子的最近优先写法：`hw^g ++ [hz] ++ (hw^m [hz])^q`。
物理上从左到右是它的逆序，读头压在最后一格（恒为 `z`）。 -/
def cntRev (q m g : ℕ) : List ΓH := blk g ++ (List.replicate q (blk m)).flatten

theorem nH_flat_blk (q m : ℕ) : nH ((List.replicate q (blk m)).flatten) = q * m := by
  induction q with
  | zero => simp [nH]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, nH_append, nH_blk, ih, Nat.succ_mul]
    omega

theorem nH_cntRev (q m g : ℕ) : nH (cntRev q m g) = q * m + g := by
  rw [cntRev, nH_append, nH_blk, nH_flat_blk, Nat.add_comm]

theorem length_cntRev (q m g : ℕ) : (cntRev q m g).length = g + 1 + q * (m + 1) := by
  rw [cntRev, List.length_append, length_blk]
  congr 1
  induction q with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, length_blk, ih,
      Nat.succ_mul]
    omega

theorem cntRev_mem (q m g : ℕ) : ∀ x ∈ cntRev q m g, x = hw ∨ x = hz := by
  intro x hx
  rw [cntRev, List.mem_append] at hx
  rcases hx with h | h
  · exact blk_mem g x h
  · rw [List.mem_flatten] at h
    obtain ⟨l, hl, hxl⟩ := h
    rw [List.mem_replicate] at hl
    obtain ⟨-, rfl⟩ := hl
    exact blk_mem m x hxl

/-! ## 3. 机器 -/

/-- 转移：奇数状态 = 计数相（`hw` 加 3、`hz` 擦不作数、撞墙转跳项相），
偶数 `2c` = 跳项相（`hz` 减一，其余右移），`0` = 停机。 -/
def smδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then (0, g, Dir.stay)
  else if q % 2 = 1 then
    (if g = hw then (q + 6, hx, Dir.left)
     else if g = hz then (q, hx, Dir.left)
     else (q - 1, g, Dir.right))
  else
    (if g = hz then (q - 2, g, Dir.right) else (q, g, Dir.right))

/-- 乘法计数器跳项机：`start = 1`（计数相、计数 0），`0` = 停机 = 接受 = 拒绝。 -/
def skipMulTM : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := smδ

theorem skipMulTM_blank : skipMulTM.blank = hz := rfl

theorem skipMulTM_accept : skipMulTM.accept = 0 := rfl

theorem skipMulTM_reject : skipMulTM.reject = 0 := rfl

/-! ## 4. 转移引理 -/

/-- 计数相读 `hw`：擦成 `hx`、左移、计数 `c ↦ c+3`。 -/
theorem dA_hw (c : ℕ) :
    skipMulTM.δ (2 * c + 1) hw = (2 * (c + 3) + 1, hx, Dir.left) := by
  have h0 : 2 * c + 1 ≠ 0 := by omega
  have h1 : (2 * c + 1) % 2 = 1 := by omega
  have h2 : 2 * c + 1 + 6 = 2 * (c + 3) + 1 := by omega
  simp [skipMulTM, smδ, h0, h1, h2]

/-- 计数相读分隔 `hz`：擦成 `hx`、左移、计数不变。 -/
theorem dA_sep (c : ℕ) :
    skipMulTM.δ (2 * c + 1) hz = (2 * c + 1, hx, Dir.left) := by
  have h0 : 2 * c + 1 ≠ 0 := by omega
  have h1 : (2 * c + 1) % 2 = 1 := by omega
  have hne : ¬ (hz = hw) := hz_ne_hw
  simp [skipMulTM, smδ, h0, h1, hne]

/-- 计数相撞左墙：转跳项相，右移出墙。 -/
theorem dA_wall (c : ℕ) :
    skipMulTM.δ (2 * c + 1) hctr = (2 * c, hctr, Dir.right) := by
  have h0 : 2 * c + 1 ≠ 0 := by omega
  have h1 : (2 * c + 1) % 2 = 1 := by omega
  have h2 : 2 * c + 1 - 1 = 2 * c := by omega
  have hnw : ¬ (hctr = hw) := hctr_ne_hw
  have hnz : ¬ (hctr = hz) := hctr_ne_hz
  simp [skipMulTM, smδ, h0, h1, h2, hnw, hnz]

/-- 跳项相读 `hw`（项体）：右移，计数不变。 -/
theorem dB_hw (c : ℕ) (hc : 0 < c) :
    skipMulTM.δ (2 * c) hw = (2 * c, hw, Dir.right) := by
  have h0 : 2 * c ≠ 0 := by omega
  have hne : ¬ ((2 * c) % 2 = 1) := by
    have h1 : (2 * c) % 2 = 0 := by omega
    rw [h1]; exact Nat.zero_ne_one
  have h1 : ¬ (hw = hz) := hw_ne_hz
  simp [skipMulTM, smδ, h0, hne, h1]

/-- 跳项相读 `hx`（擦痕区）：右移，计数不变。 -/
theorem dB_hx (c : ℕ) (hc : 0 < c) :
    skipMulTM.δ (2 * c) hx = (2 * c, hx, Dir.right) := by
  have h0 : 2 * c ≠ 0 := by omega
  have hne : ¬ ((2 * c) % 2 = 1) := by
    have h1 : (2 * c) % 2 = 0 := by omega
    rw [h1]; exact Nat.zero_ne_one
  have h1 : ¬ (hx = hz) := by decide
  simp [skipMulTM, smδ, h0, hne, h1]

/-- 跳项相读任何非 `hz` 符号：右移，计数不变。 -/
theorem dB_pass (c : ℕ) (hc : 0 < c) (g : ΓH) (hg : g ≠ hz) :
    skipMulTM.δ (2 * c) g = (2 * c, g, Dir.right) := by
  have h0 : 2 * c ≠ 0 := by omega
  have hne : ¬ ((2 * c) % 2 = 1) := by
    have h1 : (2 * c) % 2 = 0 := by omega
    rw [h1]; exact Nat.zero_ne_one
  have h1 : ¬ (g = hz) := hg
  simp [skipMulTM, smδ, h0, hne, h1]

/-- 跳项相读段尾 `hz`：计数减一，右移。 -/
theorem dB_z (c : ℕ) (hc : 0 < c) :
    skipMulTM.δ (2 * c) hz = (2 * (c - 1), hz, Dir.right) := by
  have h0 : 2 * c ≠ 0 := by omega
  have hne : ¬ ((2 * c) % 2 = 1) := by
    have h1 : (2 * c) % 2 = 0 := by omega
    rw [h1]; exact Nat.zero_ne_one
  have h2 : 2 * c - 2 = 2 * (c - 1) := by omega
  simp [skipMulTM, smδ, h0, hne, h2]

/-! ## 5. 计数相：从右往左读整块计数器 -/

/-- **计数相核心**（对「读头左侧的格子」归纳，最近优先）：这些格子只含 `hw`/`hz`，
读头那格也只含二者之一，则 `|v| + 1` 步把它们全部擦成 `hx`，读头停在左墙，
状态 = `2*(c + 3*|v 与读头的 hw 总数|) + 1`。 -/
theorem countAux (c : ℕ) : ∀ (v : List ΓH), (∀ g ∈ v, g = hw ∨ g = hz) →
    ∀ (g0 : ΓH), (g0 = hw ∨ g0 = hz) → ∀ (L0 t : List ΓH),
      skipMulTM.run (v.length + 1) ⟨2 * c + 1, v ++ (hctr :: L0), g0, t⟩
        = ⟨2 * (c + 3 * nH (g0 :: v)) + 1, L0, hctr,
           List.replicate (v.length + 1) hx ++ t⟩
  | [], _, g0, hg0, L0, t => by
    have hδ : skipMulTM.δ (2 * c + 1) g0 = (2 * (c + 3 * nH [g0]) + 1, hx, Dir.left) := by
      rcases hg0 with rfl | rfl
      · rw [nH_single_hw]
        simpa using dA_hw c
      · rw [nH_single_hz]
        simpa using dA_sep c
    show skipMulTM.run 1 ⟨2 * c + 1, hctr :: L0, g0, t⟩
      = ⟨2 * (c + 3 * nH [g0]) + 1, L0, hctr, List.replicate 1 hx ++ t⟩
    rw [stepGen skipMulTM (2 * c + 1) (2 * (c + 3 * nH [g0]) + 1) g0 hx Dir.left
      (by show 2 * c + 1 ≠ 0; omega) (by exact Nat.succ_ne_zero _) hδ (hctr :: L0) t]
    simp [TM.move]
  | g1 :: v', hv, g0, hg0, L0, t => by
    have hδ : skipMulTM.δ (2 * c + 1) g0 = (2 * (c + 3 * nH [g0]) + 1, hx, Dir.left) := by
      rcases hg0 with rfl | rfl
      · rw [nH_single_hw]
        simpa using dA_hw c
      · rw [nH_single_hz]
        simpa using dA_sep c
    have hstep : skipMulTM.run 1 ⟨2 * c + 1, (g1 :: v') ++ (hctr :: L0), g0, t⟩
        = ⟨2 * (c + 3 * nH [g0]) + 1, v' ++ (hctr :: L0), g1, hx :: t⟩ := by
      rw [List.cons_append]
      rw [stepGen skipMulTM (2 * c + 1) (2 * (c + 3 * nH [g0]) + 1) g0 hx Dir.left
        (by show 2 * c + 1 ≠ 0; omega) (by exact Nat.succ_ne_zero _) hδ
        (g1 :: (v' ++ (hctr :: L0))) t]
      simp [TM.move]
    have hmem : ∀ g ∈ v', g = hw ∨ g = hz := fun g hg => hv g (List.mem_cons_of_mem g1 hg)
    have hg1 : g1 = hw ∨ g1 = hz := hv g1 (by simp)
    rw [show (g1 :: v').length + 1 = 1 + (v'.length + 1) from by
        simp only [List.length_cons]; omega,
      TM.run_add (M := skipMulTM), hstep,
      countAux (c + 3 * nH [g0]) v' hmem g1 hg1 L0 (hx :: t)]
    have hn : nH (g0 :: g1 :: v') = nH [g0] + nH (g1 :: v') := by
      rw [show g0 :: g1 :: v' = [g0] ++ (g1 :: v') from rfl, nH_append]
    rw [hn]
    have harith : 2 * (c + 3 * (nH [g0] + nH (g1 :: v'))) + 1
        = 2 * (c + 3 * nH [g0] + 3 * nH (g1 :: v')) + 1 := by ring
    rw [harith, rep_cons_append (v'.length + 1) hx t,
      Nat.add_comm 1 (v'.length + 1)]

/-- **计数相（从起始状态）**：计数器 `cntRev q m g`、读头在末尾 `z`，
`|cntRev| + 1` 步后全部擦成 `hx`，状态 `2*(3*(q*m+g)) + 1`，读头停在左墙。 -/
theorem countRun (q m g : ℕ) (L0 t : List ΓH) :
    skipMulTM.run ((cntRev q m g).length + 1)
      ⟨1, cntRev q m g ++ (hctr :: L0), hz, t⟩
      = ⟨2 * (3 * (q * m + g)) + 1, L0, hctr,
         List.replicate ((cntRev q m g).length + 1) hx ++ t⟩ := by
  have h := countAux 0 (cntRev q m g) (cntRev_mem q m g) hz (Or.inr rfl) L0 t
  rw [nH_cons_hz, nH_cntRev] at h
  simpa using h

/-- 撞墙转身：`1` 步，读头从墙上落到擦痕区最左一格，进入跳项相。 -/
theorem turnRun (K E : ℕ) (hK : 1 ≤ K) (hE : 1 ≤ E) (L0 : List ΓH) (t : List ΓH) :
    skipMulTM.run 1 ⟨2 * K + 1, L0, hctr, List.replicate E hx ++ t⟩
      = ⟨2 * K, hctr :: L0, hx, List.replicate (E - 1) hx ++ t⟩ := by
  obtain ⟨e, rfl⟩ : ∃ e, E = e + 1 := ⟨E - 1, by omega⟩
  show skipMulTM.run 1 ⟨2 * K + 1, L0, hctr, List.replicate (e + 1) hx ++ t⟩
      = ⟨2 * K, hctr :: L0, hx, List.replicate (e + 1 - 1) hx ++ t⟩
  rw [stepGen skipMulTM (2 * K + 1) (2 * K) hctr hctr Dir.right
    (by show 2 * K + 1 ≠ 0; omega) (by show 2 * K + 1 ≠ 0; omega) (dA_wall K) L0
    (List.replicate (e + 1) hx ++ t)]
  simp [TM.move, List.replicate_succ, List.cons_append, Nat.add_sub_cancel]

/-! ## 6. 回程：穿过擦痕区 -/

/-- **穿擦痕区**：跳项相 `2c` 从一排 `hx` 的最左一格起，`m + 1` 步越过整段。 -/
theorem crossGen (c : ℕ) (hc : 0 < c) : ∀ (m : ℕ) (L t : List ΓH),
    skipMulTM.run (m + 1) ⟨2 * c, L, hx, List.replicate m hx ++ t⟩
      = cfH (2 * c) (List.replicate (m + 1) hx ++ L) t
  | 0, L, t => by
    show skipMulTM.run 1 ⟨2 * c, L, hx, t⟩ = cfH (2 * c) (List.replicate 1 hx ++ L) t
    rw [stepGen skipMulTM (2 * c) (2 * c) hx hx Dir.right
      (by show 2 * c ≠ 0; omega) (by show 2 * c ≠ 0; omega) (dB_hx c hc) L t]
    cases t with
    | nil => simp [TM.move, cfH, skipMulTM_blank]
    | cons b t' => simp [TM.move, cfH]
  | k + 1, L, t => by
    show skipMulTM.run (k + 1 + 1) ⟨2 * c, L, hx, List.replicate (k + 1) hx ++ t⟩
      = cfH (2 * c) (List.replicate (k + 1 + 1) hx ++ L) t
    have hstep : skipMulTM.run 1 ⟨2 * c, L, hx, List.replicate (k + 1) hx ++ t⟩
        = ⟨2 * c, hx :: L, hx, List.replicate k hx ++ t⟩ := by
      rw [stepGen skipMulTM (2 * c) (2 * c) hx hx Dir.right
        (by show 2 * c ≠ 0; omega) (by show 2 * c ≠ 0; omega) (dB_hx c hc) L
        (List.replicate (k + 1) hx ++ t)]
      simp [TM.move, List.replicate_succ]
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add (M := skipMulTM), hstep,
      crossGen c hc k (hx :: L) t, rep_cons_append (k + 1) hx L,
      show 1 + (k + 1) = k + 1 + 1 from by omega]

/-! ## 7. 跳项相：一段项体（`hw^* z`） -/

/-- 跳项相读项体一格：写回 `hw`、右移、计数不变（`stepGen_o` 的 `hw` 版）。 -/
theorem stepGen_hw (c : ℕ) (hc : 0 < c) (L : List ΓH) (b : ΓH) (r : List ΓH) :
    skipMulTM.run 1 ⟨2 * c, L, hw, b :: r⟩ = ⟨2 * c, hw :: L, b, r⟩ := by
  rw [stepGen skipMulTM (2 * c) (2 * c) hw hw Dir.right
    (by show 2 * c ≠ 0; omega) (by show 2 * c ≠ 0; omega) (dB_hw c hc) L (b :: r)]
  simp [TM.move]

/-- **扫 `hw^(j+1) z`**：状态 `2c`、读头在项首 `hw`，`j + 2` 步越过整项，
计数减一（状态 `2*(c-1)`），项体原样留在左带。 -/
theorem scanAllH (c : ℕ) (hc : 0 < c) :
    ∀ (j : ℕ) (L t : List ΓH),
      skipMulTM.run (j + 1 + 1) ⟨2 * c, L, hw, List.replicate j hw ++ hz :: t⟩
        = cfH (2 * (c - 1)) (hz :: (List.replicate j hw ++ hw :: L)) t
  | 0, L, t => by
    have h1 : skipMulTM.run 1 ⟨2 * c, L, hw, hz :: t⟩ = ⟨2 * c, hw :: L, hz, t⟩ :=
      stepGen_hw c hc L hz t
    show skipMulTM.run 2 ⟨2 * c, L, hw, hz :: t⟩ = cfH (2 * (c - 1)) (hz :: (hw :: L)) t
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (M := skipMulTM) 1 1, h1]
    exact stepGen_stop skipMulTM (2 * c) (2 * (c - 1)) hz (by show 2 * c ≠ 0; omega)
      (by show 2 * c ≠ 0; omega) rfl (dB_z c hc) (hw :: L) t
  | k + 1, L, t => by
    have hstep : skipMulTM.run 1
        ⟨2 * c, L, hw, List.replicate (k + 1) hw ++ hz :: t⟩
        = ⟨2 * c, hw :: L, hw, List.replicate k hw ++ hz :: t⟩ :=
      stepGen_hw c hc L hw (List.replicate k hw ++ hz :: t)
    rw [show k + 1 + 1 + 1 = 1 + (k + 1 + 1) from by omega,
      TM.run_add (M := skipMulTM) 1 (k + 1 + 1), hstep, scanAllH c hc k (hw :: L) t,
      rep_cons_append k hw (hw :: L)]

/-- 跳过一项（`hw^v z`）：`v + 1` 步，计数减一，项体原样留在左带。 -/
theorem skipOne (c : ℕ) (hc : 0 < c) (v : ℕ) (L rest : List ΓH) :
    skipMulTM.run (v + 1) (cfH (2 * c) L (List.replicate v hw ++ hz :: rest))
      = cfH (2 * (c - 1)) (hz :: (List.replicate v hw ++ L)) rest := by
  rcases v with _ | w
  · show skipMulTM.run 1 ⟨2 * c, L, hz, rest⟩ = cfH (2 * (c - 1)) (hz :: ([] ++ L)) rest
    exact stepGen_stop skipMulTM (2 * c) (2 * (c - 1)) hz (by show 2 * c ≠ 0; omega)
      (by show 2 * c ≠ 0; omega) rfl (dB_z c hc) L rest
  · have h := scanAllH c hc w L rest
    show skipMulTM.run (w + 1 + 1) ⟨2 * c, L, hw, List.replicate w hw ++ hz :: rest⟩
      = cfH (2 * (c - 1)) (hz :: (List.replicate (w + 1) hw ++ L)) rest
    rw [h, rep_cons_append w hw L]

/-- **跳项循环**（对 `pre` 归纳）：状态 `2|pre|`、右带 `segsH pre ++ rest`，
`skipSteps pre` 步后停在停机态 `0`，跳过的前缀段原样留在左带（倒序）。 -/
theorem run_gen : ∀ (pre : List ℕ) (L rest : List ΓH),
      skipMulTM.run (skipSteps pre) (cfH (2 * pre.length) L (segsH pre ++ rest))
        = cfH 0 ((segsH pre).reverse ++ L) rest
  | [], L, rest => rfl
  | v :: vs, L, rest => by
    have hpos : 0 < vs.length + 1 := by omega
    have h1 : skipMulTM.run (v + 1) (cfH (2 * (v :: vs).length) L (segsH (v :: vs) ++ rest))
        = cfH (2 * vs.length) (hz :: (List.replicate v hw ++ L)) (segsH vs ++ rest) := by
      rw [show (v :: vs).length = vs.length + 1 from rfl]
      rw [show segsH (v :: vs) = segsH [v] ++ segsH vs from by
        simpa using segsH_append [v] vs]
      rw [show segsH [v] = List.replicate v hw ++ [hz] from rfl]
      simp only [List.append_assoc, List.singleton_append]
      have hsk := skipOne (vs.length + 1) hpos v L (segsH vs ++ rest)
      rw [show 2 * ((vs.length + 1) - 1) = 2 * vs.length from by omega] at hsk
      exact hsk
    have h2 : skipMulTM.run (skipSteps vs)
        (cfH (2 * vs.length) (hz :: (List.replicate v hw ++ L)) (segsH vs ++ rest))
        = cfH 0 ((segsH vs).reverse ++ (hz :: (List.replicate v hw ++ L))) rest :=
      run_gen vs (hz :: (List.replicate v hw ++ L)) rest
    rw [skipSteps_cons, TM.run_add (M := skipMulTM), h1, h2, segsH_rev_cons]

/-! ## 8. 主定理 -/

/-- 计数相 + 转身 + 回程的总步数：`2|cntRev| + 3`。 -/
def cntSteps (q m g : ℕ) : ℕ := 2 * (cntRev q m g).length + 3

theorem cntSteps_eq (q m g : ℕ) : cntSteps q m g = 2 * (g + 1 + q * (m + 1)) + 3 := by
  rw [cntSteps, length_cntRev]

/-- **主定理**：计数器 `(hw^m z)^q ++ hw^g z`、表 `segsH tbl`，
`cntSteps q m g + skipSteps (tbl.take (3*(q*m+g)))` 步后停在停机态 `0`：

* 计数器整段擦成 `hx`（落在左带）；
* 读头停在表第 `3*(q*m+g)` 块（= 第 `q*m+g` 项的第一块）首格，正好是 `read3TM` 的入口形态；
* 跳过的前缀块原样保留在左带（倒序）。

要求 `1 ≤ q*m+g`（否则「读头在 `z`」这个入口形态对不上状态 `0` 的停机语义）
与 `3*(q*m+g) ≤ |tbl|`。 -/
theorem skipMulTM_run (q m g : ℕ) (hk : 1 ≤ q * m + g) (tbl : List ℕ)
    (hlen : 3 * (q * m + g) ≤ tbl.length) (L0 rest : List ΓH) :
    skipMulTM.run (cntSteps q m g + skipSteps (tbl.take (3 * (q * m + g))))
      ⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH tbl ++ rest⟩
      = cfH 0 ((segsH (tbl.take (3 * (q * m + g)))).reverse ++
          (List.replicate ((cntRev q m g).length + 1) hx ++ (hctr :: L0)))
          (segsH (tbl.drop (3 * (q * m + g))) ++ rest) := by
  have hK : 1 ≤ 3 * (q * m + g) := by omega
  have hE : 1 ≤ (cntRev q m g).length + 1 := by omega
  rw [show cntSteps q m g + skipSteps (tbl.take (3 * (q * m + g)))
      = ((cntRev q m g).length + 1)
        + (1 + (((cntRev q m g).length + 1) + skipSteps (tbl.take (3 * (q * m + g))))) from by
    rw [cntSteps]; omega]
  rw [TM.run_add (M := skipMulTM) ((cntRev q m g).length + 1)]
  rw [countRun q m g L0 (segsH tbl ++ rest)]
  rw [TM.run_add (M := skipMulTM) 1]
  rw [turnRun (3 * (q * m + g)) ((cntRev q m g).length + 1) hK hE L0 (segsH tbl ++ rest)]
  rw [show (cntRev q m g).length + 1 - 1 = (cntRev q m g).length from by omega]
  rw [TM.run_add (M := skipMulTM) ((cntRev q m g).length + 1)]
  rw [crossGen (3 * (q * m + g)) (by omega) ((cntRev q m g).length)
    (hctr :: L0) (segsH tbl ++ rest)]
  rw [show segsH tbl ++ rest
      = segsH (tbl.take (3 * (q * m + g)))
        ++ (segsH (tbl.drop (3 * (q * m + g))) ++ rest) from by
    rw [← List.append_assoc, segsH_take_drop]]
  rw [show 2 * (3 * (q * m + g)) = 2 * (tbl.take (3 * (q * m + g))).length from by
    rw [List.length_take]; omega]
  rw [run_gen (tbl.take (3 * (q * m + g)))
    (List.replicate ((cntRev q m g).length + 1) hx ++ (hctr :: L0))
    (segsH (tbl.drop (3 * (q * m + g))) ++ rest)]

/-- 主定理的停机版本：终态就是接受态（`accept = 0`）。 -/
theorem skipMulTM_halt (q m g : ℕ) (hk : 1 ≤ q * m + g) (tbl : List ℕ)
    (hlen : 3 * (q * m + g) ≤ tbl.length) (L0 rest : List ΓH) :
    (skipMulTM.run (cntSteps q m g + skipSteps (tbl.take (3 * (q * m + g))))
      ⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH tbl ++ rest⟩).state = 0 := by
  rw [skipMulTM_run q m g hk tbl hlen L0 rest]
  cases h : segsH (tbl.drop (3 * (q * m + g))) ++ rest with
  | nil => rfl
  | cons a r => rfl

/-! ## 9. 步数闭式 -/

/-- 总步数闭式：`2*(g+1+q*(m+1)) + 3 + (tbl.take (3*(q*m+g))).sum + 3*(q*m+g)`。 -/
theorem skipMulSteps (q m g : ℕ) (tbl : List ℕ) (hlen : 3 * (q * m + g) ≤ tbl.length) :
    cntSteps q m g + skipSteps (tbl.take (3 * (q * m + g)))
      = 2 * (g + 1 + q * (m + 1)) + 3
        + ((tbl.take (3 * (q * m + g))).sum + 3 * (q * m + g)) := by
  rw [cntSteps_eq]
  have h : skipSteps (tbl.take (3 * (q * m + g)))
      = (tbl.take (3 * (q * m + g))).sum + (tbl.take (3 * (q * m + g))).length := rfl
  rw [h, List.length_take, Nat.min_eq_left hlen]

/-! ## 10. 小规模真跑（`decide`） -/

/-- `q=1, m=1, g=1`：计数器 `hw z hw z`（最近优先），状态 `2*(3*2)+1 = 13` 起步位。
跳 6 块、每块 1 格：`cntSteps = 2*4+3 = 11`，`skipSteps = 6+6 = 12`，共 `23` 步。 -/
theorem demo_run :
    skipMulTM.run 23 ⟨1, [hw, hz, hw, hz, hctr], hz,
        segsH [1, 1, 1, 1, 1, 1]⟩
      = cfH 0 ((segsH [1, 1, 1, 1, 1, 1]).reverse ++
          (List.replicate 5 hx ++ [hctr])) [] := by
  decide

/-- `decide` 与主定理对得上（同上参数，`tbl` 长 6 = 跳满）。 -/
theorem demo_run_via_main :
    skipMulTM.run (cntSteps 1 1 1 + skipSteps ([1, 1, 1, 1, 1, 1].take (3 * (1 * 1 + 1))))
      ⟨1, cntRev 1 1 1 ++ ([hctr] : List ΓH), hz, segsH [1, 1, 1, 1, 1, 1] ++ []⟩
      = cfH 0 ((segsH ([1, 1, 1, 1, 1, 1].take (3 * (1 * 1 + 1)))).reverse ++
          (List.replicate ((cntRev 1 1 1).length + 1) hx ++ [hctr]))
          (segsH ([1, 1, 1, 1, 1, 1].drop (3 * (1 * 1 + 1))) ++ []) :=
  skipMulTM_run 1 1 1 (by omega) [1, 1, 1, 1, 1, 1] (by simp) [] []

end SkipMul
end PvsNP

#print axioms PvsNP.SkipMul.dA_hw
#print axioms PvsNP.SkipMul.dA_sep
#print axioms PvsNP.SkipMul.dA_wall
#print axioms PvsNP.SkipMul.dB_hw
#print axioms PvsNP.SkipMul.dB_hx
#print axioms PvsNP.SkipMul.dB_z
#print axioms PvsNP.SkipMul.countAux
#print axioms PvsNP.SkipMul.countRun
#print axioms PvsNP.SkipMul.turnRun
#print axioms PvsNP.SkipMul.crossGen
#print axioms PvsNP.SkipMul.scanAllH
#print axioms PvsNP.SkipMul.run_gen
#print axioms PvsNP.SkipMul.skipMulTM_run
#print axioms PvsNP.SkipMul.skipMulTM_halt
#print axioms PvsNP.SkipMul.skipMulSteps
#print axioms PvsNP.SkipMul.demo_run
