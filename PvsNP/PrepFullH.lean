import PvsNP.SegCMoveH
import PvsNP.PrepSeqH
import PvsNP.BridgeH
import PvsNP.NoHaltExtra

/-!
# `PrepFullH`（P18 第六棒）：整条 prep 链焊死

入口（`prepRun_run` 的入口，`trace = []`、外层左带空那一档）：

```
⟨stExit, [], hm, hs :: (blk q m g ++ hm :: T)⟩
```

出口（`wall_run` 的交货形 = `countAux` / `skipMul` 的入口形）：

```
⟨·, hw^(q*m+g) ++ [hm], hz, hz^(q+m+2) ++ ho :: PvsNP.SegCMoveH.c0 :: hm :: T⟩
```

链：`prepRun → cMove3 → kick → mulTape → srTM → moveBlk → wallTM`。

## 本轮焊死的两处接缝

1. **`kickTM`**：`cMove3` 出口读头压 `hz`，`mulTape.entry` 要压第一格 `hw` ⇒ 补一步右移。
   代价：右移把 `hz` 推进左带（左带变 `[hz]`，`mulTape.entry` 要求 `[]`）。
2. **`mulTape_pad_run`**：证明这台机器**不在乎**那格多出来的 `hz` ——
   `mulδ 1 = (2, ·, left)`，第一步本来就要左移；`move left` 从 `[]`（造空白）与从
   `[hz]`（踩空白）落到**同一个格局** `⟨2, [], hz, hw :: rest⟩`，所以出口逐字不变。

## 交付

* `kickTM` + `kick_run` + `kick_noHalt`；
* `cMove_noHalt`（状态只有 1/2，沿途不停机：`seq` 的前置条件）；
* `mulTape_pad_run`（左带 `[hz]` 也能跑，出口逐字 `exit`，带 `NoHaltG`）；
* **`full_run`**：`cMove ▸ kick ▸ mulTape ▸ srTM ▸ moveBlk ▸ wall` 六台真串，一条定理；
* **`prepFull_run`**：`prepRun` 段 + 上述六台段，两段磁带逐字相接（§6 记账）。

零 `sorry`、零 `admit`。
-/

set_option autoImplicit false

namespace PvsNP
namespace PrepFullH

open PvsNP.HeadTM3
open PvsNP.PrepSeqH
open PvsNP.SegCMoveH

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4096

/-! ## 0. 带子形状 -/

/-- `blk q m g` 去掉第一格 `hw`（`q ≥ 1`）：`mulTape` 入口右带。 -/
def blkTail (q m g : ℕ) (T : List ΓH) : List ΓH :=
  List.replicate (q - 1) hw ++
    (ho :: (List.replicate m hw ++ (ho :: (List.replicate g hw ++ (ho :: T)))))

/-- `moveBlk` 入口右带（`moveBlk_noHalt` 的写法，`p = q*m`）。 -/
def mbEntry (q m g : ℕ) (T : List ΓH) : List ΓH :=
  List.replicate (q * m - 1) hw ++
    (hx :: hw :: List.replicate (q - 1) hw ++
      (ho :: hw :: List.replicate (m - 1) hw ++
        (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T))))

/-- `moveBlk` 出口右带（= `wallTM` 的 `R`）。 -/
def wallR (q m _g : ℕ) (T : List ΓH) : List ΓH :=
  List.replicate (q + m + 2) hz ++ (ho :: T)

/-- `srTM` 入口右带（`c3SrIn` 的右带）。 -/
def srInTape (q m g : ℕ) (T : List ΓH) : List ΓH :=
  (PvsNP.CntRefill3H.c3SrIn q m g T).right

/-- `srTM` 出口右带（`c3SrOut` 的右带 = `moveBlk` 入口）。 -/
def srOutTape (q m g : ℕ) (T : List ΓH) : List ΓH :=
  (PvsNP.CntRefill3H.c3SrOut q m g T).right

/-- `blk ++ T = hw :: blkTail q m g T`（`q ≥ 1`）。 -/
theorem blk_cons (q m g : ℕ) (hq1 : 1 ≤ q) (T : List ΓH) :
    blk q m g ++ T = hw :: blkTail q m g T := by
  have hq' : List.replicate q hw = hw :: List.replicate (q - 1) hw := by
    cases q with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  simp only [blk, blkTail, hq', List.cons_append, List.append_assoc, List.nil_append]

/-- `srTM` 出口右带 = `mbEntry`（`replicate q hw` 拆成 `hw :: replicate (q-1) hw`）。 -/
theorem srOutTape_eq_mbEntry (q m g : ℕ) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m) (hg1 : 1 ≤ g)
    (T : List ΓH) : srOutTape q m g T = mbEntry q m g T := by
  have hq' : List.replicate q hw = hw :: List.replicate (q - 1) hw := by
    cases q with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  have hm' : List.replicate m hw = hw :: List.replicate (m - 1) hw := by
    cases m with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  have hg' : List.replicate g hw = hw :: List.replicate (g - 1) hw := by
    cases g with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  simp only [srOutTape, PvsNP.CntRefill3H.c3SrOut, mbEntry, hq', hm', hg',
    List.cons_append]

/-! ## 1. `kickTM`：右移一格（`hz` 进左带） -/

/-- 踢一格机：一步右移就停机（`accept = reject = 0`，只有状态 `0` 是停机态）。 -/
def kickTM : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := fun _ g => (0, g, Dir.right)

theorem kickTM_blank : kickTM.blank = hz := rfl

/-- 一步：右移一格，原读符号推进左带。 -/
theorem kick_run (L : List ΓH) (g b : ΓH) (R : List ΓH) :
    kickTM.run 1 (⟨1, L, g, b :: R⟩ : Cfg ℕ ΓH) = ⟨0, g :: L, b, R⟩ := by
  show kickTM.step (⟨1, L, g, b :: R⟩ : Cfg ℕ ΓH) = ⟨0, g :: L, b, R⟩
  simp [TM.step, TM.halted, TM.move, kickTM]

/-- 一步内不进停机态。 -/
theorem kick_noHalt (L : List ΓH) (g b : ΓH) (R : List ΓH) :
    NoHaltG kickTM (⟨1, L, g, b :: R⟩ : Cfg ℕ ΓH) 1 := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  show ¬ kickTM.halted (⟨1, L, g, b :: R⟩ : Cfg ℕ ΓH)
  simp [TM.halted, kickTM]

/-! ## 2. `cMoveTM` 不停机（状态只有 1 和 2） -/

/-- 走段中（读头在块内 / 停在 `hz` 上、还没踩 halt 那一步）状态恒为 `2`。 -/
theorem cMove_walk_state (C : List ΓH) (hC : ∀ x ∈ C, x = ho ∨ x = hw)
    (d : ΓH) (hd : d = ho ∨ d = hw) (B R : List ΓH) (k : ℕ)
    (hk : k ≤ C.length + 1) :
    (cMoveTM.run k (⟨2, C ++ (hz :: B), d, R⟩ : Cfg ℕ ΓH)).state = 2 := by
  induction C generalizing d R k with
  | nil =>
    simp only [List.length_nil] at hk
    interval_cases k
    · rfl
    · show (cMoveTM.step (⟨2, ([] : List ΓH) ++ (hz :: B), d, R⟩ : Cfg ℕ ΓH)).state = 2
      rw [List.nil_append]
      rcases hd with rfl | rfl
      · rw [cMove_ho hz B R]
      · rw [cMove_hw hz B R]
  | cons c C' ih =>
    have hc : c = ho ∨ c = hw := hC c (by simp)
    have hC' : ∀ x ∈ C', x = ho ∨ x = hw := fun x hx => hC x (by simp [hx])
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      rfl
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [show cMoveTM.run (m + 1) (⟨2, (c :: C') ++ (hz :: B), d, R⟩ : Cfg ℕ ΓH)
            = cMoveTM.run m (cMoveTM.run 1 (⟨2, (c :: C') ++ (hz :: B), d, R⟩
                : Cfg ℕ ΓH)) from by
        rw [show m + 1 = 1 + m from by omega, TM.run_add]]
      rw [show cMoveTM.run 1 (⟨2, (c :: C') ++ (hz :: B), d, R⟩ : Cfg ℕ ΓH)
            = ⟨2, C' ++ (hz :: B), c, d :: R⟩ from by
        rw [List.cons_append]
        show cMoveTM.step (⟨2, c :: (C' ++ (hz :: B)), d, R⟩ : Cfg ℕ ΓH)
          = ⟨2, C' ++ (hz :: B), c, d :: R⟩
        rcases hd with rfl | rfl
        · exact cMove_ho c (C' ++ (hz :: B)) R
        · exact cMove_hw c (C' ++ (hz :: B)) R]
      exact ih hC' c hc (d :: R) m (by simp only [List.length_cons] at hk ⊢; omega)

/-- **`cMove_noHalt`**：从 `cMove3` 入口跑 `q+m+g+5` 步，途中一步不进停机态。 -/
theorem cMove_noHalt (q m g : ℕ) (B T : List ΓH) :
    NoHaltG cMoveTM
      (⟨1, blkRev q m g ++ (hz :: B), hs, hm :: T⟩ : Cfg ℕ ΓH) (q + m + g + 5) := by
  set C : List ΓH :=
    List.replicate g hw ++ (ho :: (List.replicate m hw ++ (ho :: List.replicate q hw)))
    with hCdef
  have htail : blkRev q m g = ho :: C := by rw [blkRev, hCdef]
  have hlen : q + m + g + 5 = 1 + (C.length + 2) := by
    rw [hCdef]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  have hCmem : ∀ x ∈ C, x = ho ∨ x = hw := by
    intro x hx
    rw [hCdef] at hx
    rcases List.mem_append.1 hx with h1 | h2
    · exact Or.inr (List.eq_of_mem_replicate h1)
    · rcases List.mem_cons.1 h2 with rfl | h2
      · exact Or.inl rfl
      · rcases List.mem_append.1 h2 with h3 | h4
        · exact Or.inr (List.eq_of_mem_replicate h3)
        · rcases List.mem_cons.1 h4 with rfl | h4
          · exact Or.inl rfl
          · exact Or.inr (List.eq_of_mem_replicate h4)
  intro j hj
  rw [hlen] at hj
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    show ¬ cMoveTM.halted (⟨1, blkRev q m g ++ (hz :: B), hs, hm :: T⟩ : Cfg ℕ ΓH)
    simp [TM.halted, cMoveTM]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [show k + 1 = 1 + k from by omega, TM.run_add]
    rw [show cMoveTM.run 1 (⟨1, blkRev q m g ++ (hz :: B), hs, hm :: T⟩ : Cfg ℕ ΓH)
          = ⟨2, C ++ (hz :: B), ho, PvsNP.SegCMoveH.c0 :: (hm :: T)⟩ from by
      rw [htail, List.cons_append]
      exact cMove_seed ho (C ++ (hz :: B)) (hm :: T)]
    have hst : (cMoveTM.run k (⟨2, C ++ (hz :: B), ho, PvsNP.SegCMoveH.c0 :: (hm :: T)⟩
        : Cfg ℕ ΓH)).state = 2 :=
      cMove_walk_state C hCmem ho (Or.inl rfl) B (PvsNP.SegCMoveH.c0 :: (hm :: T)) k (by omega)
    intro hh
    simp only [TM.halted] at hh
    rw [hst] at hh
    rcases hh with hh | hh <;> exact absurd hh (by simp [cMoveTM])

/-! ## 3. `mulTape` 左带多一格 `hz` 无害（`cMove → mulTape` 的真正接法） -/

/-- 带一格空白的入口（`kick` 的出口）。 -/
def padC (a b : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, [hz], hw, List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))⟩

/-- 标准入口一步后落到「左空白、头在 `hz`、`hw` 推进右带」。 -/
theorem entryC_step (a b : ℕ) (T : List ΓH) :
    PvsNP.MulOnTapeH.mulTape.step (PvsNP.MulOnTapeH.entry a b T)
      = ⟨2, [], hz,
          hw :: (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))⟩ := by
  have h := PvsNP.MulOnTapeH.step_L_nil (q := 1) (q' := 2) (by decide) hw hw
    (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))
    (PvsNP.MulOnTapeH.mδ1 hw)
  simpa [PvsNP.MulOnTapeH.entry] using h

/-- 带一格空白的入口，一步后落到**同一个**格局。 -/
theorem padC_step (a b : ℕ) (T : List ΓH) :
    PvsNP.MulOnTapeH.mulTape.step (padC a b T)
      = ⟨2, [], hz,
          hw :: (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))⟩ := by
  have h := PvsNP.MulOnTapeH.step_L (q := 1) (q' := 2) (by decide) hw hw hz []
    (List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))
    (PvsNP.MulOnTapeH.mδ1 hw)
  simpa [padC] using h

/-- **`mulTape_pad_run`**：左带 `[hz]` 也能跑，出口逐字是 `exit`（不多不少），带 `NoHaltG`。 -/
theorem mulTape_pad_run (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ s, PvsNP.MulOnTapeH.mulTape.run s (padC a b T) = PvsNP.MulOnTapeH.exit a b T
      ∧ NoHaltG PvsNP.MulOnTapeH.mulTape (padC a b T) s := by
  obtain ⟨N, hrun, hnh⟩ := PvsNP.MulOnTapeH.mulTape_noHalt a b ha hb T
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      rw [h] at hrun
      have hh : PvsNP.MulOnTapeH.entry a b T = PvsNP.MulOnTapeH.exit a b T := hrun
      have hst := congrArg Cfg.state hh
      simp [PvsNP.MulOnTapeH.entry, PvsNP.MulOnTapeH.exit] at hst
    · exact h
  refine ⟨1 + (N - 1), ?_, ?_⟩
  · rw [TM.run_add]
    rw [show PvsNP.MulOnTapeH.mulTape.run 1 (padC a b T)
          = PvsNP.MulOnTapeH.mulTape.step (padC a b T) from rfl]
    rw [padC_step, ← entryC_step]
    rw [show PvsNP.MulOnTapeH.mulTape.run (N - 1)
          (PvsNP.MulOnTapeH.mulTape.step (PvsNP.MulOnTapeH.entry a b T))
          = PvsNP.MulOnTapeH.mulTape.run ((N - 1) + 1) (PvsNP.MulOnTapeH.entry a b T) from rfl]
    rw [show (N - 1) + 1 = N from by omega]
    exact hrun
  · intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      show ¬ PvsNP.MulOnTapeH.mulTape.halted (padC a b T)
      simp [TM.halted, PvsNP.MulOnTapeH.mulTape, padC]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [show PvsNP.MulOnTapeH.mulTape.run (k + 1) (padC a b T)
            = PvsNP.MulOnTapeH.mulTape.run k
                (PvsNP.MulOnTapeH.mulTape.run 1 (padC a b T)) from by
        rw [show k + 1 = 1 + k from by omega, TM.run_add]]
      rw [show PvsNP.MulOnTapeH.mulTape.run 1 (padC a b T)
            = PvsNP.MulOnTapeH.mulTape.step (padC a b T) from rfl]
      rw [padC_step, ← entryC_step]
      exact hnh (k + 1) (by omega)

/-! ## 4. 六台真串：`cMove ▸ kick ▸ mulTape ▸ srTM ▸ moveBlk ▸ wall` -/

/-- `moveBlk ▸ wallTM`。 -/
abbrev mbWall : TM (ℕ ⊕ ℕ) ΓH := PvsNP.MoveBlkH.moveBlk.seq PvsNP.BridgeH.wallTM

/-- `srTM ▸ (moveBlk ▸ wallTM)`。 -/
abbrev srMbWall : TM (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH := PvsNP.CntRefill3H.srTM.seq mbWall

/-- `mulTape ▸ (srTM ▸ (moveBlk ▸ wallTM))`。 -/
abbrev mulSrMbWall : TM (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) ΓH :=
  PvsNP.MulOnTapeH.mulTape.seq srMbWall

/-- `kick ▸ (mulTape ▸ …)`。 -/
abbrev kickMulSrMbWall : TM (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))) ΓH := kickTM.seq mulSrMbWall

/-- 整条六台：`cMove ▸ kick ▸ mulTape ▸ srTM ▸ moveBlk ▸ wall`。 -/
abbrev fullTM : TM (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))))) ΓH := cMoveTM.seq kickMulSrMbWall

/-- 段 `moveBlk ▸ wallTM`。 -/
theorem mbWall_run (q m g : ℕ) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m) (hg1 : 1 ≤ g)
    (T : List ΓH) :
    ∃ t, mbWall.run t (⟨Sum.inl 1, [hz], hw, mbEntry q m g T⟩ : Cfg (ℕ ⊕ ℕ) ΓH)
        = ⟨Sum.inr 0, List.replicate (q * m + g) hw ++ [hm], hz, wallR q m g T⟩
      ∧ NoHaltG mbWall (⟨Sum.inl 1, [hz], hw, mbEntry q m g T⟩ : Cfg (ℕ ⊕ ℕ) ΓH) t := by
  have hqm : 1 ≤ q * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨Nmb, hrun, hnh⟩ :=
    PvsNP.MoveBlkH.moveBlk_noHalt (q * m) q m g hqm hq1 hm1 hg1 [hz] T
  have hrun' : PvsNP.MoveBlkH.moveBlk.run Nmb
      (⟨1, [hz], hw, mbEntry q m g T⟩ : Cfg ℕ ΓH)
      = ⟨0, List.replicate (q * m + g) hw ++ [hz], hz, wallR q m g T⟩ := hrun
  have hnh' : NoHaltG PvsNP.MoveBlkH.moveBlk
      (⟨1, [hz], hw, mbEntry q m g T⟩ : Cfg ℕ ΓH) Nmb := hnh
  have hwall : PvsNP.BridgeH.wallTM.run (2 * (q * m + g) + 3)
      (⟨1, List.replicate (q * m + g) hw ++ [hz], hz, wallR q m g T⟩ : Cfg ℕ ΓH)
      = ⟨0, List.replicate (q * m + g) hw ++ [hm], hz, wallR q m g T⟩ :=
    PvsNP.BridgeH.wall_run (q * m + g) [] (wallR q m g T)
  have hwallnh : NoHaltG PvsNP.BridgeH.wallTM
      (⟨1, List.replicate (q * m + g) hw ++ [hz], hz, wallR q m g T⟩ : Cfg ℕ ΓH)
      (2 * (q * m + g) + 3) :=
    PvsNP.BridgeH.wall_noHalt (q * m + g) [] (wallR q m g T)
  obtain ⟨hr, hnh2⟩ := seq_run_nh PvsNP.MoveBlkH.moveBlk PvsNP.BridgeH.wallTM
    (by rw [PvsNP.MoveBlkH.moveBlk_blank, PvsNP.BridgeH.wallTM_blank])
    (⟨1, [hz], hw, mbEntry q m g T⟩ : Cfg ℕ ΓH)
    (⟨0, List.replicate (q * m + g) hw ++ [hz], hz, wallR q m g T⟩ : Cfg ℕ ΓH)
    (⟨0, List.replicate (q * m + g) hw ++ [hm], hz, wallR q m g T⟩ : Cfg ℕ ΓH)
    Nmb (2 * (q * m + g) + 3) hrun' hnh' hwall hwallnh
  exact ⟨Nmb + 1 + (2 * (q * m + g) + 3), hr, hnh2⟩

/-- 段 `srTM ▸ (…)`：右移一格进乘积块。 -/
theorem srMbWall_run (q m g : ℕ) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m) (hg1 : 1 ≤ g)
    (T : List ΓH) :
    ∃ t, srMbWall.run t
        (⟨Sum.inl 1, [], hz, srInTape q m g T⟩ : Cfg (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH)
        = ⟨Sum.inr (Sum.inr 0), List.replicate (q * m + g) hw ++ [hm], hz, wallR q m g T⟩
      ∧ NoHaltG srMbWall
          (⟨Sum.inl 1, [], hz, srInTape q m g T⟩ : Cfg (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH) t := by
  have hqm : 1 ≤ q * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hsr : PvsNP.CntRefill3H.srTM.run 1 (PvsNP.CntRefill3H.c3SrIn q m g T)
      = ⟨0, [hz], hw, srOutTape q m g T⟩ :=
    PvsNP.CntRefill3H.cnt3_seam1 q m g hqm T
  have hsnh : NoHaltG PvsNP.CntRefill3H.srTM (PvsNP.CntRefill3H.c3SrIn q m g T) 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    show ¬ PvsNP.CntRefill3H.srTM.halted (PvsNP.CntRefill3H.c3SrIn q m g T)
    simp [TM.halted, PvsNP.CntRefill3H.srTM, PvsNP.CntRefill3H.c3SrIn]
  obtain ⟨t1, hrun1, hnh1⟩ := mbWall_run q m g hq1 hm1 hg1 T
  have hNrun : mbWall.run t1
      (⟨Sum.inl 1, [hz], hw, srOutTape q m g T⟩ : Cfg (ℕ ⊕ ℕ) ΓH)
      = ⟨Sum.inr 0, List.replicate (q * m + g) hw ++ [hm], hz, wallR q m g T⟩ := by
    rw [show (⟨Sum.inl 1, [hz], hw, srOutTape q m g T⟩ : Cfg (ℕ ⊕ ℕ) ΓH)
        = ⟨Sum.inl 1, [hz], hw, mbEntry q m g T⟩ from by
      rw [srOutTape_eq_mbEntry q m g hq1 hm1 hg1 T]]
    exact hrun1
  have hNnh : NoHaltG mbWall
      (⟨Sum.inl 1, [hz], hw, srOutTape q m g T⟩ : Cfg (ℕ ⊕ ℕ) ΓH) t1 := by
    rw [show (⟨Sum.inl 1, [hz], hw, srOutTape q m g T⟩ : Cfg (ℕ ⊕ ℕ) ΓH)
        = ⟨Sum.inl 1, [hz], hw, mbEntry q m g T⟩ from by
      rw [srOutTape_eq_mbEntry q m g hq1 hm1 hg1 T]]
    exact hnh1
  obtain ⟨hr, hnh2⟩ := seq_run_nh PvsNP.CntRefill3H.srTM mbWall
    (by rw [PvsNP.CntRefill3H.srTM_blank]; rfl)
    (PvsNP.CntRefill3H.c3SrIn q m g T)
    (⟨Sum.inl 1, [hz], hw, srOutTape q m g T⟩ : Cfg (ℕ ⊕ ℕ) ΓH)
    (⟨Sum.inr 0, List.replicate (q * m + g) hw ++ [hm], hz, wallR q m g T⟩
      : Cfg (ℕ ⊕ ℕ) ΓH)
    1 t1 hsr hsnh hNrun hNnh
  exact ⟨1 + 1 + t1, hr, hnh2⟩

/-- 段 `mulTape ▸ (…)`：从「左带一格 `hz`、头压第一格 `hw`」跑到乘积块。 -/
theorem mulSrMbWall_run (q m g : ℕ) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m) (hg1 : 1 ≤ g)
    (T : List ΓH) :
    ∃ t, mulSrMbWall.run t
        (⟨Sum.inl 1, [hz], hw, blkTail q m g T⟩ : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) ΓH)
        = ⟨Sum.inr (Sum.inr (Sum.inr 0)), List.replicate (q * m + g) hw ++ [hm], hz,
            wallR q m g T⟩
      ∧ NoHaltG mulSrMbWall
          (⟨Sum.inl 1, [hz], hw, blkTail q m g T⟩ : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) ΓH) t := by
  obtain ⟨s, hrun, hnh⟩ := mulTape_pad_run q m hq1 hm1
    (List.replicate g hw ++ (ho :: T))
  have hrun' : PvsNP.MulOnTapeH.mulTape.run s
      (⟨1, [hz], hw, blkTail q m g T⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, srInTape q m g T⟩ := hrun
  have hnh' : NoHaltG PvsNP.MulOnTapeH.mulTape
      (⟨1, [hz], hw, blkTail q m g T⟩ : Cfg ℕ ΓH) s := hnh
  obtain ⟨t1, hrun1, hnh1⟩ := srMbWall_run q m g hq1 hm1 hg1 T
  obtain ⟨hr, hnh2⟩ := seq_run_nh PvsNP.MulOnTapeH.mulTape srMbWall
    (by rw [PvsNP.MulOnTapeH.mulTape_blank]; rfl)
    (⟨1, [hz], hw, blkTail q m g T⟩ : Cfg ℕ ΓH)
    (⟨Sum.inl 1, [], hz, srInTape q m g T⟩ : Cfg (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH)
    (⟨Sum.inr (Sum.inr 0), List.replicate (q * m + g) hw ++ [hm], hz, wallR q m g T⟩
      : Cfg (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH)
    s t1 hrun' hnh' hrun1 hnh1
  exact ⟨s + 1 + t1, hr, hnh2⟩

/-- 段 `kick ▸ (…)`：一步右移，把「头压 `hz`」变成「头压第一格 `hw`」。 -/
theorem kickMulSrMbWall_run (q m g : ℕ) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m) (hg1 : 1 ≤ g)
    (T : List ΓH) :
    ∃ t, kickMulSrMbWall.run t
        (⟨Sum.inl 1, [], hz, blk q m g ++ T⟩ : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))) ΓH)
        = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))), List.replicate (q * m + g) hw ++ [hm],
            hz, wallR q m g T⟩
      ∧ NoHaltG kickMulSrMbWall
          (⟨Sum.inl 1, [], hz, blk q m g ++ T⟩ : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))) ΓH) t := by
  have hkick : kickTM.run 1 (⟨1, [], hz, blk q m g ++ T⟩ : Cfg ℕ ΓH)
      = ⟨0, [hz], hw, blkTail q m g T⟩ := by
    rw [blk_cons q m g hq1 T]
    exact kick_run [] hz hw (blkTail q m g T)
  have hknh : NoHaltG kickTM (⟨1, [], hz, blk q m g ++ T⟩ : Cfg ℕ ΓH) 1 := by
    rw [blk_cons q m g hq1 T]
    exact kick_noHalt [] hz hw (blkTail q m g T)
  obtain ⟨t1, hrun1, hnh1⟩ := mulSrMbWall_run q m g hq1 hm1 hg1 T
  obtain ⟨hr, hnh2⟩ := seq_run_nh kickTM mulSrMbWall
    (by rw [kickTM_blank]; rfl)
    (⟨1, [], hz, blk q m g ++ T⟩ : Cfg ℕ ΓH)
    (⟨Sum.inl 1, [hz], hw, blkTail q m g T⟩ : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) ΓH)
    (⟨Sum.inr (Sum.inr (Sum.inr 0)), List.replicate (q * m + g) hw ++ [hm], hz,
        wallR q m g T⟩ : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) ΓH)
    1 t1 hkick hknh hrun1 hnh1
  exact ⟨1 + 1 + t1, hr, hnh2⟩

/-- **`full_run`（主交付）**：`cMove ▸ kick ▸ mulTape ▸ srTM ▸ moveBlk ▸ wall` 六台真串。

入口 = `prepRun` 出口（弃置区只剩一格 `hz`，即 `trace = []` 那一档）：
`⟨·, blkRev ++ [hz], hs, hm :: T⟩`；出口 = `hw^(q*m+g) ++ [hm]` 计数块的计数相入口形。 -/
theorem full_run (q m g : ℕ) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m) (hg1 : 1 ≤ g) (T : List ΓH) :
    ∃ t, fullTM.run t
        (⟨Sum.inl 1, blkRev q m g ++ [hz], hs, hm :: T⟩
          : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))))) ΓH)
        = ⟨fullTM.accept, List.replicate (q * m + g) hw ++ [hm], hz,
            wallR q m g (PvsNP.SegCMoveH.c0 :: (hm :: T))⟩
      ∧ NoHaltG fullTM
          (⟨Sum.inl 1, blkRev q m g ++ [hz], hs, hm :: T⟩
            : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))))) ΓH) t := by
  have hcm : cMoveTM.run (q + m + g + 5)
      (⟨1, blkRev q m g ++ [hz], hs, hm :: T⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, blk q m g ++ (PvsNP.SegCMoveH.c0 :: (hm :: T))⟩ :=
    cMove3_run q m g [] T
  have hcmnh : NoHaltG cMoveTM
      (⟨1, blkRev q m g ++ [hz], hs, hm :: T⟩ : Cfg ℕ ΓH) (q + m + g + 5) :=
    cMove_noHalt q m g [] T
  obtain ⟨t1, hrun1, hnh1⟩ := kickMulSrMbWall_run q m g hq1 hm1 hg1 (PvsNP.SegCMoveH.c0 :: (hm :: T))
  obtain ⟨hr, hnh2⟩ := seq_run_nh cMoveTM kickMulSrMbWall
    (by rw [PvsNP.SegCMoveH.cMoveTM_blank]; rfl)
    (⟨1, blkRev q m g ++ [hz], hs, hm :: T⟩ : Cfg ℕ ΓH)
    (⟨Sum.inl 1, [], hz, blk q m g ++ (PvsNP.SegCMoveH.c0 :: (hm :: T))⟩
      : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))) ΓH)
    (⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))), List.replicate (q * m + g) hw ++ [hm],
        hz, wallR q m g (PvsNP.SegCMoveH.c0 :: (hm :: T))⟩
      : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ)))) ΓH)
    (q + m + g + 5) t1 hcm hcmnh hrun1 hnh1
  exact ⟨q + m + g + 5 + 1 + t1, hr, hnh2⟩

/-! ## 5. 与 `prepRun` 的合取（`trace = []`、外层左带空） -/

/-- `hs` 不在三块串里。 -/
theorem hs_not_mem_blk (q m g : ℕ) : hs ∉ blk q m g := by
  have h1 : hs ≠ hw := by decide
  have h2 : hs ≠ ho := by decide
  simp [blk, h1, h2]

/-- **`prepFull_run`**：`prepRun` 段（相位改名 + 跳弃置区 + 格串搬左）与
`full_run`（六台段）的**磁带逐字相接**。

两段各自是同一台真 TM 的真跑；中间差的**只有状态交接**：`prepRun` 出口状态是
`some (0, hz)`（`revTM` 的走段起点态），不是 `prepRunTM.accept = none`，
所以 `TM.seq` 的「跑到 `accept` 才交接」用不上（见 §6 的记账）。
（`prepRun` 段的 `NoHaltG` 已在 `PrepSeqH.prepRun_run` 的第二合取里，这里不重述。） -/
theorem prepFull_run (q m g : ℕ) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m) (hg1 : 1 ≤ g)
    (T : List ΓH) :
    And
      (∃ tA : ℕ, (PvsNP.PrepSeqH.prepRunTM 1).run tA
          (⟨Sum.inl PvsNP.RoundH.stExit, [], hm, hs :: (blk q m g ++ hm :: T)⟩
            : Cfg (PvsNP.RoundH.QT ⊕ (ℕ ⊕ PvsNP.RevCellsH.QH)) ΓH)
          = ⟨Sum.inr (Sum.inr (some (0, hz))), blkRev q m g ++ [hz], hs, hm :: T⟩)
      (∃ tB, fullTM.run tB
          (⟨Sum.inl 1, blkRev q m g ++ [hz], hs, hm :: T⟩
            : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))))) ΓH)
          = ⟨fullTM.accept, List.replicate (q * m + g) hw ++ [hm], hz,
              wallR q m g (PvsNP.SegCMoveH.c0 :: (hm :: T))⟩
        ∧ NoHaltG fullTM
            (⟨Sum.inl 1, blkRev q m g ++ [hz], hs, hm :: T⟩
              : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))))) ΓH) tB) := by
  obtain ⟨tA, hrunA, _hnhA⟩ :=
    PvsNP.PrepSeqH.prepRun_run [] [] (blk q m g) T (hs_not_mem_blk q m g)
  constructor
  · exact ⟨tA, by
      have hz1 : (List.replicate (hm :: ([] : List ΓH).reverse).length hz ++ ([] : List ΓH))
        = [hz] := rfl
      refine hrunA.trans ?_
      rw [hz1, ← blkRev_eq]⟩
  · exact full_run q m g hq1 hm1 hg1 T

/-! ## 6. 记账：还差什么

`prepRunTM` 的出口态是 `Sum.inr (Sum.inr (some (0, hz)))`，`prepRunTM.accept` 是
`Sum.inr (Sum.inr none)`（`revTM.accept = none`）。两者不等 ⇒ `TM.seq` 的交接步
（只在 `Sum.inl M.accept` 上触发）在这条缝上打不着：复合机跑过 `tA` 步后仍留在 inl 里
（`revTM` 从 `some (0, hz)` 又走一遍 `walk_swap`）。

补法（纯机械，下一棒）：

1. `revTM` 需要一个「收尾停机态」变体（`walk_swap` 出口 `some (0, hz)` 直接落 `none`），或
2. 一条格局级交接引理 seq_run_ge（计划中，本文件未写；：磁带对、状态是指定 `q₀` 时允许换到 `Sum.inr N.start`）——
   它是 `TM.seq` 的语义放宽，**不能**当真 TM 步用，只能用在「两台机本来串在同一根带子上」的记账里。

其余全部焊死（都是真步）：

* `cMove3` 出口 → `kick`：`kick_run`（1 步）；
* `kick` 出口 → `mulTape`：`mulTape_pad_run`（左带多一格 `hz` 无害，出口逐字 `exit`）；
* `mulTape → srTM`：`c3_tape1`（rfl）；
* `srTM → moveBlk`：`srOutTape_eq_mbEntry`（`++` 重排）；
* `moveBlk → wall`：`c3MbOut` 逐字（`wall_run` 的入口，`L0 = []`）。

另外：一般档（`trace ≠ []` ⇒ 弃置区 `hz^(N-1) ++ L0` 留在左带）时，`kick` 之后左带是
`hz^N ++ L0` 而不是一格 `[hz]`；`mulTape` 的第 2 步（`mulδ 2 = (3, hx, left)`）
会往左多踩一格，`L0` 里若有 `ho` 会认错分隔符。所以一般档还需一台「清左带」机
（或 `mulTape` 的空白填充稳健性引理 `NoHalt` 版）。 -/

end PrepFullH
end PvsNP

#print axioms PvsNP.PrepFullH.blk_cons
#print axioms PvsNP.PrepFullH.srOutTape_eq_mbEntry
#print axioms PvsNP.PrepFullH.kick_run
#print axioms PvsNP.PrepFullH.kick_noHalt
#print axioms PvsNP.PrepFullH.cMove_walk_state
#print axioms PvsNP.PrepFullH.cMove_noHalt
#print axioms PvsNP.PrepFullH.mulTape_pad_run
#print axioms PvsNP.PrepFullH.mbWall_run
#print axioms PvsNP.PrepFullH.srMbWall_run
#print axioms PvsNP.PrepFullH.mulSrMbWall_run
#print axioms PvsNP.PrepFullH.kickMulSrMbWall_run
#print axioms PvsNP.PrepFullH.full_run
#print axioms PvsNP.PrepFullH.prepFull_run
