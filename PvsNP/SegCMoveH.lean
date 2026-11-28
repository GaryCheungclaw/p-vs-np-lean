import PvsNP.CntRefill3H

/-!
# P18 第五棒 `SegCMoveH`：`cMoveTM`（把 `prepRun` 出口左带上的三段搬回右带）

## 缺口（`NOTES_P18_PREPSEQ_BRIDGE.md` §1 / §4.2 的第 (c) 段）

`PrepSeqH.prepRun_run` 的出口是

```
⟨·, S.reverse ++ hz^N ++ L0, hs, hm :: T⟩            （左带非空、读头压 hs）
```

而 `CntRefill3H` 这条链（`mulTape ▸ srTM ▸ moveBlk ▸ lwTM`，计数器重灌）的入口要的是

```
⟨1, [], hz, hw^q ho hw^m ho hw^g ho T⟩                （三块在**右带**）
```

`S` 就是 `hw^q ho hw^m ho hw^g ho`（自然序），`revTM` 把它倒到左带上，于是左带
（最近优先）读作 `ho hw^g ho hw^m ho hw^q` —— **正好是倒序的三块**。左走一趟把每格
原样推到右带，推的顺序被再倒一次，右带就恢复成自然序 `hw^q ho hw^m ho hw^g ho`。
这就是本台机器：**没有乘法、没有缓冲，只有「左走 + 记号改名 c0」**。

## 机器 `cMoveTM`

| 状态 | 读 | 动作 | 作用 |
|---|---|---|---|
| 1 | `hs` | 写 `c0`、左移、转 2 | 把 `hs` 那格改名 `c0` 推上右带（`hs → c0`）|
| 1 | 其它 | 停机 | 入口不对 |
| 2 | `ho` / `hw` | 原样写回、左移 | 块内搬格 |
| 2 | `hz` | 原样写回、停机 | 三块搬完，停在弃置区首格 `hz` |
| 2 | 其它 | 停机 | — |

`blank = hz`，`accept = reject = 0`（只有 `0` 是停机态，照 `skipMulTM` / `wallTM` 的惯例）。

## 交付（零 sorry、零 admit）

* `cMove1_run`：**单块搬运**（左带 `ho :: hw^n` ⇒ 右带 `hw^n ho`，块原样从左侧消失、
  读头越过它落到下一个 `hz`）；`cMove1_space`、1 个 `decide`；
* `cMove3_run`：三块按 g、m、q 的读序搬完（右带 `hw^q ho hw^m ho hw^g ho`，逐字），
  `c0 :: hm :: T` 接在后面；`cMove3_space`、1 个 `decide`；
* `cMove3_final` / `cMove3_skeleton`：出口 `⟨0, [], hz, …⟩` —— 与 `cntRefill3` 出口
  `c3Out` 的**骨架逐字相同**（左带空、头压 `hz`），正是 `cfgIn` 入口
  `cntRev q m g ++ (hctr :: c0 :: C ++ hs :: L1)` 的**对偶形**（块从左侧挪到右侧）；
* `blkRev_eq`：`blkRev q m g = (blk q m g).reverse`（`prepRun` 出口左带的那一段）。
-/

set_option autoImplicit false

namespace PvsNP
namespace SegCMoveH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 0. 形与记号 -/

/-- 深端配置标记（`ΓH = Fin 10` 里唯一没被占用的位；`ApplyCompose.lean` 里同名的
`c0` 就是「`hs` 往里数第一格」那格，本文件让 `hs` 改名成它，随车推到右带最深端）。 -/
abbrev c0 : ΓH := 6

theorem c0_ne_hs : c0 ≠ hs := by decide

theorem c0_ne_hw : c0 ≠ hw := by decide

theorem c0_ne_ho : c0 ≠ ho := by decide

theorem c0_ne_hz : c0 ≠ hz := by decide

theorem ho_ne_hw : ho ≠ hw := by decide

theorem hw_ne_ho : hw ≠ ho := ho_ne_hw.symm

/-- 三块串（**自然序**，= `mulTape` 入口右带上的那一段）：`hw^q ho hw^m ho hw^g ho`。 -/
def blk (q m g : ℕ) : List ΓH :=
  List.replicate q hw ++ (ho :: (List.replicate m hw ++ (ho :: (List.replicate g hw ++ [ho]))))

/-- `blk` 的倒序（= `prepRun` 出口**左带**（最近优先）上的那一段）：
读头左邻起依次是 `ho hw^g ho hw^m ho hw^q`。 -/
def blkRev (q m g : ℕ) : List ΓH :=
  ho :: (List.replicate g hw ++ (ho :: (List.replicate m hw ++ (ho :: List.replicate q hw))))

/-- `blkRev` 就是 `blk` 的倒序（`prepRun` 出口左带那一段的来历）。 -/
theorem blkRev_eq (q m g : ℕ) : blkRev q m g = (blk q m g).reverse := by
  simp [blk, blkRev, List.reverse_append, List.reverse_replicate]

/-- 反向：把 `blkRev` 倒回去就是 `blk`（`cMove3_run` 收尾要用）。 -/
theorem blkRev_reverse (q m g : ℕ) : (blkRev q m g).reverse = blk q m g := by
  rw [blkRev_eq, List.reverse_reverse]

/-! ## 1. 机器 -/

/-- `cMoveδ`：`1` 起步（`hs ↦ c0`、左移）；`2` 在块内左走（`ho`/`hw` 原样写回），
读 `hz`（或别的）即停机。 -/
def cMoveδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 1 then
    (if g = hs then (2, c0, Dir.left) else (0, g, Dir.stay))
  else if s = 2 then
    (if g = ho then (2, ho, Dir.left)
     else if g = hw then (2, hw, Dir.left) else (0, g, Dir.stay))
  else (0, g, Dir.stay)

/-- 三块搬运机：左走把左带 `ho hw^g ho hw^m ho hw^q` 原样推到右带，
`hs` 那格改名 `c0` 一起推过去，停在弃置区首格 `hz`。 -/
def cMoveTM : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := cMoveδ

theorem cMoveTM_blank : cMoveTM.blank = hz := rfl

theorem cMoveTM_accept : cMoveTM.accept = 0 := rfl

theorem cMoveTM_reject : cMoveTM.reject = 0 := rfl

/-! ## 2. 四类单步 -/

/-- 起步：`hs` 改名 `c0`、左移一格（`c0` 进右带）。 -/
theorem cMove_seed (p : ΓH) (L R : List ΓH) :
    cMoveTM.step (⟨1, p :: L, hs, R⟩ : Cfg ℕ ΓH) = ⟨2, L, p, c0 :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, cMoveTM, cMoveδ]

/-- `ho` 格原样写回、左移。 -/
theorem cMove_ho (p : ΓH) (L R : List ΓH) :
    cMoveTM.step (⟨2, p :: L, ho, R⟩ : Cfg ℕ ΓH) = ⟨2, L, p, ho :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, cMoveTM, cMoveδ]

/-- `hw` 格原样写回、左移。 -/
theorem cMove_hw (p : ΓH) (L R : List ΓH) :
    cMoveTM.step (⟨2, p :: L, hw, R⟩ : Cfg ℕ ΓH) = ⟨2, L, p, hw :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, cMoveTM, cMoveδ, hw_ne_ho]

/-- 读 `hz`：停机（头不动）。 -/
theorem cMove_halt (L R : List ΓH) :
    cMoveTM.step (⟨2, L, hz, R⟩ : Cfg ℕ ΓH) = ⟨0, L, hz, R⟩ := by
  simp [TM.step, TM.halted, TM.move, cMoveTM, cMoveδ]

/-! ## 3. 走段：一趟把左带上的块格全推到右带，停在 `hz` -/

/-- 「读头在块格里（`ho`/`hw`）、左边还有整段块格 `C`、再往左是 `hz :: B`」：
`|C| + 2` 步后左边块格全部推上右带、读头停在 `hz` 上、状态 `0`。
（`C.reverse ++ d` 就是推上去的顺序：`d` 是原本被读头压着的那格。） -/
theorem cMove_walkHalt (C : List ΓH) (hC : ∀ x ∈ C, x = ho ∨ x = hw)
    (d : ΓH) (hd : d = ho ∨ d = hw) (B R : List ΓH) :
    cMoveTM.run (C.length + 2) (⟨2, C ++ (hz :: B), d, R⟩ : Cfg ℕ ΓH)
      = ⟨0, B, hz, C.reverse ++ d :: R⟩ := by
  induction C generalizing d R with
  | nil =>
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, TM.run_add]
    rw [show cMoveTM.run 1 (⟨2, ([] : List ΓH) ++ (hz :: B), d, R⟩ : Cfg ℕ ΓH)
          = ⟨2, B, hz, d :: R⟩ from by
      rw [List.nil_append]
      show cMoveTM.step (⟨2, hz :: B, d, R⟩ : Cfg ℕ ΓH) = ⟨2, B, hz, d :: R⟩
      rcases hd with rfl | rfl
      · exact cMove_ho hz B R
      · exact cMove_hw hz B R]
    rw [show cMoveTM.run 1 (⟨2, B, hz, d :: R⟩ : Cfg ℕ ΓH) = ⟨0, B, hz, d :: R⟩ from
      cMove_halt B (d :: R)]
    simp
  | cons c C' ih =>
    have hc : c = ho ∨ c = hw := hC c List.mem_cons_self
    have hC' : ∀ x ∈ C', x = ho ∨ x = hw :=
      fun x hx => hC x (List.mem_cons_of_mem c hx)
    rw [show (c :: C').length + 2 = 1 + (C'.length + 2) from by
      simp only [List.length_cons]; omega, TM.run_add]
    rw [show cMoveTM.run 1 (⟨2, (c :: C') ++ (hz :: B), d, R⟩ : Cfg ℕ ΓH)
          = ⟨2, C' ++ (hz :: B), c, d :: R⟩ from by
      rw [List.cons_append]
      show cMoveTM.step (⟨2, c :: (C' ++ (hz :: B)), d, R⟩ : Cfg ℕ ΓH)
        = ⟨2, C' ++ (hz :: B), c, d :: R⟩
      rcases hd with rfl | rfl
      · exact cMove_ho c (C' ++ (hz :: B)) R
      · exact cMove_hw c (C' ++ (hz :: B)) R]
    rw [ih hC' c hc]
    simp

/-! ## 4. ① 单块搬运 -/

/-- **单块搬运 `cMove1_run`**：左带 `ho :: hw^n`（一块：分隔符 + 块）原样搬到右带成
`hw^n ho`，块从左侧消失、读头越过它落到弃置区首格 `hz`。`n+3` 步。
（`d` 是读头原本压着的那格 —— 块串里它总落在右带最深处。） -/
theorem cMove1_run (n : ℕ) (d : ΓH) (hd : d = ho ∨ d = hw) (B R : List ΓH) :
    cMoveTM.run (n + 3)
        (⟨2, ho :: (List.replicate n hw ++ (hz :: B)), d, R⟩ : Cfg ℕ ΓH)
      = ⟨0, B, hz, List.replicate n hw ++ (ho :: (d :: R))⟩ := by
  have hC : ∀ x ∈ (ho :: List.replicate n hw : List ΓH), x = ho ∨ x = hw := by
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (List.eq_of_mem_replicate hx)
  have hw1 := cMove_walkHalt (ho :: List.replicate n hw) hC d hd B R
  rw [show (ho :: List.replicate n hw : List ΓH).length + 2 = n + 3 from by simp,
    List.cons_append] at hw1
  rw [hw1]
  simp

/-- **单块搬运不长带子**（净 `+0`）。 -/
theorem cMove1_space (n : ℕ) (d : ΓH) (hd : d = ho ∨ d = hw) (B R : List ΓH) :
    PvsNP.ChkStateH.cellCount
        (cMoveTM.run (n + 3)
          (⟨2, ho :: (List.replicate n hw ++ (hz :: B)), d, R⟩ : Cfg ℕ ΓH))
      = PvsNP.ChkStateH.cellCount
          (⟨2, ho :: (List.replicate n hw ++ (hz :: B)), d, R⟩ : Cfg ℕ ΓH) := by
  rw [cMove1_run n d hd B R]
  simp [PvsNP.ChkStateH.cellCount, List.length_append, List.length_replicate]
  omega

/-- `n = 2` 真跑：`[ho,hw,hw,hz]` 左走 5 步 ⇒ 右带 `[hw,hw,ho]`。 -/
theorem demo1 :
    cMoveTM.run 5 (⟨2, [ho, hw, hw, hz], ho, [ho]⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, [hw, hw, ho, ho, ho]⟩ := by decide

/-! ## 5. ② 三块搬运（主定理） -/

/-- **主定理 `cMove3_run`**：入口正是 `prepRun` 的出口形
（左带 = `blkRev ++ (hz :: B)`、读头压 `hs`、右带 `hm :: T`），
`q+m+g+5` 步后左带剩 `B`、读头停在 `hz`、右带逐字是
`hw^q ho hw^m ho hw^g ho ++ c0 :: hm :: T`。

`hs` 那格被改名成 `c0`、随车推到三块之后（最深端）——`hs → c0`。 -/
theorem cMove3_run (q m g : ℕ) (B T : List ΓH) :
    cMoveTM.run (q + m + g + 5)
        (⟨1, blkRev q m g ++ (hz :: B), hs, hm :: T⟩ : Cfg ℕ ΓH)
      = ⟨0, B, hz, blk q m g ++ (c0 :: (hm :: T))⟩ := by
  set C : List ΓH :=
    List.replicate g hw ++ (ho :: (List.replicate m hw ++ (ho :: List.replicate q hw))) with hCdef
  have htail : blkRev q m g = ho :: C := by
    rw [blkRev, hCdef]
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
  rw [hlen, TM.run_add]
  rw [show cMoveTM.run 1 (⟨1, blkRev q m g ++ (hz :: B), hs, hm :: T⟩ : Cfg ℕ ΓH)
        = ⟨2, C ++ (hz :: B), ho, c0 :: (hm :: T)⟩ from by
    rw [htail, List.cons_append]
    exact cMove_seed ho (C ++ (hz :: B)) (hm :: T)]
  rw [cMove_walkHalt C hCmem ho (Or.inl rfl) B (c0 :: (hm :: T))]
  have hcr : C.reverse ++ [ho] = blk q m g := by
    rw [← blkRev_reverse q m g, htail]
    exact List.reverse_cons.symm
  have hfin : C.reverse ++ (ho :: (c0 :: (hm :: T))) = blk q m g ++ (c0 :: (hm :: T)) := by
    have h1 : C.reverse ++ (ho :: (c0 :: (hm :: T))) = (C.reverse ++ [ho]) ++ (c0 :: (hm :: T)) := by
      simp
    rw [h1, hcr]
  rw [hfin]

/-- 出口命名格局（`B = []` 时就是下游能吃的带子）。 -/
def cMove3Out (q m g : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, [], hz, blk q m g ++ (c0 :: (hm :: T))⟩

/-- `B = []` 版：入口左带 = `S.reverse ++ [hz]`（弃置区只剩一格 `hz`）。 -/
theorem cMove3_final (q m g : ℕ) (T : List ΓH) :
    cMoveTM.run (q + m + g + 5)
        (⟨1, blkRev q m g ++ [hz], hs, hm :: T⟩ : Cfg ℕ ΓH)
      = cMove3Out q m g T := by
  rw [show ([hz] : List ΓH) = hz :: ([] : List ΓH) from rfl]
  exact cMove3_run q m g [] T

/-- **骨架对账**：出口左带空、读头压 `hz` —— 与 `cntRefill3` 出口 `c3Out` 逐字同骨架
（这就是 `cfgIn` 入口 `cntRev q m g ++ (hctr :: c0 :: C ++ hs :: L1)` 的**对偶形**：
块从左侧挪到右侧，读头同压 `hz`、左带同为空，只是右带内容从「乘积块」换成「三块原块」）。 -/
theorem cMove3_skeleton (q m g : ℕ) (T : List ΓH) :
    (cMove3Out q m g T).left = (CntRefill3H.c3Out q m g T).left
      ∧ (cMove3Out q m g T).head = (CntRefill3H.c3Out q m g T).head := ⟨rfl, rfl⟩


/-- **与 `cntRefill3` 链入口 `c3In` 的逐字对账**：本机出口右带 = `c3In` 右带前加一格 `hw`。
（差别只是读头停位：本机停在 `hz`，`mulTape.entry` 压在第一格 `hw` 上 ——
`c3In` 里那个 `hw^(q-1)` 就是因为那一格在头上。踢一步即接上。） -/
theorem cMove3_right_vs_c3In (q m g : ℕ) (hq : 1 ≤ q) (T : List ΓH) :
    (cMove3Out q m g T).right
      = hw :: (CntRefill3H.c3In q m g (c0 :: (hm :: T))).right := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  simp [cMove3Out, CntRefill3H.c3In, PvsNP.MulOnTapeH.entry, blk,
    List.replicate_succ (n := k) (a := hw)]

/-- **三块搬运不长带子**（`hs` 那格改名 `c0` 原样推过去，净 `+0`）。 -/
theorem cMove3_space (q m g : ℕ) (B T : List ΓH) :
    PvsNP.ChkStateH.cellCount
        (cMoveTM.run (q + m + g + 5)
          (⟨1, blkRev q m g ++ (hz :: B), hs, hm :: T⟩ : Cfg ℕ ΓH))
      = PvsNP.ChkStateH.cellCount
          (⟨1, blkRev q m g ++ (hz :: B), hs, hm :: T⟩ : Cfg ℕ ΓH) := by
  rw [cMove3_run q m g B T]
  simp [PvsNP.ChkStateH.cellCount, blk, blkRev, List.length_append, List.length_replicate]
  omega

/-- `q = m = g = 1` 真跑：8 步，右带 `hw ho hw ho hw ho c0 hm`。 -/
theorem demo3 :
    cMoveTM.run 8
        (⟨1, [ho, hw, ho, hw, ho, hw, hz], hs, [hm]⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, [hw, ho, hw, ho, hw, ho, c0, hm]⟩ := by decide

/-! ## 6. 自检：形状 / 停机态 -/

/-- 停机判据（`accept = reject = 0`）：`cMoveTM` 只有状态 `0` 是停机态。 -/
theorem cMove_halted_iff (q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    cMoveTM.halted (⟨q, l, a, r⟩ : Cfg ℕ ΓH) ↔ q = 0 := by
  show q = 0 ∨ q = 0 ↔ q = 0
  constructor
  · rintro (h | h) <;> exact h
  · exact Or.inl

end SegCMoveH
end PvsNP
