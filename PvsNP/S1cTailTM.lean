import PvsNP.Fetch3H
import PvsNP.SpaceBound

/-!
# G5p2 / S1c：表段尾 `hw^g z` 读取机 `s1cTailTM`

查表链的最后一小段：`fetch3H`（`skipMulTM ▸ read3TM`）跑完，读头已经压在
**表项三元组之后的那个位置**上，状态是 `read3TM` 的停机态 `3`。本文件从这个位置
**接着读一段 `hw^g z`**（`g` = 一元值、`z` = 段尾标记），把 `hw` 改写成 `o`，
停机时按 `Read3TM` 的同一套出口约定交出去（值在左带、最近优先）：

```
入口（= fetch3H 的出口）：cfH 3 L (hw^g z ++ rest)
出口：                    cfH 4 (z o^g L) rest
```

## 与任务卡描述的差异（**以代码为准**，如实记录）

任务卡说「从 `fetch3H` 的出口**继续走到**表段尾」。实际代码里（`Fetch3H.fetch3H_run`）
出口形态是

    cfH 3 (out3 a b c (…)) rest

即读头**已经**停在 `rest` 首格上（`rest` = 表区里该项之后的所有内容）。也就是说
「走到表段尾」这一步在 `fetch3H` 里已经做完了：**它读的最后一块的段尾 `z` 之后就是
`rest` 首格**。所以本机不需要行走相，只需要「读一段」；若调用方要读的是表区最末那一段，
把 `rest` 实例化成 `hw^g z ++ rest'` 即可（`s1cTail_after_fetch3H` 就是这么写的）。

另外，`NOTES_STEPMACHINE_DESIGN.md` 里表区每项是 `三个 hw^v z 块`（`q'`/`g'`/`dir`），
所以本机读的这段 `hw^g z` **不是**第四列：它是「表区尾部的独立一段」（索引区的
`hw^g z` 尾巴、或调用方摆在表后的尾部记录）。本机只做一件事：读一元的 `g`、
保留标记 `z`，不谈语义。方向/新状态已经由 `read3TM` 的三个 `o` 块给出。

## 状态（2 个，**故意从 `3` 起**）

* `3` = 读块中（**逐字等于 `fetch3H` 的出口态**，所以入口配置可以原样喂进来）；
* `4` = 停机（`accept = reject = 4`）。

状态编号是**刻意**选的：`fetch3H` 出口的 `state` 就是 `3`，本机 `start` 也是 `3`，
于是「入口 = `fetch3H` 的出口」是一条 `rfl` 级别的对齐，不需要任何状态翻译。

## 步数与空间

* 步数：`g + 1`（`g` 步改写 + 1 步收段尾）。
* 空间：块从右带搬到左带，**格数不变**（`rest` 非空时 `totalLen` 严格相等）；
  空尾时 `move right` 补一格空白，通用界 `run_totalLen_le` 给 `≤ 入口 + (g+1)`。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound`（`Classical.choice` 未用）。

## 链上位置

* **吃**：`Fetch3H.fetch3H_run`（入口逐字对齐它的出口）；块形状沿用
  `SkipMul.blk`（= `hw^g z`）、出口沿用 `Read3TM.out3` 的最近优先约定。
* **被吃**：`PvsNP/PatchSymTM.lean`（S4，写符号 + 挪头标）—— 它拿 `read3TM` 的三个 `o`
  块做事，本机补上的这段 `hw^g z` 是它同一侧（表区右侧）可读的最后一段输入。
-/

set_option autoImplicit false

namespace PvsNP
namespace S1cTail

open PvsNP.HeadTM3
open PvsNP.Read3TM (out3)
open PvsNP.SkipMul (blk cntSteps cntRev)
open PvsNP.SkipMul (segsH)
open PvsNP.SkipTM (skipSteps)
open PvsNP.SkipDyn (hctr)

set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

/-- 转移：`4` 停机不动；读 `hw` 写 `o` 右移（留在 `3`）；否则是段尾 `z`，原样写回、
右移、转 `4`（停机）。 -/
def s1cTailδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 4 then (4, g, Dir.stay)
  else if g = hw then (3, ho, Dir.right)
  else (4, g, Dir.right)

/-- 表段尾 `hw^g z` 读取机：`start = 3` 与 `fetch3H` 出口态逐字相同。 -/
def s1cTailTM : TM ℕ ΓH where
  start := 3
  accept := 4
  reject := 4
  blank := hz
  inp := inpB
  δ := s1cTailδ

theorem s1cTailTM_blank : s1cTailTM.blank = hz := rfl

/-- 精确步数：`g + 1`（`g` 步改写 + 1 步收段尾）。 -/
def s1cTailSteps (g : ℕ) : ℕ := g + 1

theorem s1cTailSteps_eq (g : ℕ) : s1cTailSteps g = g + 1 := rfl

/-! ## 2. 转移引理 -/

theorem d3_hw : s1cTailTM.δ 3 hw = (3, ho, Dir.right) := by
  have h : (3 : ℕ) ≠ 4 := by decide
  simp [s1cTailTM, s1cTailδ, h]

theorem d3_z : s1cTailTM.δ 3 hz = (4, hz, Dir.right) := by
  have h : (3 : ℕ) ≠ 4 := by decide
  have h2 : hz ≠ hw := hz_ne_hw
  simp [s1cTailTM, s1cTailδ, h, h2]

/-- 停机态固定点（任意符号）。 -/
theorem d4_halt (g : ΓH) : s1cTailTM.δ 4 g = (4, g, Dir.stay) := by
  simp [s1cTailTM, s1cTailδ]

/-! ## 3. 单步 -/

/-- 单步：读 `hw`，写 `o`，右移，状态仍是 `3`。 -/
theorem step_hw (L u : List ΓH) :
    s1cTailTM.run 1 (cfH 3 L (hw :: u)) = cfH 3 (ho :: L) u := by
  rw [cfH_cons, stepGen s1cTailTM 3 3 hw ho Dir.right (by decide) (by decide) d3_hw L u]
  cases u with
  | nil => simp [TM.move, cfH, s1cTailTM_blank]
  | cons b u' => simp [TM.move, cfH]

/-- 单步：读到段尾 `z`，原样写回、右移、停到 `4`。 -/
theorem step_z (L t : List ΓH) :
    s1cTailTM.run 1 (cfH 3 L (hz :: t)) = cfH 4 (hz :: L) t := by
  rw [cfH_cons]
  exact stepGen_stop s1cTailTM 3 4 hz (by decide) (by decide) s1cTailTM_blank d3_z L t

/-! ## 4. 扫一段 `hw^g z` -/

/-- **块内扫描**（对 `g` 归纳）：从状态 `3`、左带 `L`、右带 `hw^g z :: t` 出发，
`g + 1` 步后停在状态 `4`，左带 `z o^g L`，读头在 `t` 首格。 -/
theorem scanHW :

    ∀ (g : ℕ) (L t : List ΓH),
      s1cTailTM.run (g + 1) (cfH 3 L (List.replicate g hw ++ hz :: t))
        = cfH 4 (hz :: (List.replicate g ho ++ L)) t
  | 0, L, t => by
    show s1cTailTM.run 1 (cfH 3 L (hz :: t)) = cfH 4 (hz :: L) t
    exact step_z L t
  | g + 1, L, t => by
    have hsplit : List.replicate (g + 1) hw ++ hz :: t
        = hw :: (List.replicate g hw ++ hz :: t) := by
      rw [List.replicate_succ]
      rfl
    rw [hsplit,
      show g + 1 + 1 = 1 + (g + 1) from by omega,
      TM.run_add (M := s1cTailTM) 1 (g + 1),
      step_hw L (List.replicate g hw ++ hz :: t),
      scanHW g (ho :: L) t,
      rep_cons_append]

/-! ## 5. 主规格 -/

/-- **主规格 `s1cTail_run`**：右带 `blk g ++ rest`（= `hw^g z` 接尾巴），
`s1cTailSteps g = g + 1` 步后停在状态 `4`（停机），左带 `z o^g L`，读头在 `rest` 首格
（`rest = []` 时是空白格）。形态与 `Read3TM.out3` 的最近优先约定一致。 -/
theorem s1cTail_run (g : ℕ) (L rest : List ΓH) :
    s1cTailTM.run (s1cTailSteps g) (cfH 3 L (blk g ++ rest))
      = cfH 4 (hz :: (List.replicate g ho ++ L)) rest := by
  have hblk : blk g ++ rest = List.replicate g hw ++ hz :: rest := by
    simp [blk]
  rw [hblk, s1cTailSteps_eq]
  exact scanHW g L rest

/-- 停机判据：跑完 `s1cTailSteps g` 步后状态是 `4 = accept = reject`。 -/
theorem s1cTail_halt (g : ℕ) (L rest : List ΓH) :
    (s1cTailTM.run (s1cTailSteps g) (cfH 3 L (blk g ++ rest))).state = 4 := by
  rw [s1cTail_run]
  cases rest with
  | nil => rfl
  | cons x r => rfl

/-- **整条带子（左→右）**：读头右侧还有内容时，带子 = `L.reverse ++ o^g z ++ x :: r`。 -/
theorem s1cTail_tape (g : ℕ) (L : List ΓH) (x : ΓH) (r : List ΓH) :
    tapeBits (s1cTailTM.run (s1cTailSteps g) (cfH 3 L (blk g ++ x :: r)))
      = L.reverse ++ (List.replicate g ho ++ hz :: x :: r) := by
  rw [s1cTail_run, tapeBits_cons]
  simp [List.append_assoc]

/-- 空尾版：读头落在空白格上，带子末尾是「段尾 `z` + 空白格」两个 `hz`（`tapeBits_nil` 的惯例）。 -/
theorem s1cTail_tape_nil (g : ℕ) (L : List ΓH) :
    tapeBits (s1cTailTM.run (s1cTailSteps g) (cfH 3 L (blk g)))
      = L.reverse ++ (List.replicate g ho ++ [hz, hz]) := by
  rw [show blk g = blk g ++ ([] : List ΓH) from (List.append_nil _).symm, s1cTail_run,
    tapeBits_nil]
  simp [List.reverse_cons, List.reverse_append, List.append_assoc]

/-! ## 6. 接 `fetch3H`：整条链一条定理 -/

/-- **链上接口**：入口逐字取 `Fetch3H.fetch3H_run` 的左端（状态 `3`、表项三块已读成 `o`、
右带 = `hw^sg z ++ rest`），跑完本机后停到 `4`，左带 = `z o^sg` 接在 `out3 a b c …` 前面。

步数闭式：

    (cntSteps q m g + skipSteps (pre.take (3*(q*m+g)))) + ((a+1)+(b+1)+(c+1)) + (sg+1)

（三段：计数器定位 + 读三元组 + 读尾巴；`sg` 是尾部那段的一元值）。 -/
theorem s1cTail_after_fetch3H (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest : List ΓH) (a b c sg : ℕ) :
    s1cTailTM.run (s1cTailSteps sg)
      (PvsNP.Read3TM.read3TM.run (((a + 1) + (b + 1) + (c + 1)))
        (PvsNP.SkipMul.skipMulTM.run
          (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
          ⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH (pre ++ [a, b, c]) ++ (blk sg ++ rest)⟩))
      = cfH 4 (hz :: (List.replicate sg ho ++ out3 a b c
          ((segsH (pre.take (3 * (q * m + g)))).reverse ++
            (List.replicate ((cntRev q m g).length + 1) hx ++ (hctr :: L0))))) rest := by
  rw [PvsNP.Fetch3H.fetch3H_run q m g hk pre hpre L0 (blk sg ++ rest) a b c]
  exact s1cTail_run sg _ rest

/-- 链上停机判据：整条链（`fetch3H` 出口 + 尾读）跑完落在停机态 `4`。 -/
theorem s1cTail_after_fetch3H_halt (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest : List ΓH) (a b c sg : ℕ) :
    (s1cTailTM.run (s1cTailSteps sg)
      (PvsNP.Read3TM.read3TM.run (((a + 1) + (b + 1) + (c + 1)))
        (PvsNP.SkipMul.skipMulTM.run
          (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
          ⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH (pre ++ [a, b, c]) ++ (blk sg ++ rest)⟩))).state
      = 4 := by
  rw [s1cTail_after_fetch3H q m g hk pre hpre L0 rest a b c sg]
  cases rest with
  | nil => rfl
  | cons x r => rfl

/-! ## 7. 空间界 -/

open PvsNP.SpaceBound (totalLen run_totalLen_le)

/-- `totalLen` 在 `cfH` 的 cons 形态上就是 `|左带| + 1 + |右带|`。 -/
theorem totalLen_cfH_cons (q : ℕ) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    totalLen (cfH q L (a :: r)) = L.length + 1 + r.length := rfl

/-- **零增长**（`rest` 非空）：块从右带原格搬到左带，`totalLen` 严格相等。 -/
theorem s1cTail_totalLen (g : ℕ) (L : List ΓH) (x : ΓH) (r : List ΓH) :
    totalLen (s1cTailTM.run (s1cTailSteps g) (cfH 3 L (blk g ++ x :: r)))
      = totalLen (cfH 3 L (blk g ++ x :: r)) := by
  rw [s1cTail_run]
  cases g with
  | zero =>
    rw [show blk 0 ++ x :: r = hz :: x :: r from rfl, totalLen_cfH_cons, totalLen_cfH_cons]
    simp
    omega
  | succ k =>
    rw [show blk (k + 1) ++ x :: r
        = hw :: (List.replicate k hw ++ hz :: x :: r) from by
      rw [blk, List.append_assoc, List.replicate_succ]
      rfl,
      totalLen_cfH_cons, totalLen_cfH_cons]
    simp [List.length_append, List.length_replicate]
    omega

/-- **通用空间界**：全程 `totalLen ≤ 入口 totalLen + (g + 1)`（空尾补一格空白的唯一来源）。 -/
theorem s1cTail_space_le (g : ℕ) (L rest : List ΓH) :
    totalLen (s1cTailTM.run (s1cTailSteps g) (cfH 3 L (blk g ++ rest)))
      ≤ totalLen (cfH 3 L (blk g ++ rest)) + s1cTailSteps g := by
  rw [s1cTailSteps_eq]
  exact run_totalLen_le s1cTailTM (g + 1) _

/-! ## 8. `decide` 小实例 -/

/-- `g = 2`：`hw hw z` 读成 `o o z`。 -/
theorem demo_s1cTail :
    s1cTailTM.run (s1cTailSteps 2) (cfH 3 [] [hw, hw, hz, hz])
      = cfH 4 [hz, ho, ho] [hz] := by
  decide

/-- 同一条用主规格验一遍（步数闭式 `2 + 1 = 3`）。 -/
theorem demo_s1cTail_run :
    s1cTailTM.run (s1cTailSteps 2) (cfH 3 [] (blk 2 ++ [hz])) = cfH 4 [hz, ho, ho] [hz] := by
  rw [s1cTail_run]
  rfl

end S1cTail
end PvsNP

#print axioms PvsNP.S1cTail.d3_hw
#print axioms PvsNP.S1cTail.d3_z
#print axioms PvsNP.S1cTail.d4_halt
#print axioms PvsNP.S1cTail.step_hw
#print axioms PvsNP.S1cTail.step_z
#print axioms PvsNP.S1cTail.scanHW
#print axioms PvsNP.S1cTail.s1cTail_run
#print axioms PvsNP.S1cTail.s1cTail_halt
#print axioms PvsNP.S1cTail.s1cTail_tape
#print axioms PvsNP.S1cTail.s1cTail_tape_nil
#print axioms PvsNP.S1cTail.s1cTail_after_fetch3H
#print axioms PvsNP.S1cTail.s1cTail_after_fetch3H_halt
#print axioms PvsNP.S1cTail.s1cTail_totalLen
#print axioms PvsNP.S1cTail.s1cTail_space_le
#print axioms PvsNP.S1cTail.demo_s1cTail
#print axioms PvsNP.S1cTail.demo_s1cTail_run
