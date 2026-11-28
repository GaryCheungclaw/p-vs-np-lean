import PvsNP.CarryBackRead3
import PvsNP.S1cTailTM

/-!
# S3 回填（ΓH）· 链上接线：`read3` / `s1cTail` 出口 ▸ `cbTM` 一路到配置段右墙 `hs`

## 判断（先核过再动手）

`PvsNP/CarryBack.lean`（`walkGen`）和 `PvsNP/CarryBackCfg.lean`（`carryToCfg` /
`carryToCfg_tape` / `carryToCfg_halt`）**已经**是 ΓH（`ΓH = Fin 10`）、步数精确、
出口逐字的完整件；`PvsNP/CarryBackRead3.lean` 已经把 `read3TM` 的出口接到 `cbTM`，
但只走到计数器墙 `hm` 就停了（`read3_then_carry`）。

缺的**不是机器、也不是主规格**，而是**链上的入口/出口约定**：

* 入口：实际链（`S1cTail.s1cTail_after_fetch3H`）的出口是**状态 `4`、左带
  `z o^g L`、读头在 `rest` 首格**，形状和 `read3TM` 的出口（`cfH 3 (out3 …)`）不同；
* 出口：下游（S4 的「写符号 + 挪头标」那两件，尚未建）要的是**停在配置段右墙 `hs`、带子原样**
  —— 即 `carryToCfg` 的出口，而不是 `walkGen` 停在 `hm` 的中间站。

所以本件只做三件事（**不重造已有件、不改旧文件**）：

1. `read3` 出口 ▸ 全程回填到 `hs`（把 `CarryBackRead3` 的中间站延长到 `carryToCfg`）；
2. `s1cTail` 出口 ▸ 全程回填到 `hs`（现在的链实际用的入口）；
3. 整条 `fetch3H ▸ read3 ▸ s1cTail ▸ cbTM` 的合并闭式 + 空间账（带长全程不增）。

## 链上位置

* **吃**：`S1cTail.s1cTail_after_fetch3H`（状态 `4`、左带 `z o^sg ++ out3 a b c (…)`）
  与 `CarryBackRead3.read3Run`（状态 `3`、左带 `out3 a b c (…)`）。
* **被吃**：`PvsNP/PatchSymTM.lean`（S4：写符号 + 挪头标）—— 它从配置段右墙 `hs`
  起向内找头标格；本件保证「头标格 / 状态块 / 格块原样在带子上，读头压在 `hs`」。

## 几何

入口（以 `s1cTail` 为例）左带（`cfH` 最近优先序）：

```
L  =  X ++ hm :: c0 :: C ++ hs :: L1     -- X = 表段痕迹（z o^g ++ read3 前缀 + 擦痕）
```

`hm` 是计数器左墙（`SkipDyn.hctr`），`c0 :: C` 是配置段内容（状态块 + 格块），
`hs` 是配置段右墙。回填左行时只搬格子、不改写符号，于是

```
A  =  z o^g ++ X    （= 入口左带里 `hm` 之前的所有格子）
```

步数闭式（`|tbl|`、`|cfg|` 对固定机器是常数，无 big-O）：回填支腿 `|A| + |C| + 4`，
整链（`fetch3H` 出口起算）见 `s1cTail_after_fetch3H_carry_steps`。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound`。
-/

set_option autoImplicit false

namespace PvsNP
namespace CarryBackH

open PvsNP.HeadTM3
open PvsNP.CarryBack (cbTM walkGen carryToCfg carryToCfg_tape carryToCfg_halt)
open PvsNP.CarryBackRead3 (hand pre3 trail read3Run read3Run_spec out3_eq pre3_length
  hm_notMem_pre3 hm_notMem_pre3trail)
open PvsNP.Read3TM (out3)
open PvsNP.S1cTail (s1cTailTM s1cTailSteps s1cTail_run s1cTailSteps_eq s1cTail_after_fetch3H)
open PvsNP.SkipMul (blk segsH cntRev cntSteps)
open PvsNP.SkipTM (skipSteps)
open PvsNP.SkipDyn (hctr)

set_option maxHeartbeats 1000000

/-! ## 0. 成员小件（`hm` 不在表段痕迹里） -/

/-- `hm ∉ hw^n`。 -/
theorem hm_notMem_rep_hw (n : ℕ) : hm ∉ List.replicate n hw :=
  fun h => hw_ne_hm (List.eq_of_mem_replicate h).symm

/-- `hm ∉ ho^n`。 -/
theorem hm_notMem_rep_ho (n : ℕ) : hm ∉ List.replicate n ho :=
  fun h => ho_ne_hm (List.eq_of_mem_replicate h).symm

/-- `hm ∉ hx^n`。 -/
theorem hm_notMem_rep_hx (n : ℕ) : hm ∉ List.replicate n hx :=
  fun h => hm_ne_hx (List.eq_of_mem_replicate h)

/-- `hm ∉ segsH tbl`（`segsH` 只出现 `hw` / `hz`）。 -/
theorem hm_notMem_segsH : ∀ tbl : List ℕ, hm ∉ segsH tbl
  | [] => by simp [segsH]
  | v :: vs => by
    rw [PvsNP.SkipMul.segsH_cons]
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hm_notMem_rep_hw v h
    rcases List.mem_cons.mp h with h | h
    · exact hm_ne_hz h
    · exact hm_notMem_segsH vs h

/-! ## 1. 入口一：`s1cTail` 出口（状态 `4`、左带 `z o^g L`） -/

/-- **回填支腿（`s1cTail` 出口起）**：入口左带 `X ++ hm :: c0 :: C ++ hs :: L1`
（`X` = 表段痕迹），`s1cTail` 先读一段 `hw^g z`（`g + 1` 步），左带变成
`A ++ hm :: c0 :: C ++ hs :: L1`（`A = z o^g ++ X`）；`cbTM` 再左行 `|A| + |C| + 4` 步，
停在配置段右墙 `hs`（状态 `2`）。

合并步数写成一条闭式：`2 * (g + 1) + |X| + |C| + 4`
（= `s1cTailSteps g + (|A| + |C| + 4)`，见 `s1cTail_carry_steps`）。 -/
theorem s1cTail_carry (g : ℕ) (X : List ΓH) (hX : hm ∉ X)
    (a : ΓH) (ha : a ≠ hm) (c0 : ΓH) (hc0 : c0 ≠ hs)
    (C : List ΓH) (hC : hs ∉ C) (L1 t : List ΓH) :
    cbTM.run (g + X.length + C.length + 5)
      (hand 0 (s1cTailTM.run (s1cTailSteps g)
        (cfH 3 (X ++ (hm :: c0 :: (C ++ (hs :: L1)))) (blk g ++ a :: t))))
      = ⟨2, L1, hs, C.reverse ++ (c0 :: (hm :: ((hz :: (List.replicate g ho ++ X)).reverse ++ a :: t)))⟩ := by
  rw [s1cTail_run, hand, cfH_cons]
  have hA : hm ∉ hz :: (List.replicate g ho ++ X) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hm_ne_hz h
    rcases List.mem_append.mp h with h | h
    · exact hm_notMem_rep_ho g h
    · exact hX h
  have hshape :
      hz :: (List.replicate g ho ++ (X ++ (hm :: c0 :: (C ++ (hs :: L1)))))
        = (hz :: (List.replicate g ho ++ X)) ++ (hm :: c0 :: (C ++ (hs :: L1))) := by
    simp [List.append_assoc]
  rw [show g + X.length + C.length + 5
      = (hz :: (List.replicate g ho ++ X)).length + C.length + 4 from by
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega,
    hshape]
  exact carryToCfg (hz :: (List.replicate g ho ++ X)) hA a ha c0 hc0 C hC L1 t

/-- 支腿步数拆开看：`s1cTailSteps g + (|A| + |C| + 4)`，`A = z o^g ++ X`。 -/
theorem s1cTail_carry_steps (g : ℕ) (X C : List ΓH) :
    s1cTailSteps g + ((hz :: (List.replicate g ho ++ X)).length + C.length + 4)
      = 2 * (g + 1) + X.length + C.length + 4 := by
  rw [s1cTailSteps_eq]
  simp only [List.length_cons, List.length_append, List.length_replicate]
  omega

/-- 出口整条带子（左→右）：`L1^rev ++ hs ++ (C^rev ++ c0 :: hm :: A^rev ++ a :: t)`。 -/
theorem s1cTail_carry_tape (g : ℕ) (X : List ΓH) (hX : hm ∉ X)
    (a : ΓH) (ha : a ≠ hm) (c0 : ΓH) (hc0 : c0 ≠ hs)
    (C : List ΓH) (hC : hs ∉ C) (L1 t : List ΓH) :
    tapeBits (cbTM.run (g + X.length + C.length + 5)
      (hand 0 (s1cTailTM.run (s1cTailSteps g)
        (cfH 3 (X ++ (hm :: c0 :: (C ++ (hs :: L1)))) (blk g ++ a :: t)))))
      = L1.reverse ++ hs :: (C.reverse ++
          (c0 :: (hm :: ((hz :: (List.replicate g ho ++ X)).reverse ++ a :: t)))) := by
  rw [s1cTail_carry g X hX a ha c0 hc0 C hC L1 t]
  rfl

/-- 停机判据：出口状态 `2 = accept = reject`。 -/
theorem s1cTail_carry_halt (g : ℕ) (X : List ΓH) (hX : hm ∉ X)
    (a : ΓH) (ha : a ≠ hm) (c0 : ΓH) (hc0 : c0 ≠ hs)
    (C : List ΓH) (hC : hs ∉ C) (L1 t : List ΓH) :
    (cbTM.run (g + X.length + C.length + 5)
      (hand 0 (s1cTailTM.run (s1cTailSteps g)
        (cfH 3 (X ++ (hm :: c0 :: (C ++ (hs :: L1)))) (blk g ++ a :: t))))).state = 2 := by
  rw [s1cTail_carry g X hX a ha c0 hc0 C hC L1 t]

/-! ## 2. 入口二：`read3TM` 出口（状态 `3`、左带 `out3 a b c L`） -/

/-- **回填支腿（`read3` 出口起）**：`CarryBackRead3.read3_then_carry` 只到 `hm`；
这里接到 `carryToCfg`，一路停到配置段右墙 `hs`。

入口 `read3Run a b c (X ++ hm :: c0 :: C ++ hs :: L1) (x :: r)`，
出口状态 `2`、读头在 `hs`、带子原样（表项 `hw → o` 已落位）。 -/
theorem read3_then_carryCfg (a b c : ℕ) (X : List ΓH) (hX : hm ∉ X)
    (x : ΓH) (hx' : x ≠ hm) (c0 : ΓH) (hc0 : c0 ≠ hs)
    (C : List ΓH) (hC : hs ∉ C) (L1 r : List ΓH) :
    cbTM.run ((pre3 a b c ++ X).length + C.length + 4)
      (hand 0 (read3Run a b c (X ++ (hm :: c0 :: (C ++ (hs :: L1)))) (x :: r)))
      = ⟨2, L1, hs, C.reverse ++ (c0 :: (hm :: ((pre3 a b c ++ X).reverse ++ x :: r)))⟩ := by
  rw [read3Run_spec, hand, cfH_cons]
  have hA : hm ∉ pre3 a b c ++ X := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hm_notMem_pre3 a b c h
    · exact hX h
  rw [show out3 a b c (X ++ (hm :: c0 :: (C ++ (hs :: L1))))
      = (pre3 a b c ++ X) ++ (hm :: c0 :: (C ++ (hs :: L1))) from by
    rw [out3_eq, List.append_assoc]]
  exact carryToCfg (pre3 a b c ++ X) hA x hx' c0 hc0 C hC L1 r

/-- `read3` 出口起的整段步数闭式：读三元组 `(a+1)+(b+1)+(c+1)` + 回填 `|A| + |C| + 4`
= `2((a+1)+(b+1)+(c+1)) + |X| + |C| + 4`。 -/
theorem read3_then_carryCfg_steps (a b c : ℕ) (X C : List ΓH) :
    ((a + 1) + (b + 1) + (c + 1)) + ((pre3 a b c ++ X).length + C.length + 4)
      = 2 * ((a + 1) + (b + 1) + (c + 1)) + X.length + C.length + 4 := by
  rw [List.length_append, pre3_length]
  omega

/-- 出口整条带子（左→右）。 -/
theorem read3_then_carryCfg_tape (a b c : ℕ) (X : List ΓH) (hX : hm ∉ X)
    (x : ΓH) (hx' : x ≠ hm) (c0 : ΓH) (hc0 : c0 ≠ hs)
    (C : List ΓH) (hC : hs ∉ C) (L1 r : List ΓH) :
    tapeBits (cbTM.run ((pre3 a b c ++ X).length + C.length + 4)
      (hand 0 (read3Run a b c (X ++ (hm :: c0 :: (C ++ (hs :: L1)))) (x :: r))))
      = L1.reverse ++ hs :: (C.reverse ++
          (c0 :: (hm :: ((pre3 a b c ++ X).reverse ++ x :: r)))) := by
  rw [read3_then_carryCfg a b c X hX x hx' c0 hc0 C hC L1 r]
  rfl

/-- 特别地 `X = trail tbl q`（`CarryBackRead3` 的去程轨迹）时步数与原口径一致：
`2((a+1)+(b+1)+(c+1)) + skipSteps (tbl.take q) + q + |C| + 4`。 -/
theorem read3_then_carryCfg_steps_trail (a b c : ℕ) (tbl : List ℕ) (q : ℕ) (C : List ΓH) :
    ((a + 1) + (b + 1) + (c + 1)) + ((pre3 a b c ++ trail tbl q).length + C.length + 4)
      = 2 * ((a + 1) + (b + 1) + (c + 1)) + skipSteps (tbl.take q) + q + C.length + 4 := by
  rw [List.length_append, pre3_length, PvsNP.CarryBackRead3.trail_length]
  omega

/-! ## 3. 整链：`fetch3H ▸ read3 ▸ s1cTail ▸ cbTM` -/

/-- S1c 链上「`hm` 之前的一切」：`read3` 前缀 + 段尾 `o^g z` 之外的表段痕迹 + 计数器擦痕。
（`s1cTail` 的 `L` 是 `read3` 的输出前缀，所以痕迹从 `out3` 的「外」开始。） -/
def trailH (q m g : ℕ) (pre : List ℕ) : List ΓH :=
  (segsH (pre.take (3 * (q * m + g)))).reverse ++
    List.replicate ((cntRev q m g).length + 1) hx

theorem hm_notMem_trailH (q m g : ℕ) (pre : List ℕ) : hm ∉ trailH q m g pre := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact hm_notMem_segsH _ (List.mem_reverse.mp h)
  · exact hm_notMem_rep_hx _ h

theorem hm_notMem_pre3_trailH (a b c : ℕ) (q m g : ℕ) (pre : List ℕ) :
    hm ∉ pre3 a b c ++ trailH q m g pre := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact hm_notMem_pre3 a b c h
  · exact hm_notMem_trailH q m g pre h

/-- **整链主定理**：从 `fetch3H` 的出口（状态 `3`、表项三块已读成 `o`、右带
`hw^sg z ++ rest`）起，`s1cTail` 读尾巴、`cbTM` 回填到配置段右墙 `hs`。

出口逐字：状态 `2`、读头在 `hs`、`L1` 之外全在右带（`s1cTail` 写的 `z o^sg`
与 `read3` 的三个 `o` 块按原样落在回程轨迹里）。

步数（三段相加，见 `s1cTail_after_fetch3H_carry_steps`）：

    cntSteps q m g + skipSteps (pre.take (3*(q*m+g))) + ((a+1)+(b+1)+(c+1)) + (sg+1)
      + (|A| + |C| + 4),      A = z o^sg ++ pre3 a b c ++ trailH q m g pre -/
theorem s1cTail_after_fetch3H_carry (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (a b c sg : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C) (L1 : List ΓH)
    (hd : ΓH) (hd_ne : hd ≠ hm) (rest : List ΓH) :
    cbTM.run (sg + (pre3 a b c ++ trailH q m g pre).length + C.length + 5)
      (hand 0 (s1cTailTM.run (s1cTailSteps sg)
        (PvsNP.Read3TM.read3TM.run (((a + 1) + (b + 1) + (c + 1)))
          (PvsNP.SkipMul.skipMulTM.run
            (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
            ⟨1, cntRev q m g ++ (hctr :: (c0 :: C ++ hs :: L1)), hz,
              segsH (pre ++ [a, b, c]) ++ (blk sg ++ (hd :: rest))⟩))))
      = ⟨2, L1, hs, C.reverse ++ (c0 :: (hm ::
          ((hz :: (List.replicate sg ho ++ (pre3 a b c ++ trailH q m g pre))).reverse
            ++ hd :: rest)))⟩ := by
  rw [s1cTail_after_fetch3H q m g hk pre hpre (c0 :: C ++ hs :: L1) (hd :: rest) a b c sg]
  have hA : hm ∉ hz :: (List.replicate sg ho ++ (pre3 a b c ++ trailH q m g pre)) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hm_ne_hz h
    rcases List.mem_append.mp h with h | h
    · exact hm_notMem_rep_ho sg h
    · exact hm_notMem_pre3_trailH a b c q m g pre h
  have hshape :
      hz :: (List.replicate sg ho ++ (out3 a b c
        ((segsH (pre.take (3 * (q * m + g)))).reverse ++
          (List.replicate ((cntRev q m g).length + 1) hx ++ (hctr :: (c0 :: C ++ hs :: L1))))))
        = (hz :: (List.replicate sg ho ++ (pre3 a b c ++ trailH q m g pre)))
            ++ (hm :: c0 :: (C ++ (hs :: L1))) := by
    simp [out3_eq, trailH, List.append_assoc, hctr]
  rw [hand, cfH_cons, hshape]
  rw [show sg + (pre3 a b c ++ trailH q m g pre).length + C.length + 5
      = (hz :: (List.replicate sg ho ++ (pre3 a b c ++ trailH q m g pre))).length
          + C.length + 4 from by
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega]
  exact carryToCfg (hz :: (List.replicate sg ho ++ (pre3 a b c ++ trailH q m g pre))) hA
    hd hd_ne c0 hc0 C hC L1 rest

/-- 整链步数闭式：三段（计数器定位 + 读三元组 + 读尾巴）+ 回填。 -/
theorem s1cTail_after_fetch3H_carry_steps (q m g : ℕ) (pre : List ℕ) (a b c sg : ℕ)
    (C : List ΓH) :
    (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        + ((a + 1) + (b + 1) + (c + 1)) + (sg + 1)
        + ((pre3 a b c ++ trailH q m g pre).length + C.length + 4)
      = cntSteps q m g + skipSteps (pre.take (3 * (q * m + g)))
        + 2 * ((a + 1) + (b + 1) + (c + 1)) + (sg + 1)
        + (trailH q m g pre).length + C.length + 4 := by
  rw [List.length_append, pre3_length]
  omega

/-! ## 4. 空间账：全程带长不增（`+0`），只用 `totalLen` 的通用增长件夹端点 -/

open PvsNP.SpaceBound (totalLen run_totalLen_le)

/-- `totalLen` 在 `carryToCfg` 的入口形态上（逐字定义）。 -/
theorem totalLen_carry_in (A C L1 t : List ΓH) (a c0 : ΓH) :
    totalLen ⟨0, A ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩
      = A.length + C.length + L1.length + t.length + 4 := by
  simp [totalLen, List.length_append]
  omega

/-- **端点精确相等**：回填前后 `totalLen` 一模一样（只搬格子、不改写）。 -/
theorem carryToCfg_totalLen (A : List ΓH) (hA : hm ∉ A) (a : ΓH) (ha : a ≠ hm)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C) (L1 t : List ΓH) :
    totalLen (cbTM.run (A.length + C.length + 4)
      ⟨0, A ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩)
      = totalLen ⟨0, A ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩ := by
  rw [carryToCfg A hA a ha c0 hc0 C hC L1 t, totalLen_carry_in]
  simp [totalLen, List.length_append, List.length_reverse]
  omega

/-- **全程界**（`s1cTail` 出口起）：任何中间时刻 `totalLen ≤ 入口 + T`
（`T` 是回填支腿步数；对固定机器是 `O(|tbl| + |cfg|)` 的常数）。 -/
theorem s1cTail_carry_space_le (g : ℕ) (X : List ΓH) (hX : hm ∉ X)
    (a : ΓH) (ha : a ≠ hm) (c0 : ΓH) (hc0 : c0 ≠ hs)
    (C : List ΓH) (hC : hs ∉ C) (L1 t : List ΓH) (t' : ℕ)
    (ht' : t' ≤ g + X.length + C.length + 5) :
    totalLen (cbTM.run t' (hand 0 (s1cTailTM.run (s1cTailSteps g)
        (cfH 3 (X ++ (hm :: c0 :: (C ++ (hs :: L1)))) (blk g ++ a :: t)))))
      ≤ totalLen (hand 0 (s1cTailTM.run (s1cTailSteps g)
        (cfH 3 (X ++ (hm :: c0 :: (C ++ (hs :: L1)))) (blk g ++ a :: t))))
        + (g + X.length + C.length + 5) := by
  exact le_trans (run_totalLen_le cbTM t' _) (by omega)

/-- 同一界改用「入口 = 回填起点的配置」（`s1cTail` 已跑完），常数 `= 0`：
带长在整个回填过程里恰好不变。 -/
theorem s1cTail_carry_totalLen (g : ℕ) (X : List ΓH) (hX : hm ∉ X)
    (a : ΓH) (ha : a ≠ hm) (c0 : ΓH) (hc0 : c0 ≠ hs)
    (C : List ΓH) (hC : hs ∉ C) (L1 t : List ΓH) :
    totalLen (cbTM.run (g + X.length + C.length + 5)
      (hand 0 (s1cTailTM.run (s1cTailSteps g)
        (cfH 3 (X ++ (hm :: c0 :: (C ++ (hs :: L1)))) (blk g ++ a :: t)))))
      = totalLen ⟨0, (hz :: (List.replicate g ho ++ X)) ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩ := by
  rw [s1cTail_carry g X hX a ha c0 hc0 C hC L1 t, totalLen_carry_in]
  simp [totalLen, List.length_append, List.length_reverse]
  omega

/-! ## 5. 小规模真跑（`decide`） -/

/-- 全程实例：`hw z` 读成 `o z`（2 步），再从 `[hz,ho]` 左行 6 步，停在 `hs`。 -/
theorem demo_s1cTail_carry :
    cbTM.run 6 (hand 0 (s1cTailTM.run 2 (cfH 3 [hm, ho, hs] (blk 1 ++ [ho]))))
      = ⟨2, [], hs, [ho, hm, ho, hz, ho]⟩ := by
  decide

/-- 同一条用主规格验一遍。`|A| = |z o| = 2`、`|C| = 0`，所以 `cbTM` 跑 `2 + 0 + 4 = 6` 步
（合并账 `s1cTailSteps 1 + 6 = 2 + 6` 见 `s1cTail_carry_steps`）。 -/
theorem demo_s1cTail_carry_spec :
    cbTM.run 6 (hand 0 (s1cTailTM.run (s1cTailSteps 1)
      (cfH 3 (hm :: ho :: (hs :: [])) (blk 1 ++ ho :: []))))
      = ⟨2, [], hs, [ho, hm, ho, hz, ho]⟩ := by
  have h := s1cTail_carry 1 [] (by decide) ho (by decide) ho (by decide) [] (by decide) [] []
  simpa using h

/-- `read3` 出口实例：读 `hw z z z`（4 步；左带落成 `[hz,hz,hz,ho]`）再回填 `4 + 0 + 4 = 8` 步。 -/
theorem demo_read3_then_carryCfg :
    cbTM.run 8 (hand 0 (read3Run 1 0 0 (hm :: ho :: hs :: []) (ho :: [])))
      = ⟨2, [], hs, [ho, hm, ho, hz, hz, hz, ho]⟩ := by
  have h := read3_then_carryCfg 1 0 0 [] (by decide) ho (by decide) ho (by decide)
    [] (by decide) ([] : List ΓH) ([] : List ΓH)
  simpa [pre3] using h

end CarryBackH
end PvsNP

#print axioms PvsNP.CarryBackH.hm_notMem_segsH
#print axioms PvsNP.CarryBackH.s1cTail_carry
#print axioms PvsNP.CarryBackH.s1cTail_carry_steps
#print axioms PvsNP.CarryBackH.s1cTail_carry_tape
#print axioms PvsNP.CarryBackH.s1cTail_carry_halt
#print axioms PvsNP.CarryBackH.read3_then_carryCfg
#print axioms PvsNP.CarryBackH.read3_then_carryCfg_steps
#print axioms PvsNP.CarryBackH.read3_then_carryCfg_tape
#print axioms PvsNP.CarryBackH.read3_then_carryCfg_steps_trail
#print axioms PvsNP.CarryBackH.hm_notMem_trailH
#print axioms PvsNP.CarryBackH.s1cTail_after_fetch3H_carry
#print axioms PvsNP.CarryBackH.s1cTail_after_fetch3H_carry_steps
#print axioms PvsNP.CarryBackH.carryToCfg_totalLen
#print axioms PvsNP.CarryBackH.s1cTail_carry_space_le
#print axioms PvsNP.CarryBackH.s1cTail_carry_totalLen
#print axioms PvsNP.CarryBackH.demo_s1cTail_carry
