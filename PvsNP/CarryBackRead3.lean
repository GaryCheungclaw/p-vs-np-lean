import PvsNP.CarryBackCfg
import PvsNP.Read3TM
import PvsNP.SkipTM

/-!
# S3 串接：「读表 → 回程」（`read3TM` → `cbTM`）

S2 收官时读头在表段第 `q+1` 项首格。`read3TM` 把这一项 `hw^a z hw^b z hw^c z` 读成
`o^a z o^b z o^c z`（步数 `(a+1)+(b+1)+(c+1)`），读头落到项后第一位；`cbTM` 再从那里
左行回配置段（步数 `|pre3| + |trail| + 1`）。

## 几何

读表前的左带（`SkipDyn.skipDynTM_run` 的出口形态）

```
trail tbl q ++ hm :: L0        -- trail = (segs (tbl.take q))^rev ++ hx^q，hm = 计数器左墙
```

`read3TM` 只动右带那一项、左带原样不动（`Read3TM.read3TM_spec`），所以回程起点是

```
out3 a b c (trail tbl q ++ hm :: L0) = pre3 a b c ++ trail tbl q ++ hm :: L0
```

`hm` 既不在 `pre3`（只有 `hz/ho`）也不在 `trail`（只有 `o/z/hx`），于是
`CarryBack.walkGen` 直接套用。两台机器状态类型不同（`read3TM` 停在 `3`），
所以复合规格按仓库惯例给**带子等式**，`hand` 把出口带子原样交给下一台机器。

## 主规格（步数精确闭式）

```
读表 + 回程 = 2((a+1)+(b+1)+(c+1)) + skipSteps (tbl.take q) + q + 1
```

零 `sorry`、零 `admit`，公理只用 `propext` / `Quot.sound`。
-/

set_option autoImplicit false

namespace PvsNP
namespace CarryBackRead3

open PvsNP.HeadTM3
open PvsNP.CarryBack (cbTM walkGen)
open PvsNP.SkipTM (segs skipSteps)

set_option maxHeartbeats 1000000

/-! ## 1. 形态、长度、成员 -/

/-- 读表输出侧的前缀：`z o^c z o^b z o^a`（读头左侧那一段，左带最近优先序）。 -/
def pre3 (a b c : ℕ) : List ΓH :=
  hz :: (List.replicate c ho ++ hz :: (List.replicate b ho ++ hz :: List.replicate a ho))

/-- **去程留痕**：表段前缀（倒序）+ 计数器擦痕 `hx^q`。 -/
def trail (tbl : List ℕ) (q : ℕ) : List ΓH :=
  (segs (tbl.take q)).reverse ++ List.replicate q hx

/-- `read3TM` 跑满的配置（`(a+1)+(b+1)+(c+1)` 步）。 -/
def read3Run (a b c : ℕ) (L rest : List ΓH) : Cfg ℕ ΓH :=
  PvsNP.Read3TM.read3TM.run ((a + 1) + (b + 1) + (c + 1))
    (cfH 0 L (PvsNP.Read3TM.hwEntry a b c ++ rest))

/-- 交接：只换状态，带子原样转给下一台机器。 -/
def hand (s : ℕ) (c : Cfg ℕ ΓH) : Cfg ℕ ΓH := ⟨s, c.left, c.head, c.right⟩

theorem read3Run_spec (a b c : ℕ) (L rest : List ΓH) :
    read3Run a b c L rest = cfH 3 (PvsNP.Read3TM.out3 a b c L) rest :=
  PvsNP.Read3TM.read3TM_spec a b c L rest

theorem out3_eq (a b c : ℕ) (X : List ΓH) :
    PvsNP.Read3TM.out3 a b c X = pre3 a b c ++ X := by
  simp [PvsNP.Read3TM.out3, pre3, List.append_assoc]

theorem pre3_length (a b c : ℕ) :
    (pre3 a b c).length = (a + 1) + (b + 1) + (c + 1) := by
  simp [pre3]; omega

theorem trail_length (tbl : List ℕ) (q : ℕ) :
    (trail tbl q).length = skipSteps (tbl.take q) + q := by
  have h : (segs (tbl.take q)).length = skipSteps (tbl.take q) := by
    induction (tbl.take q) with
    | nil => simp [segs, skipSteps, PvsNP.TabTM.segs]
    | cons v vs ih =>
      rw [PvsNP.SkipTM.segs_cons, List.length_append, List.length_cons,
        List.length_replicate, ih]
      simp only [skipSteps, List.sum_cons, List.length_cons]
      omega
  simp [trail, h]

theorem hm_notMem_rep (m : ℕ) (s : ΓH) (hs' : s ≠ hm) : hm ∉ List.replicate m s :=
  fun h => hs' (List.eq_of_mem_replicate h).symm

theorem hm_notMem_segs (tbl : List ℕ) : hm ∉ segs tbl := by
  induction tbl with
  | nil => simp [segs, PvsNP.TabTM.segs]
  | cons v vs ih =>
    intro h
    rw [PvsNP.SkipTM.segs_cons] at h
    rcases List.mem_append.mp h with h | h
    · exact hm_notMem_rep v ho (by decide) h
    rcases List.mem_cons.mp h with h | h
    · exact (by decide : hm ≠ hz) h
    · exact ih h

theorem hm_notMem_pre3 (a b c : ℕ) : hm ∉ pre3 a b c := by
  intro h
  rw [pre3] at h
  rcases List.mem_cons.mp h with h | h
  · exact (by decide : hm ≠ hz) h
  rcases List.mem_append.mp h with h | h
  · exact hm_notMem_rep c ho (by decide) h
  rcases List.mem_cons.mp h with h | h
  · exact (by decide : hm ≠ hz) h
  rcases List.mem_append.mp h with h | h
  · exact hm_notMem_rep b ho (by decide) h
  rcases List.mem_cons.mp h with h | h
  · exact (by decide : hm ≠ hz) h
  exact hm_notMem_rep a ho (by decide) h

theorem hm_notMem_trail (tbl : List ℕ) (q : ℕ) : hm ∉ trail tbl q := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact hm_notMem_segs _ (List.mem_reverse.mp h)
  · exact hm_notMem_rep q hx (by decide) h

theorem hm_notMem_pre3trail (a b c : ℕ) (tbl : List ℕ) (q : ℕ) :
    hm ∉ (pre3 a b c ++ trail tbl q) := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact hm_notMem_pre3 a b c h
  · exact hm_notMem_trail tbl q h

/-! ## 2. 复合规格：读表 → 回程 -/

/-- **回程支腿**：`read3TM` 出口带子（`out3 …` 形态）上开 `cbTM`，走上计数器墙 `hm`。 -/
theorem read3_carry (a b c : ℕ) (tbl : List ℕ) (q : ℕ) (L0 : List ΓH)
    (x : ΓH) (hx' : x ≠ hm) (r : List ΓH) :
    cbTM.run ((pre3 a b c ++ trail tbl q).length + 1)
      ⟨0, PvsNP.Read3TM.out3 a b c (trail tbl q ++ (hm :: L0)), x, r⟩
      = ⟨0, L0, hm, (pre3 a b c ++ trail tbl q).reverse ++ x :: r⟩ := by
  rw [out3_eq, ← List.append_assoc]
  exact walkGen (pre3 a b c ++ trail tbl q) (hm_notMem_pre3trail a b c tbl q) x hx' L0 r

/-- **复合（状态层）**：读一项（`(a+1)+(b+1)+(c+1)` 步）+ 回程（`|pre3|+|trail|+1` 步），
经 `hand` 交接到 `cbTM`，停在计数器墙 `hm` 上（状态 `0`）。 -/
theorem read3_then_carry (a b c : ℕ) (tbl : List ℕ) (q : ℕ) (L0 : List ΓH)
    (x : ΓH) (hx' : x ≠ hm) (r : List ΓH) :
    cbTM.run ((pre3 a b c ++ trail tbl q).length + 1)
      (hand 0 (read3Run a b c (trail tbl q ++ (hm :: L0)) (x :: r)))
      = ⟨0, L0, hm, (pre3 a b c ++ trail tbl q).reverse ++ x :: r⟩ := by
  rw [read3Run_spec, hand, cfH_cons]
  exact read3_carry a b c tbl q L0 x hx' r

/-- **复合（带子层）**：表项 `hw → o` 留在原处，`hm` 之后是倒序回程轨迹。 -/
theorem read3_then_carry_tape (a b c : ℕ) (tbl : List ℕ) (q : ℕ) (L0 : List ΓH)
    (x : ΓH) (hx' : x ≠ hm) (r : List ΓH) :
    tapeBits (cbTM.run ((pre3 a b c ++ trail tbl q).length + 1)
      (hand 0 (read3Run a b c (trail tbl q ++ (hm :: L0)) (x :: r))))
      = L0.reverse ++ hm :: ((pre3 a b c ++ trail tbl q).reverse ++ x :: r) := by
  rw [read3_then_carry a b c tbl q L0 x hx' r]
  rfl

/-! ## 3. 步数闭式 -/

/-- 回程支腿：`|pre3| + |trail| + 1`。 -/
theorem carrySteps (a b c : ℕ) (tbl : List ℕ) (q : ℕ) :
    (pre3 a b c ++ trail tbl q).length + 1
      = (a + 1) + (b + 1) + (c + 1) + skipSteps (tbl.take q) + q + 1 := by
  rw [List.length_append, pre3_length, trail_length]
  omega

/-- **读表 → 回程**总步数：`2((a+1)+(b+1)+(c+1)) + skipSteps (tbl.take q) + q + 1`。 -/
theorem totalSteps (a b c : ℕ) (tbl : List ℕ) (q : ℕ) :
    ((a + 1) + (b + 1) + (c + 1)) + ((pre3 a b c ++ trail tbl q).length + 1)
      = 2 * ((a + 1) + (b + 1) + (c + 1)) + skipSteps (tbl.take q) + q + 1 := by
  rw [carrySteps]; omega

/-! ## 4. 小规模真跑（`decide`） -/

/-- 回程支腿实例：`pre3 1 0 0 = [hz,hz,hz,ho]`、`trail = []`，`5` 步走上 `hm`。 -/
example : cbTM.run 5 ⟨0, [hz, hz, hz, ho, hm], ho, []⟩
    = ⟨0, [], hm, [ho, hz, hz, hz, ho]⟩ := by decide

/-- 复合实例（带子）：读 `hw z z z` 一项（4 步）再回程（5 步），带子 = `hm ++ [o,hz,hz,hz,o]`。 -/
example :
    tapeBits (cbTM.run 5 (hand 0 (read3Run 1 0 0 [hm] [ho]))) = [hm, ho, hz, hz, hz, ho] := by
  decide

end CarryBackRead3
end PvsNP

#print axioms PvsNP.CarryBackRead3.trail_length
#print axioms PvsNP.CarryBackRead3.read3_carry
#print axioms PvsNP.CarryBackRead3.read3_then_carry
#print axioms PvsNP.CarryBackRead3.read3_then_carry_tape
#print axioms PvsNP.CarryBackRead3.carrySteps
#print axioms PvsNP.CarryBackRead3.totalSteps
