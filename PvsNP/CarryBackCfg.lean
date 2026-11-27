import PvsNP.CarryBack

/-!
# S3 回程机（第二层）：跨墙进配置段

第一层 `PvsNP/CarryBack.lean` 把读头从表段左行带回计数器墙 `hm`（`|A| + 1` 步）。
本文件接上去：**跨过 `hm`**（写回、左移），再左行到配置段右墙 `hs` 停下。

## 主定理（步数精确）

```
⟨0, A ++ hm :: c0 :: C ++ hs :: L1, a, t⟩
  ──|A| + |C| + 4──▶  ⟨2, L1, hs, C.reverse ++ (c0 :: hm :: (A.reverse ++ a :: t))⟩
```

拆解：`|A| + 1`（走到 `hm`）+ `1`（跨墙）+ `|C| + 2`（走到 `hs` 并停机）。

条件：`hm ∉ A`、`hs ∉ C`、`a ≠ hm`、`c0 ≠ hs`。`A` = 表段（项体 `o` + 段尾 `z`）+
擦痕 `hx^q`；`C` = 配置段内容（状态块 + 格块，字面无 `hs`）。步数 `O(|tbl| + |cfg|)`。

零 `sorry`、零 `admit`，公理只用 `propext` / `Quot.sound`。
-/

set_option autoImplicit false

namespace PvsNP
namespace CarryBack

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 1. 左行到 `hs` -/

/-- **左行到 `hs`**：左带 `D ++ hs :: L1`、读头 `x`（`x ≠ hs`、`hs ∉ D`），
`|D| + 2` 步后停在 `hs` 上（`hs` 那一步既写回又停机），停机态 `2`。 -/
theorem walkToHs (D : List ΓH) (hD : hs ∉ D) (x : ΓH) (hx : x ≠ hs)
    (L1 t : List ΓH) :
    cbTM.run (D.length + 2) ⟨1, D ++ (hs :: L1), x, t⟩
      = ⟨2, L1, hs, D.reverse ++ (x :: t)⟩ := by
  induction D generalizing x t with
  | nil =>
    show cbTM.run 2 ⟨1, hs :: L1, x, t⟩ = ⟨2, L1, hs, x :: t⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (M := cbTM) 1 1,
      st1_left x hs hx L1 t, st1_wall L1 (x :: t)]
  | cons b D' ih =>
    have hb : b ≠ hs := fun h => hD (by simp [h])
    have hD' : hs ∉ D' := fun h => hD (by simp [h])
    have hstep : cbTM.run 1 ⟨1, (b :: D') ++ (hs :: L1), x, t⟩
        = ⟨1, D' ++ (hs :: L1), b, x :: t⟩ :=
      st1_left x b hx (D' ++ (hs :: L1)) t
    rw [show (b :: D').length + 2 = 1 + (D'.length + 2) from by
        simp only [List.length_cons]; omega,
      TM.run_add (M := cbTM) 1 (D'.length + 2), hstep,
      ih hD' b hb (x :: t), List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-! ## 2. 主定理：跨墙 + 走到配置段右墙，`|A| + |C| + 4` 步 -/

/-- **主定理（完整回程）**：左带 `A ++ hm :: c0 :: C ++ hs :: L1`（`A` 是表段+擦痕，
`hm` 计数器墙，`C` 是配置段内容，`hs` 配置段右墙），读头 `a`。

`|A| + |C| + 4` 步后停机（状态 `2`），读头停在 `hs` 上，左带只剩 `L1`；
走过的一切原样落在右带（`C^rev ++ c0 :: hm :: A^rev ++ a :: t`）。 -/
theorem carryToCfg (A : List ΓH) (hA : hm ∉ A) (a : ΓH) (ha : a ≠ hm)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C)
    (L1 t : List ΓH) :
    cbTM.run (A.length + C.length + 4)
      ⟨0, A ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩
      = ⟨2, L1, hs, C.reverse ++ (c0 :: (hm :: (A.reverse ++ a :: t)))⟩ := by
  rw [show A.length + C.length + 4
      = (A.length + 1) + (1 + (C.length + 2)) from by omega,
    TM.run_add (M := cbTM) (A.length + 1) (1 + (C.length + 2)),
    walkGen A hA a ha (c0 :: (C ++ (hs :: L1))) t,
    TM.run_add (M := cbTM) 1 (C.length + 2),
    st0_wall c0 (C ++ (hs :: L1)) (A.reverse ++ a :: t),
    walkToHs C hC c0 hc0 L1 (hm :: (A.reverse ++ a :: t))]

/-- 主定理的整条带子（左→右）：`L1^rev ++ hs ++ (C^rev ++ c0 :: hm :: A^rev ++ a :: t)`。 -/
theorem carryToCfg_tape (A : List ΓH) (hA : hm ∉ A) (a : ΓH) (ha : a ≠ hm)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C)
    (L1 t : List ΓH) :
    tapeBits (cbTM.run (A.length + C.length + 4)
      ⟨0, A ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩)
      = L1.reverse ++ hs :: (C.reverse ++ (c0 :: (hm :: (A.reverse ++ a :: t)))) := by
  rw [carryToCfg A hA a ha c0 hc0 C hC L1 t]
  rfl

/-- 停机版本：终态就是接受态（`accept = 2`）。 -/
theorem carryToCfg_halt (A : List ΓH) (hA : hm ∉ A) (a : ΓH) (ha : a ≠ hm)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C)
    (L1 t : List ΓH) :
    (cbTM.run (A.length + C.length + 4)
      ⟨0, A ++ (hm :: c0 :: (C ++ (hs :: L1))), a, t⟩).state = 2 := by
  rw [carryToCfg A hA a ha c0 hc0 C hC L1 t]

/-! ## 3. 小规模真跑（`decide`） -/

/-- 中间站：`A = [hz]`、`L0 = []`，`2` 步（`|A| + 1`）走上计数器墙。 -/
example : cbTM.run 2 ⟨0, [hz, hm], hw, []⟩ = ⟨0, [], hm, [hz, hw]⟩ := by decide

/-- 全程：`A = [hz]`、`C = [hz]`，`6` 步（`|A| + |C| + 4`）停在配置段右墙 `hs`。 -/
example : cbTM.run 6 ⟨0, [hz, hm, ho, hz, hs], hw, []⟩
    = ⟨2, [], hs, [hz, ho, hm, hz, hw]⟩ := by decide
end CarryBack
end PvsNP

#print axioms PvsNP.CarryBack.walkToHs
#print axioms PvsNP.CarryBack.carryToCfg
#print axioms PvsNP.CarryBack.carryToCfg_tape
#print axioms PvsNP.CarryBack.carryToCfg_halt
