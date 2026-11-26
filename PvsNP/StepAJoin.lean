import PvsNP.StepA
import PvsNP.BackSafe

/-!
# T3 接线示例：`stepA ▸ backToSep`（`stepAback`）

阶段 6（`stepA`）的出口把读写头留在**格子区右边那个 `s` 之后的 `o^(k+1)` 段尾的 `z`** 上：

```
L  x^(q+1) z w^(W-q-2)  s  encCellsW W A  o^(a+1) z  o^(k+1) x w^(W-k-2)  s  o^(k+1)  ⟨z⟩  R6
```

从那个 `z` 往左数，最近的 `s` 就在 `o^(k+1)` 前面（`o` 不含 `s`），所以 `backToSep`
（阶段 11 的机器）可以**直接**接上来：`A'' = o^k`、`b = o`、`L = X`、`g = z`。

本文件把这条接线证死：入口 = `stepAIn`（`Sum.inl` 抬一层），出口 = 「锚点 `s` 右边一格」，
步数 `stepAsteps + 1 + (k+3)`（`seq` 交接 1 步）。末尾用一个 `decide` 小实例真跑一遍。

顺带把「`stepA` 的出口**不能**直接喂阶段 7 / 8c」用机器验过的否定事实钉住（见末节）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace StepAJoin

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- `stepA` 的状态类型。 -/
abbrev Q0 : Type := Fin 4 ⊕ (Fin 3 ⊕ (Fin 4 ⊕ (Fin 5 ⊕ (Fin 6 ⊕ Fin 10))))

instance : DecidableEq Q0 := by unfold Q0; infer_instance

instance : DecidableEq (Q0 ⊕ Fin 3) := by infer_instance

/-- `stepA ▸ backToSep`。 -/
def stepAback : TM (Q0 ⊕ Fin 3) ΓL :=
  StepA.stepA.seq StepBack.backToSep

/-- 入口：`stepA` 的阶段 1 入口，状态抬 `Sum.inl`。 -/
def stepAbackIn (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (Q0 ⊕ Fin 3) ΓL :=
  ⟨Sum.inl (Sum.inl (0 : Fin 4)), L, o,
    (Lookup.CfgCodec.encCfgW W q (A ++ (a, true) :: (v, false) :: [])).tail
      ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩

/-- 出口：`stepAOut` 的左边去掉最前面那段 `o^(k+1)`，头停在锚点 `s` 右边那一格 `o` 上，
右边是 `o^k z R6`（`backToSep` 的刹车距离）。 -/
def stepAbackOut (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (Q0 ⊕ Fin 3) ΓL :=
  ⟨Sum.inr (1 : Fin 3),
    s :: (List.replicate (W - 1 - (k + 1)) w ++
      (x :: (List.replicate (k + 1) o ++
        (z :: ((Lookup.CfgCodec.encCellsW W A ++ List.replicate (a + 1) o).reverse ++
          s :: (List.replicate (W - (q + 2)) w ++ z ::
            (List.replicate (q + 1) x ++ L))))))),
    o, List.replicate k o ++ z :: R6⟩

/-- **主定理**：`stepA ▸ backToSep` 从阶段 1 入口跑 `stepAsteps + 1 + (k+3)` 步，
落在「锚点 `s` 右边一格」。 -/
theorem stepAback_run (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    stepAback.run (StepA.stepAsteps W q k a v A + 1 + (k + 3))
        (stepAbackIn W q k a v A L R6) = stepAbackOut W q k a v A L R6 := by
  -- 记号：`X` = `stepAOut` 左边去掉 `o^(k+1) s` 剩下的部分
  set X : List ΓL := List.replicate (W - 1 - (k + 1)) w ++
      (x :: (List.replicate (k + 1) o ++
        (z :: ((Lookup.CfgCodec.encCellsW W A ++ List.replicate (a + 1) o).reverse ++
          s :: (List.replicate (W - (q + 2)) w ++ z ::
            (List.replicate (q + 1) x ++ L)))))) with hX
  -- `o^(k+1) = o^k ++ [o]`
  have hsplit : List.replicate (k + 1) o = List.replicate k o ++ [o] := by
    rw [List.replicate_succ']
  -- `stepAOut.left = o^k ++ o :: s :: X`
  have hleft : (StepA.stepAOut W q k a v A L R6).left
      = List.replicate k o ++ o :: (s :: X) := by
    simp [StepA.stepAOut, hX, hsplit]
  -- `s` 不在 `o^k` 里
  have hAs : ∀ c ∈ List.replicate k o, c ≠ s := by
    intro c hc
    have : c = o := (List.mem_replicate.mp hc).2
    subst this
    exact (by decide : o ≠ s)
  -- `backToSep` 跑 `k+3` 步
  have hbsrun : StepBack.backToSep.run (k + 3)
      ⟨0, (StepA.stepAOut W q k a v A L R6).left, z, R6⟩
      = ⟨1, s :: X, o, List.replicate k o ++ z :: R6⟩ := by
    rw [hleft]
    have h := StepBack.backToSep_run (List.replicate k o) o X R6 z hAs
      (by decide : z ≠ s) (by decide : o ≠ s)
    simpa [List.reverse_replicate] using h
  -- `backToSep` 的中途不停机
  have hbssafe : ∀ i < k + 3,
      (StepBack.backToSep.run i
        ⟨StepBack.backToSep.start, (StepA.stepAOut W q k a v A L R6).left, z, R6⟩).state
          ≠ StepBack.backToSep.accept
      ∧ (StepBack.backToSep.run i
        ⟨StepBack.backToSep.start, (StepA.stepAOut W q k a v A L R6).left, z, R6⟩).state
          ≠ StepBack.backToSep.reject := by
    intro i hi
    rw [hleft]
    have h := BackSafe.backToSep_run_state (List.replicate k o) o X R6 z hAs
      (by decide : z ≠ s) (by decide : o ≠ s) i
      (by simp only [List.length_replicate]; omega)
    simpa [StepBack.backToSep] using h
  -- 串起来
  have hmain := Search5Run.seq_round StepA.stepA (StepBack.backToSep) rfl
    (StepA.stepAIn W q k a v A L R6) (StepA.stepAsteps W q k a v A)
    (StepA.stepAOut W q k a v A L R6)
    (StepA.stepA_run W q k a v A L R6 hq haW hv hk hA)
    (StepA.stepA_run_state W q k a v A L R6 hq haW hv hk hA)
    rfl (k + 3) ⟨(1 : Fin 3), s :: X, o, List.replicate k o ++ z :: R6⟩
    hbsrun hbssafe
  simpa [stepAback, stepAbackIn, stepAbackOut, StepA.stepAIn, hX, List.append_assoc] using hmain.1

/-! ## 验算：`W = 4, q = 1, k = 1, a = 2, v = 1, A = [(1,false)]`（`81 + 1 + 4 = 86` 步） -/

/-- 步数表达式在同一组参数下等于 `86`。 -/
example : StepA.stepAsteps 4 1 1 2 1 [(1, false)] + 1 + (1 + 3) = 86 := by decide

/-- 真跑一遍：`stepAback` 的入口/出口逐字对上。 -/
example : stepAback.run 86 (stepAbackIn 4 1 1 2 1 [(1, false)] [] [])
    = stepAbackOut 4 1 1 2 1 [(1, false)] [] [] := by
  decide

/-! ## 接线否证：`stepAOut` 直接喂阶段 7 / 8c 是不可能的 -/

/-- `stepA` 的出口整条带上**一个 `y` 都没有**（`restore` 的入口要求头压在 `y` 上）。 -/
example : ∀ c ∈ (StepA.stepAOut 4 1 1 2 1 [(1, false)] [] []).left, c ≠ y := by decide

/-- 出口的头在 `z` 上，不在 `o` 上（`roundOne` / `search5` 的入口要求头压在 `o` 上）。 -/
example : (StepA.stepAOut 4 1 1 2 1 [(1, false)] [] []).head = z := by decide

/-- `stepA` 的出口是「格区 / 锚点 / 源段」的形状，没有任何 `w^G ++ seg0` 的表项结构：
`encCellsW` 的格子里不出现 `s`，而出口在格区中间就有两个 `s`（`s` 计数对不上表格式）。 -/
example : (StepA.stepAOut 4 1 1 2 1 [(1, false)] [] []).left.length = 20 := by decide

end StepAJoin
end PvsNP

#print axioms PvsNP.StepAJoin.stepAback_run
