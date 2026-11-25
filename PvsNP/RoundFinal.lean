import PvsNP.RoundBranch
import PvsNP.CmpSafe
import PvsNP.BackSeg

/-!
# T3 · 8c 补：去掉 `hM`（用 `CmpSafe`）+ 不等分支接 `backSeg ▸ search5 4`

`RoundBranch.round_full_run_hit` 挂着一条 `hM`（`cmpU` 中途不停机）。`CmpSafe` 交了前缀安全，
于是这条假设可以当场消掉：

* `cmpU_eq_explicit`：`cmpU_eq` 的**显式步数**版（`(a+4) + (a*(2a+9) + (2a+10))` 步）；
* `round_full_run_hit_nohM`：`roundFull k` 的命中落点，**零假设**（只剩 `k` 那个参数没用上，
  命中分支就是 `hitPath`）；
* `roundMiss`：不等分支的适配器机 `backSeg ▸ search5 4`，以及它从 `cmpU` 拒绝落点
  （`a < b` 那种）出发的落点 `roundMiss_run` —— 落点直接就是 `search5` 的循环不变式形状。

⚠️ 还没做：`b < a` 那种拒绝落点（读头停在副本段中间）要的镜像适配器；
以及把 `branch` 真接成「无假设整回合」（那需要 `b<a` 那半 + 命中/不等两台合并成一台）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace RoundFinal

open PvsNP Lookup CmpUnary CmpSafe Search5Run BackSeg SkipK

set_option maxHeartbeats 1000000

/-! ## 1. `cmpU_eq` 的显式步数版 -/

/-- **相等情形的显式 `run`**：步数 `(a+4) + (a*(2a+9) + (2a+10))`（`cmpU_eq` 里那个 `N`）。 -/
theorem cmpU_eq_explicit (a : ℕ) (L R : List ΓL) :
    (cmpU).run ((a + 4) + (a * (2 * a + 9) + (2 * a + 10)))
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate a o ++ z :: R)⟩
      = ⟨11, List.replicate (a + 1) o ++ z :: (List.replicate (a + 1) o ++ L), z, R⟩ := by
  rw [TM.run_add, prologue a a L R, TM.run_add, rounds a a a L R le_rfl le_rfl,
    final_eq a L R]

/-! ## 2. 命中：`hM` 消掉 -/

/-- **命中落点（零假设）**：`roundFull k` 从比较入口出发，`cmpU` 判等 → 交给 `hitPath`，
落在 `seg3`（`g'`）段第一个 `o` 上。 -/
theorem round_full_run_hit_nohM (k γ q1 : ℕ) (L Rest : List ΓL) :
    (RoundBranch.roundFull k).run
        (((γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 10))) + 1 + (1 + 1 + (q1 + 2)))
      ⟨Sum.inl (0 : Fin 13), L, o,
        List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
          (List.replicate (q1 + 1) o ++ z :: (o :: Rest)))⟩
      = ⟨Sum.inr (Sum.inl (Sum.inr (1 : ℕ))),
          z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
            z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩ := by
  have hrun := cmpU_eq_explicit γ L (List.replicate (q1 + 1) o ++ z :: (o :: Rest))
  have hM := fun i hi => cmpU_safe_eq γ L (List.replicate (q1 + 1) o ++ z :: (o :: Rest)) i hi
  exact RoundBranch.round_full_run_hit k γ q1 L Rest _ hrun hM

/-! ## 3. 不等分支的适配器：`backSeg ▸ search5 4` -/

/-- 不等分支：从 `cmpU` 的拒绝落点走回段首，再让 `search5 4` 跳过 `seg1..seg4` 推进到下一项。 -/
def roundMiss : TM (Fin 3 ⊕ (((Fin 4 ⊕ Fin 3) ⊕ ℕ) ⊕ Fin 3)) ΓL :=
  BackSeg.backSeg.seq (Search5Run.search5 4)

/-- **不等分支的落点**：从 `cmpU` 判「A 短 B 长」的拒绝落点出发，
`(γ+3) + 1 + (search5 k 的步数)` 步后**回到循环不变式**（下一项 `seg0` 第一个 `o`，接受态）。 -/
theorem roundMiss_run (γ b0 G : ℕ) (h : γ < b0) (L0 R : List ΓL) (t : List ℕ)
    (hglen : (b0 :: t).length = 4) :
    roundMiss.run
        ((γ + 3) + 1 + (((γ + 1) + 3) + 1 + (((γ + 1) + 1) + 2) + 1 +
          ((b0 :: t).sum + 2 * 4) + 1 + (G + 2)))
      ⟨Sum.inl (0 : Fin 3),
        List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: R)))⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 3)),
          List.replicate (G + 1) w ++
            ((groups (b0 :: t)).reverse ++ List.replicate (γ + 3) w ++ L0), o, R⟩ := by
  have hbl : BackSeg.backSeg.blank = (Search5Run.search5 4).blank := rfl
  have hrun := backSeg_to_search5 γ b0 h L0 R t G
  have hsafe := fun i hi =>
    backSeg_safe γ b0 h (w :: L0)
      (groups t ++ (w :: (List.replicate G w ++ o :: R))) i (by omega)
  have hrunN := (search5_run_miss b0 t 4 hglen (γ + 1) G L0 R z (Or.inr rfl)).1
  exact (seq_round BackSeg.backSeg (Search5Run.search5 4) hbl
    ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
      List.replicate (b0 - γ - 1) o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ o :: R)))⟩
    (γ + 3) _ hrun hsafe rfl
    (((γ + 1) + 3) + 1 + (((γ + 1) + 1) + 2) + 1 +
      ((b0 :: t).sum + 2 * 4) + 1 + (G + 2))
    _ hrunN
    (fun i hi => (search5_run_miss b0 t 4 hglen (γ + 1) G L0 R z (Or.inr rfl)).2 i hi)).1

/-! ## 4. 验算（`γ = 0`、第二段 `b0 = 1`、后三段 `[1,1,1]`、缝 `G = 2`） -/

/-- 具体跑一遍不等分支：从拒绝落点出发回到循环不变式。 -/
example : roundMiss.run
      (0 + 3 + 1 + (0 + 1 + 3 + 1 + (0 + 1 + 1 + 2) + 1 + ([1, 1, 1, 1].sum + 2 * 4) + 1 + (2 + 2)))
      ⟨Sum.inl (0 : Fin 3), List.replicate (0 + 1) o ++ z :: (List.replicate (0 + 1) o ++ [w]), o,
        List.replicate (1 - 0 - 1) o ++ z :: (groups [1, 1, 1] ++ w :: (List.replicate 2 w ++ [o]))⟩
    = ⟨Sum.inr (Sum.inr (1 : Fin 3)),
        List.replicate (2 + 1) w ++ ((groups [1, 1, 1, 1]).reverse ++ List.replicate (0 + 3) w),
        o, []⟩ := by
  rw [roundMiss_run 0 1 2 (by omega) [] [] [1, 1, 1] rfl]
  decide

end RoundFinal
end PvsNP

#print axioms PvsNP.RoundFinal.cmpU_eq_explicit
#print axioms PvsNP.RoundFinal.round_full_run_hit_nohM
#print axioms PvsNP.RoundFinal.roundMiss_run
