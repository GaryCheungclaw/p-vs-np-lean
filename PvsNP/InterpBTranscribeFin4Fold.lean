import PvsNP.InterpBTranscribeFin4Induct

/-!
# L278 · `land_multi_run` 折叠（把 `land_round_run` 逐轮串起来）

**不改任何已存在 `.lean`。** 只 `import` L263 的 `PvsNP.InterpBTranscribeFin4Induct`
（`5280b96` / `c4518fc`），承接它的单轮整串：

* `land_round_run`（单轮 6 段整串，出口 = `seedCfg` 同形状）
* `land_round_first`（`B := []` 的实例）

本文件把「轮的 run 作用到一个**任意** `Cfg` 上」参数化（`roundStep`），
于是上一轮的出口可以直接当下一轮的入口（`seedCfg` 形状 ⇒ `land_round_step` 一条 `simpa`），
再在 `k` 上归纳得到 `fold_spec`，最后配 L263 §3 的真实步数账：

```
每轮步数 = 16|ws| + 4|T| + 17   （|ws| = L−i，|T| = 2i）
Σ_{i<L} = 12L² + 21L ≤ transcribeCost L = 16L² + 16L   ⟺   5L ≤ 4L²   ⟺   L ≥ 2
```

`L = 0` 空折叠平凡；`L = 1` 是退化情形（`ws = [s]`，段 2/3 前提不成立，属 `land_round_last`，
不在本文件），故 `land_multi_run` 把 `2 ≤ L` 写进前提。

判据：零 `sorry`/`admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {Γ : Type} [DecidableEq Γ]

/-! ## §1 轮的参数化：入口换成任意 `Cfg` -/

/-- **`roundNest` 的参数化版**：把最内层 `sc_run_lastmark_cfg` 的入口（原本是字面 `seedCfg`）
换成任意配置 `c`。其余 6 段与各段步数一字不改，故当 `c = seedCfg …` 时定义上等于 `roundNest`。 -/
def roundStep (c : Cfg (ScSt Γ) Γ) (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ)
    (mark pad sep : Γ) (_B : List Γ) (s g : Γ) (rest T : List Γ) : Cfg (ScSt Γ) Γ :=
    Cfg.castState
      ((ins1TM pad).run ((R3f sep rest T ++ [sep]).length + 1 + 1)
        (Cfg.castState
          ((goTM pad).run 8
            (Cfg.castState
              ((scTM pad mark sep).run ((preF blk ι sep pad s g rest T).length + 3)
                (Cfg.castState
                  ((landStepTM mark pad blk ι).run
                      (2 + (1 + (4 + 1 + ((R3f sep rest T).length + 1 + 3))))
                    (Cfg.castState
                      ((scTM pad mark sep).run
                        ((T.reverse ++ (regSeq sep (s :: g :: rest)).reverse).length + 3)
                        c)
                      ⟨LxPh.sc, lxStart pad⟩))
                  ⟨ScPh.fix⟩))
              (0 : ℕ)))
          ⟨mark, In1Ph.run⟩))
      ⟨ScPh.fix⟩

/-- **入口对齐**：`c = seedCfg …` 时 `roundStep c … = roundNest …`（`seedCfg` 的定义展开即字面量），
直接得到下一轮入口形状。 -/
theorem land_round_step (c : Cfg (ScSt Γ) Γ) (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ)
    (mark pad sep : Γ) (B : List Γ) (s g : Γ) (rest T : List Γ)
    (hc : c = seedCfg sep mark pad (s :: g :: rest) T B)
    (hws : ∀ x ∈ (s :: g :: rest), x ≠ mark)
    (hsm : sep ≠ mark) (hT : ∀ x ∈ T, x ≠ mark) (hpm : pad ≠ mark)
    (hbm : ∀ b : Option Bool, ι b ≠ mark)
    (hsp : s ≠ pad) (hgp : g ≠ pad) (hsep : sep ≠ pad)
    (hrp : ∀ x ∈ rest, x ≠ pad) (hTp : ∀ x ∈ T, x ≠ pad) :
    roundStep c blk ι mark pad sep B s g rest T
      = seedCfg sep mark pad (g :: rest) (T ++ [sep, sep]) (Bstep blk ι mark pad s B) := by
  subst hc
  simpa only [roundStep, roundNest, seedCfg] using
    (land_round_run (blk := blk) (ι := ι) (mark := mark) (pad := pad) (sep := sep)
      B s g rest T hws hsm hT hpm hbm hsp hgp hsep hrp hTp)

/-! ## §2 折叠：`foldRun` 逐轮把 `roundStep` 叠到配置上 -/

/-- `B` 的累积（与 `foldRun` 同结构）。 -/
def Bacc (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (mark pad sep : Γ) :
    ℕ → List Γ → List Γ → List Γ
  | 0, _, B => B
  | (k + 1), (s :: g :: rest), B =>
      Bacc blk ι mark pad sep k (g :: rest) (Bstep blk ι mark pad s B)
  | (_ + 1), _, B => B

/-- **折叠执行**：`k` 轮，把 `roundStep` 逐轮作用到入口配置 `c` 上（`c` 作最后一个参数）。 -/
def foldRun (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (mark pad sep : Γ) :
    ℕ → List Γ → List Γ → List Γ → Cfg (ScSt Γ) Γ → Cfg (ScSt Γ) Γ
  | 0, _, _, _, c => c
  | (k + 1), (s :: g :: rest), T, B, c =>
      foldRun blk ι mark pad sep k (g :: rest) (T ++ [sep, sep]) (Bstep blk ι mark pad s B)
        (roundStep c blk ι mark pad sep B s g rest T)
  | (_ + 1), _, _, _, c => c

/-! ## §3 折叠的规格：`k` 轮后 = `seedCfg (drop k) (T ++ replicate (2k) sep) (Bacc k)` -/

theorem fold_spec (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (mark pad sep : Γ) (k : ℕ) :
    ∀ (ws T B : List Γ) (c : Cfg (ScSt Γ) Γ),
      c = seedCfg sep mark pad ws T B →
      (∀ x ∈ ws, x ≠ mark) → sep ≠ mark → (∀ x ∈ T, x ≠ mark) → pad ≠ mark →
      (∀ b : Option Bool, ι b ≠ mark) →
      (∀ x ∈ ws, x ≠ pad) → sep ≠ pad → (∀ x ∈ T, x ≠ pad) →
      k + 2 ≤ ws.length →
      foldRun blk ι mark pad sep k ws T B c
        = seedCfg sep mark pad (ws.drop k) (T ++ List.replicate (2 * k) sep)
            (Bacc blk ι mark pad sep k ws B) := by
  induction k with
  | zero =>
      intro ws T B c hc _ _ _ _ _ _ _ _ _
      subst hc
      simp only [foldRun, Bacc, List.drop_zero, List.replicate, List.append_nil]
  | succ k ih =>
      intro ws T B c hc hwsm hsm hT hpm hbm hwsp hsep hTp hlen
      cases ws with
      | nil => simp at hlen
      | cons s ws1 =>
        cases ws1 with
        | nil => simp at hlen
        | cons g rest =>
          -- ws = s :: g :: rest, hlen : Nat.succ k + 2 ≤ (s::g::rest).length
          have hlen' : k + 2 ≤ (g :: rest).length := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hws' : ∀ x ∈ (g :: rest), x ≠ mark := fun x hx => hwsm x (by simp [hx])
          have hwsp' : ∀ x ∈ (g :: rest), x ≠ pad := fun x hx => hwsp x (by simp [hx])
          have hT' : ∀ x ∈ (T ++ [sep, sep]), x ≠ mark := by
            intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact hT x h
            · rcases List.mem_cons.mp h with rfl | h
              · exact hsm
              rcases List.mem_cons.mp h with rfl | h
              · exact hsm
              exact absurd h (by simp)
          have hTp' : ∀ x ∈ (T ++ [sep, sep]), x ≠ pad := by
            intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact hTp x h
            · rcases List.mem_cons.mp h with rfl | h
              · exact hsep
              rcases List.mem_cons.mp h with rfl | h
              · exact hsep
              exact absurd h (by simp)
          -- 本轮出口 = 下一轮入口
          have hc' : roundStep c blk ι mark pad sep B s g rest T
              = seedCfg sep mark pad (g :: rest) (T ++ [sep, sep])
                  (Bstep blk ι mark pad s B) :=
            land_round_step c blk ι mark pad sep B s g rest T hc hwsm hsm hT hpm hbm
              (hwsp s (by simp)) (hwsp g (by simp)) hsep
              (fun x hx => hwsp x (by simp [hx])) hTp
          rw [foldRun]
          rw [ih (g :: rest) (T ++ [sep, sep]) (Bstep blk ι mark pad s B)
                (roundStep c blk ι mark pad sep B s g rest T) hc' hws' hsm hT' hpm hbm
                hwsp' hsep hTp' hlen']
          -- 归一化：drop、Bacc、T 累积
          simp only [Bacc, List.drop_succ_cons]
          have hrep : ([sep, sep] : List Γ) ++ List.replicate (2 * k) sep
              = List.replicate (2 * (k + 1)) sep := by
            have h2 : ([sep, sep] : List Γ) = List.replicate 2 sep := by simp
            have harith : 2 + 2 * k = 2 * (k + 1) := by ring
            rw [h2, ← List.replicate_add, harith]
          rw [List.append_assoc, hrep]

/-! ## §4 总账：`Σ_{i<L}(16(L−i)+8i+17) = 12L²+21L ≤ transcribeCost L`（`L ≥ 2`） -/

/-- 精确求和闭式：`Σ_{i<L}(16(L−i)+8i+17) = 12L²+21L`。 -/
theorem land_multi_sum_closed (L : ℕ) :
    Finset.sum (Finset.range L) (fun i => 16 * (L - i) + 8 * i + 17) = 12 * L * L + 21 * L := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hcongr : Finset.sum (Finset.range L)
            (fun i => 16 * (Nat.succ L - i) + 8 * i + 17)
          = Finset.sum (Finset.range L) (fun i => (16 * (L - i) + 8 * i + 17) + 16) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < L := Finset.mem_range.mp hi
        have hsub : Nat.succ L - i = (L - i) + 1 := by omega
        rw [hsub]; ring
      have h16 : Finset.sum (Finset.range L) (fun _ => (16 : ℕ)) = L * 16 := by
        rw [Finset.sum_const_nat (m := 16) (fun _ _ => rfl), Finset.card_range]
      rw [Finset.sum_range_succ, hcongr, Finset.sum_add_distrib, ih, h16]
      have hlast : 16 * (Nat.succ L - L) + 8 * L + 17 = 8 * L + 33 := by
        have : Nat.succ L - L = 1 := by omega
        rw [this]; ring
      rw [hlast]
      ring

/-- **`land_multi_run`（总账）**：`L` 轮的总步数（每轮真实 `16(L−i)+8i+17`）
`= 12L²+21L ≤ transcribeCost L`，只要 `L ≥ 2`（`L = 1` 退化，属 `land_round_last`）。 -/
theorem land_multi_run (L : ℕ) (hL : 2 ≤ L) :
    Finset.sum (Finset.range L) (fun i => 16 * (L - i) + 8 * i + 17)
      ≤ PvsNP.InterpBTranscribe.transcribeCost L := by
  rw [land_multi_sum_closed, PvsNP.InterpBTranscribe.transcribeCost]
  nlinarith [hL]

#print axioms PvsNP.InterpBTranscribeFin4.land_round_step
#print axioms PvsNP.InterpBTranscribeFin4.fold_spec
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_sum_closed
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_run

end InterpBTranscribeFin4
end PvsNP
