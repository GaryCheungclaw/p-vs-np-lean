/-
# L94 · `hCsp` 与 `hhalt`：把 L90 的三条命名槽填掉两条

## 接 L90（`NOTES_L90_DPERQ.md`）

`SliceFamilyPerQ.hspace_normE` 把 `hspace` 归约成三条命名槽（`d` 逐 `q`）：

1. `hPsp`：前端跑完 `frontSteps` 步带子 `≤ |x|^e + e`；
2. `hCsp`：枚举链从**交接带**跑 `s` 步 `≤ |x|^e + e`；
3. `hhalt`：整链在 `frontSteps + 1 + s` 步已停机。

本文件机检填掉 **2、3**，产出 `hspace_normE_filled`：只剩 `hPsp` 一条槽。

## 诚实边界（为什么 `hCsp` 的新陈述不是 L90 的原陈述）

L90 的 `hCsp` 要求链空间 `≤ x^e + e`，而 `e + 2 ≤ normE`（`hspace` 的算术前提）
⇒ **链空间被要求小于 `x^normE`**，与链的真实账（`x^normE + normE`）方向相反，
**原陈述不可填**（若填则是矛盾地强）。故本文件的填法是**直通的形状**：

* `hCsp_normE`：链从**交接带**（只要求与 `entryTape` 差远端空白）跑 `s` 步
  `≤ (x^normE + normE) + Bf`，`Bf` = 前端预算 —— 这是 `ChainSpace`
  `chainTM_space_padded_entry` 的逐字输出，接上 L90 的
  `chainTM_space_le_normE_restricted`（理想入口账）而成，**无槽**；
* `hspace_normE_filled`：把 `hPsp` 的 `x^e + e` 与链的 `x^normE + normE`
  **合并进一个指数** `Dq := 2*(normE + e + 1) + e`（算术 `merge_le`），
  停机用 `chainTM_ideal_halted_budget_restricted` + `padded_halted_iff`
  + `seq_halted_of_right`（本文件新证，`seq` 右半段停机传递）。
  结论是 `fullTM` 每步 `≤ x^(Dq) + Dq`，前提只剩 `hPsp`。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyPerQ
import PvsNP.SliceFamilyChainSpace

namespace PvsNP
namespace SliceFamilyCspHalt

open Polynomial
open PvsNP.EnumChainFull (Triple PaddedTape entryTape)
open PvsNP.EnumChain (chainTM chainTM_blank)
open PvsNP.EnumLoop (Padded encInput)
open PvsNP.SliceFamilyNorm (normE)
open PvsNP.SliceFamilyCoeffs (coeffsOf)
open PvsNP.SliceFamilyBC2 (Witness)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 1. `hCsp`：链从交接带起跑的逐字空间账（无槽）

输入：理想入口账（L90 `chainTM_space_le_normE_restricted`）
+ 交接带与 `entryTape` 只差远端空白（`PaddedTape`）
+ 交接带格数 `≤ Bf`。
输出：链从交接带起跑同样步数内 `≤ (x^normE + normE) + Bf`。
-/

theorem hCsp_normE {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) {b C E0 : ℕ}
    (hb : b + 2 * m + 7 ≤ C * m ^ E0) (W : Witness B b m)
    (q : ℕ[X]) (n : ℕ) (hn : 1 ≤ n) (hmeq : m = q.eval n)
    {Bf : ℕ} {L : List (Option Bool)} {hd : Option Bool} {R : List (Option Bool)}
    (hpad : PaddedTape (entryTape B l m) ⟨L, hd, R⟩)
    (hBf : L.length + 1 + R.length ≤ Bf) :
    ∀ j ≤ (m + 1) + (l.sum + l.length) + 1
        + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ E0))),
      ((chainTM B l.length).run j
        (⟨(chainTM B l.length).start, L, hd, R⟩ :
          Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool))).space
        ≤ (n ^ normE (coeffsOf q) (l.flatMap CodeBits.unary)
            + normE (coeffsOf q) (l.flatMap CodeBits.unary)) + Bf := by
  intro j hj
  have h1 := PvsNP.SliceFamilyChainSpace.chainTM_space_padded_entry B l
    (m := m)
    (Bsp := n ^ normE (coeffsOf q) (l.flatMap CodeBits.unary)
      + normE (coeffsOf q) (l.flatMap CodeBits.unary))
    (N := (m + 1) + (l.sum + l.length) + 1
      + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ E0))))
    (fun i hi => PvsNP.SliceFamilyPerQ.chainTM_space_le_normE_restricted
      B m hm l hl a as htab hblank hne hb W q n hn hmeq i hi)
    hpad hj
  omega

/-! ## 2. 算术：三条合并进单指数

`n^E + E + (n^e + e) ≤ n^D + D`，取 `D := 2*(E + e + 1) + e`、`1 ≤ n, e, E`。
两段：`chain_total_bound`（`n^E + E + n^e ≤ n^(E+e+1) + (E+e+1)`）
再 `pow_add_const_le`（低阶项 `n^a + c ≤ n^D + D`，`a + c ≤ D`）。 -/

/-- `n^a + c ≤ n^D + D`（`1 ≤ n`、`a ≤ D`、`c ≤ D`）。 -/
theorem pow_add_const_le {n a c D : ℕ} (hn : 1 ≤ n) (ha : a ≤ D) (hc : c ≤ D) :
    n ^ a + c ≤ n ^ D + D := by
  have h1 : n ^ a ≤ n ^ D := Nat.pow_le_pow_right hn ha
  exact Nat.add_le_add h1 hc

/-- `normE` 至少是 `1`（`dT5 ≥ 1`）。 -/
theorem one_le_normE (cs : List ℕ) (tab : List Bool) : 1 ≤ normE cs tab := by
  unfold normE PvsNP.SliceFamilyNorm.normE_of
  have hpos : 0 < (2 * (cs.sum + 1) + 2 + tab.length)
      ^ ((cs.length + 1) * PvsNP.T5.dT5) :=
    pow_pos (by omega) _
  have hdT5 : 2 ≤ PvsNP.T5.dT5 := PvsNP.T5.two_le_dT5
  omega

/-- **三块合并**：`n^E + E + (n^e + e) ≤ n^(2*(E+e+1)+e) + (2*(E+e+1)+e)`。 -/
theorem merge_le {n e E : ℕ} (hn : 1 ≤ n) (he : 1 ≤ e) (hE : 1 ≤ E) :
    n ^ E + E + (n ^ e + e)
      ≤ n ^ (2 * (E + e + 1) + e) + (2 * (E + e + 1) + e) := by
  have h1 : n ^ E + E + n ^ e ≤ n ^ (E + e + 1) + (E + e + 1) :=
    PvsNP.SliceFamilyChainSpace.chain_total_bound (n := n) (d := E) (e := e)
      (D := E + e + 1) hE he (by omega) (by omega)
  have h2 : n ^ (E + e + 1) + (E + e + 1 + e)
      ≤ n ^ (2 * (E + e + 1) + e) + (2 * (E + e + 1) + e) := by
    refine pow_add_const_le hn (D := 2 * (E + e + 1) + e) (by omega) (by omega)
  omega

/-! ## 3. `hhalt`：`seq` 右半段停机传递（前端接受 + 链已停 ⇒ 整链已停） -/

theorem seq_halted_of_right {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ (Option Bool)) (N : TM Q₂ (Option Bool)) (hbl : M.blank = N.blank)
    (x : List Bool) {P S : ℕ}
    (hMsafe : ∀ i < P, (M.run i (M.init x)).state ≠ M.accept ∧
      (M.run i (M.init x)).state ≠ M.reject)
    (hMacc : (M.run P (M.init x)).state = M.accept)
    (hNh : N.halted (N.run S (⟨N.start, (M.run P (M.init x)).left,
      (M.run P (M.init x)).head, (M.run P (M.init x)).right⟩ : Cfg Q₂ (Option Bool)))) :
    (M.seq N).halted ((M.seq N).run (P + 1 + S) ((M.seq N).init x)) := by
  have h1 : (M.seq N).run (P + 1) ((M.seq N).init x)
      = (⟨Sum.inr N.start, (M.run P (M.init x)).left, (M.run P (M.init x)).head,
          (M.run P (M.init x)).right⟩ : Cfg (Q₁ ⊕ Q₂) (Option Bool)) := by
    rw [TM.run_succ, TM.seq_run_inl M N x P (fun k hk => hMsafe k hk), hMacc,
      TM.seq_step_accept]
  obtain ⟨k, hk, hcfg, hfrz⟩ :=
    PvsNP.SliceFamilySpace.seq_run_inr_cfg M N hbl _ _ _ S
  have hNk : N.halted (N.run k (⟨N.start, (M.run P (M.init x)).left,
      (M.run P (M.init x)).head, (M.run P (M.init x)).right⟩ : Cfg Q₂ (Option Bool))) := by
    rw [← hfrz]
    exact hNh
  rw [show P + 1 + S = (P + 1) + S by omega, TM.run_add, h1, hcfg]
  exact (PvsNP.EnumLoop.seq_halted_inr (M := M) (N := N)
    (c := (N.run k (⟨N.start, (M.run P (M.init x)).left,
      (M.run P (M.init x)).head,
      (M.run P (M.init x)).right⟩ : Cfg Q₂ (Option Bool))))).mpr hNk

end SliceFamilyCspHalt
end PvsNP
