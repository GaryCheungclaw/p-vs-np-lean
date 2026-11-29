import PvsNP.SliceFamilyH
import PvsNP.SliceFamilySpace
import PvsNP.ChainFrontUnary

/-!
# L58 · 前端各段的空间账（`H` / `unary` / 三段拼接）

`NOTES_L54_SPACE.md` §1.3 的缺口：`unaryTM`、Horner 站 `H`、计数器 `CT`
**自身**的 `space` 定理仓库里没有，所以 `sliceMachineForAll_space` 的
`hPsp`（前端末端 `space ≤ |x|^e`）只能当**前提**。

本文件把其中能直接算的**算出来**（零 sorry / 零 admit）：

| 名字 | 内容 |
|---|---|
| `markTM_space` / `mulTM_space` / `addTM_space` / `cleanTM_space` | 四段各自的**全程**空间界（从各自的精确 `run` 终点直接读出） |
| `unaryTM_space` | `unaryTM` 跑完 `x`：`space ≤ |x| + 2`（终点带就是 `1^{|x|} ++ [none]`） |
| `seq_space_of_parts` | **两段拼接（任意起始带子）**：两段各自全程 `≤ B` ⇒ 复合机全程 `≤ B` |
| `hTM_space` | `mul ▸ add` 全程 `≤ n + c₁n + c₀ + 3` |
| `markHM_run_exact` | `mark ▸ hTM` 的**精确**终点格局（喂下一层拼接用） |
| `HTM_space` | 站 `H`（`mark ▸ mul ▸ add ▸ clean`）全程 `≤ n + c₀ + c₁n + 3` |
| `HTM_space_le` | 同一件事的 `polyEval` 形状：`≤ |polyEval [c₀,c₁] n| + n + 3` |

## 关键点：为什么「只看终点」就够

`Cfg.space = left.length + 1 + right.length`，而 `space` 沿 `run` **单调不降**
（`PvsNP.run_space_le_run`）。所以「跑完那一步装进 `B`」⇒「之前每一步都装进 `B`」
（`PvsNP.run_space_le_of_final`）——所有单段定理都是这个形状，零额外记账。

## 拼接（三段的前两段）

`seq_space_of_parts` 是 `SliceFamilySpace.seq_space_le_of_end` 的
**任意起始带子**版（那边只认 `TM.init x`，而前端各站是从 `ofTap` 的带子起步的），
且把「左半终点装得下」换成「左半**全程**装得下」，这样可以直接把
`mark`/`hTM`/`clean` 三条单段定理串起来。三段 = 用它两遍。

## 没做的（不假装）

`CT`（计数器 `0^m + 表段 + 归位`）的 `space` 定理**仍未证**——本文件不含它的机器。
所以 `sliceMachineForAll_space` 的 `hPsp` 只能消掉「`unary` + `H`」两块，`CT` 那块仍是前提。
详见 `NOTES_L58_FRONTSPACE.md`。
-/

namespace PvsNP
namespace SliceFamilyFrontSpace2

open PvsNP.SliceFamilyFront (Station oneEntry polyEntry)
open PvsNP.EnumChainFull (Triple ofTap PaddedTape)
open PvsNP.SliceFamilyH
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.ChainFrontUnary (unaryTM unarySteps unaryTM_run)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 0. 通用小件 -/

/-- 格局空间的显式展开（`Cfg.space` 的定义，`rfl`）。 -/
theorem space_mk {Q : Type} (q : Q) (L : List (Option Bool)) (a : Option Bool)
    (R : List (Option Bool)) :
    (⟨q, L, a, R⟩ : Cfg Q (Option Bool)).space = L.length + 1 + R.length := rfl

/-- 从 `Station` 的 `safe` 拿到「没停机」。 -/
theorem not_halted_of_station {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)}
    {In Mid : ℕ → Triple} {p : ℕ → ℕ} (h : Station M In Mid p) (n j : ℕ) (hj : j < p n) :
    ¬ M.halted (M.run j (ofTap M.start (In n))) := by
  obtain ⟨h1, h2⟩ := h.safe n j hj
  exact fun hh => hh.elim h1 h2

/-! ## 1. 四段的全程空间（终点带形状 → 直接算） -/

/-- `mark`：`n + 3` 步内全程 `≤ n + 2`（终点带 `1^n Z`、头在 `Z`）。 -/
theorem markTM_space (n : ℕ) :
    ∀ i ≤ n + 3, (markTM.run i (ofTap markTM.start (oneEntry n))).space ≤ n + 2 := by
  have hfin : (markTM.run (n + 3) (ofTap markTM.start (oneEntry n))).space ≤ n + 2 := by
    have hb : ofTap markTM.start (oneEntry n)
        = ⟨0, [], zz, List.replicate n oo ++ [none]⟩ := rfl
    rw [hb, markTM_run n, space_mk]
    simp only [List.length_append, List.length_replicate, List.length_singleton, List.length_nil]
    omega
  exact PvsNP.run_space_le_of_final markTM _ hfin

/-- `mul`：`mulSteps c₁ n` 步内全程 `≤ n + c₁n + 3`（终点带 `B^n Z 1^{c₁n} Z`）。 -/
theorem mulTM_space (c1 n : ℕ) :
    ∀ i ≤ mulSteps c1 n,
      ((mulTM c1).run i (ofTap (mulTM c1).start
        ⟨List.replicate n oo ++ [zz], zz, []⟩)).space ≤ n + c1 * n + 3 := by
  have hfin : ((mulTM c1).run (mulSteps c1 n) (ofTap (mulTM c1).start
      ⟨List.replicate n oo ++ [zz], zz, []⟩)).space ≤ n + c1 * n + 3 := by
    have hb : ofTap (mulTM c1).start ⟨List.replicate n oo ++ [zz], zz, []⟩
        = ⟨mc 10, List.replicate n oo ++ [zz], zz, []⟩ := rfl
    rw [hb, mul_run_final c1 n, space_mk]
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  exact PvsNP.run_space_le_of_final (mulTM c1) _ hfin

/-- `add`：`2p + 3c₀ + 5` 步内全程 `≤ |L| + p + c₀ + 2`（终点带 `L Z 1^{p+c₀} Z`）。 -/
theorem addTM_space (c0 p : ℕ) (L : List (Option Bool)) :
    ∀ i ≤ 2 * p + 3 * c0 + 5,
      ((addTM c0).run i ⟨ac 0, L, zz, List.replicate p oo ++ [zz]⟩).space
        ≤ L.length + p + c0 + 2 := by
  have hfin : ((addTM c0).run (2 * p + 3 * c0 + 5)
      ⟨ac 0, L, zz, List.replicate p oo ++ [zz]⟩).space ≤ L.length + p + c0 + 2 := by
    rw [add_run c0 p L, space_mk]
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  exact PvsNP.run_space_le_of_final (addTM c0) _ hfin

/-- `clean`：`2n + 4 + (2k + 4)` 步内全程 `≤ n + k + 3`（终点带 `B^{n+1} Z 1^k ␣`）。 -/
theorem cleanTM_space (n k : ℕ) :
    ∀ i ≤ 2 * n + 4 + (2 * k + 4),
      (cleanTM.run i ⟨0, List.replicate n none ++ [zz], zz,
        List.replicate k oo ++ [zz]⟩).space ≤ n + k + 3 := by
  have hfin : (cleanTM.run (2 * n + 4 + (2 * k + 4))
      ⟨0, List.replicate n none ++ [zz], zz, List.replicate k oo ++ [zz]⟩).space
      ≤ n + k + 3 := by
    rw [cleanTM_run n k, space_mk]
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  exact PvsNP.run_space_le_of_final cleanTM _ hfin

/-! ## 2. 三段拼接的核心：任意起始带子的两段复合空间账 -/

/-- **两段拼接（任意起始带子）**：`M` 从 `ofTap M.start In` 跑 `P` 步到接受、
全程 `≤ B`；`N` 从交接带跑 `S` 步、全程 `≤ B` ⇒ 复合机 `P+1+S` 步内全程 `≤ B`。

与 `SliceFamilySpace.seq_space_le_of_end` 的差别：那边只认 `M.init x`（输入串），
这里认任意三元组入口 `In`，且左半要**全程**界（不是终点 + 单调），
于是可以把单段定理（§1）直接喂进来。 -/
theorem seq_space_of_parts {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ (Option Bool)) (N : TM Q₂ (Option Bool)) (hbl : M.blank = N.blank)
    (In : Triple) (ml : List (Option Bool)) (ma : Option Bool) (mr : List (Option Bool))
    {P S B : ℕ}
    (hMrun : M.run P (ofTap M.start In) = ⟨M.accept, ml, ma, mr⟩)
    (hMsafe : ∀ j < P, ¬ M.halted (M.run j (ofTap M.start In)))
    (hMsp : ∀ i ≤ P, (M.run i (ofTap M.start In)).space ≤ B)
    (hNsp : ∀ j ≤ S, (N.run j ⟨N.start, ml, ma, mr⟩).space ≤ B) :
    ∀ i ≤ P + 1 + S, ((M.seq N).run i (ofTap (M.seq N).start In)).space ≤ B := by
  intro i hi
  have hinit : (⟨Sum.inl (ofTap M.start In).state, (ofTap M.start In).left,
      (ofTap M.start In).head, (ofTap M.start In).right⟩ : Cfg (Q₁ ⊕ Q₂) (Option Bool))
      = ofTap (M.seq N).start In := rfl
  rw [← hinit]
  rcases Nat.lt_or_ge P i with hgt | hle
  · obtain ⟨j, hj⟩ : ∃ j, i = P + 1 + j := ⟨i - P - 1, by omega⟩
    subst hj
    have h1 : (M.seq N).run (P + 1)
        ⟨Sum.inl (ofTap M.start In).state, (ofTap M.start In).left,
          (ofTap M.start In).head, (ofTap M.start In).right⟩
        = ⟨Sum.inr N.start, ml, ma, mr⟩ := by
      rw [TM.run_succ (M := M.seq N) P]
      rw [TM.seq_run_inl_cfg M N (ofTap M.start In) P hMsafe]
      rw [hMrun]
      dsimp only
      rw [TM.seq_step_accept M N ml ma mr]
    rw [show P + 1 + j = (P + 1) + j by omega, TM.run_add, h1]
    exact le_trans (PvsNP.SliceFamilySpace.seq_run_inr_space_le M N hbl ml ma mr j)
      (hNsp j (by omega))
  · rw [TM.seq_run_inl_cfg M N (ofTap M.start In) i (fun k hk => hMsafe k (by omega))]
    exact hMsp i hle

/-- 两段 `Station` 复合后「没停机」（喂上面的 `hMsafe`）。 -/
theorem not_halted_comp {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    {M : TM Q₁ (Option Bool)} {N : TM Q₂ (Option Bool)}
    {In Mid Out : ℕ → Triple} {p q : ℕ → ℕ}
    (hM : Station M In Mid p) (hN : Station N Mid Out q) (n j : ℕ) (hj : j < p n + 1 + q n) :
    ¬ (M.seq N).halted ((M.seq N).run j (ofTap (M.seq N).start (In n))) := by
  obtain ⟨h1, h2⟩ := PvsNP.SliceFamilyFront.comp_safe hM hN n j hj
  exact fun hh => hh.elim h1 h2

/-! ## 3. `unaryTM`：`x ↦ 1^{|x|}` 的空间（终点 `|x| + 2`） -/

/-- **`unaryTM` 的全程空间**：`2|x|+4` 步内 `≤ |x| + 2`（终点带 `0 1^{|x|} ␣`）。 -/
theorem unaryTM_space (x : List Bool) :
    ∀ i ≤ unarySteps x, (unaryTM.run i (unaryTM.init x)).space ≤ x.length + 2 := by
  have hfin : (unaryTM.run (unarySteps x) (unaryTM.init x)).space ≤ x.length + 2 := by
    rw [unaryTM_run x, space_mk]
    simp only [List.length_nil, List.length_append, List.length_replicate, List.length_singleton]
    omega
  exact PvsNP.run_space_le_of_final unaryTM _ hfin

/-! ## 4. `mul ▸ add`（站 `H` 的内核） -/

/-- **`hTM` 的全程空间**：`hSteps` 步内 `≤ n + c₁n + c₀ + 3`。

`mul` 段终点带是 `B^n Z 1^{c₁n} Z`（`n + c₁n + 3`），`add` 段在它上面再把积区冲到
`1^{c₁n+c₀}`（`n + c₁n + c₀ + 3`），所以取两者最大。 -/
theorem hTM_space (c0 c1 n : ℕ) :
    ∀ i ≤ hSteps c0 c1 n,
      ((hTM c0 c1).run i (ofTap (hTM c0 c1).start
        ⟨List.replicate n oo ++ [zz], zz, []⟩)).space ≤ n + c1 * n + c0 + 3 := by
  have hmid : (mulTM c1).run (mulSteps c1 n)
      (ofTap (mulTM c1).start ⟨List.replicate n oo ++ [zz], zz, []⟩)
      = ⟨(mulTM c1).accept, List.replicate n none ++ [zz], zz,
          List.replicate (c1 * n) oo ++ [zz]⟩ := by
    have hb : ofTap (mulTM c1).start ⟨List.replicate n oo ++ [zz], zz, []⟩
        = ⟨mc 10, List.replicate n oo ++ [zz], zz, []⟩ := rfl
    rw [hb, mul_run_final c1 n]
    rfl
  rw [show hSteps c0 c1 n = mulSteps c1 n + 1 + (2 * (c1 * n) + 3 * c0 + 5) from rfl]
  refine seq_space_of_parts (mulTM c1) (addTM c0) rfl _ _ _ _ hmid ?_ ?_ ?_
  · intro j hj
    exact not_halted_of_station (mulStation c1) n j hj
  · intro i hi
    exact le_trans (mulTM_space c1 n i hi) (by omega)
  · intro j hj
    refine le_trans (addTM_space c0 (c1 * n) (List.replicate n none ++ [zz]) j hj) ?_
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega

/-! ## 5. `mark ▸ hTM` 的精确终点（喂下一层拼接） -/

/-- **`mark ▸ hTM` 的精确终点**：`(n+3)+1+hSteps` 步后停在 `add` 的接受态，
带子正好是 `B^n Z 1^{c₀+c₁n} Z`。 -/
theorem markHM_run_exact (c0 c1 n : ℕ) :
    (markTM.seq (hTM c0 c1)).run ((n + 3) + 1 + hSteps c0 c1 n)
        (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n))
      = ⟨Sum.inr (hTM c0 c1).accept, List.replicate n none ++ [zz], zz,
          List.replicate (c0 + c1 * n) oo ++ [zz]⟩ := by
  have hMsafe : ∀ j < n + 3, ¬ markTM.halted
      (markTM.run j (ofTap markTM.start (oneEntry n))) :=
    fun j hj => not_halted_of_station markStation n j hj
  have hmid : markTM.run (n + 3) (ofTap markTM.start (oneEntry n))
      = ⟨markTM.accept, List.replicate n oo ++ [zz], zz, ([] : List (Option Bool))⟩ := by
    have hb : ofTap markTM.start (oneEntry n)
        = ⟨0, [], zz, List.replicate n oo ++ [none]⟩ := rfl
    rw [hb, markTM_run n]
    rfl
  have hacc : (markTM.run (n + 3) (ofTap markTM.start (oneEntry n))).state = markTM.accept := by
    rw [hmid]
  have hseq := TM.seq_run_append_cfg_free (M := markTM) (N := hTM c0 c1) rfl
    (ofTap markTM.start (oneEntry n)) (n + 3) (hSteps c0 c1 n) hMsafe hacc
  rw [hmid] at hseq
  dsimp only at hseq
  have hb2 : (⟨(hTM c0 c1).start, List.replicate n oo ++ [zz], zz,
      ([] : List (Option Bool))⟩ : Cfg (MQ c1 ⊕ MA c0) (Option Bool))
      = ofTap (hTM c0 c1).start ⟨List.replicate n oo ++ [zz], zz, []⟩ := rfl
  rw [hb2, hTM_run_exact c0 c1 n] at hseq
  have hinit : (⟨Sum.inl (ofTap markTM.start (oneEntry n)).state,
      (ofTap markTM.start (oneEntry n)).left, (ofTap markTM.start (oneEntry n)).head,
      (ofTap markTM.start (oneEntry n)).right⟩ :
        Cfg (Fin 5 ⊕ (MQ c1 ⊕ MA c0)) (Option Bool))
      = ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n) := rfl
  rw [← hinit, hseq]

/-! ## 6. 对外：站 `H`（`mark ▸ mul ▸ add ▸ clean`）的全程空间 -/

/-- **站 `H` 的全程空间**：`hHSteps` 步内 `≤ n + c₀ + c₁n + 3`。

三段 = `seq_space_of_parts` 两遍：先 `mark ▸ hTM`（§5 的精确终点 + §1 的 `mark` 界
+ §4 的 `hTM` 界），再 `(mark▸hTM) ▸ clean`（§1 的 `clean` 界）。 -/
theorem HTM_space (c0 c1 n : ℕ) :
    ∀ i ≤ hHSteps c0 c1 n,
      ((HTM c0 c1).run i (ofTap (HTM c0 c1).start (oneEntry n))).space
        ≤ n + c0 + c1 * n + 3 := by
  have hMarkH : ∀ i ≤ (n + 3) + 1 + hSteps c0 c1 n,
      ((markTM.seq (hTM c0 c1)).run i
        (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n))).space ≤ n + c0 + c1 * n + 3 := by
    have hmid : markTM.run (n + 3) (ofTap markTM.start (oneEntry n))
        = ⟨markTM.accept, List.replicate n oo ++ [zz], zz, ([] : List (Option Bool))⟩ := by
      have hb : ofTap markTM.start (oneEntry n)
          = ⟨0, [], zz, List.replicate n oo ++ [none]⟩ := rfl
      rw [hb, markTM_run n]
      rfl
    refine seq_space_of_parts markTM (hTM c0 c1) rfl (oneEntry n) _ _ _ hmid ?_ ?_ ?_
    · intro j hj
      exact not_halted_of_station markStation n j hj
    · intro i hi
      exact le_trans (markTM_space n i hi) (by omega)
    · intro j hj
      exact le_trans (hTM_space c0 c1 n j hj) (by omega)
  rw [show hHSteps c0 c1 n
      = ((n + 3) + 1 + hSteps c0 c1 n) + 1
        + (2 * n + 4 + (2 * (c0 + c1 * n) + 4)) from rfl]
  refine seq_space_of_parts (markTM.seq (hTM c0 c1)) cleanTM rfl (oneEntry n) _ _ _
    (markHM_run_exact c0 c1 n) ?_ ?_ ?_
  · intro j hj
    exact not_halted_comp markStation (hStation c0 c1) n j hj
  · exact hMarkH
  · intro j hj
    exact le_trans (cleanTM_space n (c0 + c1 * n) j hj) (by omega)

/-- 同一条界写成 `polyEval` 形状：`≤ polyEval [c₀,c₁] n + n + 3`（即 `O(|polyEval| + n)`）。 -/
theorem HTM_space_le (c0 c1 n : ℕ) :
    ∀ i ≤ hHSteps c0 c1 n,
      ((HTM c0 c1).run i (ofTap (HTM c0 c1).start (oneEntry n))).space
        ≤ polyEval [c0, c1] n + n + 3 := by
  intro i hi
  have h := HTM_space c0 c1 n i hi
  rw [polyEval_pair]
  omega

/-- **站 `H` 的终点空间精确值**：`hHSteps` 步后正是 `n + c₀ + c₁n + 3`
（左带留 `n+1` 个空白 + 右带 `1^{c₀+c₁n} ␣`）。 -/
theorem HTM_run_end_space (c0 c1 n : ℕ) :
    ((HTM c0 c1).run (hHSteps c0 c1 n)
      (ofTap (HTM c0 c1).start (oneEntry n))).space = n + c0 + c1 * n + 3 := by
  have hMsafe : ∀ j < (n + 3) + 1 + hSteps c0 c1 n,
      ¬ (markTM.seq (hTM c0 c1)).halted
        ((markTM.seq (hTM c0 c1)).run j
          (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n))) :=
    fun j hj => not_halted_comp markStation (hStation c0 c1) n j hj
  have hacc : ((markTM.seq (hTM c0 c1)).run ((n + 3) + 1 + hSteps c0 c1 n)
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n))).state
      = (markTM.seq (hTM c0 c1)).accept := by
    rw [markHM_run_exact]
    rfl
  have hseq := TM.seq_run_append_cfg_free (M := markTM.seq (hTM c0 c1)) (N := cleanTM) rfl
    (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)) ((n + 3) + 1 + hSteps c0 c1 n)
    (2 * n + 4 + (2 * (c0 + c1 * n) + 4)) hMsafe hacc
  rw [markHM_run_exact c0 c1 n] at hseq
  dsimp only at hseq
  have hb2 : (⟨(cleanTM).start, List.replicate n none ++ [zz], zz,
      List.replicate (c0 + c1 * n) oo ++ [zz]⟩ : Cfg (Fin 10) (Option Bool))
      = ⟨0, List.replicate n none ++ [zz], zz,
          List.replicate (c0 + c1 * n) oo ++ [zz]⟩ := rfl
  rw [hb2, cleanTM_run n (c0 + c1 * n)] at hseq
  have hinit : (⟨Sum.inl (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).state,
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).left,
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).head,
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).right⟩ :
        Cfg (((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10)) (Option Bool))
      = ofTap ((markTM.seq (hTM c0 c1)).seq cleanTM).start (oneEntry n) := rfl
  rw [show HTM c0 c1 = (markTM.seq (hTM c0 c1)).seq cleanTM from rfl,
    show hHSteps c0 c1 n
      = ((n + 3) + 1 + hSteps c0 c1 n) + 1
        + (2 * n + 4 + (2 * (c0 + c1 * n) + 4)) from rfl,
    ← hinit, hseq, space_mk]
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

end SliceFamilyFrontSpace2
end PvsNP
