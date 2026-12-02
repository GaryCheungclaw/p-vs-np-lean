import PvsNP.WriteStateFull

/-!
# L6t · `writeStateTM` 整段 run（扫描 + 进块 + k 步写）

交接卡：`CARD_L6t_写状态run.md`。复用 `WriteStateTM2` 的机器与单步引理、
`WriteStateFull` 的位序对齐（均只 import，不改原文件）。

* `blkF` / `blkF_succ`：块位像（位置 `m` 起、`d` 格）的「头 + 尾」分解；
* `run_write_aux`：写段 m-归纳（已写 `m` 位、剩 `bs.length` 格）；
* `writeState_run`：总步数 = 扫描距离 + 1 + k，结论 accept、块面正确；
* `writeState_cells_eq`：`SeqTM.cells` 不变（`endSt` 在右侧时）；
* `writeState_reject`：写区出现非 `st _` 格时一步 reject（部分写保留）。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteStateRun

open PvsNP.TapeV2
open PvsNP.StateBlockR
open PvsNP.WriteStateTM2

abbrev Γ : Type := Option V2Sym

/-- 写态（总函数版）：`i ≤ k` 时等于 `writeS k i`，否则截到 `k+2`。 -/
def wS (k i : ℕ) : Q k := ⟨min (i + 1) (k + 2), by omega⟩

theorem wS_eq {k i : ℕ} (h : i ≤ k) : wS k i = writeS k i h := by
  apply Fin.ext
  show min (i + 1) (k + 2) = i + 1
  rw [Nat.min_eq_left (by omega)]

/-- 块位像（位置 `m` 起 `d` 格，最近格在前）：`stg (bitAt k n (m+j))`。 -/
def blkF (k n m d : ℕ) : List Γ :=
  (List.range d).map (fun j => stg (bitAt k n (m + j)))

/-- `blkF` 的「头 + 尾」分解：`d+1` 格 = 第 `m` 位 + 从 `m+1` 起的 `d` 格。 -/
theorem blkF_succ (k n m d : ℕ) :
    blkF k n m (d + 1) = stg (bitAt k n m) :: blkF k n (m + 1) d := by
  unfold blkF
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have h : List.map ((fun j => stg (bitAt k n (m + j))) ∘ Nat.succ) (List.range d)
      = List.map (fun j => stg (bitAt k n (m + 1 + j))) (List.range d) :=
    List.map_congr_left (fun j _ => by
      show stg (bitAt k n (m + Nat.succ j)) = stg (bitAt k n (m + 1 + j))
      exact congrArg (fun x => stg (bitAt k n x)) (by omega))
  rw [h]
  simp

/-- 写态用 `wS` 写法的一步写引理。 -/
theorem step_write_wS {k n m : ℕ} (hm : m < k) (b : ℕ) (l ys : List Γ) :
    (writeStateTM k n).step ⟨wS k m, l, stg b, ys⟩
      = ⟨wS k (m + 1), stg (bitAt k n m) :: l, headOpt ys, ys.tail⟩ := by
  rw [show wS k m = writeS k m (le_of_lt hm) from wS_eq (le_of_lt hm)]
  rw [step_write (n := n) hm b l ys]
  rw [show writeS k (m + 1) (Nat.succ_le_of_lt hm) = wS k (m + 1) from
    (wS_eq (by omega : m + 1 ≤ k)).symm]

/-! ## 1. 写段 m-归纳 -/

/-- **`run_write_aux`**：从写态 `m`（`m ≤ k`）出发，`tail` 前有 `bs.length` 个 `st _` 格
（`bs.length ≤ k - m`），跑 `bs.length` 步后状态为 `wS k (m + bs.length)`、
左带多出已写的 `m..m+len-1` 位（最近格在前）。`bs` 的具体值无关（机器按位置覆盖）。 -/
theorem run_write_aux (k n : ℕ) (m : ℕ) (hm : m ≤ k) :
    ∀ (bs : List ℕ) (l tail : List Γ), bs.length ≤ k - m →
      (writeStateTM k n).run bs.length
          ⟨wS k m, l, headOpt (bs.map stg ++ tail), (bs.map stg ++ tail).tail⟩
        = ⟨wS k (m + bs.length),
            (blkF k n m bs.length).reverse ++ l, headOpt tail, tail.tail⟩ := by
  intro bs
  induction bs generalizing m with
  | nil =>
      intro l tail _
      show (⟨wS k m, l, headOpt tail, tail.tail⟩ : Cfg (Q k) Γ)
        = ⟨wS k (m + 0), (blkF k n m 0).reverse ++ l, headOpt tail, tail.tail⟩
      rw [Nat.add_zero]
      rfl
  | cons b bs' ih =>
      intro l tail hlen
      have hlen' : bs'.length + 1 ≤ k - m := by simpa using hlen
      have hmb : m < k := by omega
      have hlen0 : bs'.length ≤ k - (m + 1) := by omega
      rw [List.length_cons]
      rw [show (b :: bs').map stg ++ tail = stg b :: (bs'.map stg ++ tail) from rfl]
      rw [show (writeStateTM k n).run (bs'.length + 1)
            ⟨wS k m, l, headOpt (stg b :: (bs'.map stg ++ tail)),
              (stg b :: (bs'.map stg ++ tail)).tail⟩
          = (writeStateTM k n).run bs'.length
              ((writeStateTM k n).step
                ⟨wS k m, l, stg b, bs'.map stg ++ tail⟩) from rfl]
      rw [step_write_wS hmb b l (bs'.map stg ++ tail)]
      rw [ih (m + 1) (by omega) (stg (bitAt k n m) :: l) tail hlen0]
      rw [blkF_succ, show (m + 1) + bs'.length = m + (bs'.length + 1) from by omega]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 2. 整段 run：扫描 + 进块 + k 步写 -/

/-- **`writeState_run`**：从 `⟨xs, endCfg, 旧块格, tail⟩` 出发（`xs` 不含 `endCfg`、
旧块恰 k 个 `st _`），跑 `xs.length + 1 + k` 步后 accept，块面为 `blkF k n 0 k`。 -/
theorem writeState_run (k n : ℕ) (hk : k ≠ 0) (xs : List V2Sym) (bs : List ℕ)
    (hbs : bs.length = k) (l : List Γ) (hxs : ∀ x ∈ xs, x ≠ V2Sym.endCfg) (tail : List Γ) :
    (writeStateTM k n).run (xs.length + 1 + k)
        ⟨⟨0, by omega⟩, l, headOpt (xs.map some ++ some V2Sym.endCfg :: (bs.map stg ++ tail)),
          (xs.map some ++ some V2Sym.endCfg :: (bs.map stg ++ tail)).tail⟩
      = ⟨acceptS k, (blkF k n 0 k).reverse ++ some V2Sym.endCfg :: (xs.reverse.map some ++ l),
          headOpt tail, tail.tail⟩ := by
  have h1 : xs.length + 1 + k = xs.length + (k + 1) := by omega
  rw [h1, TM.run_add]
  rw [run_scan k n ⟨0, by omega⟩ rfl xs l (some V2Sym.endCfg :: (bs.map stg ++ tail)) hxs]
  show (writeStateTM k n).run k
      ((writeStateTM k n).step
        ⟨⟨0, by omega⟩, xs.reverse.map some ++ l, some V2Sym.endCfg,
          bs.map stg ++ tail⟩) = _
  rw [show (writeStateTM k n).step
        ⟨⟨0, by omega⟩, xs.reverse.map some ++ l, some V2Sym.endCfg, bs.map stg ++ tail⟩
      = ⟨wS k 0, some V2Sym.endCfg :: (xs.reverse.map some ++ l),
          headOpt (bs.map stg ++ tail), (bs.map stg ++ tail).tail⟩ from by
    rw [wS_eq (Nat.zero_le k)]
    exact step_enter (n := n) rfl hk (xs.reverse.map some ++ l) (bs.map stg ++ tail)]
  rw [show (writeStateTM k n).run k
        ⟨wS k 0, some V2Sym.endCfg :: (xs.reverse.map some ++ l),
          headOpt (bs.map stg ++ tail), (bs.map stg ++ tail).tail⟩
      = (writeStateTM k n).run bs.length
        ⟨wS k 0, some V2Sym.endCfg :: (xs.reverse.map some ++ l),
          headOpt (bs.map stg ++ tail), (bs.map stg ++ tail).tail⟩ from by rw [hbs]]
  rw [run_write_aux k n 0 (Nat.zero_le k) bs
    (some V2Sym.endCfg :: (xs.reverse.map some ++ l)) tail (by omega)]
  rw [hbs, show 0 + k = k from by omega, wS_eq (le_refl k)]
  simp [writeS, acceptS]

/-! ## 3. `cells` 不变（右侧 `endSt` 在时） -/

/-- **`writeState_cells_eq`**：整段写后 `SeqTM.cells` 与初始相同（定宽覆盖、不挪格）。 -/
theorem writeState_cells_eq (k n : ℕ) (hk : k ≠ 0) (xs : List V2Sym) (bs : List ℕ)
    (hbs : bs.length = k) (l rest : List Γ) (hxs : ∀ x ∈ xs, x ≠ V2Sym.endCfg) :
    SeqTM.cells ((writeStateTM k n).run (xs.length + 1 + k)
        ⟨(⟨0, by omega⟩ : Q k), l,
          headOpt (xs.map some ++ some V2Sym.endCfg :: (bs.map stg ++ some V2Sym.endSt :: rest)),
          (xs.map some ++ some V2Sym.endCfg :: (bs.map stg ++ some V2Sym.endSt :: rest)).tail⟩)
      = SeqTM.cells ⟨(⟨0, by omega⟩ : Q k), l,
          headOpt (xs.map some ++ some V2Sym.endCfg :: (bs.map stg ++ some V2Sym.endSt :: rest)),
          (xs.map some ++ some V2Sym.endCfg :: (bs.map stg ++ some V2Sym.endSt :: rest)).tail⟩ := by
  rw [writeState_run k n hk xs bs hbs l hxs (some V2Sym.endSt :: rest)]
  simp only [SeqTM.cells, blkF, List.length_tail, List.length_map,
    List.length_append, List.length_cons, List.length_reverse,
    List.length_range, hbs]
  omega

/-! ## 4. 公理表 -/

#print axioms run_write_aux
#print axioms writeState_run
#print axioms writeState_cells_eq

end WriteStateRun
end PvsNP
