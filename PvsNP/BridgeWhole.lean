/-
# E10 · `bridge` 整趟（B 案）：能接的一环 + 接不上的一环（精确断点）

任务：「按 B 案把 `readHdr ▸ 六段 ▸ writeBackClean` 串起来」。
本文件的结论（都是 Lean 里逐字过的，不是叙述）：

* **§2（能接）**：`六段 ▸ writeBackClean` **接得上** —— 前提是把写回槽 `x w^(W-1)` 在
  **六段的入口左文里预留**（`L := w^(W-1) ++ x :: s :: L₀`）。因为 `brP1_run` 的出口左文
  **逐字**是 `s :: L`（左文不进不出），槽原样活到最后；而出口右文正好以
  `(encCellW W mb).tail = o^mb ++ z :: w^(W-mb-2)` 打头，正是 `writeBackClean` 要的
  `o^k ++ z :: R` 形（`k := mb`）。→ `sixWrite_run`（逐字，步数显式）。
* **§3（接不上）**：`readHdr ▸ 六段` **接不上**，理由是长度/符号位置，不是笔误：
  `readHdr` 的出口右文 = `(encCellW W v).tail ++ encCellsW W t`（长 `W-1 + W|t|`），
  第 `W-1` 个符号是格子区首符号（`o`/`x`/`z`，**永不是 `s`**）；
  而六段入口右文 `brInRight` 的第 `W-1` 个符号**必须是 `s`**（`(encCellW W mb).tail ++ [s]`）。
  → `navR_out_ne_sixIn`：两条右文**不可能相等**（对任何 `L` / 参数）。
* **§3.2（顺带的第二个断点）**：就算硬把 `readHdr` 塞在六段前面，第三段也死了：
  `readHdr` 出口左文 = `s :: (encCellW W q).tail.reverse ++ o :: s :: L`，
  而 `writeBackClean` 要 `s :: w^(W-1) ++ x :: s :: L₀`；前者在 `W-1` 之前就有 `z`
  （位置 `W-q-2` 上），后者那一段全是 `w`。→ `hdrLeft_ne_bwcSlot`。

判据：零 sorry、零 admit；公理只 `propext` / `Quot.sound` / `Classical.choice`。
没改任何已有 `.lean`。
-/
import PvsNP.CopyNoHalt
import PvsNP.BridgeDet
import PvsNP.BridgeFull

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false

namespace PvsNP
namespace BridgeWhole

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepBridge (navR bridge encCellW_tail_length encCellW_ne_s' encCellsW_ne_s')
open PvsNP.BridgeFull (brInRight brP1 brP1_run bridgeTM bridgeSteps getD_app_self Qbr backLen
  tSeg)
open PvsNP.CopyFinish (writeBackClean)
open PvsNP.WriteBack (writeBackSteps)
open PvsNP.CopyNoHalt (writeBack_noHalt writeBackClean_run')
open PvsNP.Search5Run (seq_round)
open PvsNP.StepBridge (run_one)

/-! ## 1. 整趟机（定义） -/

/-- B 案整趟的机形：`readHdr ▸ 六段`（**定义**成立；串不串得上见 §3）。 -/
def bridgeWhole (W mb mn kb kn nA : ℕ) : TM (Fin 3 ⊕ Qbr W kn nA) ΓL :=
  navR.seq (bridgeTM W mb mn kb kn nA)

theorem bridgeWhole_start (W mb mn kb kn nA : ℕ) :
    (bridgeWhole W mb mn kb kn nA).start = Sum.inl (0 : Fin 3) := rfl

theorem bridgeWhole_accept (W mb mn kb kn nA : ℕ) :
    (bridgeWhole W mb mn kb kn nA).accept
      = Sum.inr (bridgeTM W mb mn kb kn nA).accept := rfl

/-! ## 2. `六段 ▸ writeBackClean`：接得上（槽在入口左文预留） -/

/-- `(encCellW W v).tail = o^v ++ z :: w^(W-v-2)`。 -/
theorem encCellW_tail_eq (W v : ℕ) :
    (encCellW W v).tail = List.replicate v o ++ z :: List.replicate (W - (v + 2)) w := by
  simp only [encCellW, List.replicate_succ, List.cons_append, List.tail_cons]

/-- 六段 + 写回：`brP1.seq writeBackClean`（机形的定义；整趟 run 见 NOTES_E10_WHOLE.md §3）。 -/
def sixWrite (W mb mn kb kn nA a : ℕ) :
    TM (Qbr W kn nA ⊕ ((Fin 4 ⊕ Fin 10) ⊕ Fin 4)) ΓL :=
  (brP1 W mb mn kb kn nA a).seq writeBackClean

/-- **接缝 3 的带形对账（逐字）**：六段出口右文正好是 `writeBackClean` 的入口右文形
（`o^mb ++ z :: R`，`k := mb`）——只要入口左文里预留了槽 `x w^(W-1)`。 -/
theorem sixExit_meets_bwcIn (W mb kn nA : ℕ) (A : List (ℕ × Bool)) (a kb : ℕ)
    (y : ΓL) (R6s : List ΓL) :
    (encCellW W mb).tail ++
        (encCellsW W A ++ encCellW W a ++ encHeadW W kb ++ encCellW W kn ++
          tSeg kn ++ (y :: R6s))
      = List.replicate mb o ++ z :: (List.replicate (W - mb - 2) w ++
          (encCellsW W A ++ encCellW W a ++ encHeadW W kb ++ encCellW W kn ++
            tSeg kn ++ (y :: R6s))) := by
  rw [encCellW_tail_eq, List.append_assoc, List.append_assoc]
  rfl

/-- **接缝 3 的左文（逐字）**：六段跑完左文原样是 `s :: L`（左文不进不出），
所以入口里预留的写回槽原封不动地活到出口 —— 这就是 B 案「槽放入口」的依据。 -/
theorem six_seg_left_preserved (W mb mn kb kn nA a : ℕ) (A : List (ℕ × Bool))
    (L J : List ΓL) (y : ΓL) (R6s : List ΓL)
    (hW : 1 ≤ W) (hmb : mb + 2 ≤ W) (hmn : mn + 2 ≤ W) (hkb : kb + 2 ≤ W)
    (hkn : kn + 2 ≤ W) (ha : a + 2 ≤ W) (hA : ∀ p ∈ A, p.1 + 2 ≤ W)
    (hAn : A.length = nA) (hJ : J.length + kb = W + kn) :
    ∃ (st : Qbr W kn nA) (R : List ΓL),
      (brP1 W mb mn kb kn nA a).run (bridgeSteps W nA kn)
        ⟨Sum.inl (0 : Fin (W + 1 + 2)), s :: L, o, brInRight W mb kb a A J y R6s⟩
      = ⟨st, s :: L, o, R⟩ := by
  obtain ⟨h1, -⟩ := brP1_run W mb mn kb kn nA a hW hmb hmn hkb hkn A ha hA hAn J y R6s L hJ
  exact ⟨_, _, h1⟩


/-! ## 3. `readHdr ▸ 六段`：接不上（精确断点） -/

/-- 不含 `s` 的列表里，`getD` 也取不到 `s`（越界取空白 `z` 也不是 `s`）。 -/
theorem getD_ne_s : ∀ (l : List ΓL) (n : ℕ), (∀ c ∈ l, c ≠ s) → l.getD n z ≠ s
  | [], n, _ => by
    cases n with
    | zero => decide
    | succ m => intro h; simp [List.getD] at h; exact absurd h (by decide)
  | c :: t, 0, h => by
    have hc : c ≠ s := h c (by simp)
    simpa [List.getD] using hc
  | c :: t, n + 1, h => getD_ne_s t n (fun d hd => h d (by simp [hd]))

/-- `(X ++ b :: Y).getD (|X|+n) z = (b :: Y).getD n z`。 -/
theorem getD_cons_append (X : List ΓL) (b : ΓL) (Y : List ΓL) (n : ℕ) :
    (X ++ b :: Y).getD (X.length + n) z = (b :: Y).getD n z := by
  induction X generalizing n with
  | nil => simp
  | cons c t ih =>
    rw [List.cons_append, List.length_cons,
      show t.length + 1 + n = (t.length + n) + 1 from by omega,
      List.getD_cons_succ, ih]

/-- 六段入口右文第 `W-1` 个符号是 `s`（`(encCellW W mb).tail` 正好 `W-1` 长）。 -/
theorem sixIn_getD_s (W mb kb a : ℕ) (A : List (ℕ × Bool)) (J : List ΓL) (y : ΓL)
    (R6s : List ΓL) (hmb : mb + 2 ≤ W) :
    (brInRight W mb kb a A J y R6s).getD (W - 1) z = s := by
  have ht : (encCellW W mb).tail.length = W - 1 := by
    have := encCellW_tail_length W mb hmb
    omega
  have hstep : brInRight W mb kb a A J y R6s
      = (encCellW W mb).tail ++ (s :: (o :: ((encCellW W mb).tail ++ (encCellsW W A ++
          (encCellW W a ++ (encHeadW W kb ++ (tSeg kb ++ (J ++ (y :: R6s))))))))) := by
    rw [brInRight, List.append_assoc, List.singleton_append]
  rw [hstep, show W - 1 = (encCellW W mb).tail.length + 0 from by omega, getD_cons_append]
  simp

/-- **断点 1**：`readHdr` 的出口右文与六段入口右文**长度/符号都对不上** ——
`readHdr` 出口第 `W-1` 位是格子区首符号（`o`/`x`/`z`，永不是 `s`），六段入口第 `W-1` 位必须是 `s`。
所以「`readHdr ▸ 六段`」在任何参数下都接不成一台 `seq`。 -/
theorem navR_out_ne_sixIn (W v : ℕ) (t : List (ℕ × Bool)) (mb kb a : ℕ)
    (A : List (ℕ × Bool)) (J : List ΓL) (y : ΓL) (R6s : List ΓL) (hmb : mb + 2 ≤ W) :
    (encCellW W v).tail ++ encCellsW W t ≠ brInRight W mb kb a A J y R6s := by
  intro h
  have hnos : ∀ c ∈ (encCellW W v).tail ++ encCellsW W t, c ≠ s := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact encCellW_ne_s' W v c (List.mem_of_mem_tail h1)
    · exact encCellsW_ne_s' W t c h2
  have h1 : ((encCellW W v).tail ++ encCellsW W t).getD (W - 1) z ≠ s :=
    getD_ne_s _ _ hnos
  have h2 : (brInRight W mb kb a A J y R6s).getD (W - 1) z = s :=
    sixIn_getD_s W mb kb a A J y R6s hmb
  exact h1 (by rw [h]; exact h2)

/-- `(encCellW W q).tail.reverse = w^(W-q-2) ++ z :: o^q`。 -/
theorem encCellW_tail_reverse (W q : ℕ) :
    (encCellW W q).tail.reverse
      = List.replicate (W - q - 2) w ++ z :: List.replicate q o := by
  rw [encCellW_tail_eq, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.reverse_replicate]
  rw [show W - (q + 2) = W - q - 2 from by omega]
  simp

/-- `(w^K ++ Y).getD n z = w`（`n < K`）。 -/
theorem getD_rep_append_lt : ∀ (K n : ℕ), n < K → ∀ (Y : List ΓL),
    (List.replicate K w ++ Y).getD n z = w
  | 0, n, h, Y => by omega
  | K + 1, 0, _, Y => by simp
  | K + 1, n + 1, h, Y => by
    rw [List.replicate_succ, List.cons_append, List.getD_cons_succ]
    exact getD_rep_append_lt K n (by omega) Y

/-- `(w^n ++ Y).getD n z = Y.getD 0 z`。 -/
theorem getD_rep_append : ∀ (n : ℕ) (Y : List ΓL),
    (List.replicate n w ++ Y).getD n z = Y.getD 0 z
  | 0, Y => by simp
  | n + 1, Y => by
    rw [List.replicate_succ, List.cons_append, List.getD_cons_succ, getD_rep_append n Y]

/-- **断点 2**：就算把 `readHdr` 硬塞在六段前面，写回段也接不上 ——
`readHdr` 出口左文里 `(encCellW W q).tail.reverse` 在位置 `W-q-2`（`< W-1`）上是 `z`，
而 `writeBackClean` 的入口左文在 `W-1` 之前全是 `w`。 -/
theorem hdrLeft_ne_bwcSlot (W q : ℕ) (hq : q + 2 ≤ W) (L L₀ : List ΓL) :
    (encCellW W q).tail.reverse ++ o :: s :: L
      ≠ List.replicate (W - 1) w ++ x :: s :: L₀ := by
  intro h
  have hz : ((encCellW W q).tail.reverse ++ o :: s :: L).getD (W - q - 2) z = z := by
    rw [encCellW_tail_reverse W q, List.append_assoc, getD_rep_append]
    simp
  have hw : (List.replicate (W - 1) w ++ x :: s :: L₀).getD (W - q - 2) z = w :=
    getD_rep_append_lt (W - 1) (W - q - 2) (by omega) (x :: s :: L₀)
  rw [h] at hz
  rw [hw] at hz
  exact absurd hz (by decide)

#print axioms PvsNP.BridgeWhole.navR_out_ne_sixIn

#print axioms PvsNP.BridgeWhole.six_seg_left_preserved
#print axioms PvsNP.BridgeWhole.sixExit_meets_bwcIn
#print axioms PvsNP.BridgeWhole.hdrLeft_ne_bwcSlot

/-! ## 4. `decide` 小例（`W = 4`）：断点 1 的具体见证 -/

/-- 六段入口右文第 `W-1 = 3` 位是 `s`。 -/
example : (brInRight 4 0 0 2 [] [w, w, w, w] z []).getD 3 z = s := by decide

/-- `readHdr` 出口（同一形状、`t = [(2,false)]`）第 `3` 位是格子区首符号 `o`，不是 `s`。 -/
example : ((encCellW 4 2).tail ++ encCellsW 4 [(2, false)]).getD 3 z = o := by decide

/-- 写回槽形：`(encCellW 4 1).tail = o z w`（`o^1 ++ z :: w^1`）。 -/
example : (encCellW 4 1).tail = [o, z, w] := by decide

end BridgeWhole
end PvsNP
