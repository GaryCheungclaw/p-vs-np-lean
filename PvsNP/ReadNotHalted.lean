/-
# L7ae · 两台读机的「不提前停」

`readHeadV3` / `readStateV3` 的读头往左回走，位置界失效（终点 `|left|` 远小于步数），
所以走「相位分段 + 偏跑」：先把 `run_scan` / `run_bits_left` 改造成 `take` 版，
再按「扫描段 / 过格段 / 读头位段」三段拼出前缀状态值 < 2^k。

不改两台原语文件；本文件只新增。
-/

import PvsNP.ReadHeadV3TM
import PvsNP.ReadStateV3TM

set_option autoImplicit false

namespace PvsNP
namespace ReadNotHalted

open PvsNP.TapeV3

/-! ## 1. 偏跑：扫描段（`take` 版） -/

theorem readHead_run_scan_take (k : ℕ) :
    ∀ (xs : List V3Sym) (l rest : List (Option V3Sym)) (j : ℕ),
      (∀ x ∈ xs, ReadHeadV3TM.ScanPass x) → j ≤ xs.length →
      (ReadHeadV3TM.readHeadV3TM k).run j
          (ReadHeadV3TM.scanCfg k xs (ReadHeadV3TM.scanS k) l rest)
        = ReadHeadV3TM.zc k (ReadHeadV3TM.scanS k)
            ((xs.take j).reverse.map some ++ l) ((xs.drop j).map some ++ rest)
  | [], l, rest, j, _, hj => by
      simp at hj
      subst hj
      rfl
  | s :: xs, l, rest, j, h, hj => by
      have hs : ReadHeadV3TM.ScanPass s := h s (by simp)
      have hxs : ∀ x ∈ xs, ReadHeadV3TM.ScanPass x := fun x hx => h x (by simp [hx])
      cases j with
      | zero => rfl
      | succ j =>
          have hj' : j ≤ xs.length := by simpa using hj
          simp only [TM.run]
          rw [ReadHeadV3TM.step_scan l rest hs,
            readHead_run_scan_take k xs (some s :: l) rest j hxs hj']
          simp [List.take_succ_cons, List.reverse_cons, List.map_append,
            List.append_assoc]

theorem readState_run_scan_take (k : ℕ) :
    ∀ (xs : List V3Sym) (l rest : List (Option V3Sym)) (j : ℕ),
      (∀ x ∈ xs, ReadStateV3TM.ScanPass x) → j ≤ xs.length →
      (ReadStateV3TM.readStateV3TM k).run j
          (ReadStateV3TM.scanCfg k xs (ReadStateV3TM.scanS k) l rest)
        = ReadStateV3TM.zc k (ReadStateV3TM.scanS k)
            ((xs.take j).reverse.map some ++ l) ((xs.drop j).map some ++ rest)
  | [], l, rest, j, _, hj => by
      simp at hj
      subst hj
      rfl
  | s :: xs, l, rest, j, h, hj => by
      have hs : ReadStateV3TM.ScanPass s := h s (by simp)
      have hxs : ∀ x ∈ xs, ReadStateV3TM.ScanPass x := fun x hx => h x (by simp [hx])
      cases j with
      | zero => rfl
      | succ j =>
          have hj' : j ≤ xs.length := by simpa using hj
          simp only [TM.run]
          rw [ReadStateV3TM.step_scan l rest hs,
            readState_run_scan_take k xs (some s :: l) rest j hxs hj']
          simp [List.take_succ_cons, List.reverse_cons, List.map_append,
            List.append_assoc]

/-! ## 2. 偏跑：读位段（`take` 版，带值界假设） -/

theorem readHead_run_bits_take (k : ℕ) :
    ∀ (W : List ℕ) (q : ℕ) (hq : q < 2 ^ k) (rest : List V3Sym)
      (ys : List (Option V3Sym)) (_hbits : ∀ b ∈ W, b ≤ 1)
      (hbnd : ∀ (i : ℕ), i ≤ W.length → ReadHeadV3TM.walkVal q (W.take i) < 2 ^ k),
      ∀ (j : ℕ) (hj : j ≤ W.length),
      (ReadHeadV3TM.readHeadV3TM k).run j
          (ReadHeadV3TM.wcf k ⟨q, by omega⟩ (W.map V3Sym.b ++ rest) ys)
        = ReadHeadV3TM.wcf k ⟨ReadHeadV3TM.walkVal q (W.take j), by
            have := hbnd j hj; omega⟩ ((W.drop j).map V3Sym.b ++ rest)
            ((W.take j).reverse.map (fun b => some (V3Sym.b b)) ++ ys)
  | [], q, hq, rest, ys, _, _, j, hj => by
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      simp [TM.run, ReadHeadV3TM.walkVal]
  | b :: t, q, hq, rest, ys, hbits, hbnd, j, hj => by
      have hb : b ≤ 1 := hbits b (by simp)
      have hbt : ∀ x ∈ t, x ≤ 1 := fun x hx => hbits x (by simp [hx])
      have hb1 : q * 2 + b < 2 ^ k := by
        have := hbnd 1 (by simp)
        simpa [ReadHeadV3TM.walkVal] using this
      have hbnd' : ∀ i, i ≤ t.length →
          ReadHeadV3TM.walkVal (q * 2 + b) (t.take i) < 2 ^ k := by
        intro i hi
        have := hbnd (i + 1) (by simpa using hi)
        simpa [List.take_succ_cons, ReadHeadV3TM.walkVal] using this
      cases j with
      | zero => rfl
      | succ j =>
          have hj' : j ≤ t.length := by simpa using hj
          simp only [TM.run, List.map_cons, List.cons_append]
          rw [ReadHeadV3TM.step_bit_left hq hb hb1 (t.map V3Sym.b ++ rest) ys,
            readHead_run_bits_take k t (q * 2 + b) hb1 rest
              (some (V3Sym.b b) :: ys) hbt hbnd' j hj']
          simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.map_append,
            List.append_assoc, ReadHeadV3TM.walkVal]

theorem readState_run_bits_take (k : ℕ) :
    ∀ (W : List ℕ) (q : ℕ) (hq : q < 2 ^ k) (rest : List V3Sym)
      (ys : List (Option V3Sym)) (_hbits : ∀ b ∈ W, b ≤ 1)
      (hbnd : ∀ (i : ℕ), i ≤ W.length → ReadHeadV3TM.walkVal q (W.take i) < 2 ^ k),
      ∀ (j : ℕ) (hj : j ≤ W.length),
      (ReadStateV3TM.readStateV3TM k).run j
          (ReadStateV3TM.wcf k ⟨q, by omega⟩ (W.map V3Sym.b ++ rest) ys)
        = ReadStateV3TM.wcf k ⟨ReadHeadV3TM.walkVal q (W.take j), by
            have := hbnd j hj; omega⟩ ((W.drop j).map V3Sym.b ++ rest)
            ((W.take j).reverse.map (fun b => some (V3Sym.b b)) ++ ys)
  | [], q, hq, rest, ys, _, _, j, hj => by
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      simp [TM.run, ReadHeadV3TM.walkVal]
  | b :: t, q, hq, rest, ys, hbits, hbnd, j, hj => by
      have hb : b ≤ 1 := hbits b (by simp)
      have hbt : ∀ x ∈ t, x ≤ 1 := fun x hx => hbits x (by simp [hx])
      have hb1 : q * 2 + b < 2 ^ k := by
        have := hbnd 1 (by simp)
        simpa [ReadHeadV3TM.walkVal] using this
      have hbnd' : ∀ i, i ≤ t.length →
          ReadHeadV3TM.walkVal (q * 2 + b) (t.take i) < 2 ^ k := by
        intro i hi
        have := hbnd (i + 1) (by simpa using hi)
        simpa [List.take_succ_cons, ReadHeadV3TM.walkVal] using this
      cases j with
      | zero => rfl
      | succ j =>
          have hj' : j ≤ t.length := by simpa using hj
          simp only [TM.run, List.map_cons, List.cons_append]
          rw [ReadStateV3TM.step_bit_left hq hb hb1 (t.map V3Sym.b ++ rest) ys,
            readState_run_bits_take k t (q * 2 + b) hb1 rest
              (some (V3Sym.b b) :: ys) hbt hbnd' j hj']
          simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.map_append,
            List.append_assoc, ReadHeadV3TM.walkVal]

/-! ## 3. 位串前缀的值界 -/

/-- `take` 里的元素仍是原表的元素（只消 `take`，不引库引理）。 -/
theorem mem_take_of_mem {l : List ℕ} (t b : ℕ) (hb : b ∈ l.take t) : b ∈ l := by
  induction t generalizing l with
  | zero => simp at hb
  | succ t ih =>
      cases l with
      | nil => simp at hb
      | cons x xs =>
          rw [List.take_succ_cons] at hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · simp
          · exact List.mem_cons_of_mem x (ih hb)

theorem bits_rev_take_lt (k n : ℕ) :
    ∀ t, t ≤ k → ReadHeadV3TM.walkVal 0 ((bits k n).reverse.take t) < 2 ^ k := by
  intro t ht
  have hbits : ∀ b ∈ (bits k n).reverse.take t, b ≤ 1 := by
    intro b hb
    have hb' : b ∈ (bits k n).reverse := mem_take_of_mem t b hb
    rw [List.mem_reverse] at hb'
    exact ReadHeadV3TM.bits_le k n b hb'
  have hlen : ((bits k n).reverse.take t).length ≤ t := by
    rw [List.length_take]; omega
  have hle := ReadHeadV3TM.walkVal_le 0 ((bits k n).reverse.take t) hbits
  simp only [Nat.zero_add, Nat.one_mul] at hle
  have h2 : 2 ^ ((bits k n).reverse.take t).length ≤ 2 ^ k :=
    pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2) (by omega)
  have hp : 0 < 2 ^ ((bits k n).reverse.take t).length := by positivity
  omega

/-! ## 4. 过格段：`j` 步后的状态值仍 < 2^k -/

theorem readHead_cells_take_lt (k : ℕ) :
    ∀ (vs : List ℕ), (∀ v ∈ vs, v < 2 ^ k) →
      ∀ (j : ℕ), j ≤ (cells k vs).length →
      ∀ (q : ℕ) (hq : q < 2 ^ k) (rest : List V3Sym) (ys : List (Option V3Sym)),
      ((ReadHeadV3TM.readHeadV3TM k).run j
        (ReadHeadV3TM.wcf k ⟨q, by omega⟩ ((cells k vs).reverse ++ rest) ys)).state.val
        < 2 ^ k
  | [], hvs, j, hj, q, hq, rest, ys => by
      have hj0 : j = 0 := by have := hj; simp [cells] at this; omega
      subst hj0
      simpa [ReadHeadV3TM.wcf, TM.run, cells] using hq
  | v :: vs, hvs, j, hj, q, hq, rest, ys => by
      have hv : v < 2 ^ k := hvs v (by simp)
      have hvs' : ∀ u ∈ vs, u < 2 ^ k := fun u hu => hvs u (by simp [hu])
      have hcons : cells k (v :: vs) = cell k v ++ cells k vs := cells_cons k v vs
      have htotal : (cells k (v :: vs)).length = (k + 1) + (cells k vs).length := by
        rw [hcons, List.length_append, cell_length]
      have hj' : j ≤ (k + 1) + (cells k vs).length := by omega
      by_cases hle : j ≤ (cells k vs).length
      · rw [hcons, List.reverse_append, List.append_assoc]
        exact readHead_cells_take_lt k vs hvs' j hle q hq ((cell k v).reverse ++ rest) ys
      · simp only [not_le] at hle
        obtain ⟨t, ht, rfl⟩ : ∃ t, t ≤ k ∧ j = (cells k vs).length + 1 + t := by
          refine ⟨j - ((cells k vs).length + 1), ?_, by omega⟩
          omega
        rw [hcons, List.reverse_append, List.append_assoc]
        rw [show (cells k vs).length + 1 + t
            = (cells k vs).reverse.length + (1 + t) from by
          simp [List.length_reverse]; omega]
        rw [TM.run_add (m := (cells k vs).reverse.length) (n := 1 + t),
          ReadHeadV3TM.run_cellrevs k vs hvs' q hq ((cell k v).reverse ++ rest) ys]
        have hout : ReadHeadV3TM.outState vs q < 2 ^ k := by
          cases vs with
          | nil => simpa [ReadHeadV3TM.outState] using hq
          | cons u us => simpa [ReadHeadV3TM.outState] using hvs' u (by simp)
        rw [ReadHeadV3TM.cell_reverse k v, List.cons_append]
        rw [TM.run_add (m := 1) (n := t), ReadHeadV3TM.run_one,
          ReadHeadV3TM.step_sep_left hout _ _]
        have hbits1 : ∀ b ∈ (bits k v).reverse, b ≤ 1 := by
          intro b hb
          rw [List.mem_reverse] at hb
          exact ReadHeadV3TM.bits_le k v b hb
        have hbnd0 : ∀ i, i ≤ (bits k v).reverse.length →
            ReadHeadV3TM.walkVal 0 ((bits k v).reverse.take i) < 2 ^ k := by
          intro i hi
          simpa [bits_length] using bits_rev_take_lt k v i (by simpa [bits_length] using hi)
        rw [readHead_run_bits_take k ((bits k v).reverse) 0 (by positivity) rest
          (some V3Sym.sep :: ((cells k vs).map some ++ ys)) hbits1 hbnd0
          t (by simpa [bits_length] using ht)]
        simpa [ReadHeadV3TM.wcf] using hbnd0 t (by simpa [bits_length] using ht)

/-! ## 5. 前缀状态界：从「扫描刚撞 `endCfg`」起 -/

theorem readHead_prefix_lt (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hR : ∀ v ∈ R, v < 2 ^ k) :
    ∀ j, j ≤ R.length * (k + 1) + k + 1 →
      ((ReadHeadV3TM.readHeadV3TM k).run j
        (ReadHeadV3TM.wcf k ⟨0, by positivity⟩ ((ReadHeadV3TM.preList k L h R).reverse)
          (some V3Sym.endCfg ::
            ((cell k s).map some ++ (some V3Sym.endSt :: tail))))).state.val < 2 ^ k := by
  intro j hj
  rw [ReadHeadV3TM.preList_reverse k L h R]
  have hcellen : (cells k R).length = R.length * (k + 1) := cells_length k R
  by_cases hle : j ≤ R.length * (k + 1)
  · have hlen2 : j ≤ (cells k R).length := by rw [hcellen]; exact hle
    have := readHead_cells_take_lt k R hR j hlen2 0 (by positivity)
      (V3Sym.sep :: ((bits k h).reverse.map V3Sym.b ++
        (V3Sym.hd :: ReadHeadV3TM.junk k L)))
      (some V3Sym.endCfg :: ((cell k s).map some ++ (some V3Sym.endSt :: tail)))
    simpa using this
  · simp only [not_le] at hle
    obtain ⟨t, ht, rfl⟩ : ∃ t, t ≤ k ∧ j = R.length * (k + 1) + 1 + t := by
      refine ⟨j - (R.length * (k + 1) + 1), ?_, by omega⟩
      omega
    rw [show R.length * (k + 1) + 1 + t = (cells k R).reverse.length + (1 + t) from by
      simp [List.length_reverse, hcellen]; omega]
    rw [TM.run_add (m := (cells k R).reverse.length) (n := 1 + t),
      ReadHeadV3TM.run_cellrevs k R hR 0 (by positivity)
        (V3Sym.sep :: ((bits k h).reverse.map V3Sym.b ++
          (V3Sym.hd :: ReadHeadV3TM.junk k L)))
        (some V3Sym.endCfg :: ((cell k s).map some ++ (some V3Sym.endSt :: tail)))]
    have hout : ReadHeadV3TM.outState R 0 < 2 ^ k := by
      cases R with
      | nil => simp [ReadHeadV3TM.outState]
      | cons v vs => simpa [ReadHeadV3TM.outState] using hR v (by simp)
    rw [TM.run_add (m := 1) (n := t), ReadHeadV3TM.run_one,
      ReadHeadV3TM.step_sep_left hout _ _]
    have hbits1 : ∀ b ∈ (bits k h).reverse, b ≤ 1 := by
      intro b hb
      rw [List.mem_reverse] at hb
      exact ReadHeadV3TM.bits_le k h b hb
    have hbnd0 : ∀ i, i ≤ (bits k h).reverse.length →
        ReadHeadV3TM.walkVal 0 ((bits k h).reverse.take i) < 2 ^ k := by
      intro i hi
      simpa [bits_length] using bits_rev_take_lt k h i (by simpa [bits_length] using hi)
    rw [readHead_run_bits_take k ((bits k h).reverse) 0 (by positivity)
      (V3Sym.hd :: ReadHeadV3TM.junk k L)
      (some V3Sym.sep :: ((cells k R).map some ++
        (some V3Sym.endCfg :: ((cell k s).map some ++ (some V3Sym.endSt :: tail)))))
      hbits1 hbnd0 t (by simpa [bits_length] using ht)]
    simpa [ReadHeadV3TM.wcf] using hbnd0 t (by simpa [bits_length] using ht)

/-! ## 6. `readHeadV3` 不提前停 -/

theorem readHeadV3_not_halted_before (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hR : ∀ v ∈ R, v < 2 ^ k) :
    ∀ i, i ≤ (ReadHeadV3TM.preList k L h R).length + R.length * (k + 1) + k + 2 →
      ¬ (ReadHeadV3TM.readHeadV3TM k).halted
          ((ReadHeadV3TM.readHeadV3TM k).run i (ReadHeadV3TM.initCfg k L h R s tail)) := by
  intro i hi hh
  have hinit : ReadHeadV3TM.initCfg k L h R s tail
      = ReadHeadV3TM.scanCfg k (ReadHeadV3TM.preList k L h R) (ReadHeadV3TM.scanS k) []
          (some V3Sym.endCfg ::
            ((cell k s).map some ++ (some V3Sym.endSt :: tail))) := by
    simp [ReadHeadV3TM.initCfg, ReadHeadV3TM.scanCfg, ReadHeadV3TM.preList, encodeV3,
      cell_eq, List.map_append, List.append_assoc]
  have hbound : ((ReadHeadV3TM.readHeadV3TM k).run i
      (ReadHeadV3TM.initCfg k L h R s tail)).state.val < 2 ^ k + 1 := by
    by_cases hle : i ≤ (ReadHeadV3TM.preList k L h R).length
    · rw [hinit, readHead_run_scan_take k (ReadHeadV3TM.preList k L h R) [] _
          i (ReadHeadV3TM.preList_pass k L h R) hle]
      simp [ReadHeadV3TM.zc, ReadHeadV3TM.scanS]
    · simp only [not_le] at hle
      obtain ⟨j, rfl⟩ : ∃ j, i = (ReadHeadV3TM.preList k L h R).length + 1 + j :=
        ⟨i - ((ReadHeadV3TM.preList k L h R).length + 1), by omega⟩
      have hj : j ≤ R.length * (k + 1) + k + 1 := by omega
      rw [show (ReadHeadV3TM.preList k L h R).length + 1 + j
          = ((ReadHeadV3TM.preList k L h R).length + 1) + j from rfl,
        hinit, TM.run_add (m := (ReadHeadV3TM.preList k L h R).length + 1) (n := j),
        (ReadHeadV3TM.readHeadV3_find k L h R
          ((cell k s).map some ++ (some V3Sym.endSt :: tail))).2]
      have := readHead_prefix_lt k L h R s tail hR j hj
      omega
  rcases hh with hacc | hrej
  · have hv : ((ReadHeadV3TM.readHeadV3TM k).run i
        (ReadHeadV3TM.initCfg k L h R s tail)).state.val = 2 ^ k + 1 := by
      rw [hacc]; rfl
    omega
  · have hv : ((ReadHeadV3TM.readHeadV3TM k).run i
        (ReadHeadV3TM.initCfg k L h R s tail)).state.val = 2 ^ k + 2 := by
      rw [hrej]; rfl
    omega

/-! ## 7. `readStateV3` 的前缀状态界与不提前停 -/

theorem readState_prefix_lt (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) :
    ∀ j, j ≤ (cell k s).length →
      ((ReadStateV3TM.readStateV3TM k).run j
        (ReadStateV3TM.wcf k ⟨0, by positivity⟩
          ((ReadStateV3TM.preVal k L h R s).reverse)
          (some V3Sym.endSt :: tail))).state.val < 2 ^ k := by
  intro j hj
  rw [ReadStateV3TM.preVal_reverse k L h R s, ReadStateV3TM.cell_reverse k s]
  cases j with
  | zero => simp [ReadStateV3TM.wcf, TM.run]
  | succ j =>
      have hj' : j ≤ k := by
        have hc := cell_length k s; omega
      simp only [TM.run, List.cons_append]
      rw [ReadStateV3TM.step_sep_left (q := 0) (by positivity) _ _]
      have hbits1 : ∀ b ∈ (bits k s).reverse, b ≤ 1 := by
        intro b hb
        rw [List.mem_reverse] at hb
        exact ReadHeadV3TM.bits_le k s b hb
      have hbnd0 : ∀ i, i ≤ (bits k s).reverse.length →
          ReadHeadV3TM.walkVal 0 ((bits k s).reverse.take i) < 2 ^ k := by
        intro i hi
        simpa [bits_length] using bits_rev_take_lt k s i (by simpa [bits_length] using hi)
      erw [readState_run_bits_take k ((bits k s).reverse) 0 (by positivity)
        (V3Sym.endCfg :: (ReadHeadV3TM.preList k L h R).reverse)
        (some V3Sym.sep :: (some V3Sym.endSt :: tail))
        hbits1 hbnd0 j (by simpa [bits_length] using hj')]
      simpa [ReadStateV3TM.wcf] using hbnd0 j (by simpa [bits_length] using hj')

theorem readStateV3_not_halted_before (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (s : ℕ) (tail : List (Option V3Sym)) :
    ∀ i, i ≤ (ReadStateV3TM.preVal k L h R s).length + 1 + (cell k s).length →
      ¬ (ReadStateV3TM.readStateV3TM k).halted
          ((ReadStateV3TM.readStateV3TM k).run i
            (ReadStateV3TM.initCfg k L h R s tail)) := by
  intro i hi hh
  have hinit : ReadStateV3TM.initCfg k L h R s tail
      = ReadStateV3TM.scanCfg k (ReadStateV3TM.preVal k L h R s)
          (ReadStateV3TM.scanS k) [] (some V3Sym.endSt :: tail) := by
    simp [ReadStateV3TM.initCfg, ReadStateV3TM.scanCfg, ReadStateV3TM.preVal,
      ReadStateV3TM.preList, encodeV3, cell_eq, List.map_append, List.append_assoc]
  have hbound : ((ReadStateV3TM.readStateV3TM k).run i
      (ReadStateV3TM.initCfg k L h R s tail)).state.val < 2 ^ k + 1 := by
    by_cases hle : i ≤ (ReadStateV3TM.preVal k L h R s).length
    · rw [hinit, readState_run_scan_take k (ReadStateV3TM.preVal k L h R s) [] _
          i (ReadStateV3TM.preVal_pass k L h R s) hle]
      simp [ReadStateV3TM.zc, ReadStateV3TM.scanS]
    · simp only [not_le] at hle
      obtain ⟨j, rfl⟩ :
          ∃ j, i = (ReadStateV3TM.preVal k L h R s).length + 1 + j :=
        ⟨i - ((ReadStateV3TM.preVal k L h R s).length + 1), by omega⟩
      have hj : j ≤ (cell k s).length := by
        have hc := cell_length k s; omega
      rw [show (ReadStateV3TM.preVal k L h R s).length + 1 + j
          = ((ReadStateV3TM.preVal k L h R s).length + 1) + j from rfl,
        hinit,
        TM.run_add (m := (ReadStateV3TM.preVal k L h R s).length + 1) (n := j),
        (ReadStateV3TM.readStateV3_find k L h R s tail).2]
      have := readState_prefix_lt k L h R s tail j hj
      omega
  rcases hh with hacc | hrej
  · have hv : ((ReadStateV3TM.readStateV3TM k).run i
        (ReadStateV3TM.initCfg k L h R s tail)).state.val = 2 ^ k + 1 := by
      rw [hacc]; rfl
    omega
  · have hv : ((ReadStateV3TM.readStateV3TM k).run i
        (ReadStateV3TM.initCfg k L h R s tail)).state.val = 2 ^ k + 2 := by
      rw [hrej]; rfl
    omega

/-! ## 8. decide 小测（`k = 2`，`d = 5`：前 `d+R(k+1)+k+2` 步不 halt，下一步 accept） -/

example : ¬ (ReadHeadV3TM.readHeadV3TM 2).halted
    ((ReadHeadV3TM.readHeadV3TM 2).run 9
      (ReadHeadV3TM.initCfg 2 [] 1 [] 0 [])) := by decide

example : (ReadHeadV3TM.readHeadV3TM 2).halted
    ((ReadHeadV3TM.readHeadV3TM 2).run 10
      (ReadHeadV3TM.initCfg 2 [] 1 [] 0 [])) := by decide

example : ¬ (ReadStateV3TM.readStateV3TM 2).halted
    ((ReadStateV3TM.readStateV3TM 2).run 13
      (ReadStateV3TM.initCfg 2 [] 1 [] 0 [])) := by decide

example : (ReadStateV3TM.readStateV3TM 2).halted
    ((ReadStateV3TM.readStateV3TM 2).run 14
      (ReadStateV3TM.initCfg 2 [] 1 [] 0 [])) := by decide

/-! ## 9. 公理表 -/

#print axioms readHead_run_scan_take
#print axioms readState_run_scan_take
#print axioms readHead_run_bits_take
#print axioms readState_run_bits_take
#print axioms readHeadV3_not_halted_before
#print axioms readStateV3_not_halted_before

end ReadNotHalted
end PvsNP
