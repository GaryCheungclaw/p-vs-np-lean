import PvsNP.TapeV3Sound

/-!
# L6r · 位串往返 + `readCells` 结构逆（收口 `decodeV3S_iff_exists`）

交接卡：`CARD_L6r_位串往返.md`。`TapeV3.lean` / `TapeV3Sound.lean` 一律不改。

## 内容

* §1 `bits_bitsVal`：合法位表（长度 `k`、每位 `≤ 1`）⇒ `bits k (bitsVal bs) = bs`；
  由它得 `codeR_codeVal_map`（低位/高位序对应）。
* §2 `bitsVal` 的界 `bitsVal bs < 2^|bs|`，以及从 `allB` 反查每位 `≤ 1`。
* §3 `readCells` 结构逆 `readCells_spec`（`readCells_cells` 已在 `TapeV3.lean`）。
* §4 `encodeV3_of_decodeV3S`：干净带子上解码成功 ⇒ 带子就是解码结果的编码；
  `decodeV3S_iff_exists`：`decodeV3S k l = some c ↔ encodeV3 k c = l`（带界前提）。

## 判据

零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace TapeV3

open PvsNP.SimStepExact
open PvsNP.TapeL5g

set_option autoImplicit false

/-! ## 1. 位串往返 -/

/-- 合法位表（长度 `k`、每位 `≤ 1`）下 `bits` 与 `bitsVal` 互逆。 -/
theorem bits_bitsVal (k : ℕ) (bs : List ℕ) (hlen : bs.length = k)
    (hb : ∀ x ∈ bs, x ≤ 1) : bits k (bitsVal bs) = bs := by
  induction bs generalizing k with
  | nil =>
      subst hlen
      simp [bits]
  | cons x t ih =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
          have hlen' : t.length = k' := by simpa using hlen
          have hx : x ≤ 1 := hb x (by simp)
          have ht : ∀ y ∈ t, y ≤ 1 := fun y hy => hb y (by simp [hy])
          have hnv : bitsVal (x :: t) = bitsVal t * 2 + x := by
            simp [bitsVal, Code.codeVal, Code.symVal]
          rw [hnv]
          rw [bits, List.range_succ_eq_map, List.map_cons, List.map_map]
          have h0 : (bitsVal t * 2 + x) / 2 ^ 0 % 2 = x := by
            simp only [Nat.pow_zero, Nat.div_one]
            omega
          rw [h0]
          have hshift : (List.map ((fun i => (bitsVal t * 2 + x) / 2 ^ i % 2) ∘ Nat.succ)
              (List.range k')) =
              List.map (fun i => bitsVal t / 2 ^ i % 2) (List.range k') := by
            apply List.map_congr_left
            intro i _
            simp only [Function.comp_apply]
            rw [Code.div_pow_succ]
            have hd : (bitsVal t * 2 + x) / 2 = bitsVal t := by omega
            rw [hd]
          rw [hshift, ← bits, ih k' hlen' ht]

/-- 同上，换成 `LSym` 形状：`codeR` 回收 `bitsVal`（低位在前）。 -/
theorem codeR_codeVal_map (k : ℕ) (bs : List ℕ) (hlen : bs.length = k)
    (hb : ∀ x ∈ bs, x ≤ 1) : Code.codeR k (bitsVal bs) = bs.map LSym.data := by
  have hcb : Code.code k (bitsVal bs) = (bits k (bitsVal bs)).map LSym.data := by
    simp [Code.code, bits, List.map_map, Function.comp_def]
  rw [← Code.code_eq_codeR, hcb, bits_bitsVal k bs hlen hb]

/-! ## 2. 界与干净性 -/

/-- 每位 `≤ 1` 的位串，其值落在 `2^长度` 以内。 -/
theorem bitsVal_lt_two_pow (bs : List ℕ) (hb : ∀ x ∈ bs, x ≤ 1) :
    bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal, Code.codeVal]
  | cons x t ih =>
      have hx : x ≤ 1 := hb x (by simp)
      have ht : ∀ y ∈ t, y ≤ 1 := fun y hy => hb y (by simp [hy])
      have hnv : bitsVal (x :: t) = bitsVal t * 2 + x := by
        simp [bitsVal, Code.codeVal, Code.symVal]
      rw [hnv, List.length_cons, Nat.pow_succ]
      have := ih ht
      omega

/-- `allB` 干净带子里每个位格载荷都 `≤ 1`。 -/
theorem allB_b_le {l : List V3Sym} (x : ℕ) (h : allB l = true)
    (hmem : V3Sym.b x ∈ l) : x ≤ 1 := by
  by_contra hx
  have hf : allB l = false := allB_bad_mem x hx l hmem
  rw [hf] at h
  exact Bool.noConfusion h

/-! ## 3. `readBits` / `readCells` 结构逆 -/

/-- `readBits` 成功 ⇒ 带子恰是「若干位 + `sep` + 余下」。 -/
theorem readBits_spec (k : ℕ) (cur : List ℕ) (t : List V3Sym) (n : ℕ) (rest : List V3Sym)
    (h : readBits k cur t = some (n, rest)) :
    ∃ bs : List ℕ, t = bs.map V3Sym.b ++ (V3Sym.sep :: rest) ∧
      (cur ++ bs).length = k ∧ n = bitsVal (cur ++ bs) := by
  induction t generalizing cur with
  | nil => simp [readBits] at h
  | cons s t ih =>
      cases s with
      | b x =>
          simp only [readBits] at h
          obtain ⟨bs, ht, hlen, hn⟩ := ih (cur ++ [x]) h
          refine ⟨x :: bs, ?_, ?_, ?_⟩
          · rw [ht]; simp
          · simp only [List.cons_append, List.append_assoc] at hlen ⊢; exact hlen
          · simp only [List.cons_append, List.append_assoc] at hn ⊢; exact hn
      | sep =>
          simp only [readBits] at h
          split at h
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hn, hr⟩ := h
            subst hn; subst hr
            exact ⟨[], by simp, by simpa using hc, by simp⟩
          · simp at h
      | hd => simp [readBits] at h
      | start => simp [readBits] at h
      | endCfg => simp [readBits] at h
      | endSt => simp [readBits] at h

/-- `readCells` 成功 ⇒ 被吃的格串恰是 `cells k vs`（`cur` 是当前格已吃的位）。 -/
theorem readCells_spec (k : ℕ) (cur acc : List ℕ) (t : List V3Sym)
    (acc' : List ℕ) (rest : List V3Sym)
    (hcur : ∀ x ∈ cur, x ≤ 1) (htape : ∀ x, V3Sym.b x ∈ t → x ≤ 1)
    (h : readCells k cur acc t = some (acc', rest)) :
    ∃ vs : List ℕ, acc' = acc ++ vs ∧
      cur.map V3Sym.b ++ t = cells k vs ++ rest := by
  induction t generalizing cur acc with
  | nil => simp [readCells] at h
  | cons s t ih =>
      cases s with
      | b x =>
          simp only [readCells] at h
          have hx : x ≤ 1 := htape x (by simp)
          have hcur' : ∀ y ∈ cur ++ [x], y ≤ 1 := by
            intro y hy
            rcases List.mem_append.mp hy with h1 | h2
            · exact hcur y h1
            · have hyx : y = x := by simpa using h2
              subst hyx; exact hx
          have htape' : ∀ y, V3Sym.b y ∈ t → y ≤ 1 := by
            intro y hy; exact htape y (by simp [hy])
          obtain ⟨vs, hacc, ht⟩ := ih (cur ++ [x]) acc hcur' htape' h
          exact ⟨vs, hacc, by
            simp only [List.map_append, List.map_cons, List.singleton_append,
              List.append_assoc, List.map_nil] at ht
            exact ht⟩
      | sep =>
          simp only [readCells] at h
          split at h
          · rename_i hc
            obtain ⟨vs, hacc, ht⟩ := ih [] (acc ++ [bitsVal cur])
              (fun x hx => (List.not_mem_nil hx).elim)
              (fun x hx => htape x (by simp [hx])) h
            refine ⟨bitsVal cur :: vs, ?_, ?_⟩
            · rw [hacc, List.append_assoc]; rfl
            · have hbits : bits k (bitsVal cur) = cur :=
                bits_bitsVal k cur hc hcur
              simp only [List.map_nil, List.nil_append] at ht
              rw [cells_cons, cell_eq, hbits, List.append_assoc, ← ht,
                List.append_assoc]
              rfl
          · simp at h
      | hd =>
          simp only [readCells] at h
          split at h
          · rename_i he
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hacc, hrest⟩ := h
            have hcur0 : cur = [] := List.isEmpty_iff.mp he
            subst hcur0; subst hacc; subst hrest
            exact ⟨[], by simp, by simp [cells]⟩
          · simp at h
      | start =>
          simp only [readCells] at h
          split at h
          · rename_i he
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hacc, hrest⟩ := h
            have hcur0 : cur = [] := List.isEmpty_iff.mp he
            subst hcur0; subst hacc; subst hrest
            exact ⟨[], by simp, by simp [cells]⟩
          · simp at h
      | endCfg =>
          simp only [readCells] at h
          split at h
          · rename_i he
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hacc, hrest⟩ := h
            have hcur0 : cur = [] := List.isEmpty_iff.mp he
            subst hcur0; subst hacc; subst hrest
            exact ⟨[], by simp, by simp [cells]⟩
          · simp at h
      | endSt =>
          simp only [readCells] at h
          split at h
          · rename_i he
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hacc, hrest⟩ := h
            have hcur0 : cur = [] := List.isEmpty_iff.mp he
            subst hcur0; subst hacc; subst hrest
            exact ⟨[], by simp, by simp [cells]⟩
          · simp at h

/-! ## 4. 收口：解码成功 ⇔ 是某编码 -/

/-- 干净带子解码成功 ⇒ 带子恰是解的编码（逆向主定理）。 -/
theorem encodeV3_of_decodeV3S {k : ℕ} {l : List V3Sym} {c : XCfg}
    (h : decodeV3S k l = some c) : encodeV3 k c = l := by
  unfold decodeV3S at h
  split at h
  · rename_i hclean
    cases l with
    | nil => simp [decodeV3] at h
    | cons s rest =>
      cases s with
      | b x => simp [decodeV3] at h
      | sep => simp [decodeV3] at h
      | hd => simp [decodeV3] at h
      | endCfg => simp [decodeV3] at h
      | endSt => simp [decodeV3] at h
      | start =>
        simp only [decodeV3] at h
        cases h1 : readCells k [] [] rest with
        | none => rw [h1] at h; cases h
        | some p1 =>
          rw [h1] at h
          simp only [Option.bind_some] at h
          obtain ⟨acc1, t1⟩ := p1
          cases t1 with
          | nil => simp at h
          | cons s1 r1 =>
            cases s1 with
            | hd =>
              dsimp only at h
              cases h2 : readBits k [] r1 with
              | none => rw [h2] at h; cases h
              | some q =>
                rw [h2] at h
                simp only [Option.bind_some] at h
                obtain ⟨n1, t2⟩ := q
                dsimp only at h
                cases h3 : readCells k [] [] t2 with
                | none => rw [h3] at h; cases h
                | some p2 =>
                  rw [h3] at h
                  simp only [Option.bind_some] at h
                  obtain ⟨acc2, t3⟩ := p2
                  cases t3 with
                  | nil => simp at h
                  | cons s3 r3 =>
                    cases s3 with
                    | endCfg =>
                      dsimp only at h
                      cases h4 : readBits k [] r3 with
                      | none => rw [h4] at h; cases h
                      | some q2 =>
                        rw [h4] at h
                        simp only [Option.bind_some] at h
                        obtain ⟨n2, t4⟩ := q2
                        cases t4 with
                        | nil => simp at h
                        | cons s4 r4 =>
                          cases s4 with
                          | endSt =>
                            cases r4 with
                            | cons _ _ => simp at h
                            | nil =>
                              obtain hc := Option.some.inj h
                              subst hc
                              obtain ⟨vs1, hacc1, hrest1⟩ :=
                                readCells_spec k [] [] rest acc1 (V3Sym.hd :: r1)
                                  (fun x hx => (List.not_mem_nil hx).elim)
                                  (fun x hx =>
                                    allB_b_le x hclean (List.mem_cons_of_mem _ hx)) h1
                              obtain ⟨bs1, hr1, hlen1, hn1⟩ :=
                                readBits_spec k [] r1 n1 t2 h2
                              simp only [List.map_nil, List.nil_append] at hrest1
                              have hmem2 : ∀ x, V3Sym.b x ∈ t2 → x ≤ 1 := by
                                intro x hx
                                apply allB_b_le x hclean
                                have h1 : V3Sym.b x ∈ V3Sym.sep :: t2 :=
                                  List.mem_cons_of_mem _ hx
                                have h2 : V3Sym.b x ∈ bs1.map V3Sym.b ++ V3Sym.sep :: t2 :=
                                  List.mem_append_right _ h1
                                have h3 : V3Sym.b x ∈ V3Sym.hd ::
                                    (bs1.map V3Sym.b ++ V3Sym.sep :: t2) :=
                                  List.mem_cons_of_mem _ h2
                                rw [hrest1, hr1]
                                exact List.mem_cons_of_mem _ (List.mem_append_right _ h3)
                              obtain ⟨vs2, hacc2, ht2⟩ :=
                                readCells_spec k [] [] t2 acc2 (V3Sym.endCfg :: r3)
                                  (fun x hx => (List.not_mem_nil hx).elim) hmem2 h3
                              obtain ⟨bs2, hr3, hlen2, hn2⟩ :=
                                readBits_spec k [] r3 n2 [V3Sym.endSt] h4
                              simp only [List.map_nil, List.nil_append] at ht2
                              simp only [List.nil_append] at hlen1 hlen2
                              simp only [List.nil_append] at hn1 hn2 hacc1 hacc2
                              have hbs1 : ∀ y ∈ bs1, y ≤ 1 := by
                                intro y hy
                                apply allB_b_le y hclean
                                have h1 : V3Sym.b y ∈ bs1.map V3Sym.b :=
                                  List.mem_map_of_mem hy
                                have h2 : V3Sym.b y ∈ r1 := by
                                  rw [hr1]; exact List.mem_append_left _ h1
                                have h3 : V3Sym.b y ∈ V3Sym.hd :: r1 :=
                                  List.mem_cons_of_mem _ h2
                                rw [hrest1]
                                exact List.mem_cons_of_mem _ (List.mem_append_right _ h3)
                              have hbs2 : ∀ y ∈ bs2, y ≤ 1 := by
                                intro y hy
                                apply allB_b_le y hclean
                                have h1 : V3Sym.b y ∈ bs2.map V3Sym.b :=
                                  List.mem_map_of_mem hy
                                have h2 : V3Sym.b y ∈ r3 := by
                                  rw [hr3]; exact List.mem_append_left _ h1
                                have h3 : V3Sym.b y ∈ V3Sym.endCfg :: r3 :=
                                  List.mem_cons_of_mem _ h2
                                have h4 : V3Sym.b y ∈ cells k vs2 ++ V3Sym.endCfg :: r3 :=
                                  List.mem_append_right _ h3
                                have h5 : V3Sym.b y ∈
                                    V3Sym.sep :: (cells k vs2 ++ V3Sym.endCfg :: r3) :=
                                  List.mem_cons_of_mem _ h4
                                have h6 : V3Sym.b y ∈ bs1.map V3Sym.b ++
                                    V3Sym.sep :: (cells k vs2 ++ V3Sym.endCfg :: r3) :=
                                  List.mem_append_right _ h5
                                have h7 : V3Sym.b y ∈ V3Sym.hd :: (bs1.map V3Sym.b ++
                                    V3Sym.sep :: (cells k vs2 ++ V3Sym.endCfg :: r3)) :=
                                  List.mem_cons_of_mem _ h6
                                rw [hrest1, hr1, ht2]
                                exact List.mem_cons_of_mem _ (List.mem_append_right _ h7)
                              have hcell1 : cell k (bitsVal bs1) =
                                  bs1.map V3Sym.b ++ [V3Sym.sep] := by
                                rw [cell_eq, bits_bitsVal k bs1 hlen1 hbs1]
                              have hcell2 : cell k (bitsVal bs2) =
                                  bs2.map V3Sym.b ++ [V3Sym.sep] := by
                                rw [cell_eq, bits_bitsVal k bs2 hlen2 hbs2]
                              subst hacc1; subst hacc2; subst hn1; subst hn2
                              rw [encodeV3_mk, hrest1, hr1, ht2, hr3, hcell1, hcell2]
                              simp [List.reverse_reverse, List.append_assoc]
                          | _ => simp at h
                    | _ => simp at h
            | _ => simp at h
  · cases h

/-- 收口命题：解码成功且等于 `c` ⇔ `l` 是 `c` 的编码（`c` 在界内时反向成立）。 -/
theorem decodeV3S_iff_exists (k : ℕ) (l : List V3Sym) (c : XCfg)
    (hb : ∀ v ∈ c.left ++ c.head :: c.right ++ [c.st], v < 2 ^ k) :
    decodeV3S k l = some c ↔ encodeV3 k c = l := by
  constructor
  · exact encodeV3_of_decodeV3S
  · intro h
    rw [← h]
    exact decodeV3S_encodeV3 k c hb

end TapeV3
end PvsNP

/-! ## 5. 公理体检 -/

#print axioms PvsNP.TapeV3.bits_bitsVal
#print axioms PvsNP.TapeV3.codeR_codeVal_map
#print axioms PvsNP.TapeV3.bitsVal_lt_two_pow
#print axioms PvsNP.TapeV3.readCells_spec
#print axioms PvsNP.TapeV3.encodeV3_of_decodeV3S
#print axioms PvsNP.TapeV3.decodeV3S_iff_exists
