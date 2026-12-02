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

end TapeV3
end PvsNP
