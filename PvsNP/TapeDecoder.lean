import PvsNP.CollapseInlineDecodeTM

/-!
# S2-N80 · 解释器第一砖：从带子上读机器编码（**固定状态数**的机器）

`SliceGapFor codeOracle2` 只剩两条路：解释器，或留作具名条件。解释器的第一件事是
**把机器编码从带子上读出来**（9 个一元头 + 规则表）。本文件只做这一件，并正面回答
「这台读头机器是不是固定状态」。

## 交付

1. **纯解码函数**（规格层，不是机器）：
   `readNat : List Bool → Option (ℕ × List Bool)`（读一段一元，消费终止符 `0`）、
   `readNats : ℕ → List Bool → Option (List ℕ × List Bool)`（读恰好 `k` 段）。
   编码：`encNat n = 1ⁿ 0`，`encNats ns = (encNat ·) 逐段拼接`。
2. **精确刻画**（`↔`，不是单向）：
   `readNat_eq_some_iff : readNat bits = some (n, r) ↔ bits = encNat n ++ r`，
   `readNats_eq_some_iff : readNats k bits = some (ns, r) ↔ ns.length = k ∧ bits = encNats ns ++ r`。
   两向都在 ⇒ 解码器**无损**（没有「解出来但原串更长」的漏洞）。
3. **固定状态数**（核心，`readNat_by_fixed_machine`）：读一段一元由
   `PvsNP.DecodeTM.unaryScanTM : TM (Fin 3) (Fin 4)` 完成 —— **3 个状态、4 个符号，
   与输入完全无关**；`n+1` 步精确停在 `accept`，左带 = `1ⁿ`，即
   **值 = 停机左带长度**（`readNat_value_is_left_length`）。这是复用已机检的
   `unaryScanTM_run`（`3c79ecf`），不是重写的递归函数。
   拒绝侧同样闭合：`readNat_none_reject`（无终止符 ⇒ 同一台机器 `reject`）。
4. **边界（新结论，值得记）**：`nats_count_not_determined` —— 同一个串
   `1ⁿ 0 0 r` 既是合法的 1 段码又是合法的 2 段码（后者的第二段值为 0）。
   ⇒ **「读 k 段」里的 k 不是带子的函数**，机器不能靠自己判断段数；段数要么由
   外部给（9 个头就是硬编码的 9），要么格式里先印段数。这是解释器设计里
   必须记住的一条硬约束，不是实现细节。

## 与既有件的关系（复用，不重造）

`CodeBits.parseUnary / parseNs / encNats` 有本文件 `readNat / readNats / encNats` 的
**往返**（`parseNs_encNats`）与注入性（`encNats_inj`），但没有 `↔` 刻画；本文件补上
`↔`，并在机器侧直接接 `DecodeTM.unaryScanTM`。ΓH 层（`Fin 10`）的完整 9 头 + 表段
读头已在 `HeadTM4.lean`（`decHead4_spec` / `headTM4_spec_real`）与 `TabTM.lean`
（`tabTM_decodes`）落地。

零 `sorry`；公理只有 `propext` / `Quot.sound` / `Classical.choice`（逐条 `#print axioms` 见文末）。
-/

namespace PvsNP
namespace TapeDecoder

open PvsNP.DecodeTM

set_option autoImplicit false

/-! ## 1. 编码与纯解码函数 -/

/-- 一段一元码：`1ⁿ` 后跟终止符 `0`。 -/
def encNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- 多段一元码：逐段拼接（段与段之间靠每段自己的终止符 `0` 分开）。 -/
def encNats : List ℕ → List Bool
  | [] => []
  | x :: xs => encNat x ++ encNats xs

/-- 读一段一元：数开头的 `1`，遇 `0` 停并消费它；没有 `0` ⇒ 失败。 -/
def readNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: r => some (0, r)
  | true :: r => (readNat r).map (fun p => (p.1 + 1, p.2))

/-- 读恰好 `k` 段一元。 -/
def readNats : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, r => some ([], r)
  | (k + 1), r => (readNat r).bind (fun p => (readNats k p.2).map (fun q => (p.1 :: q.1, q.2)))

/-! ## 2. 往返与精确刻画 -/

/-- **往返**：`1ⁿ 0` 后接任意尾，读回 `(n, 尾)`。 -/
theorem readNat_encNat (n : ℕ) (r : List Bool) :
    readNat (encNat n ++ r) = some (n, r) := by
  induction n with
  | zero => simp [encNat, readNat]
  | succ n ih =>
    rw [show encNat (n + 1) ++ r = true :: (encNat n ++ r) by
      simp [encNat, List.replicate_succ]]
    simp only [readNat, ih, Option.map_some]

/-- **无损**（正向）：解出的 `(n, r)` 恰好拼接回原串。 -/
theorem readNat_some_split_aux : ∀ (bits : List Bool) (p : ℕ × List Bool),
    readNat bits = some p → bits = encNat p.1 ++ p.2
  | [], p, h => by simp [readNat] at h
  | false :: bs, p, h => by
    have hs : readNat (false :: bs) = some (0, bs) := rfl
    rw [hs] at h
    have hp : p = (0, bs) := (Option.some.inj h).symm
    subst hp
    simp [encNat]
  | true :: bs, p, h => by
    have hs : readNat (true :: bs) = (readNat bs).map (fun q => (q.1 + 1, q.2)) := rfl
    rw [hs] at h
    cases hb : readNat bs with
    | none => rw [hb] at h; simp at h
    | some q =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hp : p = (q.1 + 1, q.2) := h.symm
      subst hp
      rw [readNat_some_split_aux bs q hb]
      simp [encNat, List.replicate_succ]

theorem readNat_some_split {bits : List Bool} {n : ℕ} {r : List Bool}
    (h : readNat bits = some (n, r)) : bits = encNat n ++ r :=
  readNat_some_split_aux bits (n, r) h

/-- **精确刻画**：`readNat` 的像就是 `encNat · ++ ·`。 -/
theorem readNat_eq_some_iff (bits : List Bool) (n : ℕ) (r : List Bool) :
    readNat bits = some (n, r) ↔ bits = encNat n ++ r :=
  ⟨readNat_some_split, fun h => h ▸ readNat_encNat n r⟩

/-- **往返（多段）**。 -/
theorem readNats_encNats : ∀ (ns : List ℕ) (r : List Bool),
    readNats ns.length (encNats ns ++ r) = some (ns, r)
  | [], r => by simp [readNats, encNats]
  | x :: xs, r => by
    have h : encNats (x :: xs) ++ r = encNat x ++ (encNats xs ++ r) := by
      simp [encNats, List.append_assoc]
    rw [h, List.length_cons]
    show readNats (Nat.succ xs.length) (encNat x ++ (encNats xs ++ r))
      = some (x :: xs, r)
    rw [readNats, readNat_encNat]
    simp only [Option.bind_some]
    rw [readNats_encNats xs r]
    rfl

/-- **精确刻画（多段）**：段数对得上，且整串恰是 `encNats ns ++ r`。 -/
theorem readNats_spec_aux : ∀ (k : ℕ) (bits : List Bool) (q : List ℕ × List Bool),
    readNats k bits = some q → q.1.length = k ∧ bits = encNats q.1 ++ q.2
  | 0, bits, q, h => by
    have hs : readNats 0 bits = some ([], bits) := rfl
    rw [hs] at h
    have hq : q = ([], bits) := (Option.some.inj h).symm
    subst hq
    exact ⟨rfl, by simp [encNats]⟩
  | k + 1, bits, q, h => by
    rw [readNats] at h
    cases hb : readNat bits with
    | none => rw [hb] at h; simp at h
    | some p =>
      rw [hb] at h
      simp only [Option.bind_some] at h
      cases hr : readNats k p.2 with
      | none => rw [hr] at h; simp at h
      | some q' =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have hq : q = (p.1 :: q'.1, q'.2) := h.symm
        subst hq
        have hbits := readNat_some_split_aux bits p hb
        obtain ⟨hlen, hrest⟩ := readNats_spec_aux k p.2 q' hr
        refine ⟨?_, ?_⟩
        · rw [List.length_cons, hlen]
        · rw [hbits, hrest, encNats]
          simp [List.append_assoc]

theorem readNats_eq_some_iff (k : ℕ) (bits : List Bool) (ns : List ℕ) (r : List Bool) :
    readNats k bits = some (ns, r) ↔ ns.length = k ∧ bits = encNats ns ++ r := by
  constructor
  · intro h
    simpa using readNats_spec_aux k bits (ns, r) h
  · rintro ⟨hlen, hbits⟩
    subst hlen
    rw [hbits]
    exact readNats_encNats ns r

/-! ## 3. 固定状态数的机器（核心） -/

/-- **核心定理**：`readNat` 的每一次成功解码，都由**同一台固定机器**
`unaryScanTM : TM (Fin 3) (Fin 4)` 完成：`n+1` 步后停在 `accept`，
左带恰为 `1ⁿ`，右带恰为解码出的剩余 `r`。

复用的机检件：`PvsNP.DecodeTM.unaryScanTM_run`（`CollapseInlineDecodeTM.lean:180`，`3c79ecf`）。 -/
theorem readNat_by_fixed_machine (bits : List Bool) (n : ℕ) (r : List Bool)
    (h : readNat bits = some (n, r)) :
    unaryScanTM.run (n + 1) (unaryScanTM.init bits)
      = ⟨sAcc, List.replicate n b1, b0, r.map bIn⟩ := by
  have hbits := readNat_some_split h
  rw [hbits]
  have he : encNat n ++ r = List.replicate n true ++ false :: r := by
    simp [encNat, List.append_assoc]
  rw [he]
  exact unaryScanTM_run n r

/-- 状态数与字母表**与输入无关**（3 个状态、4 个符号）。 -/
theorem unaryScanTM_state_card : Fintype.card (Fin 3) = 3 := rfl

theorem unaryScanTM_alpha_card : Fintype.card (Fin 4) = 4 := rfl

/-- **值的读取口径**：解码出的自然数 = 停机配置的左带长度（读头走多远就数了多少）。 -/
theorem readNat_value_is_left_length (bits : List Bool) (n : ℕ) (r : List Bool)
    (h : readNat bits = some (n, r)) :
    (unaryScanTM.run (n + 1) (unaryScanTM.init bits)).left.length = n := by
  rw [readNat_by_fixed_machine bits n r h]
  simp

/-- **拒绝侧**：`readNat = none` ⇒ 全 `1`（无终止符）。 -/
theorem readNat_none_all_true : ∀ (bits : List Bool), readNat bits = none → ∀ b ∈ bits, b = true
  | [], _, _, hb => by simp at hb
  | false :: bs, h, b, hb => by
    simp [readNat] at h
  | true :: bs, h, b, hb => by
    simp only [readNat] at h
    cases hb' : readNat bs with
    | none =>
      rw [hb'] at h
      simp only [Option.map_none] at h
      rcases List.mem_cons.mp hb with rfl | hmem
      · rfl
      · exact readNat_none_all_true bs hb' b hmem
    | some p => rw [hb'] at h; simp at h

/-- 全 `1` 的串就是 `replicate 长度 true`。 -/
theorem eq_replicate_of_all_true : ∀ (bits : List Bool), (∀ b ∈ bits, b = true) →
    bits = List.replicate bits.length true
  | [], _ => rfl
  | b :: bs, h => by
    have hb : b = true := h b (by simp)
    have ih := eq_replicate_of_all_true bs (fun x hx => h x (by simp [hx]))
    rw [hb, ih, List.length_cons, List.length_replicate, List.replicate_succ]

/-- **拒绝侧机器闭合**：无终止符 ⇒ 同一台固定机器 `reject`（`n+1` 步）。 -/
theorem readNat_none_reject (bits : List Bool) (h : readNat bits = none) :
    (unaryScanTM.run (bits.length + 1) (unaryScanTM.init bits)).state = sRej := by
  have hall := readNat_none_all_true bits h
  rw [eq_replicate_of_all_true bits hall]
  simp only [List.length_replicate]
  rw [unaryScanTM_run_reject bits.length]

/-- **多段的头一段也是同一台机器读的**：`readNats` 解出的第一段 `n`，
由 `unaryScanTM` 在 `n+1` 步内读出，且停机右带与纯解码器的余项**逐位一致**
（`encNats ns ++ r`，不是「估个大概」）。 -/
theorem readNats_head_by_fixed_machine (n : ℕ) (ns : List ℕ) (bits : List Bool) (r : List Bool)
    (h : readNats (ns.length + 1) bits = some (n :: ns, r)) :
    unaryScanTM.run (n + 1) (unaryScanTM.init bits)
      = ⟨sAcc, List.replicate n b1, b0, (encNats ns ++ r).map bIn⟩ := by
  rw [readNats] at h
  cases hb : readNat bits with
  | none => rw [hb] at h; simp at h
  | some p =>
    rw [hb] at h
    simp only [Option.bind_some] at h
    cases hr : readNats ns.length p.2 with
    | none => rw [hr] at h; simp at h
    | some q =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hq : (p.1 :: q.1, q.2) = (n :: ns, r) := h
      have h1 : p.1 :: q.1 = n :: ns := congrArg Prod.fst hq
      have h2 : q.2 = r := congrArg Prod.snd hq
      obtain ⟨hp1, hq1⟩ := List.cons.inj h1
      have hrest : p.2 = encNats ns ++ q.2 :=
        ((readNats_eq_some_iff ns.length p.2 q.1 q.2).mp hr).2.trans (by rw [hq1])
      have hp : readNat bits = some (n, encNats ns ++ r) := by
        rw [hb]
        show some (p.1, p.2) = some (n, encNats ns ++ r)
        rw [hrest, h2, hp1]
      exact readNat_by_fixed_machine bits n (encNats ns ++ r) hp

/-! ## 4. 边界：段数不是带子的函数 -/

/-- **同一个串，两种合法读法**：`1ⁿ 0 0 r` 既可读成「1 段 `[n]`」，
也可读成「2 段 `[n, 0]`」。所以「读 k 段」的 `k` **必须由外部提供**
（9 个头是硬编码的 9），机器无法从带子上判断段数。 -/
theorem nats_count_not_determined (n : ℕ) (r : List Bool) :
    readNats 1 (encNats [n, 0] ++ r) = some ([n], false :: r) ∧
    readNats 2 (encNats [n, 0] ++ r) = some ([n, 0], r) := by
  constructor
  · have h := readNats_encNats ([n] : List ℕ) (encNat 0 ++ r)
    simpa [encNats, encNat, List.append_assoc] using h
  · have h := readNats_encNats ([n, 0] : List ℕ) r
    simpa using h

end TapeDecoder
end PvsNP

#print axioms PvsNP.TapeDecoder.readNat_encNat
#print axioms PvsNP.TapeDecoder.readNat_eq_some_iff
#print axioms PvsNP.TapeDecoder.readNats_encNats
#print axioms PvsNP.TapeDecoder.readNats_eq_some_iff
#print axioms PvsNP.TapeDecoder.readNat_by_fixed_machine
#print axioms PvsNP.TapeDecoder.readNat_value_is_left_length
#print axioms PvsNP.TapeDecoder.readNat_none_reject
#print axioms PvsNP.TapeDecoder.readNats_head_by_fixed_machine
#print axioms PvsNP.TapeDecoder.nats_count_not_determined
