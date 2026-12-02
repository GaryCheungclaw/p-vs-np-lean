import PvsNP.ReadBlockTM
import PvsNP.TableV3

/-!
# L6k · 表项键匹配机 `matchKeyTM`（有限控制，只比 q 与 a）

交接卡：`CARD_L6k_键匹配.md`。规格见 `SPEC_MATCH.md`。

## 带子布局与读向

一项 `= sep :: stateBlock k q ++ stateBlock k a ++ rest`（`sep = markS`），
读头从**项末格**（a 块最高位）起向**左**走，与 `ReadBlockTM` 同向：

* 前 `k` 格是 a 块（高位在前），边读边与常量 `a` 的对应位比；
* 再 `k` 格是 q 块，边读边与常量 `q` 比；
* 全对 ⇒ 恰 `2k` 步后进 `accept`（读头停在 `sep` 上，带子一字不改）；
* 第 `i` 位不等 ⇒ 恰 `i+1` 步后 `reject`（`stay` 冻结）。

## 状态类型

常量 `q`、`a` 已经烘进转移函数，状态里只需一个计数器：

```
Q = Fin (2*k + 2)     -- 0 … 2k-1 读计数、2k = accept、2k+1 = reject
```

比卡上建议的 `Fin (2^(2k)+2)` 小得多，且仍是 `Fin _`（有限，无 `List`/无界 `ℕ` 载荷）。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace MatchKeyTM

open PvsNP.TapeL5g PvsNP.StateBlock PvsNP.ReadBlockTM PvsNP.TableV3

/-! ## 1. 状态、期望位、转移 -/

/-- 状态空间：`Fin (2k+2)`。 -/
abbrev QMK (k : ℕ) := Fin (k + k + 2)

def startMK (k : ℕ) : QMK k := ⟨0, by omega⟩
def acceptMK (k : ℕ) : QMK k := ⟨k + k, by omega⟩
def rejectMK (k : ℕ) : QMK k := ⟨k + k + 1, by omega⟩

@[simp] theorem startMK_val (k : ℕ) : (startMK k).val = 0 := rfl
@[simp] theorem acceptMK_val (k : ℕ) : (acceptMK k).val = k + k := rfl
@[simp] theorem rejectMK_val (k : ℕ) : (rejectMK k).val = k + k + 1 := rfl

/-- 左读第 `s` 步应读的位：`s < k` 读 a 的第 `k-1-s` 位，否则读 q 的第 `2k-1-s` 位。 -/
def expBit (k q a s : ℕ) : ℕ :=
  if s < k then a / 2 ^ (k - 1 - s) % 2 else q / 2 ^ (k + k - 1 - s) % 2

theorem expBit_lt_two (k q a s : ℕ) : expBit k q a s < 2 := by
  unfold expBit; split <;> exact Nat.mod_lt _ (by decide)

/-- 结构记号 `sep` 的带面符号。 -/
def sepSym : Option LSym := some sep

/-- 转移：读态 + 期望位 ⇒ 计数 +1、左移；不匹配 ⇒ reject `stay`；停机态自环。 -/
def matchKeyδ (k q a : ℕ) (s : QMK k) (x : Option LSym) : QMK k × Option LSym × Dir :=
  if hs : s.val < k + k then
    match x with
    | some (LSym.st b) =>
        if b = expBit k q a s.val then (⟨s.val + 1, by omega⟩, x, Dir.left)
        else (rejectMK k, x, Dir.stay)
    | _ => (rejectMK k, x, Dir.stay)
  else (s, x, Dir.stay)

/-- 表项键匹配机。 -/
def matchKeyTM (k q a : ℕ) : TM (QMK k) (Option LSym) where
  start := startMK k
  accept := acceptMK k
  reject := rejectMK k
  blank := none
  inp := fun b => some (LSym.st b.toNat)
  δ := matchKeyδ k q a

/-! ## 2. 数值层引理 -/

/-- `st b`（`b < 2`）的位值就是 `b`。 -/
theorem symBit_st (b : ℕ) (hb : b < 2) : symBit (LSym.st b) = b := by
  interval_cases b <;> rfl

/-- `stateBlock` 换上 `symBit` 就是逐位数字表。 -/
theorem blk_syms_eq_digits (k n : ℕ) :
    (stateBlock k n).map symBit = (List.range k).map (fun i => n / 2 ^ i % 2) := by
  simp only [stateBlock, List.map_map]
  congr 1
  funext i
  exact symBit_st _ (Nat.mod_lt _ (by decide))

/-- 反向块（读序）的第 `i` 位 = 原块第 `k-1-i` 位 = `v / 2^(k-1-i) % 2`。 -/
theorem blk_rev_get (k v i : ℕ) (hi : i < k) :
    ((stateBlock k v).map symBit).reverse[i]'(by
        rw [List.length_reverse, List.length_map, stateBlock_length]; exact hi)
      = v / 2 ^ (k - 1 - i) % 2 := by
  rw [List.getElem_reverse]
  simp only [List.length_map, stateBlock_length, List.getElem_map]
  simp only [stateBlock, List.getElem_map, List.getElem_range]
  have h := Nat.mod_lt (v / 2 ^ (k - 1 - i)) (by decide : 0 < 2)
  interval_cases hv : v / 2 ^ (k - 1 - i) % 2 <;> rfl

/-- `range` 数字表的第 `i` 项就是第 `i` 位。 -/
theorem range_map_get (m : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < m) :
    ((List.range m).map f).get ⟨i, by simpa using hi⟩ = f i := by
  simp [List.getElem_map, List.getElem_range]

/-! ## 3. 扫描配置与单步 -/

/-- 左读扫描配置：`W` 是读序剩余位（最近的在头），`pre` 是块外左侧，`acc` 是已读。 -/
def cfgScan (k : ℕ) (W : List ℕ) (s : ℕ) (hs : s < k + k + 2)
    (pre acc : List (Option LSym)) : Cfg (QMK k) (Option LSym) :=
  ⟨⟨s, hs⟩, ((W.map bitSym) ++ pre).tail, headOpt ((W.map bitSym) ++ pre), acc⟩

@[simp] theorem cfgScan_left (k W s hs pre acc) :
    (cfgScan k W s hs pre acc).left = ((W.map bitSym) ++ pre).tail := rfl
@[simp] theorem cfgScan_head (k W s hs pre acc) :
    (cfgScan k W s hs pre acc).head = headOpt ((W.map bitSym) ++ pre) := rfl
@[simp] theorem cfgScan_right (k W s hs pre acc) :
    (cfgScan k W s hs pre acc).right = acc := rfl
@[simp] theorem cfgScan_state_val (k W s hs pre acc) :
    (cfgScan k W s hs pre acc).state.val = s := rfl

/-- 读态不停机。 -/
theorem not_halted_MK {k q a : ℕ} {s : QMK k} (hs : s.val < k + k)
    (l : List (Option LSym)) (x : Option LSym) (r : List (Option LSym)) :
    ¬ (matchKeyTM k q a).halted ⟨s, l, x, r⟩ := by
  simp [TM.halted, matchKeyTM, acceptMK, rejectMK, Fin.ext_iff]
  omega

/-- `δ` 化简（匹配位）。 -/
theorem δ_match {k q a : ℕ} {s : QMK k} (hs : s.val < k + k) {b : ℕ}
    (hb : b = expBit k q a s.val) :
    matchKeyδ k q a s (some (LSym.st b))
      = (⟨s.val + 1, by omega⟩, some (LSym.st b), Dir.left) := by
  simp only [matchKeyδ, hs, ↓reduceDIte]
  rw [hb]
  simp

/-- `δ` 化简（不匹配位）。 -/
theorem δ_mismatch {k q a : ℕ} {s : QMK k} (hs : s.val < k + k) {b : ℕ}
    (hb : b ≠ expBit k q a s.val) :
    matchKeyδ k q a s (some (LSym.st b)) = (rejectMK k, some (LSym.st b), Dir.stay) := by
  simp only [matchKeyδ, hs, ↓reduceDIte]
  simp [hb]

/-- 读态遇到非位记号 ⇒ reject（stay）。 -/
theorem δ_bad {k q a : ℕ} {s : QMK k} (hs : s.val < k + k) {x : Option LSym}
    (hx : ∀ b, x ≠ some (LSym.st b)) :
    matchKeyδ k q a s x = (rejectMK k, x, Dir.stay) := by
  unfold matchKeyδ
  rw [dite_eq_left hs]
  cases x with
  | none => rfl
  | some sym => cases sym <;> first | rfl | (exact absurd rfl (hx _))

/-- 停机态自环。 -/
theorem δ_stay {k q a : ℕ} {s : QMK k} (hs : ¬ s.val < k + k) (x : Option LSym) :
    matchKeyδ k q a s x = (s, x, Dir.stay) := by
  simp [matchKeyδ, hs]

/-- 左移一步的 zipper 形状。 -/
theorem move_left_none {Q : Type} {M : TM Q (Option LSym)} (hb : M.blank = none)
    (s : Q) (l : List (Option LSym)) (a : Option LSym) (acc : List (Option LSym)) :
    M.move s l a acc Dir.left = ⟨s, l.tail, headOpt l, a :: acc⟩ := by
  cases l with
  | nil => simp [TM.move, hb, headOpt]
  | cons b l' => rfl

/-- 匹配步：读一个位，计数 +1、左移。 -/
theorem step_match (k q a : ℕ) {b : ℕ} (_hb : b < 2) {t : List ℕ} {s : ℕ}
    (hs : s < k + k) (he : b = expBit k q a s) (pre acc : List (Option LSym))
    (hs2 : s < k + k + 2) :
    (matchKeyTM k q a).step (cfgScan k (b :: t) s hs2 pre acc)
      = cfgScan k t (s + 1) (by omega) pre (bitSym b :: acc) := by
  have hnh : ¬ (matchKeyTM k q a).halted (cfgScan k (b :: t) s hs2 pre acc) :=
    not_halted_MK (k := k) (q := q) (a := a) (s := ⟨s, hs2⟩) hs _ _ _
  unfold TM.step
  split
  · rename_i h; exact absurd h hnh
  · simp [matchKeyTM, matchKeyδ, cfgScan, headOpt, bitSym, hs, he, ↓reduceDIte,
      move_left_none]

/-- 不匹配步：reject、`stay` 冻结。 -/
theorem step_bad (k q a : ℕ) {b : ℕ} (_hb : b < 2) {t : List ℕ} {s : ℕ}
    (hs : s < k + k) (hne : b ≠ expBit k q a s) (pre acc : List (Option LSym))
    (hs2 : s < k + k + 2) :
    (matchKeyTM k q a).step (cfgScan k (b :: t) s hs2 pre acc)
      = ⟨rejectMK k, t.map bitSym ++ pre, bitSym b, acc⟩ := by
  have hnh : ¬ (matchKeyTM k q a).halted (cfgScan k (b :: t) s hs2 pre acc) :=
    not_halted_MK (k := k) (q := q) (a := a) (s := ⟨s, hs2⟩) hs _ _ _
  unfold TM.step
  split
  · rename_i h; exact absurd h hnh
  · simp [matchKeyTM, matchKeyδ, cfgScan, headOpt, bitSym, hs, hne, ↓reduceDIte,
      TM.move]

/-- 位列表走完、读头落在块外左邻 `b` 上 ⇒ 一步 reject。 -/
theorem step_bad_nil (k q a : ℕ) {b : ℕ} (_hb : b < 2) {s : ℕ}
    (hs : s < k + k) (hne : b ≠ expBit k q a s) (pre0 acc : List (Option LSym)) :
    (matchKeyTM k q a).step (cfgScan k [] s (by omega) (bitSym b :: pre0) acc)
      = ⟨rejectMK k, pre0, bitSym b, acc⟩ := by
  have hnh : ¬ (matchKeyTM k q a).halted
      (cfgScan k [] s (by omega) (bitSym b :: pre0) acc) :=
    not_halted_MK (k := k) (q := q) (a := a) (s := ⟨s, by omega⟩) hs _ _ _
  unfold TM.step
  split
  · rename_i h; exact absurd h hnh
  · simp [matchKeyTM, matchKeyδ, cfgScan, headOpt, bitSym, hs, hne, ↓reduceDIte,
      TM.move]

/-! ## 4. 主扫描引理 -/

/-- 读 `W`（读序位表）全程匹配：`|W|` 步后状态 = `⟨s+|W|⟩`，带子只动读头。 -/
theorem run_scan (k q a : ℕ) :
    ∀ (W : List ℕ) (s : ℕ) (hs : s < k + k) (pre acc : List (Option LSym))
      (hbound : s + W.length ≤ k + k)
      (_hbit : ∀ i (hi : i < W.length), W.get ⟨i, hi⟩ = expBit k q a (s + i)),
      (matchKeyTM k q a).run W.length (cfgScan k W s (by omega) pre acc)
        = cfgScan k [] (s + W.length) (by omega) pre ((W.map bitSym).reverse ++ acc)
  | [], s, hs, pre, acc, _, _ => rfl
  | [b], s, hs, pre, acc, _hbound, hbit => by
      have hb : b = expBit k q a s := hbit 0 (by simp)
      have hb2 : b < 2 := by rw [hb]; exact expBit_lt_two k q a s
      show (matchKeyTM k q a).step (cfgScan k [b] s (by omega) pre acc)
        = cfgScan k [] (s + 1) (by omega) pre (((b :: []).map bitSym).reverse ++ acc)
      rw [step_match k q a hb2 hs hb pre acc (by omega)]
      rfl
  | b :: c :: t, s, hs, pre, acc, hbound, hbit => by
      have hb : b = expBit k q a s := hbit 0 (by simp)
      have hb2 : b < 2 := by rw [hb]; exact expBit_lt_two k q a s
      have hbit' : ∀ i (hi : i < (c :: t).length),
          (c :: t).get ⟨i, hi⟩ = expBit k q a (s + 1 + i) := by
        intro i hi
        have h := hbit (i + 1) (by simpa using hi)
        simpa [List.get_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      have hbound' : s + 1 + (c :: t).length ≤ k + k := by
        have hlen : (b :: c :: t).length = (c :: t).length + 1 := List.length_cons
        omega
      have hs' : s + 1 < k + k := by
        have hlen : (b :: c :: t).length = (c :: t).length + 1 := List.length_cons
        have hpos : 0 < (c :: t).length := by simp
        omega
      rw [show (matchKeyTM k q a).run (b :: c :: t).length
              (cfgScan k (b :: c :: t) s (by omega) pre acc)
            = (matchKeyTM k q a).run (c :: t).length
              ((matchKeyTM k q a).step (cfgScan k (b :: c :: t) s (by omega) pre acc)) from rfl]
      rw [step_match k q a hb2 hs hb pre acc (by omega)]
      rw [run_scan k q a (c :: t) (s + 1) hs' pre (bitSym b :: acc) hbound' hbit']
      simp only [cfgScan, List.map_cons, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append, List.length_cons]
      simp only [Nat.add_comm, Nat.add_left_comm]

/-- 手搭：`sep :: b1 ++ b2 ++ rest`，读头在 `b2` 末格。 -/
def mkCfg (k : ℕ) (b1 b2 : List LSym) (rest : List (Option LSym)) :
    Cfg (QMK k) (Option LSym) :=
  ⟨startMK k, ((b1.map some ++ b2.map some).reverse ++ [sepSym]).tail,
    headOpt ((b1.map some ++ b2.map some).reverse ++ [sepSym]), rest⟩

/-! ## 5. 有限性、WF -/

instance matchKey_fintype (k : ℕ) : Fintype (QMK k) := inferInstance

/-- **`matchKey_wf`**：停机态上 `δ` 是 `stay` 自环。 -/
theorem matchKey_wf (k q a : ℕ) : SeqTM.WF (matchKeyTM k q a) := by
  intro s x hq
  have h : ¬ s.val < k + k := by
    rcases hq with h | h
    · subst h; simp [matchKeyTM, acceptMK]
    · subst h; simp [matchKeyTM, rejectMK]
  exact δ_stay h x

/-! ## 6. 手搭配置（小测用）与 `decide` 小测 -/

-- k=3, q=5=101₂, a=2=010₂：6 步后 accept（状态值 6）
example : ((matchKeyTM 3 5 2).run 6 (mkCfg 3 (stateBlock 3 5) (stateBlock 3 2) [])).state.val
    = 6 := by decide

-- 跑完读头停在 sep 上、左侧清空（带子原样）
example : ((matchKeyTM 3 5 2).run 6 (mkCfg 3 (stateBlock 3 5) (stateBlock 3 2) [])).left = [] := by
  decide
example : ((matchKeyTM 3 5 2).run 6 (mkCfg 3 (stateBlock 3 5) (stateBlock 3 2) [])).head
    = some LSym.markS := by decide
example : ((matchKeyTM 3 5 2).run 6 (mkCfg 3 (stateBlock 3 5) (stateBlock 3 2) [])).right
    = (stateBlock 3 5).map some ++ (stateBlock 3 2).map some := by decide

-- a 块错（改最低位，读序第 2 位才错）：3 步 reject（状态值 7）
example : ((matchKeyTM 3 5 2).run 3
    (mkCfg 3 (stateBlock 3 5) [LSym.st 1, LSym.st 1, LSym.st 0] [])).state.val = 7 := by decide

-- a 块错最高位（读序第 0 位就错）：1 步 reject
example : ((matchKeyTM 3 5 2).run 1
    (mkCfg 3 (stateBlock 3 5) [LSym.st 0, LSym.st 1, LSym.st 1] [])).state.val = 7 := by decide

-- q 块错最低位（读序第 5 位才错）：6 步 reject
example : ((matchKeyTM 3 5 2).run 6
    (mkCfg 3 [LSym.st 0, LSym.st 0, LSym.st 1] (stateBlock 3 2) [])).state.val = 7 := by decide

-- k=1 边界：q=1, a=0，2 步 accept
example : ((matchKeyTM 1 1 0).run 2 (mkCfg 1 (stateBlock 1 1) (stateBlock 1 0) [])).state.val
    = 2 := by decide

#check @matchKeyTM
#check fun (k q a : ℕ) => (matchKeyTM k q a : TM (Fin (k + k + 2)) (Option LSym))
#check fun (k q a : ℕ) (c : Cfg (Fin (k + k + 2)) (Option LSym)) => (matchKeyTM k q a).run 0 c

example : QMK 3 = Fin 8 := rfl

example (k q a : ℕ) : (matchKeyTM k q a).start = (⟨0, by omega⟩ : Fin (k + k + 2)) := rfl

#print axioms matchKey_wf

end MatchKeyTM
end PvsNP
