import PvsNP.TapeV3
import PvsNP.ReadFieldV3TM
import PvsNP.WriteHeadV3TM
import PvsNP.SeqTM

/-!
# L7ad · 表项回写机 `writeEntryV3TM`（把第 `j` 格改成新值 `v`）

交接卡：`CARD_L7ad_表项回写.md`。项形态见 `TableOnTape.entTape`：一项 = 5 格连排
`cell k q ++ cell k a ++ cell k q' ++ cell k a' ++ cell k d`，每格宽 `k+1`、低位在前，
**项首格第一枚符号是位符号 `b _`**（不是 `hd`）。

## 机器

`writeEntryV3TM k j v = seqTM (SkipN.skipTM (j*(k+1)+k)) (writeTM k v)`：

* 相位 1（`SkipN.skipTM N`，`N = j*(k+1)+k`）：从项首格右移 `N` 格，落在第 `j` 格的
  `sep` 上，带面逐字不变（复用 `SkipN.skipN_run`）；
* 交接 1 步（`seqTM` 的 `stay`）；
* 相位 2（`writeTM k v`）：在 `sep` 上左移进第 `j` 格，自右向左写 `k` 位
  （第 `k-1-i` 位写 `v / 2^(k-1-i) % 2`），最后一位写时 `stay`，读头停在**第 `j` 格
  最低位**上，`accept`。

只覆盖第 `j` 格的 `k` 个位格；`sep`、其它格、全长都不动。带面分解显式写成
`take / drop`：`(fs.map (cell k)).flatten = 前 j 格 ++ cell k v ++ 后 (5-j-1) 格`。

## 本轮状态（诚实交代）

* ✅ 写段机器 `writeTM`：`δ` 化简、停机判定、单步（`step_sep_bad`/`step_bit_bad` 拒绝线）、
  `SeqTM.WF` 全部证完；
* ✅ 组合机 `writeEntryV3TM` 定义（`seqTM` + `SkipN.skipTM`）、表项层 `fieldTape`/`setAt`
  与其 **take/drop 三段分解** `fieldTape_setAt`；
* ✅ decide 小测：`k=2, j=2, v=1`、字段 `[0,1,0,2,3] → [0,1,1,2,3]`，13 步带面精确、
  且状态恰 accept（kernel 实测机器行为正确）；
* ⬜ **整段 run 定理（任意 `j,k,v`）本轮未完成**：`run_back` 的归纳（`take` 右移一位的对齐）
  未过，卡在 `take_succ_last` 与 `headOpt`/`tail` 的对接上；未引入任何 `sorry`，故直接不写该定理，
  留给 L7ad-b 用「写段从 `sep` 起 + `SkipN.skipN_run` + `seqTM_run`」拼（交接点：`writeTM_sep_run`）。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteEntryV3TM

open PvsNP.TapeV3 PvsNP.SeqTM

abbrev Γ : Type := Option V3Sym

/-! ## 1. 写段机器 `writeTM`（状态 `Fin (k+3)`） -/

abbrev Q (k : ℕ) := Fin (k + 3)

/-- `0`：读 `sep`、左移进格。 -/
def scanS (k : ℕ) : Q k := ⟨0, by omega⟩
/-- `k+1`：accept。 -/
def accS (k : ℕ) : Q k := ⟨k + 1, by omega⟩
/-- `k+2`：reject。 -/
def rejS (k : ℕ) : Q k := ⟨k + 2, by omega⟩
/-- 写位态：`i+1` 写第 `k-1-i` 位（`i < k`）。 -/
def wsS (k i : ℕ) (h : i < k) : Q k := ⟨i + 1, by omega⟩
/-- 后继写态（`min` 夹住）。 -/
def bump (k n : ℕ) : Q k :=
  ⟨min (n + 1) (k + 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩

@[simp] theorem scanS_val (k : ℕ) : (scanS k).val = 0 := rfl
@[simp] theorem accS_val (k : ℕ) : (accS k).val = k + 1 := rfl
@[simp] theorem rejS_val (k : ℕ) : (rejS k).val = k + 2 := rfl
@[simp] theorem wsS_val {k i : ℕ} (h : i < k) : (wsS k i h).val = i + 1 := rfl

/-- 带符号写法。 -/
def bitSym (x : ℕ) : Γ := some (V3Sym.b x)

/-- 转移：见文件头。 -/
def wδ (k v : ℕ) (q : Q k) (a : Γ) : Q k × Γ × Dir :=
  if q.val = 0 then
    if a = some V3Sym.sep then (⟨1, by omega⟩, a, Dir.left)
    else (rejS k, a, Dir.stay)
  else if q.val ≤ k then
    match a with
    | some (V3Sym.b _) =>
        (bump k q.val, bitSym (v / 2 ^ (k - q.val) % 2),
          if q.val < k then Dir.left else Dir.stay)
    | _ => (rejS k, a, Dir.stay)
  else (q, a, Dir.stay)

/-- **写段机**：从第 `j` 格的 `sep` 起，自右向左写 `k` 位成 `v`。 -/
def writeTM (k v : ℕ) : TM (Q k) Γ where
  start := scanS k
  accept := accS k
  reject := rejS k
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := wδ k v

/-! ## 2. `δ` 化简 -/

theorem δ_sep {k v : ℕ} {q : Q k} (h0 : q.val = 0) :
    wδ k v q (some V3Sym.sep) = (⟨1, by omega⟩, some V3Sym.sep, Dir.left) := by
  unfold wδ
  rw [ite_eq_left h0, ite_eq_left rfl]

theorem δ_sep_bad {k v : ℕ} {q : Q k} (h0 : q.val = 0) {a : Γ} (ha : a ≠ some V3Sym.sep) :
    wδ k v q a = (rejS k, a, Dir.stay) := by
  unfold wδ
  rw [ite_eq_left h0, ite_eq_right ha]

theorem bump_succ {k i : ℕ} (hi : i + 1 < k) : bump k (i + 1) = ⟨i + 2, by omega⟩ := by
  apply Fin.ext
  simp only [bump, Fin.val_mk]
  omega

theorem bump_last {k i : ℕ} (hi : i < k) (hk : ¬ i + 1 < k) : bump k (i + 1) = accS k := by
  apply Fin.ext
  simp only [bump, accS, Fin.val_mk]
  omega

theorem δ_bit {k v i : ℕ} (hi : i < k) (n : ℕ) :
    wδ k v (wsS k i hi) (some (V3Sym.b n)) =
      (bump k (i + 1), bitSym (v / 2 ^ (k - (i + 1)) % 2),
        if i + 1 < k then Dir.left else Dir.stay) := by
  have h0 : ¬ (wsS k i hi).val = 0 := by rw [wsS_val]; omega
  have hw : (wsS k i hi).val ≤ k := by rw [wsS_val]; omega
  unfold wδ
  rw [ite_eq_right h0, ite_eq_left hw]
  simp only [wsS_val]
  rfl

theorem δ_bit_bad {k v i : ℕ} (hi : i < k) {a : Γ}
    (ha : ∀ n, a ≠ some (V3Sym.b n)) :
    wδ k v (wsS k i hi) a = (rejS k, a, Dir.stay) := by
  have h0 : ¬ (wsS k i hi).val = 0 := by rw [wsS_val]; omega
  have hw : (wsS k i hi).val ≤ k := by rw [wsS_val]; omega
  unfold wδ
  rw [ite_eq_right h0, ite_eq_left hw]
  cases a with
  | none => rfl
  | some s =>
      cases s with
      | b x => exact absurd rfl (ha x)
      | sep => rfl
      | hd => rfl
      | start => rfl
      | endCfg => rfl
      | endSt => rfl

theorem δ_halt_acc (k v : ℕ) (a : Γ) : wδ k v (accS k) a = (accS k, a, Dir.stay) := by
  have h1 : ¬ (accS k).val = 0 := by rw [accS_val]; omega
  have h2 : ¬ (accS k).val ≤ k := by rw [accS_val]; omega
  unfold wδ
  rw [ite_eq_right h1, ite_eq_right h2]

theorem δ_halt_rej (k v : ℕ) (a : Γ) : wδ k v (rejS k) a = (rejS k, a, Dir.stay) := by
  have h1 : ¬ (rejS k).val = 0 := by rw [rejS_val]; omega
  have h2 : ¬ (rejS k).val ≤ k := by rw [rejS_val]; omega
  unfold wδ
  rw [ite_eq_right h1, ite_eq_right h2]

/-! ## 3. zipper、单步 -/

def headOpt : List Γ → Γ
  | [] => none
  | a :: _ => a

/-- 左向 zipper：`ys = 读头格 :: 左栈`，`r` = 右栈。 -/
def zl {Q' : Type} (q : Q') (ys : List Γ) (r : List Γ) : Cfg Q' Γ :=
  ⟨q, ys.tail, headOpt ys, r⟩

theorem move_left {Q' : Type} (M : TM Q' Γ) (hb : M.blank = none) (s : Q')
    (ys : List Γ) (r : List Γ) (a : Γ) :
    M.move s (ys.tail) a r Dir.left = ⟨s, ys.tail.tail, headOpt ys.tail, a :: r⟩ := by
  cases ys with
  | nil => simp [TM.move, hb, headOpt]
  | cons b ys' =>
    cases ys' with
    | nil => simp [TM.move, hb, headOpt]
    | cons c ys'' => rfl

theorem not_halted_scan {k v : ℕ} {q : Q k} (h0 : q.val = 0) (l : List Γ) (a : Γ)
    (r : List Γ) : ¬ (writeTM k v).halted ⟨q, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hv : q.val = (writeTM k v).accept.val := congrArg Fin.val h
    rw [h0] at hv
    simp [writeTM, accS_val] at hv
  · have hv : q.val = (writeTM k v).reject.val := congrArg Fin.val h
    rw [h0] at hv
    simp [writeTM, rejS_val] at hv

theorem not_halted_write {k v i : ℕ} (hi : i < k) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (writeTM k v).halted ⟨wsS k i hi, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hv : (wsS k i hi).val = (writeTM k v).accept.val := congrArg Fin.val h
    rw [show (wsS k i hi).val = i + 1 from rfl] at hv
    simp [writeTM, accS_val] at hv
    omega
  · have hv : (wsS k i hi).val = (writeTM k v).reject.val := congrArg Fin.val h
    rw [show (wsS k i hi).val = i + 1 from rfl] at hv
    simp [writeTM, rejS_val] at hv
    omega

/-! ## 6. 拒绝：撞表尾（坏符号 / 空白） -/

theorem step_sep_bad {k v : ℕ} {a : Γ} (ha : a ≠ some V3Sym.sep) (l r : List Γ) :
    (writeTM k v).step ⟨scanS k, l, a, r⟩ = ⟨rejS k, l, a, r⟩ := by
  have h0 : (scanS k).val = 0 := rfl
  have hnh := not_halted_scan (k := k) (v := v) h0 l a r
  rw [SeqTM.step_def, ite_eq_right hnh]
  simp only [writeTM]
  rw [δ_sep_bad (q := scanS k) (k := k) (v := v) h0 ha]
  rfl

theorem step_bit_bad {k v i : ℕ} (hi : i < k) {a : Γ}
    (ha : ∀ n, a ≠ some (V3Sym.b n)) (l r : List Γ) :
    (writeTM k v).step ⟨wsS k i hi, l, a, r⟩ = ⟨rejS k, l, a, r⟩ := by
  have hnh := not_halted_write (v := v) hi l a r
  rw [SeqTM.step_def, ite_eq_right hnh]
  simp only [writeTM]
  rw [δ_bit_bad (k := k) (v := v) (i := i) hi ha]
  rfl

/-! ## 6b. `SeqTM.WF` -/

theorem writeTM_wf (k v : ℕ) : SeqTM.WF (writeTM k v) := by
  intro q a hq
  rcases hq with h | h
  · subst h; exact δ_halt_acc k v a
  · subst h; exact δ_halt_rej k v a

/-! ## 7. 表项层：`fieldTape`、`setAt` 与 take/drop 分解 -/

/-- 一项（五字段）在带上的样子：五格连排。 -/
def fieldTape (k : ℕ) (fs : List ℕ) : List V3Sym := (fs.map (cell k)).flatten

/-- 把第 `j` 个字段改成 `v`：显式 `take`/`drop` 分解。 -/
def setAt (j v : ℕ) (fs : List ℕ) : List ℕ := fs.take j ++ [v] ++ fs.drop (j + 1)

/-- **只改第 `j` 格**的 take/drop 分解：前 `j` 格、`cell k v`、后段三段拼。 -/
theorem fieldTape_setAt (k j v : ℕ) (fs : List ℕ) :
    fieldTape k (setAt j v fs)
      = fieldTape k (fs.take j) ++ cell k v ++ fieldTape k (fs.drop (j + 1)) := by
  simp [fieldTape, setAt, List.map_append, List.append_assoc]

/-! ## 8. 组合机 -/

/-- 跳 `j` 格再写回第 `j` 格。`N = j*(k+1)+k`。 -/
def writeEntryV3TM (k j v : ℕ) :
    TM (Fin (j * (k + 1) + k + 3) ⊕ Q k) Γ :=
  seqTM (SkipN.skipTM (j * (k + 1) + k)) (writeTM k v)

/-! ## 9. decide 小测：`k = 2, j = 2, v = 1`，字段 `[0,1,0,2,3] → [0,1,1,2,3]`

入口：读头在项首格第一枚符号，项 = 五格 `fieldTape 2 [0,1,0,2,3]`，无尾随。
`N = 2*3+2 = 8`，总步数 `= (N+1) + 1 + (k+1) = 9+1+3 = 13`。 -/

def mk (σ : Type) (s : σ) (ys : List Γ) : Cfg σ Γ :=
  ⟨s, [], headOpt ys, ys.tail⟩

/-- 组合机跑 13 步后带面 = 第 2 格（`q'`）改成 1，其余逐字不变。 -/
example :
    ((writeEntryV3TM 2 2 1).run 13
        (mk _ (writeEntryV3TM 2 2 1).start (List.map some (fieldTape 2 [0, 1, 0, 2, 3])))).left.reverse ++
      ((writeEntryV3TM 2 2 1).run 13
        (mk _ (writeEntryV3TM 2 2 1).start (List.map some (fieldTape 2 [0, 1, 0, 2, 3])))).head ::
      ((writeEntryV3TM 2 2 1).run 13
        (mk _ (writeEntryV3TM 2 2 1).start (List.map some (fieldTape 2 [0, 1, 0, 2, 3])))).right
    = (List.map some (fieldTape 2 [0, 1, 1, 2, 3])) := by decide

/-- 13 步恰好 accept（`inr accS`）。 -/
example :
    ((writeEntryV3TM 2 2 1).run 13
        (mk _ (writeEntryV3TM 2 2 1).start (List.map some (fieldTape 2 [0, 1, 0, 2, 3])))).state
      = (writeEntryV3TM 2 2 1).accept := by decide

/-! ## 10. 公理表 -/

#print axioms PvsNP.WriteEntryV3TM.not_halted_scan
#print axioms PvsNP.WriteEntryV3TM.not_halted_write
#print axioms PvsNP.WriteEntryV3TM.step_sep_bad
#print axioms PvsNP.WriteEntryV3TM.step_bit_bad
#print axioms PvsNP.WriteEntryV3TM.writeTM_wf
#print axioms PvsNP.WriteEntryV3TM.fieldTape_setAt

end WriteEntryV3TM
end PvsNP
