/-
# E19：把 `assignCheck` 的长度相 + 揭相（揭晓相）真的建成有限转移表

E14（`NondetTMReal`）把 `CheckCompiled` 留成命题；E17（`GuessWrapperTM`）把
`CheckTape` 留成**对外部检查机的契约**，没有实例。本文件做三件事，并明确
分开「真的证了」与「降级成接口」。

## 1. 真的建了一台显式有限状态机（零假设）

`comp M h5 startI`（§3）是一台**具体的**非确定机：状态集 `Fin (5 + M.nQ + 1)`，
转移表逐条写死（`stepG`，`if` 链 + `match` 全展开，没有任何「任意函数」）。

* 状态 `0`：在输入左端写左端标记 `⟨4⟩`，右移，进入 `1`；
* 状态 `1`：跳过前导空白（证书的空白填充）；
* 状态 `1/2`：读证书数据位（`⟨1⟩`假 / `⟨2⟩`真），一路右移；
  遇到分隔符 `⟨3⟩` 进状态 `4`；证书区里出现「空白夹在数据之后」（非规范）
  或其它符号，进状态 `3`（拒绝停机）；
* 状态 `4`：原地切相，进入外部揭相机（状态 `5 + j` 复用外部状态 `j`）；
* 状态 `5 + j`：逐字复用外部机 `M` 的转移表 `stepN j`。

由此证成（§4–§6，全部零假设）：

* `run_pad` / `run_data` / `run_scan` / `run_phase1`：**精确运行刻画**
  （每一步的构型都写出来），
* `run_phase1`：`|t'| + 3` 步后恰好落在揭相入口 `ifaceIn`（单构型），
* `p1_state_le`：`s ≤ |t'| + 2` 时所有构型状态 `≤ 4`（故 `accG = false`），
* `halts_comp` / `decides_comp`：见 §6。

## 2. 揭相机（解码公式 + 求值）降级成显式接口

`EvalIface`（§2）把「解码 `enc f = x`、核对证书长度 = `bound f`、逐位求值」
打包成一台**外部机** `M` + 两条契约（`decides` / `halts`）。本文件
**没有**写出这台机的转移表 —— 这是唯一降级处，影响 §7 的
`CheckTapeG` 实例与 §8 的接线定理（两者都以 `EvalIface` 为前提）。

## 3. 修 E17 的 `CheckTape` 契约，并证明原契约不可满足

E17 的 `CheckTape.decides/halts` 对**任意** `ts` 量化，而 `strip` 把证书区里
的空白解码成 `false`、又无法在带上探测「输入结束」。§9 证明：

  `no_CheckTape_assignCheck`：**不存在**满足 E17 契约的机器 + 解码器
  （对 `assignCheck`、单射 `enc`）。证明用两条只差尾部空白、`strip` 长度不同
  的带子：任何机器在「尾部空白」上行为相同（`acceptsFrom_pad_right`），
  但 `assignCheck` 的答案不同。

因此 §7 的契约 `CheckTapeG` 把量化限制到**规范证书区** `CanonCert`
（前导空白 + 纯数据位），这也是包装机在完备性方向实际会写出的形状。
该契约可满足：本文件给出实例（依赖 §2 接口）。

## 未证范围（必读）

* `EvalIface.decides` / `EvalIface.halts`：外部揭相机的两条契约是**假设**。
* §8 的 `taut_compl_in_PolyNTIMEfam`：**按长度分族的 PolyNTIME**，
  **没有**单机化（与 E17 同一层级）。
* 没有 `NP ≠ coNP` / `P ≠ NP` / 任何下界。

零 `sorry` / `admit` / 新增 `axiom`。
-/

import PvsNP.GuessWrapperTM

set_option autoImplicit false

namespace PvsNP.CheckCompiled

open PvsNP.NondetTMReal
open PvsNP.CoNPReal
open PvsNP.ProofSystemReal
open PvsNP.GuessWrapperTM

/-! ## 1. 字母表与「规范证书区」 -/

/-- 左端标记。 -/
def symL (M : NondetTM) (h5 : 5 ≤ M.nΓ) : Fin (M.nΓ + 1) := ⟨4, by omega⟩
/-- 证书位「假」。 -/
def symF (M : NondetTM) (h5 : 5 ≤ M.nΓ) : Fin (M.nΓ + 1) := ⟨1, by omega⟩
/-- 证书位「真」。 -/
def symT (M : NondetTM) (h5 : 5 ≤ M.nΓ) : Fin (M.nΓ + 1) := ⟨2, by omega⟩
/-- 证书/公式分隔符。 -/
def symS (M : NondetTM) (h5 : 5 ≤ M.nΓ) : Fin (M.nΓ + 1) := ⟨3, by omega⟩

theorem symF_ne_symT (M : NondetTM) (h5 : 5 ≤ M.nΓ) : symF M h5 ≠ symT M h5 := by
  intro h; have hv := congrArg Fin.val h; simp [symF, symT] at hv

theorem symF_ne_symS (M : NondetTM) (h5 : 5 ≤ M.nΓ) : symF M h5 ≠ symS M h5 := by
  intro h; have hv := congrArg Fin.val h; simp [symF, symS] at hv

theorem symT_ne_symS (M : NondetTM) (h5 : 5 ≤ M.nΓ) : symT M h5 ≠ symS M h5 := by
  intro h; have hv := congrArg Fin.val h; simp [symT, symS] at hv

theorem symL_ne_symF (M : NondetTM) (h5 : 5 ≤ M.nΓ) : symL M h5 ≠ symF M h5 := by
  intro h; have hv := congrArg Fin.val h; simp [symL, symF] at hv

theorem symL_ne_symT (M : NondetTM) (h5 : 5 ≤ M.nΓ) : symL M h5 ≠ symT M h5 := by
  intro h; have hv := congrArg Fin.val h; simp [symL, symT] at hv

theorem symL_ne_symS (M : NondetTM) (h5 : 5 ≤ M.nΓ) : symL M h5 ≠ symS M h5 := by
  intro h; have hv := congrArg Fin.val h; simp [symL, symS] at hv

theorem symF_ne_blank (M : NondetTM) (h5 : 5 ≤ M.nΓ)
    (hb : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩) : symF M h5 ≠ M.blank := by
  intro h; have hv := congrArg Fin.val h; simp [symF, hb] at hv

theorem symT_ne_blank (M : NondetTM) (h5 : 5 ≤ M.nΓ)
    (hb : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩) : symT M h5 ≠ M.blank := by
  intro h; have hv := congrArg Fin.val h; simp [symT, hb] at hv

theorem symS_ne_blank (M : NondetTM) (h5 : 5 ≤ M.nΓ)
    (hb : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩) : symS M h5 ≠ M.blank := by
  intro h; have hv := congrArg Fin.val h; simp [symS, hb] at hv

theorem symL_ne_blank (M : NondetTM) (h5 : 5 ≤ M.nΓ)
    (hb : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩) : symL M h5 ≠ M.blank := by
  intro h; have hv := congrArg Fin.val h; simp [symL, hb] at hv

/-- 证书位：`F` / `T` 之一，且既不是空白也不是分隔符。 -/
def IsCertBit {nΓ : Nat} (BLANK STOP F T : Fin (nΓ + 1)) (a : Fin (nΓ + 1)) : Prop :=
  (a = F ∨ a = T) ∧ a ≠ BLANK ∧ a ≠ STOP

/-- **规范证书区**：`前导空白^a ++ 证书位`。证书位里没有空白、没有分隔符；
这与包装机在完备性方向写出的形状一致（`blank^a ++ w.map dataSym`）。 -/
def CanonCert {nΓ : Nat} (BLANK STOP F T : Fin (nΓ + 1))
    (t : List (Fin (nΓ + 1))) : Prop :=
  ∃ a u, t = List.replicate a BLANK ++ u ∧ ∀ b ∈ u, IsCertBit BLANK STOP F T b

/-- 把证书区解码成 `Bool` 列表：丢掉前导空白，逐位读「是否真」。 -/
def decodeCert {nΓ : Nat} (BLANK T : Fin (nΓ + 1))
    (t : List (Fin (nΓ + 1))) : List Bool :=
  (t.dropWhile (fun a => a = BLANK)).map (fun a => decide (a = T))

theorem dropWhile_eq_self_of_ne {α : Type} [DecidableEq α] {BLANK : α} :
    ∀ {u : List α}, (∀ b ∈ u, b ≠ BLANK) →
      u.dropWhile (fun x => x = BLANK) = u := by
  intro u
  induction u with
  | nil => intro _; rfl
  | cons b bs ih =>
      intro h
      have hb : ¬ (b = BLANK) := h b (by simp)
      simp [hb]

theorem dropWhile_blank_replicate {α : Type} [DecidableEq α] (BLANK : α) (a : Nat)
    (u : List α) (h : ∀ b ∈ u, b ≠ BLANK) :
    (List.replicate a BLANK ++ u).dropWhile (fun x => x = BLANK) = u := by
  induction a with
  | zero => simpa using dropWhile_eq_self_of_ne (BLANK := BLANK) h
  | succ a ih =>
      rw [List.replicate_succ, List.cons_append]
      simp [ih]

/-- 规范证书区上 `decodeCert` 的显式值。 -/
theorem decodeCert_canon {nΓ : Nat} {BLANK STOP T F : Fin (nΓ + 1)}
    {t : List (Fin (nΓ + 1))} (h : CanonCert BLANK STOP F T t) :
    ∃ u : List (Fin (nΓ + 1)),
      decodeCert BLANK T t = u.map (fun a => decide (a = T)) := by
  obtain ⟨a, u, ht, hu⟩ := h
  refine ⟨u, ?_⟩
  unfold decodeCert
  rw [ht, dropWhile_blank_replicate BLANK a u (fun b hb => (hu b hb).2.1)]

/-! ## 1b. `strip` 与 `decodeCert` 的一致性 -/

/-- 数据位串（无分隔符）上 `readW` 读到第一个分隔符为止。 -/
theorem readW_data_append (Cm : Chk) :
    ∀ (u : List (Fin (Cm.M.nΓ + 1))), (∀ b ∈ u, b ≠ Cm.symStop) →
      ∀ (code : List (Fin (Cm.M.nΓ + 1))),
        readW Cm (u ++ Cm.symStop :: code) = u.map (fun b => decide (b = Cm.symT)) := by
  intro u
  induction u with
  | nil => intro _ code; simp [readW]
  | cons b bs ih =>
      intro h code
      have hb : b ≠ Cm.symStop := h b (by simp)
      have hbs : ∀ c ∈ bs, c ≠ Cm.symStop := fun c hc => h c (by simp [hc])
      simp only [List.cons_append]
      rw [show readW Cm (b :: (bs ++ Cm.symStop :: code)) =
          decide (b = Cm.symT) :: readW Cm (bs ++ Cm.symStop :: code) by
        simp [readW, hb]]
      rw [ih hbs code]
      rfl

/-- 数据位串（无空白、无分隔符）上 `strip` 的显式值。 -/
theorem strip_data_append (Cm : Chk) :
    ∀ (u : List (Fin (Cm.M.nΓ + 1))),
      (∀ b ∈ u, b ≠ Cm.M.blank) → (∀ b ∈ u, b ≠ Cm.symStop) →
      ∀ (code : List (Fin (Cm.M.nΓ + 1))),
        strip Cm (u ++ Cm.symStop :: code) = u.map (fun b => decide (b = Cm.symT)) := by
  intro u
  induction u with
  | nil =>
      intro _ _ code
      simp [strip, Chk.symStop_ne_blank, readW]
  | cons b bs ih =>
      intro hnb hns code
      have hb : b ≠ Cm.M.blank := hnb b (by simp)
      have hbsb : ∀ c ∈ bs, c ≠ Cm.M.blank := fun c hc => hnb c (by simp [hc])
      have hbss : ∀ c ∈ bs, c ≠ Cm.symStop := fun c hc => hns c (by simp [hc])
      have hbns : b ≠ Cm.symStop := hns b (by simp)
      simp only [List.cons_append]
      rw [show strip Cm (b :: (bs ++ Cm.symStop :: code)) =
          readW Cm (b :: (bs ++ Cm.symStop :: code)) by simp [strip, hb]]
      rw [show readW Cm (b :: (bs ++ Cm.symStop :: code)) =
          decide (b = Cm.symT) :: readW Cm (bs ++ Cm.symStop :: code) by
        simp [readW, hbns]]
      rw [readW_data_append Cm bs hbss code]
      rfl

theorem strip_blank_cons (Cm : Chk) (xs : List (Fin (Cm.M.nΓ + 1))) :
    strip Cm (Cm.M.blank :: xs) = strip Cm xs := by
  simp [strip]

/-- **`strip` 在规范证书区上的显式值**：前导空白被跳过，数据位逐位解码。 -/
theorem strip_canon (Cm : Chk) (a : Nat) (u : List (Fin (Cm.M.nΓ + 1)))
    (hu : ∀ b ∈ u, IsCertBit Cm.M.blank Cm.symStop Cm.symF Cm.symT b)
    (code : List (Fin (Cm.M.nΓ + 1))) :
    strip Cm (List.replicate a Cm.M.blank ++ u ++ Cm.symStop :: code) =
      u.map (fun b => decide (b = Cm.symT)) := by
  have hnb : ∀ b ∈ u, b ≠ Cm.M.blank := fun b hb => (hu b hb).2.1
  have hns : ∀ b ∈ u, b ≠ Cm.symStop := fun b hb => (hu b hb).2.2
  induction a with
  | zero =>
      simpa using strip_data_append Cm u hnb hns code
  | succ a ih =>
      rw [List.replicate_succ, List.cons_append]
      rw [List.cons_append, strip_blank_cons]
      exact ih

/-! ## 2. 复合机：状态 `0..4` 是显式长度/定位相，`5+j` 复用揭相机 `j` -/

abbrev Gam (M : NondetTM) : Type := Fin (M.nΓ + 1)
abbrev StG (M : NondetTM) : Type := Fin (5 + M.nQ + 1)

def st0 (M : NondetTM) : StG M := ⟨0, Nat.succ_pos _⟩
def st1 (M : NondetTM) : StG M := ⟨1, by omega⟩
def st2 (M : NondetTM) : StG M := ⟨2, by omega⟩
def st3 (M : NondetTM) : StG M := ⟨3, by omega⟩
def st4 (M : NondetTM) : StG M := ⟨4, by omega⟩
/-- 尾态：外部状态 `j` 嵌进复合机。 -/
def stUp (M : NondetTM) (j : Fin (M.nQ + 1)) : StG M :=
  ⟨5 + (j : Nat), by have := j.isLt; omega⟩

@[simp] theorem st0_val (M : NondetTM) : (st0 M : Nat) = 0 := rfl
@[simp] theorem st1_val (M : NondetTM) : (st1 M : Nat) = 1 := rfl
@[simp] theorem st2_val (M : NondetTM) : (st2 M : Nat) = 2 := rfl
@[simp] theorem st3_val (M : NondetTM) : (st3 M : Nat) = 3 := rfl
@[simp] theorem st4_val (M : NondetTM) : (st4 M : Nat) = 4 := rfl
@[simp] theorem stUp_val (M : NondetTM) (j : Fin (M.nQ + 1)) :
    (stUp M j : Nat) = 5 + (j : Nat) := rfl

/-- 复合机的转移表（逐条写死）。状态 `1` 先认数据位、再认分隔符、最后认空白。 -/
def stepG (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (a : Gam M) : List (StG M × Gam M × Dir) :=
  if (q : Nat) = 0 then [(st1 M, symL M h5, Dir.right)]
  else if (q : Nat) = 1 then
    (if a = symF M h5 then [(st2 M, a, Dir.right)]
     else if a = symT M h5 then [(st2 M, a, Dir.right)]
     else if a = symS M h5 then [(st4 M, a, Dir.right)]
     else if a = M.blank then [(st1 M, a, Dir.right)]
     else [(st3 M, a, Dir.stay)])
  else if (q : Nat) = 2 then
    (if a = symF M h5 then [(st2 M, a, Dir.right)]
     else if a = symT M h5 then [(st2 M, a, Dir.right)]
     else if a = symS M h5 then [(st4 M, a, Dir.right)]
     else [(st3 M, a, Dir.stay)])
  else if (q : Nat) = 3 then []
  else if (q : Nat) = 4 then [(stUp M startI, a, Dir.stay)]
  else
    (M.stepN ⟨(q : Nat) - 5, by have := q.isLt; omega⟩ a).map
      (fun p => (stUp M p.1, p.2.1, p.2.2))

/-- 复合机。 -/
@[reducible] def comp (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) : NondetTM where
  nQ := 5 + M.nQ
  nΓ := M.nΓ
  start := ⟨0, Nat.succ_pos _⟩
  blank := M.blank
  inp := M.inp
  stepN := stepG M h5 startI

@[simp] theorem comp_nQ (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) : (comp M h5 hb0 startI).nQ = 5 + M.nQ := rfl

@[simp] theorem comp_nΓ (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) : (comp M h5 hb0 startI).nΓ = M.nΓ := rfl

@[simp] theorem comp_blank (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) : (comp M h5 hb0 startI).blank = M.blank := rfl

@[simp] theorem comp_inp (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) : (comp M h5 hb0 startI).inp = M.inp := rfl

@[simp] theorem comp_start (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) : (comp M h5 hb0 startI).start = st0 M := rfl

/-! ### 2a. 转移表的逐条展开 -/

theorem stepG_zero (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (hq : (q : Nat) = 0) (a : Gam M) :
    stepG M h5 startI q a = [(st1 M, symL M h5, Dir.right)] := by
  rw [stepG, if_pos hq]

theorem stepG_one_F (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (hq1 : (q : Nat) = 1) (a : Gam M) (ha : a = symF M h5) :
    stepG M h5 startI q a = [(st2 M, a, Dir.right)] := by
  subst ha
  rw [stepG, if_neg (by rw [hq1]; omega), if_pos hq1, if_pos rfl]

theorem stepG_one_T (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (hq1 : (q : Nat) = 1) (a : Gam M) (ha : a = symT M h5) :
    stepG M h5 startI q a = [(st2 M, a, Dir.right)] := by
  subst ha
  rw [stepG, if_neg (by rw [hq1]; omega), if_pos hq1,
    if_neg (symF_ne_symT M h5).symm, if_pos rfl]

theorem stepG_one_S (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (hq1 : (q : Nat) = 1) (a : Gam M) (ha : a = symS M h5) :
    stepG M h5 startI q a = [(st4 M, a, Dir.right)] := by
  subst ha
  rw [stepG, if_neg (by rw [hq1]; omega), if_pos hq1,
    if_neg (symF_ne_symS M h5).symm, if_neg (symT_ne_symS M h5).symm, if_pos rfl]

theorem stepG_one_blank (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (q : StG M) (hq1 : (q : Nat) = 1) (a : Gam M) (ha : a = M.blank) :
    stepG M h5 startI q a = [(st1 M, a, Dir.right)] := by
  subst ha
  rw [stepG, if_neg (by rw [hq1]; omega), if_pos hq1,
    if_neg (symF_ne_blank M h5 hb0).symm, if_neg (symT_ne_blank M h5 hb0).symm,
    if_neg (symS_ne_blank M h5 hb0).symm, if_pos rfl]

theorem stepG_one_other (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (hq1 : (q : Nat) = 1) (a : Gam M) (hF : a ≠ symF M h5)
    (hT : a ≠ symT M h5) (hS : a ≠ symS M h5) (hb : a ≠ M.blank) :
    stepG M h5 startI q a = [(st3 M, a, Dir.stay)] := by
  rw [stepG, if_neg (by rw [hq1]; omega), if_pos hq1, if_neg hF, if_neg hT, if_neg hS, if_neg hb]

theorem stepG_two_F (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (hq2 : (q : Nat) = 2) (a : Gam M) (ha : a = symF M h5) :
    stepG M h5 startI q a = [(st2 M, a, Dir.right)] := by
  subst ha
  rw [stepG, if_neg (by rw [hq2]; omega), if_neg (by rw [hq2]; omega), if_pos hq2, if_pos rfl]

theorem stepG_two_T (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (hq2 : (q : Nat) = 2) (a : Gam M) (ha : a = symT M h5) :
    stepG M h5 startI q a = [(st2 M, a, Dir.right)] := by
  subst ha
  rw [stepG, if_neg (by rw [hq2]; omega), if_neg (by rw [hq2]; omega), if_pos hq2,
    if_neg (symF_ne_symT M h5).symm, if_pos rfl]

theorem stepG_two_S (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (hq2 : (q : Nat) = 2) (a : Gam M) (ha : a = symS M h5) :
    stepG M h5 startI q a = [(st4 M, a, Dir.right)] := by
  subst ha
  rw [stepG, if_neg (by rw [hq2]; omega), if_neg (by rw [hq2]; omega), if_pos hq2,
    if_neg (symF_ne_symS M h5).symm, if_neg (symT_ne_symS M h5).symm, if_pos rfl]

theorem stepG_two_other (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (hq2 : (q : Nat) = 2) (a : Gam M) (hF : a ≠ symF M h5)
    (hT : a ≠ symT M h5) (hS : a ≠ symS M h5) :
    stepG M h5 startI q a = [(st3 M, a, Dir.stay)] := by
  rw [stepG, if_neg (by rw [hq2]; omega), if_neg (by rw [hq2]; omega), if_pos hq2,
    if_neg hF, if_neg hT, if_neg hS]

theorem stepG_three (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (h3 : (q : Nat) = 3) (a : Gam M) :
    stepG M h5 startI q a = [] := by
  rw [stepG, if_neg (by rw [h3]; omega), if_neg (by rw [h3]; omega),
    if_neg (by rw [h3]; omega), if_pos h3]

theorem stepG_four (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (q : StG M) (h4 : (q : Nat) = 4) (a : Gam M) :
    stepG M h5 startI q a = [(stUp M startI, a, Dir.stay)] := by
  rw [stepG, if_neg (by rw [h4]; omega), if_neg (by rw [h4]; omega),
    if_neg (by rw [h4]; omega), if_neg (by rw [h4]; omega), if_pos h4]

theorem stepG_tail (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (a : Gam M) (j : Fin (M.nQ + 1)) :
    stepG M h5 startI (stUp M j) a
      = (M.stepN j a).map (fun p => (stUp M p.1, p.2.1, p.2.2)) := by
  have hv : (stUp M j : Nat) = 5 + (j : Nat) := rfl
  rw [stepG, if_neg (by rw [hv]; omega), if_neg (by rw [hv]; omega),
    if_neg (by rw [hv]; omega), if_neg (by rw [hv]; omega), if_neg (by rw [hv]; omega)]
  have harg : (⟨(stUp M j : Nat) - 5, by have := (stUp M j).isLt; omega⟩ : Fin (M.nQ + 1)) = j := by
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  rw [harg]

/-! ### 2b. 状态嵌入 `ccfg` -/

def ccfg (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (c : Cfg M.nQ M.nΓ) : Cfg (5 + M.nQ) M.nΓ :=
  ⟨stUp M c.state, c.left, c.head, c.right⟩

theorem ccfg_state (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (c : Cfg M.nQ M.nΓ) :
    ((ccfg M h5 hb0 startI c).state : Nat) = 5 + (c.state : Nat) := rfl

theorem move_ccfg (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1))
    (q : StG M) (s : Fin (M.nQ + 1)) (hq : (q : Nat) = 5 + (s : Nat))
    (l : List (Gam M)) (a : Gam M) (r : List (Gam M)) (d : Dir) :
    move (comp M h5 hb0 startI) q l a r d = ccfg M h5 hb0 startI (move M s l a r d) := by
  cases d with
  | stay =>
      simp only [move]
      rw [Cfg.mk.injEq]
      exact ⟨Fin.ext (by simp [ccfg, hq]), rfl, rfl, rfl⟩
  | left =>
      cases l with
      | nil =>
          simp only [move]
          rw [Cfg.mk.injEq]
          exact ⟨Fin.ext (by simp [ccfg, hq]), rfl, rfl, rfl⟩
      | cons b l' =>
          simp only [move]
          rw [Cfg.mk.injEq]
          exact ⟨Fin.ext (by simp [ccfg, hq]), rfl, rfl, rfl⟩
  | right =>
      cases r with
      | nil =>
          simp only [move]
          rw [Cfg.mk.injEq]
          exact ⟨Fin.ext (by simp [ccfg, hq]), rfl, rfl, rfl⟩
      | cons b r' =>
          simp only [move]
          rw [Cfg.mk.injEq]
          exact ⟨Fin.ext (by simp [ccfg, hq]), rfl, rfl, rfl⟩

theorem step_ccfg (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (c : Cfg M.nQ M.nΓ) :
    step (comp M h5 hb0 startI) (ccfg M h5 hb0 startI c)
      = (step M c).map (ccfg M h5 hb0 startI) := by
  obtain ⟨s, l, a, r⟩ := c
  simp only [step, ccfg]
  rw [stepG_tail M h5 startI a s]
  simp only [List.map_map]
  congr 1
  funext p
  exact move_ccfg M h5 hb0 startI _ p.1 (by rfl) l p.2.1 r p.2.2

theorem halted_ccfg (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (c : Cfg M.nQ M.nΓ) :
    Halted (comp M h5 hb0 startI) (ccfg M h5 hb0 startI c) ↔ Halted M c := by
  obtain ⟨s, l, a, r⟩ := c
  simp only [Halted, ccfg]
  rw [stepG_tail M h5 startI a s]
  simp

/-! ### 2c. 运行拆分 -/

theorem run_add (M : NondetTM) (a : Nat) : ∀ (b : Nat) (c : C M),
    run M (a + b) c = (run M a c).flatMap (run M b) := by
  intro b
  induction b with
  | zero =>
      intro c
      rw [show run M 0 = (fun x => [x]) from by funext x; rw [run_zero]]
      simp
  | succ b ih =>
      intro c
      rw [show a + (b+1) = (a+b)+1 from by omega, run_succ, ih c]
      have hR : run M (b+1) = fun x => (run M b x).flatMap (step M) := by
        funext x; rw [run_succ]
      rw [hR, List.flatMap_assoc]

theorem run_one (M : NondetTM) (c : C M) : run M 1 c = step M c := by
  rw [show (1 : Nat) = 0 + 1 from rfl, run_succ, run_zero]
  simp

theorem run_step (M : NondetTM) {c c' : C M} (h : step M c = [c']) (k : Nat) :
    run M (k + 1) c = run M k c' := by
  rw [show k + 1 = 1 + k from by omega, run_add M 1 k c, run_one, h]
  simp

theorem run_ccfg (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) :
    ∀ (m : Nat) (c : Cfg M.nQ M.nΓ),
      run (comp M h5 hb0 startI) m (ccfg M h5 hb0 startI c)
        = (run M m c).map (ccfg M h5 hb0 startI) := by
  intro m
  induction m with
  | zero =>
      intro c
      simp
  | succ m ih =>
      intro c
      rw [run_succ, ih c, run_succ, List.flatMap_map, List.map_flatMap]
      simp only [step_ccfg M h5 hb0 startI]

/-! ## 3. 单步与运行刻画 -/

theorem reverse_cons_append {α : Type} (b : α) (bs w : List α) :
    (b :: bs).reverse ++ w = bs.reverse ++ b :: w := by
  rw [List.reverse_cons, List.append_assoc]
  rfl

theorem replicate_succ_reverse {α : Type} (k : Nat) (x : α) :
    (List.replicate (k+1) x).reverse = (List.replicate k x).reverse ++ [x] := by
  rw [List.replicate_succ, List.reverse_cons]

theorem step_zero (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (w rest : List (Gam M)) :
    step (comp M h5 hb0 startI) ⟨st0 M, w, M.blank, rest⟩
      = [⟨st1 M, symL M h5 :: w, rest.headD M.blank, rest.tail⟩] := by
  simp only [step]
  rw [stepG_zero M h5 startI (st0 M) rfl]
  cases rest <;> simp [move]

theorem step_blank (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (w rest : List (Gam M)) :
    step (comp M h5 hb0 startI) ⟨st1 M, w, M.blank, rest⟩
      = [⟨st1 M, M.blank :: w, rest.headD M.blank, rest.tail⟩] := by
  simp only [step]
  rw [stepG_one_blank M h5 startI hb0 (st1 M) rfl M.blank rfl]
  cases rest <;> simp [move]

theorem step_data_one (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (w rest : List (Gam M)) (b : Gam M)
    (hb : b = symF M h5 ∨ b = symT M h5) :
    step (comp M h5 hb0 startI) ⟨st1 M, w, b, rest⟩
      = [⟨st2 M, b :: w, rest.headD M.blank, rest.tail⟩] := by
  simp only [step]
  rcases hb with rfl | rfl
  · rw [stepG_one_F M h5 startI (st1 M) rfl _ rfl]
    cases rest <;> simp [move]
  · rw [stepG_one_T M h5 startI (st1 M) rfl _ rfl]
    cases rest <;> simp [move]

theorem step_data_two (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (w rest : List (Gam M)) (b : Gam M)
    (hb : b = symF M h5 ∨ b = symT M h5) :
    step (comp M h5 hb0 startI) ⟨st2 M, w, b, rest⟩
      = [⟨st2 M, b :: w, rest.headD M.blank, rest.tail⟩] := by
  simp only [step]
  rcases hb with rfl | rfl
  · rw [stepG_two_F M h5 startI (st2 M) rfl _ rfl]
    cases rest <;> simp [move]
  · rw [stepG_two_T M h5 startI (st2 M) rfl _ rfl]
    cases rest <;> simp [move]

theorem step_sep_one (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (w rest : List (Gam M)) :
    step (comp M h5 hb0 startI) ⟨st1 M, w, symS M h5, rest⟩
      = [⟨st4 M, symS M h5 :: w, rest.headD M.blank, rest.tail⟩] := by
  simp only [step]
  rw [stepG_one_S M h5 startI (st1 M) rfl _ rfl]
  cases rest <;> simp [move]

theorem step_sep_two (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (w rest : List (Gam M)) :
    step (comp M h5 hb0 startI) ⟨st2 M, w, symS M h5, rest⟩
      = [⟨st4 M, symS M h5 :: w, rest.headD M.blank, rest.tail⟩] := by
  simp only [step]
  rw [stepG_two_S M h5 startI (st2 M) rfl _ rfl]
  cases rest <;> simp [move]

theorem step_switch (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (w rest : List (Gam M)) (a : Gam M) :
    step (comp M h5 hb0 startI) ⟨st4 M, w, a, rest⟩
      = [⟨stUp M startI, w, a, rest⟩] := by
  simp only [step]
  rw [stepG_four M h5 startI (st4 M) rfl]
  simp [move]

/-- 从 `st1` 跳过 `k` 个空白。 -/
theorem run_pad (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) :
    ∀ (k : Nat) (w rest : List (Gam M)),
      run (comp M h5 hb0 startI) k
        ⟨st1 M, w, (List.replicate k M.blank ++ rest).headD M.blank,
          (List.replicate k M.blank ++ rest).tail⟩
      = [⟨st1 M, (List.replicate k M.blank).reverse ++ w, rest.headD M.blank, rest.tail⟩] := by
  intro k
  induction k with
  | zero =>
      intro w rest
      simp
  | succ k ih =>
      intro w rest
      have hstep : step (comp M h5 hb0 startI)
          ⟨st1 M, w, (List.replicate (k+1) M.blank ++ rest).headD M.blank,
            (List.replicate (k+1) M.blank ++ rest).tail⟩
          = [⟨st1 M, M.blank :: w, (List.replicate k M.blank ++ rest).headD M.blank,
              (List.replicate k M.blank ++ rest).tail⟩] := by
        rw [show List.replicate (k+1) M.blank ++ rest
              = M.blank :: (List.replicate k M.blank ++ rest) from by
          rw [List.replicate_succ, List.cons_append]]
        exact step_blank M h5 hb0 startI w (List.replicate k M.blank ++ rest)
      rw [run_step _ hstep, ih (M.blank :: w) rest]
      rw [replicate_succ_reverse, List.append_assoc]
      rfl

/-- 从 `st0` 写左端标记并跳过 `k` 个空白。 -/
theorem run_pad0 (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (k : Nat) (rest : List (Gam M)) :
    run (comp M h5 hb0 startI) (k+1) ⟨st0 M, [], M.blank, List.replicate k M.blank ++ rest⟩
      = [⟨st1 M, (List.replicate k M.blank).reverse ++ [symL M h5],
          rest.headD M.blank, rest.tail⟩] := by
  have hstep : step (comp M h5 hb0 startI) ⟨st0 M, [], M.blank, List.replicate k M.blank ++ rest⟩
      = [⟨st1 M, [symL M h5], (List.replicate k M.blank ++ rest).headD M.blank,
          (List.replicate k M.blank ++ rest).tail⟩] :=
    step_zero M h5 hb0 startI [] (List.replicate k M.blank ++ rest)
  rw [run_step _ hstep, run_pad M h5 hb0 startI k [symL M h5] rest]

/-- 从 `st2` 扫过数据位串 `vs`（其后是 `rest`），停在 `rest` 的头。 -/
theorem run_data_q2 (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) :
    ∀ (vs : List (Gam M)), (∀ b ∈ vs, b = symF M h5 ∨ b = symT M h5) →
      ∀ (w rest : List (Gam M)),
        run (comp M h5 hb0 startI) vs.length
          ⟨st2 M, w, (vs ++ rest).headD M.blank, (vs ++ rest).tail⟩
        = [⟨st2 M, vs.reverse ++ w, rest.headD M.blank, rest.tail⟩] := by
  intro vs
  induction vs with
  | nil =>
      intro _ w rest
      simp
  | cons b bs ih =>
      intro hb w rest
      have hb' : b = symF M h5 ∨ b = symT M h5 := hb b (by simp)
      have hbs : ∀ c ∈ bs, c = symF M h5 ∨ c = symT M h5 :=
        fun c hc => hb c (by simp [hc])
      have hstep : step (comp M h5 hb0 startI)
          ⟨st2 M, w, ((b :: bs) ++ rest).headD M.blank, ((b :: bs) ++ rest).tail⟩
          = [⟨st2 M, b :: w, (bs ++ rest).headD M.blank, (bs ++ rest).tail⟩] := by
        simp only [List.cons_append]
        exact step_data_two M h5 hb0 startI w (bs ++ rest) b hb'
      rw [show (b :: bs).length = bs.length + 1 from by simp]
      rw [run_step _ hstep, ih hbs (b :: w) rest, reverse_cons_append]

/-- 从 `st1` 扫过非空数据位串 `(b :: bs)`，停在 `rest` 的头（状态 `st2`）。 -/
theorem run_data_prefix (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (b : Gam M) (bs : List (Gam M))
    (hb : ∀ c ∈ (b :: bs), c = symF M h5 ∨ c = symT M h5) (w rest : List (Gam M)) :
    run (comp M h5 hb0 startI) ((b :: bs).length)
      ⟨st1 M, w, ((b :: bs) ++ rest).headD M.blank, ((b :: bs) ++ rest).tail⟩
    = [⟨st2 M, (b :: bs).reverse ++ w, rest.headD M.blank, rest.tail⟩] := by
  have hb0' : b = symF M h5 ∨ b = symT M h5 := hb b (by simp)
  have hbs : ∀ c ∈ bs, c = symF M h5 ∨ c = symT M h5 := fun c hc => hb c (by simp [hc])
  have hstep : step (comp M h5 hb0 startI)
      ⟨st1 M, w, ((b :: bs) ++ rest).headD M.blank, ((b :: bs) ++ rest).tail⟩
      = [⟨st2 M, b :: w, (bs ++ rest).headD M.blank, (bs ++ rest).tail⟩] := by
    simp only [List.cons_append]
    exact step_data_one M h5 hb0 startI w (bs ++ rest) b hb0'
  rw [show (b :: bs).length = bs.length + 1 from by simp]
  rw [run_step _ hstep, run_data_q2 M h5 hb0 startI bs hbs (b :: w) rest, reverse_cons_append]

/-- 从 `st1` 读分隔符：1 步到 `st4`。 -/
theorem run_sep_from_one (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (w code : List (Gam M)) :
    run (comp M h5 hb0 startI) 1 ⟨st1 M, w, symS M h5, code⟩
      = [⟨st4 M, symS M h5 :: w, code.headD M.blank, code.tail⟩] := by
  rw [run_one]
  exact step_sep_one M h5 hb0 startI w code

/-- 从 `st2` 读分隔符：1 步到 `st4`。 -/
theorem run_sep_from_two (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (w code : List (Gam M)) :
    run (comp M h5 hb0 startI) 1 ⟨st2 M, w, symS M h5, code⟩
      = [⟨st4 M, symS M h5 :: w, code.headD M.blank, code.tail⟩] := by
  rw [run_one]
  exact step_sep_two M h5 hb0 startI w code

/-- 从 `st2` 扫过数据位串 `u`，再读分隔符：`|u|+1` 步到 `st4`。 -/
theorem run_scan_two (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) :
    ∀ (u : List (Gam M)), (∀ b ∈ u, b = symF M h5 ∨ b = symT M h5) →
      ∀ (w code : List (Gam M)),
        run (comp M h5 hb0 startI) (u.length + 1)
          ⟨st2 M, w, (u ++ symS M h5 :: code).headD M.blank,
            (u ++ symS M h5 :: code).tail⟩
        = [⟨st4 M, symS M h5 :: (u.reverse ++ w), code.headD M.blank, code.tail⟩] := by
  intro u
  induction u with
  | nil =>
      intro _ w code
      simpa using run_sep_from_two M h5 hb0 startI w code
  | cons b bs ih =>
      intro hb w code
      have hb' : b = symF M h5 ∨ b = symT M h5 := hb b (by simp)
      have hbs : ∀ c ∈ bs, c = symF M h5 ∨ c = symT M h5 := fun c hc => hb c (by simp [hc])
      have hstep : step (comp M h5 hb0 startI)
          ⟨st2 M, w, ((b :: bs) ++ symS M h5 :: code).headD M.blank,
            ((b :: bs) ++ symS M h5 :: code).tail⟩
          = [⟨st2 M, b :: w, (bs ++ symS M h5 :: code).headD M.blank,
              (bs ++ symS M h5 :: code).tail⟩] := by
        simp only [List.cons_append]
        exact step_data_two M h5 hb0 startI w (bs ++ symS M h5 :: code) b hb'
      rw [show (b :: bs).length + 1 = bs.length + 1 + 1 from by simp]
      rw [run_step _ hstep, ih hbs (b :: w) code, reverse_cons_append]

/-- 从 `st1` 扫过数据位串 `u`，再读分隔符：`|u|+1` 步到 `st4`。 -/
theorem run_scan (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) :
    ∀ (u : List (Gam M)), (∀ b ∈ u, b = symF M h5 ∨ b = symT M h5) →
      ∀ (w code : List (Gam M)),
        run (comp M h5 hb0 startI) (u.length + 1)
          ⟨st1 M, w, (u ++ symS M h5 :: code).headD M.blank,
            (u ++ symS M h5 :: code).tail⟩
        = [⟨st4 M, symS M h5 :: (u.reverse ++ w), code.headD M.blank, code.tail⟩] := by
  intro u
  induction u with
  | nil =>
      intro _ w code
      simpa using run_sep_from_one M h5 hb0 startI w code
  | cons b bs ih =>
      intro hb w code
      have hb' : b = symF M h5 ∨ b = symT M h5 := hb b (by simp)
      have hbs : ∀ c ∈ bs, c = symF M h5 ∨ c = symT M h5 := fun c hc => hb c (by simp [hc])
      have hstep : step (comp M h5 hb0 startI)
          ⟨st1 M, w, ((b :: bs) ++ symS M h5 :: code).headD M.blank,
            ((b :: bs) ++ symS M h5 :: code).tail⟩
          = [⟨st2 M, b :: w, (bs ++ symS M h5 :: code).headD M.blank,
              (bs ++ symS M h5 :: code).tail⟩] := by
        simp only [List.cons_append]
        exact step_data_one M h5 hb0 startI w (bs ++ symS M h5 :: code) b hb'
      rw [show (b :: bs).length + 1 = bs.length + 1 + 1 from by simp]
      rw [run_step _ hstep, run_scan_two M h5 hb0 startI bs hbs (b :: w) code,
        reverse_cons_append]

/-- **相位一精确运行**：`|t'| + 3` 步后恰好落在揭相入口（单构型）。 -/
theorem run_phase1 (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (a : Nat) (u : List (Gam M))
    (hu : ∀ b ∈ u, b = symF M h5 ∨ b = symT M h5) (code : List (Gam M)) :
    run (comp M h5 hb0 startI) (a + u.length + 3)
      ⟨st0 M, [], M.blank, List.replicate a M.blank ++ u ++ symS M h5 :: code⟩
    = [⟨stUp M startI, symS M h5 :: (u.reverse ++ ((List.replicate a M.blank).reverse ++ [symL M h5])),
        code.headD M.blank, code.tail⟩] := by
  have hsplit : a + u.length + 3 = (a+1) + (u.length + 1 + 1) := by omega
  rw [hsplit, run_add]
  rw [show (⟨st0 M, [], M.blank, List.replicate a M.blank ++ u ++ symS M h5 :: code⟩ : C (comp M h5 hb0 startI))
      = ⟨st0 M, [], M.blank, List.replicate a M.blank ++ (u ++ symS M h5 :: code)⟩ from by
    simp [List.append_assoc]]
  rw [run_pad0 M h5 hb0 startI a (u ++ symS M h5 :: code)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [run_add]
  rw [run_scan M h5 hb0 startI u hu _ code]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [run_one, step_switch M h5 hb0 startI _ code.tail (code.headD M.blank)]

/-! ## 4. 揭相机接口（唯一降级处）与规范契约 -/

/-- 揭相入口：证书区（横卧在左）之后是输入代码，头指向代码首符。 -/
def ifaceIn (M : NondetTM) (h5 : 5 ≤ M.nΓ) (startI : Fin (M.nQ + 1))
    (t' : List (Gam M)) (x : List Bool) : Cfg M.nQ M.nΓ :=
  ⟨startI, (t' ++ [symS M h5]).reverse ++ [symL M h5],
   (x.map M.inp).headD M.blank, (x.map M.inp).tail⟩

variable {check : Formula → List Bool → Bool}
variable {enc : Formula → List Bool}

/-- **揭相机接口**：解码公式 + 核对证书长度 + 逐位求值。
`decides` / `halts` 是契约（本文件不写这台机的转移表）。 -/

structure EvalIface (check : Formula → List Bool → Bool) (enc : Formula → List Bool) where
  M : NondetTM
  h5 : 5 ≤ M.nΓ
  hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩
  hinp : ∀ b : Bool, M.inp b ≠ M.blank
  startI : Fin (M.nQ + 1)
  accI : Fin (M.nQ + 1) → Bool
  T : Nat → Nat → Nat
  decides : ∀ (t' : List (Gam M)) (x : List Bool),
    CanonCert M.blank (symS M h5) (symF M h5) (symT M h5) t' →
    (AcceptsFrom M accI (ifaceIn M h5 startI t' x) (T x.length t'.length) ↔
      ∃ f : Formula, enc f = x ∧ check f (decodeCert M.blank (symT M h5) t') = true)
  halts : ∀ (t' : List (Gam M)) (x : List Bool),
    CanonCert M.blank (symS M h5) (symF M h5) (symT M h5) t' →
    ∀ c ∈ run M (T x.length t'.length) (ifaceIn M h5 startI t' x), Halted M c

/-- 复合机的接受集：相位一状态 `0..4` 一律不接受；尾态用外部机的 `accI`。 -/
def accG (ifc : EvalIface check enc) :
    Fin ((comp ifc.M ifc.h5 ifc.hb0 ifc.startI).nQ + 1) → Bool :=
  fun q =>
    if 5 ≤ (q : Nat) then
      ifc.accI ⟨(q : Nat) - 5, by
        have hq : (q : Nat) < 5 + ifc.M.nQ + 1 := q.isLt
        omega⟩
    else false

theorem accG_lt (ifc : EvalIface check enc)
    (q : Fin ((comp ifc.M ifc.h5 ifc.hb0 ifc.startI).nQ + 1))
    (h : (q : Nat) < 5) : accG ifc q = false := by
  unfold accG
  rw [if_neg (by omega)]

theorem accG_up (ifc : EvalIface check enc) (j : Fin (ifc.M.nQ + 1)) :
    accG ifc (stUp ifc.M j) = ifc.accI j := by
  unfold accG
  have hv : (stUp ifc.M j : Nat) = 5 + (j : Nat) := rfl
  rw [if_pos (by omega)]
  have hq : (stUp ifc.M j : Nat) < 5 + ifc.M.nQ + 1 := (stUp ifc.M j).isLt
  congr 1
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

theorem accG_ccfg (ifc : EvalIface check enc) (c : Cfg ifc.M.nQ ifc.M.nΓ) :
    accG ifc (ccfg ifc.M ifc.h5 ifc.hb0 ifc.startI c).state = ifc.accI c.state := by
  have h : (ccfg ifc.M ifc.h5 ifc.hb0 ifc.startI c).state = stUp ifc.M c.state := rfl
  rw [h, accG_up]

/-- 复合机 + 它的 `Chk` 包装（供 §8 的包装机使用）。 -/
abbrev cmd (ifc : EvalIface check enc) : Chk where
  M := comp ifc.M ifc.h5 ifc.hb0 ifc.startI
  h4 := by show 4 ≤ ifc.M.nΓ; have h5 := ifc.h5; omega
  hblank := ifc.hb0
  hinp := ifc.hinp

@[simp] theorem cmd_M (ifc : EvalIface check enc) :
    (cmd ifc).M = comp ifc.M ifc.h5 ifc.hb0 ifc.startI := rfl

@[simp] theorem cmd_stop (ifc : EvalIface check enc) : (cmd ifc).symStop = symS ifc.M ifc.h5 := by
  apply Fin.ext; rfl

@[simp] theorem cmd_symF (ifc : EvalIface check enc) : (cmd ifc).symF = symF ifc.M ifc.h5 := by
  apply Fin.ext; rfl

@[simp] theorem cmd_symT (ifc : EvalIface check enc) : (cmd ifc).symT = symT ifc.M ifc.h5 := by
  apply Fin.ext; rfl

/-! ### 4a. 相位一的状态界（用于「早期构型不接受」） -/

/-- 从 `st0` 走 `k+1` 步 = 写标记 + 跳过 `k` 个空白。 -/
theorem run_pad0_k (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (a k : Nat) (hk : k ≤ a) (rest : List (Gam M)) :
    run (comp M h5 hb0 startI) (k+1) ⟨st0 M, [], M.blank, List.replicate a M.blank ++ rest⟩
      = [⟨st1 M, (List.replicate k M.blank).reverse ++ [symL M h5],
          (List.replicate (a-k) M.blank ++ rest).headD M.blank,
          (List.replicate (a-k) M.blank ++ rest).tail⟩] := by
  have hstep : step (comp M h5 hb0 startI) ⟨st0 M, [], M.blank, List.replicate a M.blank ++ rest⟩
      = [⟨st1 M, [symL M h5], (List.replicate a M.blank ++ rest).headD M.blank,
          (List.replicate a M.blank ++ rest).tail⟩] :=
    step_zero M h5 hb0 startI [] (List.replicate a M.blank ++ rest)
  rw [run_step _ hstep]
  have hrep : List.replicate a M.blank
      = List.replicate k M.blank ++ List.replicate (a-k) M.blank := by
    rw [← List.replicate_add, Nat.add_sub_cancel' hk]
  rw [hrep, List.append_assoc]
  exact run_pad M h5 hb0 startI k [symL M h5] (List.replicate (a-k) M.blank ++ rest)

/-- 从 `st1` 扫过 `u.take j`（`1 ≤ j ≤ |u|`）：`j` 步，状态 `st2`。 -/
theorem run_data_take (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (u : List (Gam M))
    (hu : ∀ b ∈ u, b = symF M h5 ∨ b = symT M h5) (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ u.length)
    (w rest : List (Gam M)) :
    run (comp M h5 hb0 startI) j ⟨st1 M, w, (u ++ rest).headD M.blank, (u ++ rest).tail⟩
      = [⟨st2 M, (u.take j).reverse ++ w, (u.drop j ++ rest).headD M.blank,
          (u.drop j ++ rest).tail⟩] := by
  have hdec : u = u.take j ++ u.drop j := (List.take_append_drop j u).symm
  have hlen : (u.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
  cases ht : u.take j with
  | nil =>
      rw [ht] at hlen
      simp at hlen
      omega
  | cons b bs =>
      have hu' : u = (b :: bs) ++ u.drop j := by rw [← ht]; exact hdec
      have hbj : ∀ c ∈ (b :: bs), c = symF M h5 ∨ c = symT M h5 := by
        intro c hc
        have hcu : c ∈ u := by rw [hu']; exact List.mem_append_left _ hc
        exact hu c hcu
      have hlen' : (b :: bs).length = j := by rw [← ht]; exact hlen
      have htake : u.take (b :: bs).length = b :: bs := by rw [hlen']; exact ht
      have hu'' : u = (b :: bs) ++ u.drop (b :: bs).length := by
        conv_lhs => rw [← List.take_append_drop (b :: bs).length u]
        rw [htake]
      have hlist : (u ++ rest) = (b :: bs) ++ (u.drop (b :: bs).length ++ rest) := by
        conv_lhs => rw [hu'']
        rw [List.append_assoc]
      rw [← hlen']
      simp only [hlist]
      exact run_data_prefix M h5 hb0 startI b bs hbj w (u.drop (b :: bs).length ++ rest)

/-- 相位一在 `s ≤ |t'|+2` 步内状态不超过 `4`（因此 `accG = false`）。 -/
theorem p1_state_le (M : NondetTM) (h5 : 5 ≤ M.nΓ) (hb0 : M.blank = ⟨0, Nat.succ_pos M.nΓ⟩)
    (startI : Fin (M.nQ + 1)) (a : Nat) (u code : List (Gam M))
    (hu : ∀ b ∈ u, b = symF M h5 ∨ b = symT M h5) (s : Nat) (hs : s ≤ a + u.length + 2) :
    ∀ c ∈ run (comp M h5 hb0 startI) s
        ⟨st0 M, [], M.blank, List.replicate a M.blank ++ u ++ symS M h5 :: code⟩,
      (c.state : Nat) ≤ 4 := by
  intro c hc
  have hassoc : (List.replicate a M.blank ++ u ++ symS M h5 :: code)
      = (List.replicate a M.blank ++ (u ++ symS M h5 :: code)) := by rw [List.append_assoc]
  rw [hassoc] at hc
  by_cases hs0 : s = 0
  · rw [hs0, run_zero] at hc
    rw [List.mem_singleton] at hc
    rw [hc]
    simp
  · by_cases hsa : s ≤ a + 1
    · have hk : s - 1 ≤ a := by omega
      have hs' : s - 1 + 1 = s := by omega
      rw [← hs'] at hc
      rw [run_pad0_k M h5 hb0 startI a (s-1) hk (u ++ symS M h5 :: code)] at hc
      rw [List.mem_singleton] at hc
      rw [hc]
      simp
    · have hsge : a + 1 < s := by omega
      set j := s - (a + 1) with hjdef
      have hj1 : 1 ≤ j := by omega
      have hjeq : a + 1 + j = s := by omega
      rw [← hjeq, run_add] at hc
      rw [run_pad0 M h5 hb0 startI a (u ++ symS M h5 :: code)] at hc
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
      have hjle : j ≤ u.length + 1 := by omega
      by_cases hj : j ≤ u.length
      · rw [run_data_take M h5 hb0 startI u hu j hj1 hj
          ((List.replicate a M.blank).reverse ++ [symL M h5]) (symS M h5 :: code)] at hc
        rw [List.mem_singleton] at hc
        rw [hc]
        simp
      · have hj' : j = u.length + 1 := by omega
        rw [hj', run_scan M h5 hb0 startI u hu
          ((List.replicate a M.blank).reverse ++ [symL M h5]) code] at hc
        rw [List.mem_singleton] at hc
        rw [hc]
        simp

/-! ### 4b. 复合机的接受 ⟺ 揭相机的接受 -/

theorem acceptsFrom_comp_iff (ifc : EvalIface check enc) (a : Nat) (u code : List (Gam ifc.M))
    (hu : ∀ b ∈ u, b = symF ifc.M ifc.h5 ∨ b = symT ifc.M ifc.h5) :
    AcceptsFrom (comp ifc.M ifc.h5 ifc.hb0 ifc.startI) (accG ifc)
      ⟨st0 ifc.M, [], ifc.M.blank, List.replicate a ifc.M.blank ++ u ++ symS ifc.M ifc.h5 :: code⟩
      (a + u.length + 3 + ifc.T code.length (a + u.length))
    ↔ AcceptsFrom ifc.M ifc.accI
      ⟨ifc.startI,
        symS ifc.M ifc.h5 :: (u.reverse ++ ((List.replicate a ifc.M.blank).reverse ++ [symL ifc.M ifc.h5])),
        code.headD ifc.M.blank, code.tail⟩
      (ifc.T code.length (a + u.length)) := by
  have hout : (⟨stUp ifc.M ifc.startI,
        symS ifc.M ifc.h5 :: (u.reverse ++ ((List.replicate a ifc.M.blank).reverse ++ [symL ifc.M ifc.h5])),
        code.headD ifc.M.blank, code.tail⟩ : C (comp ifc.M ifc.h5 ifc.hb0 ifc.startI))
      = ccfg ifc.M ifc.h5 ifc.hb0 ifc.startI
        ⟨ifc.startI,
          symS ifc.M ifc.h5 :: (u.reverse ++ ((List.replicate a ifc.M.blank).reverse ++ [symL ifc.M ifc.h5])),
          code.headD ifc.M.blank, code.tail⟩ := rfl
  constructor
  · rintro ⟨s, hs, c, hc, hhalt, hacc⟩
    by_cases hsmall : s ≤ a + u.length + 2
    · have hle := p1_state_le ifc.M ifc.h5 ifc.hb0 ifc.startI a u code hu s hsmall c hc
      rw [accG_lt ifc c.state (by omega)] at hacc
      exact absurd hacc (by simp)
    · have hsge : a + u.length + 3 ≤ s := by omega
      obtain ⟨m, hm⟩ : ∃ m, s = a + u.length + 3 + m := ⟨s - (a + u.length + 3), by omega⟩
      rw [hm, run_add, run_phase1 ifc.M ifc.h5 ifc.hb0 ifc.startI a u hu code] at hc
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
      rw [hout, run_ccfg ifc.M ifc.h5 ifc.hb0 ifc.startI m] at hc
      rw [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact ⟨m, by omega, c', hc', by rwa [halted_ccfg] at hhalt, by rwa [accG_ccfg] at hacc⟩
  · rintro ⟨m, hm, c', hc', hhalt, hacc⟩
    refine ⟨a + u.length + 3 + m, by omega, ccfg ifc.M ifc.h5 ifc.hb0 ifc.startI c', ?_, ?_, ?_⟩
    · rw [run_add, run_phase1 ifc.M ifc.h5 ifc.hb0 ifc.startI a u hu code]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hout, run_ccfg ifc.M ifc.h5 ifc.hb0 ifc.startI m]
      exact List.mem_map_of_mem hc'
    · rwa [halted_ccfg]
    · rwa [accG_ccfg]

/-! ### 4c. 规范契约 `CheckTapeG`（E17 `CheckTape` 的修复版） -/

structure CheckTapeG (Cm : Chk) (check : Formula → List Bool → Bool)
    (enc : Formula → List Bool) where
  acc : Fin (Cm.M.nQ + 1) → Bool
  T : Nat → Nat → Nat
  decides : ∀ (t' : List (Gam Cm.M)) (x : List Bool),
    CanonCert Cm.M.blank Cm.symStop Cm.symF Cm.symT t' →
    (AcceptsFrom Cm.M acc (Cm.startOn (t' ++ [Cm.symStop] ++ x.map Cm.M.inp)) (T x.length t'.length) ↔
      ∃ f : Formula, enc f = x ∧
        check f (strip Cm (t' ++ [Cm.symStop] ++ x.map Cm.M.inp)) = true)
  halts : ∀ (t' : List (Gam Cm.M)) (x : List Bool),
    CanonCert Cm.M.blank Cm.symStop Cm.symF Cm.symT t' →
    ∀ c ∈ run Cm.M (T x.length t'.length) (Cm.startOn (t' ++ [Cm.symStop] ++ x.map Cm.M.inp)),
      Halted Cm.M c

/-- **`CheckTapeG` 实例**：复合机 + 步数界 `|t'| + 3 + T揭相`。 -/
def compiledCheckTape (ifc : EvalIface check enc) : CheckTapeG (cmd ifc) check enc where
  acc := accG ifc
  T := fun n m => m + 3 + ifc.T n m
  decides := fun (t' : List (Gam (cmd ifc).M)) (x : List Bool)
      (hcanon : CanonCert (cmd ifc).M.blank (cmd ifc).symStop (cmd ifc).symF (cmd ifc).symT t') => by
    obtain ⟨a, u₀, ht₀, hu₀⟩ := hcanon
    let u : List (Gam (comp ifc.M ifc.h5 ifc.hb0 ifc.startI)) := u₀
    have hu : ∀ b ∈ u, IsCertBit (cmd ifc).M.blank (cmd ifc).symStop (cmd ifc).symF
        (cmd ifc).symT b := hu₀
    have ht : t' = List.replicate a (cmd ifc).M.blank ++ u := ht₀
    have hlen : t'.length = a + u.length := by rw [ht]; simp
    have hstrip : strip (cmd ifc) (t' ++ [(cmd ifc).symStop] ++ x.map (cmd ifc).M.inp)
        = decodeCert ifc.M.blank (symT ifc.M ifc.h5)
            (List.replicate a (cmd ifc).M.blank ++ u) := by
      rw [ht, List.append_assoc, List.singleton_append]
      rw [strip_canon (cmd ifc) a u hu]
      unfold decodeCert
      rw [dropWhile_blank_replicate ifc.M.blank a u (fun b hb => (hu b hb).2.1)]
      rfl
    rw [hlen, hstrip]
    rw [ht, List.append_assoc, List.singleton_append]
    change (AcceptsFrom (comp ifc.M ifc.h5 ifc.hb0 ifc.startI) (accG ifc)
        ⟨st0 ifc.M, [], ifc.M.blank,
          (List.replicate a (cmd ifc).M.blank ++ u)
            ++ (symS ifc.M ifc.h5 :: x.map (cmd ifc).M.inp)⟩
        (a + u.length + 3 + ifc.T x.length (a + u.length)) ↔
      ∃ f : Formula, enc f = x ∧
        check f (decodeCert ifc.M.blank (symT ifc.M ifc.h5)
          (List.replicate a (cmd ifc).M.blank ++ u)) = true)
    have hdata : ∀ b ∈ u, b = symF ifc.M ifc.h5 ∨ b = symT ifc.M ifc.h5 :=
      fun b hb => (hu b hb).1
    have hstep := acceptsFrom_comp_iff (check := check) (enc := enc) ifc a u
      (x.map (cmd ifc).M.inp) hdata
    rw [show (x.map (cmd ifc).M.inp).length = x.length from by simp] at hstep
    refine hstep.trans ?_
    have hcfg : (⟨ifc.startI,
          symS ifc.M ifc.h5 :: (u.reverse ++
            ((List.replicate a ifc.M.blank).reverse ++ [symL ifc.M ifc.h5])),
          (x.map (cmd ifc).M.inp).headD ifc.M.blank,
          (x.map (cmd ifc).M.inp).tail⟩ : Cfg ifc.M.nQ ifc.M.nΓ)
        = ifaceIn ifc.M ifc.h5 ifc.startI (List.replicate a ifc.M.blank ++ u) x := by
      simp [ifaceIn, List.reverse_append, List.append_assoc]
    rw [hcfg]
    have hdec := ifc.decides (List.replicate a ifc.M.blank ++ u) x ⟨a, u, rfl, hu⟩
    rw [show (List.replicate a ifc.M.blank ++ u).length = a + u.length from by simp] at hdec
    exact hdec
  halts := fun (t' : List (Gam (cmd ifc).M)) (x : List Bool)
      (hcanon : CanonCert (cmd ifc).M.blank (cmd ifc).symStop (cmd ifc).symF (cmd ifc).symT t')
      (c : C (cmd ifc).M)
      (hc : c ∈ run (cmd ifc).M (t'.length + 3 + ifc.T x.length t'.length)
        ((cmd ifc).startOn (t' ++ [(cmd ifc).symStop] ++ x.map (cmd ifc).M.inp))) => by
    obtain ⟨a, u₀, ht₀, hu₀⟩ := hcanon
    let u : List (Gam (comp ifc.M ifc.h5 ifc.hb0 ifc.startI)) := u₀
    have hu : ∀ b ∈ u, IsCertBit (cmd ifc).M.blank (cmd ifc).symStop (cmd ifc).symF
        (cmd ifc).symT b := hu₀
    have ht : t' = List.replicate a (cmd ifc).M.blank ++ u := ht₀
    change c ∈ run (comp ifc.M ifc.h5 ifc.hb0 ifc.startI)
      (t'.length + 3 + ifc.T x.length t'.length)
      ⟨st0 ifc.M, [], ifc.M.blank,
        t' ++ [(cmd ifc).symStop] ++ x.map (cmd ifc).M.inp⟩ at hc
    rw [ht, List.append_assoc, List.singleton_append, cmd_stop ifc] at hc
    rw [show (List.replicate a ifc.M.blank ++ u).length = a + u.length from by simp] at hc
    have hsplit : a + u.length + 3 + ifc.T x.length (a + u.length)
        = (a + u.length + 3) + ifc.T x.length (a + u.length) := by omega
    rw [hsplit, run_add] at hc
    rw [show List.replicate a (cmd ifc).M.blank = List.replicate a ifc.M.blank from by
        simp only [cmd_M, comp_blank]] at hc
    rw [run_phase1 ifc.M ifc.h5 ifc.hb0 ifc.startI a u
      (fun b hb => Or.imp id id (hu b hb).1) (x.map (cmd ifc).M.inp)] at hc
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
    rw [show (⟨stUp ifc.M ifc.startI,
        symS ifc.M ifc.h5 :: (u.reverse ++ ((List.replicate a ifc.M.blank).reverse ++ [symL ifc.M ifc.h5])),
        (x.map (cmd ifc).M.inp).headD ifc.M.blank, (x.map (cmd ifc).M.inp).tail⟩ :
        C (comp ifc.M ifc.h5 ifc.hb0 ifc.startI))
      = ccfg ifc.M ifc.h5 ifc.hb0 ifc.startI
        ⟨ifc.startI,
          symS ifc.M ifc.h5 :: (u.reverse ++ ((List.replicate a ifc.M.blank).reverse ++ [symL ifc.M ifc.h5])),
          (x.map (cmd ifc).M.inp).headD ifc.M.blank, (x.map (cmd ifc).M.inp).tail⟩ from rfl] at hc
    rw [run_ccfg ifc.M ifc.h5 ifc.hb0 ifc.startI _] at hc
    rw [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    have hcfg : (⟨ifc.startI,
          symS ifc.M ifc.h5 :: (u.reverse ++
            ((List.replicate a ifc.M.blank).reverse ++ [symL ifc.M ifc.h5])),
          (x.map (cmd ifc).M.inp).headD ifc.M.blank,
          (x.map (cmd ifc).M.inp).tail⟩ : Cfg ifc.M.nQ ifc.M.nΓ)
        = ifaceIn ifc.M ifc.h5 ifc.startI (List.replicate a ifc.M.blank ++ u) x := by
      simp [ifaceIn, List.reverse_append, List.append_assoc]
    have hlen2 : (List.replicate a ifc.M.blank ++ u).length = a + u.length := by simp
    rw [hcfg, ← hlen2] at hc'
    exact (halted_ccfg ifc.M ifc.h5 ifc.hb0 ifc.startI c').mpr
      (ifc.halts (List.replicate a ifc.M.blank ++ u) x ⟨a, u, rfl, hu⟩ c' hc')

/-! ## 5. 防退化：具体检查 -/

/-- ① 空证书被拒绝：`assignCheck (x₀) [] = false`（`bound x₀ = 1`，长度不符）。 -/
theorem empty_cert_rejected : assignCheck (Formula.var 0) [] = false :=
  PvsNP.CoNPReal.assignCheck_rejects_nil

/-- ② 正确反例证书被接受：`x₀` 在赋值 `[false]` 下求值为假，长度也正好是 `1`。 -/
theorem false_cert_accepted : assignCheck (Formula.var 0) [false] = true :=
  PvsNP.CoNPReal.assignCheck_accepts_false

/-- ③ 机器级：相位一的头五个状态一律不接受（`accG` 的早接受被排除）。 -/
theorem no_early_accept (ifc : EvalIface check enc) :
    accG ifc (st0 ifc.M) = false ∧ accG ifc (st3 ifc.M) = false :=
  ⟨accG_lt ifc _ (by simp [st0_val]), accG_lt ifc _ (by simp [st3_val])⟩

/-- ④ 机器级具体运行：`a = 1`、证书为空时，恰好 4 步（`|t'|+3`）到达揭相入口。
这条把 `run_phase1` 从「参数化引理」落到一个可手工核对的算例上。 -/
theorem run_phase1_concrete (ifc : EvalIface check enc) (code : List (Gam ifc.M)) :
    run (comp ifc.M ifc.h5 ifc.hb0 ifc.startI) 4
      ⟨st0 ifc.M, [], ifc.M.blank,
        List.replicate 1 ifc.M.blank ++ ([] ++ symS ifc.M ifc.h5 :: code)⟩
    = [⟨stUp ifc.M ifc.startI,
        symS ifc.M ifc.h5 :: ([] ++ ((List.replicate 1 ifc.M.blank).reverse ++ [symL ifc.M ifc.h5])),
        code.headD ifc.M.blank, code.tail⟩] := by
  simpa using run_phase1 ifc.M ifc.h5 ifc.hb0 ifc.startI 1 [] (by simp) code

/-- ⑤ 机器级接受：若 `enc x₀ = x`，则带「证书 `[symF]`」的带子会被复合机接受，
步数界为 `1 + 3 + T`。这是 `assignCheck` 侧接受事实的机器级对应物。 -/
theorem machine_accepts_false_cert (ifc : EvalIface assignCheck enc) (x : List Bool)
    (hx : enc (Formula.var 0) = x) :
    AcceptsFrom (cmd ifc).M (accG ifc)
      ((cmd ifc).startOn ([symF (cmd ifc).M ifc.h5] ++ [(cmd ifc).symStop] ++ x.map (cmd ifc).M.inp))
      (1 + 3 + ifc.T x.length 1) := by
  have hcanon : CanonCert (cmd ifc).M.blank (cmd ifc).symStop (cmd ifc).symF (cmd ifc).symT
      ([symF (cmd ifc).M ifc.h5] : List (Gam (cmd ifc).M)) := by
    refine ⟨0, [symF (cmd ifc).M ifc.h5], by simp, ?_⟩
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · exact symF_ne_blank (cmd ifc).M ifc.h5 ifc.hb0
    · exact symF_ne_symS (cmd ifc).M ifc.h5
  have hdec := (compiledCheckTape (check := assignCheck) (enc := enc) ifc).decides
    [symF (cmd ifc).M ifc.h5] x hcanon
  have hacc : (compiledCheckTape (check := assignCheck) (enc := enc) ifc).acc = accG ifc := rfl
  have hT : (compiledCheckTape (check := assignCheck) (enc := enc) ifc).T x.length
      ([symF (cmd ifc).M ifc.h5] : List (Gam (cmd ifc).M)).length = 1 + 3 + ifc.T x.length 1 := rfl
  rw [hacc, hT] at hdec
  refine hdec.mpr ⟨Formula.var 0, hx, ?_⟩
  have hstrip : strip (cmd ifc)
      ([symF (cmd ifc).M ifc.h5] ++ [(cmd ifc).symStop] ++ x.map (cmd ifc).M.inp)
      = [false] := by
    rw [show ([symF (cmd ifc).M ifc.h5] ++ [(cmd ifc).symStop] ++ x.map (cmd ifc).M.inp)
        = (List.replicate 0 (cmd ifc).M.blank ++ [symF (cmd ifc).M ifc.h5])
          ++ ((cmd ifc).symStop :: x.map (cmd ifc).M.inp) from by simp]
    rw [strip_canon (cmd ifc) 0 [symF (cmd ifc).M ifc.h5] (by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact ⟨Or.inl rfl, symF_ne_blank (cmd ifc).M ifc.h5 ifc.hb0,
        symF_ne_symS (cmd ifc).M ifc.h5⟩)]
    simp only [List.map_cons, List.map_nil]
    rw [show decide (symF (cmd ifc).M ifc.h5 = (cmd ifc).symT) = false from by
      cases h : decide (symF (cmd ifc).M ifc.h5 = (cmd ifc).symT) with
      | false => rfl
      | true => exact absurd (of_decide_eq_true h) (symF_ne_symT (cmd ifc).M ifc.h5)]
  rw [hstrip]
  exact false_cert_accepted

/-! ## 6. 接线与诚实边界 -/

/-- **接线（条件式）**：把 E13 的 `TAUT ∈ coNP` 与 E14 的
`NP_subset_PolyNTIME_of_guessWrapper` 拼起来：只要每个多项式界验证器都有
多项式时间的猜证书包装机，就有 `TAUT` 的补语言 ∈ `PolyNTIME`。

剩下的唯一缺口是 `hW`（`GuessWrapper` 的存在性）；本文件的
`compiledCheckTape` 正好补上了 `hW` 里「检查机」那一半，但**没有**补
「猜证书那台机」，所以这里只给条件式，不声称无条件结论。 -/
theorem taut_compl_in_PolyNTIME_of_guessWrapper
    (enc : Formula → List Bool)
    (hW : ∀ V : CoNPReal.Verifier, CoNPReal.PolyWitnessBound V →
        ∃ W : GuessWrapper V enc,
          (∀ (f : Formula) (w : V.W), V.check f w = true → V.wlen w ≤ W.q (enc f).length) ∧
          Poly W.q ∧ Poly W.T) :
    PolyNTIME (EncodedLang enc (fun f => ¬ TAUT f)) :=
  NP_subset_PolyNTIME_of_guessWrapper enc hW (fun f => ¬ TAUT f) taut_in_coNP

end PvsNP.CheckCompiled
