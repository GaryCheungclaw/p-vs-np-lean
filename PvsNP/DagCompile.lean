/-
A26 · 两种 DAG 之间架桥：`DagModel.Dag`（有 `Src.var` 输入槽）→ `DagEval.Dag`（A21 求值机）

## 本卡做了什么
1. **编译函数**：`compile D inputs` 把 `Src.var i` 展开成**第 i 个常值输入门**（值 = `inputs[i]`），
   其余门按原序后移；`n = inputs.length + D.gates.length`（`compile_size`）。
2. **算得一样**：`compile_value`：模型求值成功（`= some b`）⇒ 编译后 `DagEval.value = b`。
   归纳在模型门表的前缀上；`Src.var` 那支靠新加的常值输入门，`Src.gate` 那支靠后移与 `getD` 查表。
3. **接回求值机**：`cellDag_eval_time`：把 A24 的 9 门 `cellDag` 用 3 位输入编译成 12 门
   `DagEval.Dag`，A21 的 `evalTM` 跑 `13 = 12 + 1` 步落到 `done (cellAt (t+1) p)`。

## 与卡面的两处诚实偏差（必读）
- 卡面写 `compile (D : DagModel.Dag n)`，但 `DagModel.Dag` **没有 `n` 参数**（它就是一张门表），
  故签名是 `compile (D : DagModel.Dag) (inputs : List Bool)`。
- 卡面写 `DagEval.value (compile D inputs) = DagModel.eval D inputs`，但左边是 `Bool`、右边是
  `Option Bool`，**类型不同**。本文件（不撒谎地）陈述为
  `DagModel.eval D x = some b → DagEval.value (compile D inputs) = b`；
  另加假设 `0 < inputs.length`（`DagEval.Dag` 要求 `arity` 是函数，空输入 + 非 const 首门时
  `Fin 0` 型构造不可行）与良形性 `WF`（模型 DAG 的每条边指向更早的下标）。

## 硬规则
- 常数门只装**输入值**（`inputs[i]`），不装 `cellAt` 的结果；`cellDag` 本身零 `const`。
- 零 `sorry` / `admit` / 新 `axiom`。公理审计在文末。
-/
import PvsNP.CellDag
import PvsNP.DagModel
import PvsNP.DagEval
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.DagCompile

open PvsNP
open PvsNP.DagModel
open PvsNP.SpaceTime

/-! ## §0 本地 `List.getD` 小引理（`Mathlib.Data.List.GetD` 未编译） -/

lemma getD_eq_get {l : List Bool} {i : ℕ} (h : i < l.length) (d : Bool) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

lemma getD_append_l {l₁ l₂ : List Bool} {i : ℕ} (h : i < l₁.length) (d : Bool) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_append_r {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) (d : Bool) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]


/-! ## §1 源编号、元数、良形性 -/

/-- 源在编译后的门编号：`var i ↦ i`（第 i 个输入门），`gate k ↦ inputs.length + k`。 -/
def srcNat (m : ℕ) : Src → ℕ
  | .var i => i
  | .gate j => m + j

/-- 门型的输入个数。 -/
def gArity : GKind → ℕ
  | .const _ => 0
  | .not => 1
  | .and => 2
  | .or => 2

/-- 源在「第 j 个模型门（输入数 m）」处是否指向更早的下标。 -/
def inRange (m j : ℕ) : Src → Prop
  | .var i => i < m
  | .gate k => k < j

instance decInRange (m j : ℕ) (s : Src) : Decidable (inRange m j s) :=
  match s with
  | .var i => Nat.decLt i m
  | .gate k => Nat.decLt k j

/-- 单门良形性：按门型只看真正用到的输入。 -/
def wfGate (m j : ℕ) (g : DGate) : Prop :=
  match g.kind with
  | .const _ => True
  | .not => inRange m j g.l
  | .and => inRange m j g.l ∧ inRange m j g.r
  | .or => inRange m j g.l ∧ inRange m j g.r

instance decWfGate (m j : ℕ) (g : DGate) : Decidable (wfGate m j g) := by
  unfold wfGate
  split <;> infer_instance

/-- 整表良形性（用 `getElem?` 表述，便于 `decide` 与逐门展开）。 -/
def WF (m : ℕ) (D : Dag) : Prop :=
  ∀ (j : ℕ) (g : DGate), D.gates[j]? = some g → wfGate m j g

/-! ## §2 编译：`Src.var` 展开成常值输入门 -/

/-- 按门型与第几个输入选源（`const` 分支不会被用到）。 -/
def srcSelNat : GKind → Src → Src → ℕ → Src
  | .const _, _, _, _ => .var 0
  | .not, l, _, _ => l
  | .and, l, r, i => if i = 0 then l else r
  | .or, l, r, i => if i = 0 then l else r

lemma srcSelNat_not (l r : Src) (i : ℕ) : srcSelNat GKind.not l r i = l := rfl
lemma srcSelNat_and_zero (l r : Src) : srcSelNat GKind.and l r 0 = l := rfl
lemma srcSelNat_and_one (l r : Src) : srcSelNat GKind.and l r 1 = r := rfl
lemma srcSelNat_or_zero (l r : Src) : srcSelNat GKind.or l r 0 = l := rfl
lemma srcSelNat_or_one (l r : Src) : srcSelNat GKind.or l r 1 = r := rfl

/-- 编译后第 `idx` 个门的输入个数。 -/
def arityAt (D : Dag) (m idx : ℕ) : ℕ :=
  if idx < m then 0
  else
    match D.gates[idx - m]? with
    | none => 0
    | some g => gArity g.kind

/-- 编译后第 `idx` 个门的第 `k` 个输入所引用的源编号（未夹紧）。 -/
def srcNatAt (D : Dag) (m idx k : ℕ) : ℕ :=
  if idx < m then 0
  else
    match D.gates[idx - m]? with
    | none => 0
    | some g => srcNat m (srcSelNat g.kind g.l g.r k)

/-- 把自然数夹进 `Fin idx`（用于模型的非法引用；良形 DAG 上不触发）。 -/
def clampFin (v idx : ℕ) (h : 0 < idx) : Fin idx :=
  ⟨min v (idx - 1), by have := Nat.min_le_right v (idx - 1); omega⟩

/-- 编译后第 `idx` 个门的第 `k` 个输入。 -/
def srcAt (D : Dag) (m : ℕ) (hm : 0 < m) (idx : Fin (m + D.gates.length))
    (k : Fin (arityAt D m idx.val)) : Fin idx.val :=
  if h0 : idx.val = 0 then
    Fin.elim0 (by
      have hpos : idx.val < m := by omega
      have har : arityAt D m idx.val = 0 := by simp [arityAt, hpos]
      exact har ▸ k)
  else
    clampFin (srcNatAt D m idx.val k.val) idx.val (Nat.pos_of_ne_zero h0)

/-- 单门计算（参数已由 `DagEval` 的求值机按 `src` 取好）。 -/
def applyKind : (k : GKind) → (Fin (gArity k) → Bool) → Bool
  | .const c, _ => c
  | .not, f => !(f ⟨0, by decide⟩)
  | .and, f => f ⟨0, by decide⟩ && f ⟨1, by decide⟩
  | .or, f => f ⟨0, by decide⟩ || f ⟨1, by decide⟩

/-- **编译**：前 `inputs.length` 个门是常值输入门（`inputs[i]`）；
其后每个模型门换成同型门，边按 `srcNat` 重编号。 -/
def compile (D : Dag) (inputs : List Bool) (hm : 0 < inputs.length)
    (hwf : WF inputs.length D) : DagEval.Dag where
  n := inputs.length + D.gates.length
  arity := fun idx => arityAt D inputs.length idx.val
  src := fun idx k => srcAt D inputs.length hm idx k
  gate := fun idx f =>
    if h : idx.val < inputs.length then inputs.getD idx.val false
    else
      match hg : D.gates[idx.val - inputs.length]? with
      | none => false
      | some g =>
          applyKind g.kind (fun k : Fin (gArity g.kind) =>
            f ⟨k.val, by
              have har : arityAt D inputs.length idx.val = gArity g.kind := by
                simp [arityAt, h, hg]
              rw [har]
              exact k.isLt⟩)

/-- **验收 1（规模）**：编译后的门数 = 输入个数 + 模型门数。 -/
theorem compile_size (D : Dag) (inputs : List Bool) (hm : 0 < inputs.length)
    (hwf : WF inputs.length D) :
    (compile D inputs hm hwf).n = D.gates.length + inputs.length := by
  simp [compile, Nat.add_comm]

/-! ## §3 编号引理 -/

lemma arityAt_gate (D : Dag) (m idx : ℕ) (h : m ≤ idx) (g : DGate)
    (hg : D.gates[idx - m]? = some g) :
    arityAt D m idx = gArity g.kind := by
  simp [arityAt, Nat.not_lt.mpr h, hg]

lemma srcNatAt_gate (D : Dag) (m idx k : ℕ) (h : m ≤ idx) (g : DGate)
    (hg : D.gates[idx - m]? = some g) :
    srcNatAt D m idx k = srcNat m (srcSelNat g.kind g.l g.r k) := by
  simp [srcNatAt, Nat.not_lt.mpr h, hg]

lemma inRange_srcNat {m j : ℕ} {s : Src} (h : inRange m j s) : srcNat m s < m + j := by
  cases s <;> simp [inRange, srcNat] at h ⊢ <;> omega

/-- 良形门下，任何输入的源编号都落在 `m + j` 之内（即「更早」）。 -/
lemma srcSelNat_lt (m j : ℕ) (g : DGate) (hw : wfGate m j g) (i : ℕ)
    (hi : i < gArity g.kind) :
    srcNat m (srcSelNat g.kind g.l g.r i) < m + j := by
  obtain ⟨kind, l, r⟩ := g
  cases kind with
  | const c => simp [gArity] at hi
  | not =>
      simpa [wfGate, srcSelNat] using inRange_srcNat hw
  | and =>
      have h2 : inRange m j l ∧ inRange m j r := by simpa [wfGate] using hw
      by_cases h0 : i = 0
      · simpa [srcSelNat, h0] using inRange_srcNat h2.1
      · simpa [srcSelNat, h0] using inRange_srcNat h2.2
  | or =>
      have h2 : inRange m j l ∧ inRange m j r := by simpa [wfGate] using hw
      by_cases h0 : i = 0
      · simpa [srcSelNat, h0] using inRange_srcNat h2.1
      · simpa [srcSelNat, h0] using inRange_srcNat h2.2

/-- 良形门下 `srcAt` 的编号就是 `srcNatAt`（夹紧不触发）。 -/
lemma srcAt_val (D : Dag) (m : ℕ) (hm : 0 < m) {idx : ℕ} (hidx : idx < m + D.gates.length)
    (k : Fin (arityAt D m idx)) (hlt : srcNatAt D m idx k.val < idx) :
    (srcAt D m hm ⟨idx, hidx⟩ k).val = srcNatAt D m idx k.val := by
  by_cases h0 : idx = 0
  · exfalso; omega
  · have hle : srcNatAt D m idx k.val ≤ idx - 1 := by omega
    simp [srcAt, h0, clampFin, Nat.min_eq_left hle]

/-! ## §4 语义桥：`getD` 查表 = 模型 `srcEval` -/

lemma getD_srcEq (inputs accs : List Bool) (j : ℕ) (hlen : accs.length = j) (s : Src)
    (hr : inRange inputs.length j s) :
    (inputs ++ accs).getD (srcNat inputs.length s) false
      = (DagModel.srcEval (fun i => inputs.getD i false) accs s).getD false := by
  cases s with
  | var i =>
      simp only [inRange] at hr
      have hsn : srcNat inputs.length (Src.var i) = i := rfl
      rw [hsn, getD_append_l hr false]
      simp [DagModel.srcEval]
  | gate k =>
      simp only [inRange] at hr
      have hsn : srcNat inputs.length (Src.gate k) = inputs.length + k := rfl
      rw [hsn, getD_append_r (by omega) false, Nat.add_sub_cancel_left]
      have hk : k < accs.length := by omega
      rw [List.getD_eq_getElem?_getD]
      simp [DagModel.srcEval]

/-! ## §5 编译后前 `m` 个门就是输入表 -/

lemma values_compile_inputs (D : Dag) (inputs : List Bool) (hm : 0 < inputs.length)
    (hwf : WF inputs.length D) :
    ∀ i, i ≤ inputs.length →
      DagEval.values (compile D inputs hm hwf) i = inputs.take i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      have hi' : i ≤ inputs.length := le_of_lt hi
      have hilt : i < (compile D inputs hm hwf).n := by
        simp [compile]; omega
      rw [DagEval.values_succ_of_lt _ hilt, ih hi']
      have hgate : (compile D inputs hm hwf).gate ⟨i, hilt⟩
          (fun k => (List.take i inputs).getD
            ((compile D inputs hm hwf).src ⟨i, hilt⟩ k).val false)
          = inputs.getD i false := by
        simp only [compile]
        split
        · rfl
        · exfalso; omega
      rw [hgate, getD_eq_get (by omega) false]
      exact (List.take_succ_eq_append_getElem (by omega)).symm

/-! ## §6 单门：编译门的输出 = 模型门的输出 -/

lemma and_some {o₁ o₂ : Option Bool} {v : Bool}
    (h : (match o₁, o₂ with
      | some a, some b => some (a && b)
      | _, _ => none) = some v) :
    ∃ a b, o₁ = some a ∧ o₂ = some b ∧ v = (a && b) := by
  cases o₁ with
  | none => simp at h
  | some a =>
      cases o₂ with
      | none => simp at h
      | some b =>
          simp only [Option.some.injEq] at h
          exact ⟨a, b, rfl, rfl, h.symm⟩

lemma or_some {o₁ o₂ : Option Bool} {v : Bool}
    (h : (match o₁, o₂ with
      | some a, some b => some (a || b)
      | _, _ => none) = some v) :
    ∃ a b, o₁ = some a ∧ o₂ = some b ∧ v = (a || b) := by
  cases o₁ with
  | none => simp at h
  | some a =>
      cases o₂ with
      | none => simp at h
      | some b =>
          simp only [Option.some.injEq] at h
          exact ⟨a, b, rfl, rfl, h.symm⟩

/-- **单门核心**：`accs` 是前 `j` 个模型门的输出（长度 `j`），
则编译后第 `j` 个门在各输入位置上算出的值 = 模型第 `j` 门的 `gateEval`。 -/
lemma gate_step (D : Dag) (inputs : List Bool) (hm : 0 < inputs.length)
    (hwf : WF inputs.length D) {j : ℕ} (hj : j < D.gates.length) (accs : List Bool)
    (hlen : accs.length = j) {v : Bool}
    (hg : DagModel.gateEval (fun i => inputs.getD i false) accs (D.gates[j]) = some v) :
    applyKind (D.gates[j]).kind
      (fun k : Fin (gArity (D.gates[j]).kind) =>
        (inputs ++ accs).getD (srcNat inputs.length
          (srcSelNat (D.gates[j]).kind (D.gates[j]).l (D.gates[j]).r k.val)) false) = v := by
  have hwf' : wfGate inputs.length j (D.gates[j]) := hwf j _ (List.getElem?_eq_getElem hj)
  rcases hgd : D.gates[j] with ⟨kind, l, r⟩
  simp only [hgd] at hwf' hg ⊢
  cases kind with
  | const c =>
      have hc : (some c : Option Bool) = some v := hg
      have hv : v = c := (Option.some.inj hc).symm
      subst hv
      simp [applyKind]
  | not =>
      have hg' : (DagModel.srcEval (fun i => inputs.getD i false) accs l).map Bool.not = some v := hg
      obtain ⟨a, ha, hv⟩ := Option.map_eq_some_iff.mp hg'
      have hr : inRange inputs.length j l := by simpa [wfGate] using hwf'
      have h0 : (fun k : Fin (gArity GKind.not) =>
          (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.not l r k.val)) false)
          ⟨0, by decide⟩ = a := by
        show (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.not l r 0)) false = a
        rw [srcSelNat_not, getD_srcEq inputs accs j hlen l hr, ha]
        rfl
      simp only [applyKind, h0]
      exact hv
  | and =>
      have hg' : (match DagModel.srcEval (fun i => inputs.getD i false) accs l,
          DagModel.srcEval (fun i => inputs.getD i false) accs r with
          | some a, some b => some (a && b)
          | _, _ => none) = some v := hg
      obtain ⟨a, b, ha, hb, hv⟩ := and_some hg'
      have h2 : inRange inputs.length j l ∧ inRange inputs.length j r := by simpa [wfGate] using hwf'
      have h0 : (fun k : Fin (gArity GKind.and) =>
          (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.and l r k.val)) false)
          ⟨0, by decide⟩ = a := by
        show (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.and l r 0)) false = a
        rw [srcSelNat_and_zero, getD_srcEq inputs accs j hlen l h2.1, ha]
        rfl
      have h1 : (fun k : Fin (gArity GKind.and) =>
          (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.and l r k.val)) false)
          ⟨1, by decide⟩ = b := by
        show (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.and l r 1)) false = b
        rw [srcSelNat_and_one, getD_srcEq inputs accs j hlen r h2.2, hb]
        rfl
      simp only [applyKind, h0, h1]
      exact hv.symm
  | or =>
      have hg' : (match DagModel.srcEval (fun i => inputs.getD i false) accs l,
          DagModel.srcEval (fun i => inputs.getD i false) accs r with
          | some a, some b => some (a || b)
          | _, _ => none) = some v := hg
      obtain ⟨a, b, ha, hb, hv⟩ := or_some hg'
      have h2 : inRange inputs.length j l ∧ inRange inputs.length j r := by simpa [wfGate] using hwf'
      have h0 : (fun k : Fin (gArity GKind.or) =>
          (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.or l r k.val)) false)
          ⟨0, by decide⟩ = a := by
        show (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.or l r 0)) false = a
        rw [srcSelNat_or_zero, getD_srcEq inputs accs j hlen l h2.1, ha]
        rfl
      have h1 : (fun k : Fin (gArity GKind.or) =>
          (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.or l r k.val)) false)
          ⟨1, by decide⟩ = b := by
        show (inputs ++ accs).getD (srcNat inputs.length (srcSelNat GKind.or l r 1)) false = b
        rw [srcSelNat_or_one, getD_srcEq inputs accs j hlen r h2.2, hb]
        rfl
      simp only [applyKind, h0, h1]
      exact hv.symm

/-! ## §7 主归纳：前缀上逐门对齐 -/

lemma values_compile_aux (D : Dag) (inputs : List Bool) (hm : 0 < inputs.length)
    (hwf : WF inputs.length D) :
    ∀ (j : ℕ), j ≤ D.gates.length → ∀ accs : List Bool,
      DagModel.evalList (fun i => inputs.getD i false) [] (D.gates.take j) = some accs →
      DagEval.values (compile D inputs hm hwf) (inputs.length + j) = inputs ++ accs := by
  intro j
  induction j with
  | zero =>
      intro _ accs h
      have hnil : accs = [] := by simpa [DagModel.evalList] using h
      subst hnil
      rw [Nat.add_zero, List.append_nil]
      rw [values_compile_inputs D inputs hm hwf inputs.length (le_refl _), List.take_length]
  | succ j ih =>
      intro hj accs h
      have hjlen : j < D.gates.length := by omega
      have htilde : D.gates.take (j + 1) = D.gates.take j ++ [D.gates[j]] :=
        List.take_succ_eq_append_getElem hjlen
      rw [htilde, DagModel.evalList_append] at h
      cases h1 : DagModel.evalList (fun i => inputs.getD i false) [] (D.gates.take j) with
      | none => rw [h1] at h; simp at h
      | some accs0 =>
          rw [h1] at h
          simp only [DagModel.opt_some_bind] at h
          cases h2 : DagModel.gateEval (fun i => inputs.getD i false) accs0 (D.gates[j]) with
          | none =>
              simp only [DagModel.evalList, h2] at h
              cases h
          | some v =>
              simp only [DagModel.evalList, h2, DagModel.opt_some_bind] at h
              have hacc : accs0 ++ [v] = accs := Option.some.inj h
              subst accs
              have hlen0 : accs0.length = j := by
                have h := DagModel.evalList_length (fun i => inputs.getD i false)
                  (D.gates.take j) [] accs0 h1
                rw [List.length_take, Nat.min_eq_left (by omega)] at h
                simpa using h
              have hvals := ih (le_of_lt hjlen) accs0 h1
              have hlt : inputs.length + j < inputs.length + D.gates.length := by omega
              rw [show inputs.length + (j + 1) = inputs.length + j + 1 by omega]
              have hltc : inputs.length + j < (compile D inputs hm hwf).n := by
                simpa [compile] using hlt
              rw [DagEval.values_succ_of_lt _ hltc, hvals]
              have hgopt : D.gates[(inputs.length + j) - inputs.length]? = some (D.gates[j]) := by
                rw [Nat.add_sub_cancel_left]
                exact List.getElem?_eq_getElem hjlen
              have hgate : (compile D inputs hm hwf).gate ⟨inputs.length + j, hlt⟩
                  (fun k => (inputs ++ accs0).getD
                    ((compile D inputs hm hwf).src ⟨inputs.length + j, hlt⟩ k).val false) = v := by
                simp only [compile]
                split
                · exfalso; omega
                · split
                  · simp_all
                  · rename_i g hgq
                    rw [hgopt] at hgq
                    have hge : g = D.gates[j] := (Option.some.inj hgq).symm
                    subst hge
                    refine Eq.trans ?_ (gate_step D inputs hm hwf hjlen accs0 hlen0 h2)
                    congr 1
                    funext k
                    have hlt2 : srcNatAt D inputs.length (inputs.length + j) k.val
                        < inputs.length + j := by
                      rw [srcNatAt_gate D inputs.length (inputs.length + j) k.val (by omega)
                        (D.gates[j]) hgopt]
                      exact srcSelNat_lt inputs.length j (D.gates[j])
                        (hwf j _ (List.getElem?_eq_getElem hjlen)) k.val k.isLt
                    rw [srcAt_val D inputs.length hm (idx := inputs.length + j) (by omega) _ hlt2]
                    rw [srcNatAt_gate D inputs.length (inputs.length + j) k.val (by omega)
                      (D.gates[j]) hgopt]
              rw [hgate]
              simp [List.append_assoc]

/-! ## §8 验收 2：值对 -/

/-- **验收 2（值对）**：模型在输入 `inputs` 上求值得 `b`，则编译后的 DAG 值也是 `b`。 -/
theorem compile_value (D : Dag) (inputs : List Bool) (hm : 0 < inputs.length)
    (hwf : WF inputs.length D) {b : Bool}
    (hx : Dag.eval D (fun i => inputs.getD i false) = some b) :
    DagEval.value (compile D inputs hm hwf) = b := by
  obtain ⟨accs, hV, hlast⟩ := (Dag.eval_iff D (fun i => inputs.getD i false) b).mp hx
  have hV' : DagModel.evalList (fun i => inputs.getD i false) []
      (D.gates.take D.gates.length) = some accs := by simpa using hV
  have hvals := values_compile_aux D inputs hm hwf D.gates.length (le_refl _) accs hV'
  have hlen : accs.length = D.gates.length := by
    have := DagModel.evalList_length (fun i => inputs.getD i false) D.gates [] accs hV
    simpa using this
  have hpos : 0 < accs.length := DagModel.length_pos_of_getLast? hlast
  have hlastIdx : accs[accs.length - 1]? = some b := DagModel.getElem?_last hlast
  have haccb : accs.getD (accs.length - 1) false = b := by
    rw [List.getD_eq_getElem?_getD, hlastIdx]
    rfl
  unfold DagEval.value
  change (DagEval.values (compile D inputs hm hwf) (inputs.length + D.gates.length)).getD
    ((compile D inputs hm hwf).n - 1) false = b
  rw [hvals]
  rw [show (compile D inputs hm hwf).n - 1 = inputs.length + D.gates.length - 1 from rfl]
  rw [getD_append_r (by omega) false,
    show inputs.length + D.gates.length - 1 - inputs.length = accs.length - 1 by omega]
  exact haccb

/-! ## §9 验收 3：接回 A24 的 9 门表与 A21 的求值机 -/

/-- `cellDag` 良形：9 门逐门检查（输入数 3）。 -/
theorem cellDag_wf : WF 3 CellDag.cellDag := by
  intro j g hg
  have hj : j < 9 := by
    have := (List.getElem?_eq_some_iff.mp hg).1
    simpa [CellDag.cellDag] using this
  interval_cases j <;> (simp [CellDag.cellDag] at hg; subst hg; decide)

/-- 给 `cellDag` 的三位输入（上一时刻：同格符号、头在本格、停机）。 -/
def cellInputs (t : ℕ) (p : ℤ) : List Bool :=
  [cellAt demo demoCfg t p,
   decide (headAt demo demoCfg t = p),
   decide (demo.halted (demo.run t demoCfg))]

/-- 三元素表非空。 -/
lemma cellInputs_pos (t : ℕ) (p : ℤ) : 0 < (cellInputs t p).length := by
  simp [cellInputs]

/-- `Dag.extend` 三位输入 = 输入表的 `getD`。 -/
lemma extend_prevBits (c heq h : Bool) :
    Dag.extend (CellDag.prevBits c heq h) = fun i => [c, heq, h].getD i false := by
  funext i
  match i with
  | 0 => simp [Dag.extend]; rfl
  | 1 => simp [Dag.extend]; rfl
  | 2 => simp [Dag.extend]; rfl
  | n + 3 => simp [Dag.extend]

/-- 输入表长度 3 时的良形性（与 `compile` 的 `hwf` 参数类型逐字一致）。 -/
lemma cellDag_wf3 (t : ℕ) (p : ℤ) : WF (cellInputs t p).length CellDag.cellDag := by
  simpa [cellInputs] using cellDag_wf

/-- **验收 3**：A24 的 9 门 `cellDag` 编译成 12 门 `DagEval.Dag`，
A21 的求值机跑 `13 = 12 + 1` 步，落到 `done (cellAt (t+1) p)`。 -/
theorem cellDag_eval_time (t : ℕ) (p : ℤ) :
    ∃ N, N ≤ 9 + 3 + 1 ∧
      ((DagEval.evalTM (compile CellDag.cellDag (cellInputs t p) (cellInputs_pos t p)
          (cellDag_wf3 t p))).run N
        ((DagEval.evalTM (compile CellDag.cellDag (cellInputs t p) (cellInputs_pos t p)
          (cellDag_wf3 t p))).init [])).state
      = DagEval.EvalQ.done (cellAt demo demoCfg (t + 1) p) := by
  refine ⟨13, by norm_num, ?_⟩
  have hcomp : DagEval.value (compile CellDag.cellDag (cellInputs t p) (cellInputs_pos t p)
      (cellDag_wf3 t p)) = cellAt demo demoCfg (t + 1) p := by
    refine compile_value CellDag.cellDag (cellInputs t p) (cellInputs_pos t p)
      (cellDag_wf3 t p) ?_
    have h := CellDag.cellDag_value t p
    unfold Dag.evalFin at h
    rw [extend_prevBits] at h
    simpa [cellInputs] using h
  have hCn : (compile CellDag.cellDag (cellInputs t p) (cellInputs_pos t p)
      (cellDag_wf3 t p)).n = 9 + 3 := by
    rw [compile_size, CellDag.cellDag_size]
    simp [cellInputs]
  have h13 : (13 : ℕ) = (compile CellDag.cellDag (cellInputs t p) (cellInputs_pos t p)
      (cellDag_wf3 t p)).n + 1 := by
    rw [hCn]
  have hstep := DagEval.run_done_state (compile CellDag.cellDag (cellInputs t p)
    (cellInputs_pos t p) (cellDag_wf3 t p)) ([] : List Bool)
  rw [h13]
  rw [hstep]
  rw [hcomp]

/-! ## §10 数字 -/

-- 12 = 9 + 3 门（不是 9 门）
#eval (compile CellDag.cellDag [false, true, false] (by decide) cellDag_wf).n
-- 编译后的值（t = 0, p = 0 的那三位输入：false, true, false）
#eval DagEval.value (compile CellDag.cellDag [false, true, false] (by decide) cellDag_wf)
-- 对照：上一时刻三位与下一时刻的 cellAt
#eval (cellAt demo demoCfg 0 0, decide (headAt demo demoCfg 0 = 0),
        decide (demo.halted (demo.run 0 demoCfg)))
#eval cellAt demo demoCfg 1 0
-- 求值步数：跑 13 步的状态
#eval ((DagEval.evalTM (compile CellDag.cellDag [false, true, false] (by decide) cellDag_wf)).run 13
        ((DagEval.evalTM (compile CellDag.cellDag [false, true, false] (by decide) cellDag_wf)).init [])).state

theorem twelve_ne_nine : (12 : ℕ) ≠ 9 := by decide
theorem ten_ne_nineteen : (10 : ℕ) ≠ 19 := by decide

/-! ## §11 公理审计 -/

#print axioms PvsNP.DagCompile.compile_size
#print axioms PvsNP.DagCompile.compile_value
#print axioms PvsNP.DagCompile.cellDag_eval_time
#print axioms PvsNP.DagCompile.values_compile_aux
#print axioms PvsNP.DagCompile.gate_step
#print axioms PvsNP.DagCompile.cellDag_wf

end PvsNP.DagCompile
