/-
S2-N26 · 修 `DagFamily.comp` 的语义（门表逐位后移 + 良构）
`DagLayer.toDag` 直接拼接各位门表（缺 `DGate.shift`），位内 `.gate j` 会指到前面几位的门上
（`DagLayerEval.eval_comp_counterexample` 是机检反例：`N = 2`，`F₁ = [const false, not (var 0)]`，
第 1 位算出 `true`，应为 `false`）；`idFam` 每位都是 `var 0`，`N ≥ 2` 时不是恒等。
本文件只新建（`DagLayer.lean` 留作历史），修法：
1. `toDagS`：逐位 `DGate.shift (offsetS F i)` 后拼接，`toDagS_size` 仍是等式（后移不加门）。
2. `idFam2`：第 `i` 位用 `Dag.var i.val` ⇒ `eval_idFam2 : (idFam2 N).eval x = some x`。
3. `WF`：每位非空、门只读 `i < N` 的变量、`.gate j` 只指向本段内已写入的门。在 `WF` 下：
   `eval_compS`（**完整版**）`(compS F₂ F₁).eval x = (F₁.eval x).bind (fun y => F₂.eval y)`、
   `size_compS_eq`（`N * F₁.size + F₂.size`）、`eval_iterateS`（`n` 层 = `n` 次迭代）。
   「变量 < N」必需：`Dag.compose` 把 `var i` 换成 `gate (f i)`，`i ≥ N` 时两边读的值不同。
命名：新定义都在 `PvsNP.DagLayer2`，一律函数式调用（`compS F₂ F₁`、`offsetS F i`、`WF F`）。
零 `sorry`/`admit`/新 `axiom`；公理审计：`propext`、`Classical.choice`、`Quot.sound`。
-/
import PvsNP.DagLayerEval
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
namespace PvsNP.DagLayer2
open PvsNP.DagModel
open PvsNP.DagLayer
open PvsNP.CircuitLayer
variable {N : ℕ}

/-! ## §1 后移的小引理 -/
theorem src_shift_zero (s : Src) : s.shift 0 = s := by
  cases s <;> rfl
theorem src_shift_shift (s : Src) (a b : ℕ) : (s.shift a).shift b = s.shift (a + b) := by
  cases s with
  | var i => rfl
  | gate j => simp [Src.shift, Nat.add_assoc]
theorem gate_shift_zero (g : DGate) : g.shift 0 = g := by
  obtain ⟨k, l, r⟩ := g
  simp [DGate.shift, src_shift_zero]
theorem gate_shift_shift (g : DGate) (a b : ℕ) : (g.shift a).shift b = g.shift (a + b) := by
  obtain ⟨k, l, r⟩ := g
  simp [DGate.shift, src_shift_shift]
theorem map_gate_shift_zero (l : List DGate) : l.map (DGate.shift 0) = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, gate_shift_zero, ih]
/-- 连两次后移 = 一次后移（偏移相加）。 -/
theorem map_gate_shift_comp (l : List DGate) (a b : ℕ) :
    (l.map (DGate.shift a)).map (DGate.shift b) = l.map (DGate.shift (a + b)) := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, ih, gate_shift_shift]

/-! ## §2 良构谓词 `WF`
`SrcOK n p s`：`p` = 本段**已写入门数**。`var i` 要 `i < n`，`gate j` 要 `j < p`。
`GateListOK n p gs` 沿门表把 `p` 逐门 +1。 -/
/-- 源合法：变量在 `n` 以内、门引用指向本段已写入的门。 -/
def SrcOK (n p : ℕ) : Src → Prop
  | .var i => i < n
  | .gate j => j < p
/-- 单门合法。 -/
def GateOK (n p : ℕ) (g : DGate) : Prop := SrcOK n p g.l ∧ SrcOK n p g.r
/-- 门表合法（位置从 `p` 起）。 -/
def GateListOK (n p : ℕ) : List DGate → Prop
  | [] => True
  | g :: gs => GateOK n p g ∧ GateListOK n (p + 1) gs
/-- 变量上界（与位置无关；`gate` 不受限）：复合求值只需要这一条。 -/
def SrcVarOK (n : ℕ) : Src → Prop
  | .var i => i < n
  | .gate _ => True
def GateVarOK (n : ℕ) (g : DGate) : Prop := SrcVarOK n g.l ∧ SrcVarOK n g.r
def GatesVarOK (n : ℕ) : List DGate → Prop
  | [] => True
  | g :: gs => GateVarOK n g ∧ GatesVarOK n gs
theorem srcVarOK_of_srcOK {n p : ℕ} {s : Src} (h : SrcOK n p s) : SrcVarOK n s := by
  cases s with
  | var i => exact h
  | gate _ => trivial
theorem gateVarOK_of_gateOK {n p : ℕ} {g : DGate} (h : GateOK n p g) : GateVarOK n g :=
  ⟨srcVarOK_of_srcOK h.1, srcVarOK_of_srcOK h.2⟩
theorem gatesVarOK_of_gateListOK (n : ℕ) :
    ∀ (p : ℕ) {gs : List DGate}, GateListOK n p gs → GatesVarOK n gs
  | _, [], _ => trivial
  | p, _ :: gs, h => ⟨gateVarOK_of_gateOK h.1, gatesVarOK_of_gateListOK n (p + 1) h.2⟩
/-- **良构**：每位有输出门（非空），且整个门表在本位内合法。 -/
def WF (F : DagFamily N) : Prop :=
  ∀ i : Fin N, 0 < (F.bits i).size ∧ GateListOK N 0 (F.bits i).gates
theorem srcOK_shift {n p d : ℕ} {s : Src} (h : SrcOK n p s) : SrcOK n (p + d) (s.shift d) := by
  cases s with
  | var i => exact h
  | gate j => exact Nat.add_lt_add_right h d
theorem gateOK_shift {n p d : ℕ} {g : DGate} (h : GateOK n p g) :
    GateOK n (p + d) (g.shift d) :=
  ⟨srcOK_shift h.1, srcOK_shift h.2⟩
theorem gateListOK_shift (n : ℕ) :
    ∀ (d p : ℕ) {gs : List DGate},
      GateListOK n p gs → GateListOK n (p + d) (gs.map (DGate.shift d))
  | _, _, [], _ => trivial
  | d, p, _ :: gs, h => by
      refine ⟨gateOK_shift h.1, ?_⟩
      have hrec := gateListOK_shift n d (p + 1) h.2
      have he : p + 1 + d = p + d + 1 := by omega
      rwa [he] at hrec
/-- 门表拼接的合法位置账。 -/
theorem gateListOK_append {n p : ℕ} :
    ∀ {gs₁ gs₂ : List DGate}, GateListOK n p (gs₁ ++ gs₂) ↔
      GateListOK n p gs₁ ∧ GateListOK n (p + gs₁.length) gs₂
  | [], _ => by simp [GateListOK]
  | _ :: gs₁, gs₂ => by
      have ih := gateListOK_append (n := n) (p := p + 1) (gs₁ := gs₁) (gs₂ := gs₂)
      have he : p + 1 + gs₁.length = p + (gs₁.length + 1) := by omega
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨h2a, h2b⟩ := ih.mp h2
        refine ⟨⟨h1, h2a⟩, ?_⟩
        rwa [he] at h2b
      · rintro ⟨⟨h1, h2a⟩, h2b⟩
        refine ⟨h1, ih.mpr ⟨h2a, ?_⟩⟩
        rwa [he]
/-- 复合单门：变量只读 `n` 以内的。 -/
theorem srcOK_compose {n k p : ℕ} {f : ℕ → ℕ} {s : Src} (hs : SrcOK n p s)
    (hf : ∀ i, i < n → f i < k) : SrcOK n (k + p) (s.compose f k) := by
  cases s with
  | var i => exact Nat.lt_of_lt_of_le (hf i hs) (Nat.le_add_right k p)
  | gate j =>
      have hsp : j < p := hs
      show j + k < k + p
      omega
theorem gateOK_compose {n k p : ℕ} {f : ℕ → ℕ} {g : DGate} (hg : GateOK n p g)
    (hf : ∀ i, i < n → f i < k) : GateOK n (k + p) (g.compose f k) :=
  ⟨srcOK_compose hg.1 hf, srcOK_compose hg.2 hf⟩
/-- 把一段门表整体复合到 `k` 后面。 -/
theorem gateListOK_compose (n k : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i < k) :
    ∀ (p : ℕ) {gs : List DGate}, GateListOK n p gs →
      GateListOK n (k + p) (gs.map (DGate.compose f k))
  | _, [], _ => trivial
  | p, _ :: gs, h => by
      refine ⟨gateOK_compose h.1 hf, ?_⟩
      have hrec := gateListOK_compose n k f hf (p + 1) h.2
      have he : k + (p + 1) = k + p + 1 := by omega
      rwa [he] at hrec

/-! ## §3 `toDagS`：逐位后移后拼接 -/
/-- 把一串 `Dag` 的门表依次拼接：第 `k` 段整体后移前面各段的总门数。 -/
def concatShift : List Dag → List DGate
  | [] => []
  | D :: Ds => D.gates ++ (concatShift Ds).map (DGate.shift D.size)
/-- 复合用的大 `Dag`：每位门表按前面各位规模之和后移后再拼接。 -/
def toDagS (F : DagFamily N) : Dag := ⟨concatShift (List.ofFn F.bits)⟩
theorem concatShift_length (L : List Dag) :
    (concatShift L).length = (L.map Dag.size).sum := by
  induction L with
  | nil => rfl
  | cons D Ds ih =>
      simp only [concatShift, List.length_append, List.length_map, ih, List.map_cons,
        List.sum_cons, Dag.size]
/-- 后移不增门：拼接后的规模 = 各位规模之和。 -/
theorem toDagS_size (F : DagFamily N) : (toDagS F).size = F.size := by
  simp only [toDagS, Dag.size, concatShift_length, List.map_ofFn, List.sum_ofFn,
    DagFamily.size, Function.comp]

/-! ## §4 逐段求值 -/
/-- 逐段独立求值：全成功才 `some`。 -/
def evalBlocks (x : ℕ → Bool) : List Dag → Option (List (List Bool))
  | [] => some []
  | D :: Ds => (evalList x [] D.gates).bind fun v => (evalBlocks x Ds).map (fun vs => v :: vs)
/-- 各段结果按顺序连起来。 -/
def resCat : List (List Bool) → List Bool
  | [] => []
  | v :: vs => v ++ resCat vs
/-- 后移一段门表：语义只是把已有输出接在前面。 -/
theorem evalList_shift_map (x : ℕ → Bool) (gs : List DGate) (pre : List Bool) :
    ∀ mid : List Bool,
      evalList x (pre ++ mid) (gs.map (DGate.shift pre.length)) =
        (evalList x mid gs).map (fun acc => pre ++ acc) := by
  induction gs with
  | nil => intro mid; rfl
  | cons g gs ih =>
      intro mid
      simp only [List.map_cons, evalList, gateEval_shift]
      cases hg : gateEval x mid g with
      | none => rfl
      | some v =>
          simp only [opt_some_bind]
          rw [List.append_assoc, ih (mid ++ [v])]
/-- 变量在 `n` 以内时的源复合。 -/
theorem srcEval_compose_varOK (x xs : ℕ → Bool) (f : ℕ → ℕ) (pre mid : List Bool) (n : ℕ)
    (hf : ∀ i, i < n → pre[f i]? = some (xs i)) :
    ∀ (s : Src), SrcVarOK n s →
      srcEval x (pre ++ mid) (s.compose f pre.length) = srcEval xs mid s
  | .var i, hs => by
      have hlt : f i < pre.length := by
        obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.mp (hf i hs)
        exact h1
      simp only [Src.compose, srcEval]
      rw [List.getElem?_append_left hlt]
      exact hf i hs
  | .gate j, _ => by
      simp only [Src.compose, srcEval]
      rw [List.getElem?_append_right (by omega)]
      rw [Nat.add_sub_cancel]
theorem gateEval_compose_varOK (x xs : ℕ → Bool) (f : ℕ → ℕ) (pre mid : List Bool) (n : ℕ)
    (hf : ∀ i, i < n → pre[f i]? = some (xs i)) :
    ∀ (g : DGate), GateVarOK n g →
      gateEval x (pre ++ mid) (g.compose f pre.length) = gateEval xs mid g
  | ⟨k, l, r⟩, hg => by
      obtain ⟨hl, hr⟩ := hg
      have hl' := srcEval_compose_varOK x xs f pre mid n hf l hl
      have hr' := srcEval_compose_varOK x xs f pre mid n hf r hr
      cases k <;> simp [gateEval, DGate.compose, hl', hr']
/-- 复合一段门表：`pre` 充当 `xs` 的重定向表。 -/
theorem evalList_compose_map (x xs : ℕ → Bool) (f : ℕ → ℕ) (n : ℕ) (pre : List Bool)
    (hf : ∀ i, i < n → pre[f i]? = some (xs i)) :
    ∀ (gs : List DGate), GatesVarOK n gs → ∀ mid : List Bool,
      evalList x (pre ++ mid) (gs.map (DGate.compose f pre.length)) =
        (evalList xs mid gs).map (fun acc => pre ++ acc)
  | [], _, _ => rfl
  | g :: gs, hb, mid => by
      obtain ⟨hb1, hb2⟩ := hb
      have hg := gateEval_compose_varOK x xs f pre mid n hf g hb1
      simp only [List.map_cons, evalList, hg]
      cases hgate : gateEval xs mid g with
      | none => rfl
      | some v =>
          simp only [opt_some_bind]
          rw [List.append_assoc, evalList_compose_map x xs f n pre hf gs hb2 (mid ++ [v])]
/-- 逐段求值反转：给点逐段结果就得到 `evalBlocks`。 -/
theorem evalBlocks_ext (x : ℕ → Bool) :
    ∀ (L : List Dag) (vs : List (List Bool)) (_hlen : vs.length = L.length),
      (∀ (p : ℕ) (hp : p < L.length),
        evalList x [] (L[p]).gates = some (vs[p]'(_hlen.symm ▸ hp))) →
      evalBlocks x L = some vs := by
  intro L
  induction L with
  | nil =>
      intro vs hlen _
      have hv : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hv
      rfl
  | cons D Ds ih =>
      intro vs hlen h
      obtain ⟨v, vs', hv⟩ : ∃ v vs', vs = v :: vs' := by
        cases vs with
        | nil => simp at hlen
        | cons v vs' => exact ⟨v, vs', rfl⟩
      subst hv
      have h0 : evalList x [] D.gates = some v := by
        have := h 0 (by simp)
        simpa using this
      have hlen' : vs'.length = Ds.length := by simpa using hlen
      have h' : ∀ (p : ℕ) (hp : p < Ds.length),
          evalList x [] (Ds[p]).gates = some (vs'[p]'(hlen'.symm ▸ hp)) := by
        intro p hp
        have := h (p + 1) (by simpa using hp)
        simpa using this
      rw [evalBlocks, h0, opt_some_bind, ih vs' hlen' h']
      rfl
/-- 某段失败 ⇒ 整串失败。 -/
theorem evalBlocks_none_of_fails (x : ℕ → Bool) :
    ∀ (L : List Dag) (p : ℕ) (hp : p < L.length),
      evalList x [] (L[p]).gates = none → evalBlocks x L = none
  | [], p, hp, _ => absurd hp (by simp)
  | D :: _, 0, _, h => by
      have hD : evalList x [] D.gates = none := by simpa using h
      simp only [evalBlocks, hD]
      rfl
  | D :: Ds, q + 1, hp, h => by
      have hp' : q < Ds.length := by simpa using hp
      have hq : evalList x [] (Ds[q]).gates = none := by simpa using h
      have ih := evalBlocks_none_of_fails x Ds q hp' hq
      simp only [evalBlocks, ih]
      cases evalList x [] D.gates <;> rfl
/-- **拼接后的整段求值**：逐段结果按序连起来，`none` 也一路传下去。 -/
theorem evalList_concatShift_opt (x : ℕ → Bool) (L : List Dag) :
    ∀ pre : List Bool,
      evalList x pre ((concatShift L).map (DGate.shift pre.length)) =
        (evalBlocks x L).map (fun vs => pre ++ resCat vs) := by
  induction L with
  | nil => intro pre; simp [concatShift, evalBlocks, resCat, evalList, List.append_nil]
  | cons D Ds ih =>
      intro pre
      simp only [concatShift, List.map_append, map_gate_shift_comp]
      rw [evalList_append]
      have hstep : evalList x pre (D.gates.map (DGate.shift pre.length))
          = (evalList x [] D.gates).map (fun acc => pre ++ acc) := by
        have := evalList_shift_map x D.gates pre []
        simpa using this
      rw [hstep]
      simp only [evalBlocks]
      cases hD : evalList x [] D.gates with
      | none => rfl
      | some v =>
          have hDlen : v.length = D.size := by
            have := evalList_length x D.gates [] v hD
            simpa [Dag.size] using this
          have hlen : (pre ++ v).length = D.size + pre.length := by
            simp [hDlen]; omega
          simp only [Option.map_some, opt_some_bind]
          rw [← hlen, ih (pre ++ v)]
          simp only [Option.map_map, Function.comp_def, resCat, List.append_assoc]
/-- `pre = []` 的特例（`shift 0` 不动门表）。 -/
theorem evalList_concatShift_nil (x : ℕ → Bool) (L : List Dag) :
    evalList x [] (concatShift L) = (evalBlocks x L).map resCat := by
  have := evalList_concatShift_opt x L []
  simpa [map_gate_shift_zero, Function.comp, List.nil_append] using this

/-! ## §5 `offsetS` / `outIdxS`：下标账 -/
/-- 第 `i` 位门表在 `toDagS` 里的起始门下标（前面各位规模之和）。 -/
def offsetS (F : DagFamily N) (i : Fin N) : ℕ :=
  (((List.ofFn F.bits).take i.val).map Dag.size).sum
/-- 第 `i` 位的输出门下标（本位最后一个门）。 -/
def outIdxS (F : DagFamily N) (i : Fin N) : ℕ :=
  offsetS F i + ((F.bits i).size - 1)
/-- 取前 `k` 项之和 + 第 `k` 项 ≤ 总和。 -/
theorem list_sum_take_add_le (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    (l.take k).sum + l[k]'hk ≤ l.sum := by
  have hd : l.take k ++ l[k]'hk :: l.drop (k + 1) = l := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  conv_rhs => rw [← hd]
  rw [List.sum_append, List.sum_cons]
  omega
/-- 前缀和 + 本位规模 ≤ 总规模。 -/
theorem offsetS_add_size_le (F : DagFamily N) (i : Fin N) :
    offsetS F i + (F.bits i).size ≤ F.size := by
  have hL : offsetS F i = (((List.ofFn F.bits).map Dag.size).take i.val).sum := by
    simp [offsetS, List.map_take]
  have hlen : i.val < ((List.ofFn F.bits).map Dag.size).length := by simp
  have hget : ((List.ofFn F.bits).map Dag.size)[i.val]'hlen = (F.bits i).size := by
    simp [List.getElem_ofFn]
  calc offsetS F i + (F.bits i).size
      = (((List.ofFn F.bits).map Dag.size).take i.val).sum
          + ((List.ofFn F.bits).map Dag.size)[i.val]'hlen := by rw [hL, hget]
    _ ≤ ((List.ofFn F.bits).map Dag.size).sum := list_sum_take_add_le _ _ hlen
    _ = F.size := by
        rw [List.map_ofFn, List.sum_ofFn]
        simp [DagFamily.size, Dag.size, Function.comp]
/-- 输出门下标落在总规模内（本位非空时）。 -/
theorem outIdxS_lt (F : DagFamily N) (i : Fin N) (hpos : 0 < (F.bits i).size) :
    outIdxS F i < F.size := by
  have h := offsetS_add_size_le F i
  simp only [outIdxS]
  omega
/-- `resCat` 里「第 `p` 段第 `k` 个」的定位。 -/
theorem resCat_getElem?_of_get : ∀ (vs : List (List Bool)) (p : ℕ) (hp : p < vs.length)
    (v : List Bool) (hv : vs[p]? = some v) (k : ℕ) (hk : k < v.length),
    (resCat vs)[(((vs.take p).map List.length).sum) + k]? = some (v[k]'hk) := by
  intro vs
  induction vs with
  | nil => intro p hp; exact absurd hp (by simp)
  | cons w ws ih =>
      intro p hp v hv k hk
      cases p with
      | zero =>
          have hv' : v = w := by simpa using hv.symm
          subst hv'
          simp only [resCat, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
          rw [List.getElem?_append_left hk]
          exact List.getElem?_eq_getElem hk
      | succ q =>
          have hp' : q < ws.length := by simpa using hp
          have hv' : ws[q]? = some v := by simpa using hv
          have hlen : (((w :: ws).take (q + 1)).map List.length).sum
              = w.length + ((ws.take q).map List.length).sum := by
            rw [List.take_succ_cons, List.map_cons, List.sum_cons]
          rw [hlen, resCat, Nat.add_assoc]
          rw [List.getElem?_append_right (by omega)]
          rw [Nat.add_sub_cancel_left]
          exact ih q hp' v hv' k hk
/-- 前缀和：`v` 各位长度与 `F` 各位规模一致时，`take` 之和就是 `offsetS`。 -/
theorem take_map_length_eq_offsetS (F : DagFamily N) (v : Fin N → List Bool)
    (hlen : ∀ i, (v i).length = (F.bits i).size) (i : Fin N) :
    (((List.ofFn v).take i.val).map List.length).sum = offsetS F i := by
  have hEq : (List.ofFn v).map List.length = (List.ofFn F.bits).map Dag.size := by
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => hlen j)
  rw [offsetS, List.map_take, List.map_take, hEq]
/-- **下标要点**：`resCat` 在第 `outIdxS` 处就是第 `i` 位的输出值。 -/
theorem resCat_outIdxS (F : DagFamily N) (v : Fin N → List Bool) (y : Fin N → Bool)
    (hlen : ∀ i, (v i).length = (F.bits i).size)
    (hlast : ∀ i, (v i).getLast? = some (y i))
    (i : Fin N) (hpos : 0 < (v i).length) :
    (resCat (List.ofFn v))[outIdxS F i]? = some (y i) := by
  have hgetv : (List.ofFn v)[i.val]? = some (v i) := by
    rw [List.getElem?_eq_getElem (by simp : i.val < (List.ofFn v).length)]
    congr 1
    simp [List.getElem_ofFn]
  have hk : (v i).length - 1 < (v i).length := by omega
  have hmain := resCat_getElem?_of_get (List.ofFn v) i.val (by simp) (v i) hgetv
    ((v i).length - 1) hk
  rw [take_map_length_eq_offsetS F v hlen i] at hmain
  have hlast' : (v i)[(v i).length - 1]'hk = y i := by
    have h1 : (v i)[(v i).length - 1]? = some (y i) := by
      rw [← List.getLast?_eq_getElem?]
      exact hlast i
    have h2 : (v i)[(v i).length - 1]? = some ((v i)[(v i).length - 1]'hk) :=
      List.getElem?_eq_getElem hk
    rw [h2] at h1
    exact Option.some.inj h1
  simp only [outIdxS]
  rw [← hlen i, hmain, hlast']

/-! ## §6 `compS`：复合（逐位后移版） -/
/-- 复合里外层的重定向表：`var i ↦ F₁` 第 `i` 位的输出门。 -/
def compSrcS (F : DagFamily N) : ℕ → ℕ :=
  fun i => if h : i < N then outIdxS F ⟨i, h⟩ else 0
/-- **复合**：`F₁` 的门表（逐位后移）拼成大 `Dag` 作前缀，外层逐位接上。 -/
def compS (F₂ F₁ : DagFamily N) : DagFamily N where
  bits j := Dag.compose (toDagS F₁) (compSrcS F₁) (F₂.bits j)
theorem compS_bits (F₂ F₁ : DagFamily N) (j : Fin N) :
    (compS F₂ F₁).bits j = Dag.compose (toDagS F₁) (compSrcS F₁) (F₂.bits j) := rfl
/-- 重定向表落在前缀里（外层变量都在 `N` 以内时）。 -/
theorem compSrcS_lt (F : DagFamily N) (h : WF F) :
    ∀ i, i < N → compSrcS F i < F.size := by
  intro i hi
  have hcs : compSrcS F i = outIdxS F ⟨i, hi⟩ := by simp [compSrcS, hi]
  rw [hcs]
  exact outIdxS_lt F ⟨i, hi⟩ (h ⟨i, hi⟩).1
/-- **复合的规模（精确等式）**：`N * F₁.size + F₂.size`。 -/
theorem size_compS_eq (F₂ F₁ : DagFamily N) :
    (compS F₂ F₁).size = N * F₁.size + F₂.size := by
  have hterm : ∀ j : Fin N, ((compS F₂ F₁).bits j).size = F₁.size + (F₂.bits j).size := by
    intro j
    simp only [compS]
    rw [Dag.size_compose, toDagS_size]
  calc (compS F₂ F₁).size = ∑ j : Fin N, (F₁.size + (F₂.bits j).size) := by
        simp only [DagFamily.size, hterm]
    _ = (∑ _j : Fin N, F₁.size) + ∑ j : Fin N, (F₂.bits j).size := Finset.sum_add_distrib
    _ = N * F₁.size + F₂.size := by
        rw [sum_const_fin]
        simp [DagFamily.size]

/-! ## §7 `WF` 的传递 -/
theorem size_pos_of_WF {F : DagFamily N} (h : WF F) (hN : 0 < N) : 0 < F.size := by
  have hbit := (h ⟨0, hN⟩).1
  have hle : (F.bits ⟨0, hN⟩).size ≤ F.size := by
    rw [DagFamily.size]
    exact Finset.single_le_sum (f := fun i : Fin N => (F.bits i).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega
/-- `concatShift` 的门表整体合法（每位的门只引用本位内已写入的门）。 -/
theorem gateListOK_concatShift (n : ℕ) :
    ∀ (L : List Dag),
      (∀ (p : ℕ) (hp : p < L.length), GateListOK n 0 (L[p]).gates) →
      GateListOK n 0 (concatShift L)
  | [], _ => trivial
  | D :: Ds, h => by
      have hD : GateListOK n 0 D.gates := by
        have := h 0 (by simp)
        simpa using this
      have hDs : GateListOK n 0 (concatShift Ds) := by
        refine gateListOK_concatShift n Ds ?_
        intro p hp
        have := h (p + 1) (by simpa using hp)
        simpa using this
      simp only [concatShift]
      rw [gateListOK_append]
      refine ⟨hD, ?_⟩
      have hshift := gateListOK_shift n D.size 0 hDs
      simpa [Dag.size] using hshift
theorem gateListOK_toDagS (F : DagFamily N) (h : WF F) : GateListOK N 0 (toDagS F).gates := by
  rw [toDagS]
  refine gateListOK_concatShift N (List.ofFn F.bits) ?_
  intro p hp
  have hpN : p < N := by simpa using hp
  rw [List.getElem_ofFn (f := F.bits) (by simpa using hp)]
  exact (h ⟨p, hpN⟩).2
/-- 把 `D₂` 的门表复合到 `D₁` 后面：整体合法。 -/
theorem gateListOK_composeDag (n : ℕ) (f : ℕ → ℕ) {D₁ D₂ : Dag}
    (h₁ : GateListOK n 0 D₁.gates) (h₂ : GateListOK n 0 D₂.gates)
    (hf : ∀ i, i < n → f i < D₁.size) :
    GateListOK n 0 (Dag.compose D₁ f D₂).gates := by
  rw [Dag.compose, gateListOK_append]
  refine ⟨h₁, ?_⟩
  have hrec := gateListOK_compose n D₁.size f hf 0 h₂
  have he : 0 + D₁.gates.length = D₁.size + 0 := by simp [Dag.size]
  rwa [he]
/-- **`WF` 传递**：两边良构 ⇒ 复合良构。 -/
theorem comp_WF (F₂ F₁ : DagFamily N) (h₂ : WF F₂) (h₁ : WF F₁) :
    WF (compS F₂ F₁) := by
  intro j
  have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hsize₁ : 0 < F₁.size := size_pos_of_WF h₁ hNpos
  constructor
  · rw [compS_bits, Dag.size_compose, toDagS_size]
    omega
  · rw [compS_bits]
    exact gateListOK_composeDag N (compSrcS F₁) (gateListOK_toDagS F₁ h₁) (h₂ j).2
      (fun i hi => by rw [toDagS_size]; exact compSrcS_lt F₁ h₁ i hi)

/-! ## §8 完整语义 -/
/-- `D.eval x = none` 说明门表求值失败（本位非空）。 -/
theorem eval_none_imp_evalList_none (D : Dag) (x : ℕ → Bool) (hne : 0 < D.size)
    (h : D.eval x = none) : evalList x [] D.gates = none := by
  cases he : evalList x [] D.gates with
  | none => rfl
  | some acc =>
      exfalso
      have hlen : acc.length = D.size := by
        have := evalList_length x D.gates [] acc he
        simpa [Dag.size] using this
      have hacc : acc ≠ [] := by
        intro e; rw [e] at hlen; simp at hlen; omega
      obtain ⟨a, as, rfl⟩ : ∃ a as, acc = a :: as := by
        cases acc with
        | nil => exact absurd rfl hacc
        | cons a as => exact ⟨a, as, rfl⟩
      rw [Dag.eval, Dag.evalAux, he] at h
      simp at h
/-- 整层求值为 `none` ⇒ 有某一位失败。 -/
theorem exists_fail_of_eval_none (F : DagFamily N) (x : Fin N → Bool)
    (h : F.eval x = none) : ∃ i, F.evalBit x i = none := by
  by_contra hc
  simp only [not_exists] at hc
  have hall : ∀ i, F.evalBit x i = some ((F.evalBit x i).getD false) := by
    intro i
    cases hb : F.evalBit x i with
    | none => exact absurd hb (hc i)
    | some a => rfl
  rw [DagFamily.eval_some_of_all_bits F x _ hall] at h
  exact absurd h (by simp)
/-- **复合（`Dag` 层）的完整语义**：给定前缀求值结果与重定向表，复合就是函数复合。 -/
theorem eval_compose_eq (D₁ D₂ : Dag) (f : ℕ → ℕ) (n : ℕ) (x xs : ℕ → Bool)
    (v₁s : List Bool) (hV : evalList x [] D₁.gates = some v₁s)
    (hf : ∀ i, i < n → v₁s[f i]? = some (xs i))
    (hb : GatesVarOK n D₂.gates) (hne : 0 < D₂.size) :
    (Dag.compose D₁ f D₂).eval x = D₂.eval xs := by
  have hVlen : v₁s.length = D₁.size := by
    have := evalList_length x D₁.gates [] v₁s hV
    simpa [Dag.size] using this
  have hmap : evalList x v₁s (D₂.gates.map (DGate.compose f v₁s.length)) =
      (evalList xs [] D₂.gates).map (fun acc => v₁s ++ acc) := by
    have := evalList_compose_map x xs f n v₁s hf D₂.gates hb []
    simpa using this
  rw [hVlen] at hmap
  simp only [Dag.compose, Dag.eval, Dag.evalAux]
  rw [evalList_append, hV, opt_some_bind, hmap]
  cases h₂ : evalList xs [] D₂.gates with
  | none => rfl
  | some acc =>
      simp only [Option.map_some, opt_some_bind]
      have hlen : acc.length = D₂.size := by
        have := evalList_length xs D₂.gates [] acc h₂
        simpa [Dag.size] using this
      have hacc : acc ≠ [] := by
        intro e; rw [e] at hlen; simp at hlen; omega
      rw [List.getLast?_append_of_ne_nil v₁s hacc]
/-- **`compS` 的完整语义（无条件完整版，只带良构前提）**。 -/
theorem eval_compS (F₂ F₁ : DagFamily N) (h₂ : WF F₂) (h₁ : WF F₁) (x : Fin N → Bool) :
    (compS F₂ F₁).eval x = (F₁.eval x).bind (fun y => F₂.eval y) := by
  cases h₁e : F₁.eval x with
  | none =>
      show (compS F₂ F₁).eval x = none
      obtain ⟨i, hi⟩ := exists_fail_of_eval_none F₁ x h₁e
      have hfail : evalList (Dag.extend x) [] (F₁.bits i).gates = none :=
        eval_none_imp_evalList_none (F₁.bits i) (Dag.extend x) (h₁ i).1 hi
      have hblocks : evalBlocks (Dag.extend x) (List.ofFn F₁.bits) = none := by
        refine evalBlocks_none_of_fails (Dag.extend x) (List.ofFn F₁.bits) i.val
          (by simpa using i.isLt) ?_
        rw [List.getElem_ofFn (f := F₁.bits) (by simpa using i.isLt)]
        exact hfail
      have hVnone : evalList (Dag.extend x) [] (toDagS F₁).gates = none := by
        rw [toDagS, evalList_concatShift_nil, hblocks]
        rfl
      refine DagFamily.eval_none_of_bit_none (compS F₂ F₁) x i ?_
      rw [DagFamily.evalBit_def, compS_bits]
      simp only [Dag.evalFin, Dag.compose, Dag.eval, Dag.evalAux, evalList_append, hVnone]
      rfl
  | some y =>
      show (compS F₂ F₁).eval x = F₂.eval y
      set v : Fin N → List Bool := fun i => (evalList (Dag.extend x) [] (F₁.bits i).gates).getD []
        with hv
      have hbit' : ∀ i : Fin N, evalList (Dag.extend x) [] (F₁.bits i).gates = some (v i) := by
        intro i
        have hy : (F₁.bits i).eval (Dag.extend x) = some (y i) :=
          (DagFamily.eval_eq_some_iff F₁ x y).mp h₁e i
        obtain ⟨vs, hvs, -⟩ := (Dag.eval_iff (F₁.bits i) (Dag.extend x) (y i)).mp hy
        simp only [hv]
        rw [hvs]
        simp
      have hvlen : ∀ i : Fin N, (v i).length = (F₁.bits i).size := by
        intro i
        have := evalList_length (Dag.extend x) (F₁.bits i).gates [] (v i) (hbit' i)
        simpa [Dag.size] using this
      have hvlast : ∀ i : Fin N, (v i).getLast? = some (y i) := by
        intro i
        have hy : (F₁.bits i).eval (Dag.extend x) = some (y i) :=
          (DagFamily.eval_eq_some_iff F₁ x y).mp h₁e i
        obtain ⟨vs, hvs, hlast⟩ := (Dag.eval_iff (F₁.bits i) (Dag.extend x) (y i)).mp hy
        have hveq : v i = vs := by
          have hh := hbit' i
          rw [hvs] at hh
          exact (Option.some.inj hh).symm
        rw [hveq]
        exact hlast
      have hblocks : evalBlocks (Dag.extend x) (List.ofFn F₁.bits) = some (List.ofFn v) := by
        refine evalBlocks_ext (Dag.extend x) (List.ofFn F₁.bits) (List.ofFn v) ?_ ?_
        · simp
        · intro p hp
          rw [List.getElem_ofFn (f := F₁.bits) (by simpa using hp)]
          rw [List.getElem_ofFn (f := v) (by simpa using hp)]
          exact hbit' ⟨p, by simpa using hp⟩
      have hV : evalList (Dag.extend x) [] (toDagS F₁).gates = some (resCat (List.ofFn v)) := by
        rw [toDagS, evalList_concatShift_nil, hblocks]
        rfl
      have hir : ∀ i, i < N → (resCat (List.ofFn v))[compSrcS F₁ i]? = some (Dag.extend y i) := by
        intro i hi
        have hcs : compSrcS F₁ i = outIdxS F₁ ⟨i, hi⟩ := by simp [compSrcS, hi]
        rw [hcs]
        have hpos : 0 < (v ⟨i, hi⟩).length := by
          rw [hvlen ⟨i, hi⟩]
          exact (h₁ ⟨i, hi⟩).1
        rw [resCat_outIdxS F₁ v y hvlen hvlast ⟨i, hi⟩ hpos]
        congr 1
        simp [Dag.extend, hi]
      cases h₂e : F₂.eval y with
      | none =>
          obtain ⟨j, hj⟩ := exists_fail_of_eval_none F₂ y h₂e
          refine DagFamily.eval_none_of_bit_none (compS F₂ F₁) x j ?_
          rw [DagFamily.evalBit_def, compS_bits, Dag.evalFin]
          rw [eval_compose_eq (toDagS F₁) (F₂.bits j) (compSrcS F₁) N (Dag.extend x)
            (Dag.extend y) (resCat (List.ofFn v)) hV hir
            (gatesVarOK_of_gateListOK N 0 (h₂ j).2) (h₂ j).1]
          exact hj
      | some z =>
          refine (DagFamily.eval_eq_some_iff (compS F₂ F₁) x z).mpr ?_
          intro j
          rw [DagFamily.evalBit_def, compS_bits, Dag.evalFin]
          rw [eval_compose_eq (toDagS F₁) (F₂.bits j) (compSrcS F₁) N (Dag.extend x)
            (Dag.extend y) (resCat (List.ofFn v)) hV hir
            (gatesVarOK_of_gateListOK N 0 (h₂ j).2) (h₂ j).1]
          exact (DagFamily.eval_eq_some_iff F₂ y z).mp h₂e j

/-! ## §9 恒等层与迭代 -/
/-- 恒等层：第 `i` 位读第 `i` 位输入（真恒等）。 -/
def idFam2 (N : ℕ) : DagFamily N where
  bits i := Dag.var i.val
theorem eval_idFam2 (x : Fin N → Bool) : (idFam2 N).eval x = some x := by
  refine DagFamily.eval_some_of_all_bits (idFam2 N) x x ?_
  intro i
  rw [DagFamily.evalBit_def]
  show (Dag.var i.val).eval (Dag.extend x) = some (x i)
  rw [Dag.eval_var]
  congr 1
  simp [Dag.extend, i.isLt]
theorem WF_idFam2 (N : ℕ) : WF (idFam2 N) := by
  intro i
  refine ⟨?_, ?_⟩
  · show 0 < (Dag.var i.val).size
    rw [Dag.size_var]
    exact Nat.one_pos
  · show GateListOK N 0 (Dag.var i.val).gates
    refine ⟨⟨i.isLt, i.isLt⟩, trivial⟩
/-- `F` 的 `n` 次复合（`0` 层是恒等层）。 -/
def iterateS (F : DagFamily N) : ℕ → DagFamily N
  | 0 => idFam2 N
  | n + 1 => compS (iterateS F n) F
theorem WF_iterateS (F : DagFamily N) (hF : WF F) : ∀ n, WF (iterateS F n)
  | 0 => WF_idFam2 N
  | n + 1 => comp_WF (iterateS F n) F (WF_iterateS F hF n) hF
/-- `n` 次 Kleisli 迭代求值。 -/
def evalPow (F : DagFamily N) : ℕ → (Fin N → Bool) → Option (Fin N → Bool)
  | 0 => fun x => some x
  | n + 1 => fun x => (F.eval x).bind (evalPow F n)
/-- **迭代语义**：`n` 层复合 = `n` 次迭代求值。 -/
theorem eval_iterateS (F : DagFamily N) (hF : WF F) :
    ∀ (n : ℕ) (x : Fin N → Bool), (iterateS F n).eval x = evalPow F n x
  | 0, x => eval_idFam2 x
  | n + 1, x => by
      show (compS (iterateS F n) F).eval x = (F.eval x).bind (evalPow F n)
      rw [eval_compS (iterateS F n) F (WF_iterateS F hF n) hF]
      simp only [eval_iterateS F hF n]

/-! ## §10 回归测试：旧 bug 反例在 `compS` 上不再复现 -/
/-- 旧反例的 `F₁`（第 1 位含内部 `.gate 0`）。 -/
def testF₁ : DagFamily 2 :=
  ⟨fun i => if i.val = 0 then Dag.const false else Dag.not (Dag.var 0)⟩
/-- 旧反例的输入。 -/
def testX : Fin 2 → Bool := fun _ => true
/-- **回归测试**：新 `compS` 在第 1 位算出 `false`（修好了）。 -/
theorem compS_counterexample_fixed :
    ((compS (idFam2 2) testF₁).eval testX).map (fun z : Fin 2 → Bool => z ⟨1, by omega⟩)
      = some false := by
  decide
/-- 回归测试不是空转：该 `F₁` 确实良构。 -/
theorem testF₁_WF : WF testF₁ := by
  intro i
  constructor
  · fin_cases i <;> simp [testF₁, Dag.size, Dag.not, Dag.push, Dag.var, Dag.const]
  · fin_cases i <;>
      simp [testF₁, GateListOK, GateOK, SrcOK, Dag.not, Dag.push, Dag.var, Dag.const, Dag.size]
/-- 同一 `F₁` 良构 ⇒ 语义定理也给出第 1 位 = `false`（不靠 `decide`）。 -/
theorem compS_counterexample_fixed_semantic :
    (compS (idFam2 2) testF₁).eval testX = some (fun _ => false) := by
  rw [eval_compS (idFam2 2) testF₁ (WF_idFam2 2) testF₁_WF]
  have h₁ : testF₁.eval testX = some (fun _ : Fin 2 => false) := by decide
  rw [h₁]
  exact eval_idFam2 _
end PvsNP.DagLayer2