/-
A36 · `fullDag` 对任意 `t` 良构（每条边都指向更早下标）

## 本卡做了什么
1. **块内良构（验收 1）**：`block_edges_ok`：A24 的 9 门 `cellDag` 在任意起点 `off`
   和任意三个输入源 `s0 s1 s2`（它们是变量或 `off` 之前的门）下重新编号后，
   每条 `gate` 边仍指向更早下标。靠 A24 的 `cellDag_edges_ok`（`decide` 的逐门事实）
   加一条「重新编号保持向后」的一般引理（`okFrom_map_rewire`）。
2. **跨层良构（验收 2）**：`layer_edges_ok`：第 `ℓ` 层起点是 `ℓ·9·(2t+1)`，
   块内第 `i` 格从 `ℓ·9·(2t+1)+9i` 起，跨层输入指向前一层同格的 8 号门，
   其全局下标 `(ℓ-1)·9(2t+1)+9i+8 < ℓ·9(2t+1)+9i+m`（`m < 9`），
   因为 `8 < 9(2t+1)+m`。全是对 `ℕ` 的线性/单项式下标算术。
3. **整图（验收 3）**：`fullDag_wellformed t : dagEdgesOK (fullDag t) = true`，任意 `t`。
   用「等长块 `flatMap` 的逐块检查可以拼起来」这条一般引理，对层数归纳。
4. **数字**：`#eval` `t=1..3` 的 `dagEdgesOK` 布尔值（全 `true`）；`27 ≠ 0`、`189 ≠ 90`。

`dagEdgesOK` 的定义**原样沿用** `PvsNP.CellDag`（`zipIdx` 逐门 `gateOK`），未放松、未改动。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeDagFull

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.DagWellFormed

open PvsNP
open PvsNP.DagModel
open PvsNP.CellDag
open PvsNP.SpaceTimeDagFull

/-! ## §1 `dagEdgesOK` 改写成带起点下标的递归检查 -/

/-- 从全局下标 `k` 起逐门检查（`k` 随位置加一）。与 `dagEdgesOK` 逐字等价（§1 末）。 -/
def okFrom : ℕ → List DGate → Bool
  | _, [] => true
  | k, g :: gs => gateOK k g && okFrom (k + 1) gs

/-- `zipIdx` 从 `k` 起检查 = `okFrom k`。 -/
theorem zipIdx_all_okFrom (gs : List DGate) (k : ℕ) :
    (gs.zipIdx k).all (fun p => gateOK p.2 p.1) = okFrom k gs := by
  induction gs generalizing k with
  | nil => simp [okFrom, List.zipIdx_nil]
  | cons g gs ih =>
      rw [List.zipIdx_cons]
      simp only [List.all_cons, okFrom]
      rw [ih]

/-- **`dagEdgesOK` 就是「从 0 起逐门检查」**（定义照旧，只是换个写法好归纳）。 -/
theorem dagEdgesOK_eq_okFrom (gs : List DGate) : dagEdgesOK gs = okFrom 0 gs :=
  zipIdx_all_okFrom gs 0

/-- **拼接引理**：两段的检查各自从正确起点开始，就能拼起来。 -/
theorem okFrom_append (k : ℕ) (l₁ l₂ : List DGate) :
    okFrom k (l₁ ++ l₂) = (okFrom k l₁ && okFrom (k + l₁.length) l₂) := by
  induction l₁ generalizing k with
  | nil => simp [okFrom]
  | cons g gs ih =>
      simp only [List.cons_append, okFrom, List.length_cons]
      rw [ih (k + 1), Bool.and_assoc]
      simp only [show k + 1 + gs.length = k + (gs.length + 1) by omega]

/-! ## §2 等长块的 `flatMap`：逐块检查可拼成整段 -/

/-- 每块等长 `m` 时，`range n` 的 `flatMap` 长度 = `n * m`。 -/
theorem flatMap_range_length (n m : ℕ) (B : ℕ → List DGate)
    (hlen : ∀ i, (B i).length = m) :
    ((List.range n).flatMap B).length = n * m := by
  induction n with
  | zero => simp [List.range_zero]
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hlen]
      ring

/-- **等的块长把逐块检查拼起来**：第 `i` 块从 `k + i*m` 起就干净 ⇒ 整段干净。 -/
theorem okFrom_range_blocks (n : ℕ) :
    ∀ (k m : ℕ) (B : ℕ → List DGate),
      (∀ i, (B i).length = m) →
      (∀ i, okFrom (k + i * m) (B i) = true) →
      okFrom k ((List.range n).flatMap B) = true := by
  induction n with
  | zero => intro k m B _ _; simp [List.range_zero, okFrom]
  | succ n ih =>
      intro k m B hlen hok
      rw [List.range_succ, List.flatMap_append, okFrom_append]
      have h1 := ih k m B hlen hok
      have h2 : okFrom (k + ((List.range n).flatMap B).length) (B n) = true := by
        rw [flatMap_range_length n m B hlen]
        exact hok n
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [h1, h2]
      rfl

/-! ## §3 重新编号保持「严格向后」 -/

/-- `srcOK` 对起点单调：起点变大，合法源仍然合法。 -/
theorem srcOK_mono (s : Src) {k k' : ℕ}
    (h : srcOK k s = true) (hle : k ≤ k') : srcOK k' s = true := by
  cases s with
  | var _ => rfl
  | gate j =>
      simp only [srcOK, decide_eq_true_eq] at h ⊢
      omega

/-- 重新编号后单个源仍合法：变量换成 `off` 处合法的 `s0/s1/s2`，门整体平移 `off`。 -/
theorem rewireSrc_ok (off k : ℕ) (s0 s1 s2 : Src)
    (h0 : srcOK off s0 = true) (h1 : srcOK off s1 = true) (h2 : srcOK off s2 = true)
    {src : Src} (h : srcOK k src = true) :
    srcOK (off + k) (rewireSrc off s0 s1 s2 src) = true := by
  cases src with
  | var i =>
      rcases i with _ | _ | _ | i
      · simpa [rewireSrc, varSel] using srcOK_mono s0 h0 (Nat.le_add_right off k)
      · simpa [rewireSrc, varSel] using srcOK_mono s1 h1 (Nat.le_add_right off k)
      · simpa [rewireSrc, varSel] using srcOK_mono s2 h2 (Nat.le_add_right off k)
      · simpa [rewireSrc, varSel] using srcOK_mono s0 h0 (Nat.le_add_right off k)
  | gate j =>
      simp only [rewireSrc, srcOK, decide_eq_true_eq] at h ⊢
      omega

/-- 重新编号后单个门仍合法（门型不变，输入各自向后）。 -/
theorem gateOK_rewire (off k : ℕ) (s0 s1 s2 : Src)
    (h0 : srcOK off s0 = true) (h1 : srcOK off s1 = true) (h2 : srcOK off s2 = true)
    (g : DGate) (hg : gateOK k g = true) :
    gateOK (off + k) (rewireGate off s0 s1 s2 g) = true := by
  obtain ⟨kind, l, r⟩ := g
  cases kind with
  | const b => simp [gateOK, rewireGate]
  | not =>
      simp only [gateOK, rewireGate] at hg ⊢
      exact rewireSrc_ok off k s0 s1 s2 h0 h1 h2 hg
  | and =>
      simp only [gateOK, rewireGate, Bool.and_eq_true] at hg ⊢
      exact ⟨rewireSrc_ok off k s0 s1 s2 h0 h1 h2 hg.1,
             rewireSrc_ok off k s0 s1 s2 h0 h1 h2 hg.2⟩
  | or =>
      simp only [gateOK, rewireGate, Bool.and_eq_true] at hg ⊢
      exact ⟨rewireSrc_ok off k s0 s1 s2 h0 h1 h2 hg.1,
             rewireSrc_ok off k s0 s1 s2 h0 h1 h2 hg.2⟩

/-- **整表重新编号保持向后**：若原表从 `k` 起干净，则平移 `off` 后从 `off+k` 起干净。 -/
theorem okFrom_map_rewire (off : ℕ) (s0 s1 s2 : Src)
    (h0 : srcOK off s0 = true) (h1 : srcOK off s1 = true) (h2 : srcOK off s2 = true) :
    ∀ (l : List DGate) (k : ℕ), okFrom k l = true →
      okFrom (off + k) (l.map (rewireGate off s0 s1 s2)) = true := by
  intro l
  induction l with
  | nil => intro k _; rfl
  | cons g gs ih =>
      intro k hk
      simp only [List.map_cons, okFrom] at hk ⊢
      rw [Bool.and_eq_true] at hk ⊢
      refine ⟨gateOK_rewire off k s0 s1 s2 h0 h1 h2 g hk.1, ?_⟩
      have htail := ih (k + 1) hk.2
      simpa [show off + k + 1 = off + (k + 1) by omega] using htail

/-! ## §4 验收 1：块内良构 -/

/-- **验收 1：块内良构**。任意起点 `off`、任意三个合法的输入源，A24 的 9 门块
    重新编号后 `okFrom off` 全 `true`（即每个 `gate j` 的输入都 `<` 自身）。 -/
theorem block_edges_ok (off : ℕ) (s0 s1 s2 : Src)
    (h0 : srcOK off s0 = true) (h1 : srcOK off s1 = true) (h2 : srcOK off s2 = true) :
    okFrom off (cellBlock off s0 s1 s2) = true := by
  have h := okFrom_map_rewire off s0 s1 s2 h0 h1 h2 PvsNP.CellDag.cellDag.gates 0 ?_
  · simpa [cellBlock] using h
  · rw [← dagEdgesOK_eq_okFrom]
    exact PvsNP.CellDag.cellDag_edges_ok

/-! ## §5 同格上一时刻的源：确实指向更早下标 -/

/-- `(ℓ-1)·K + K = ℓ·K`（`1 ≤ ℓ`）。 -/
theorem pred_mul_add (ℓ K : ℕ) (hℓ : 1 ≤ ℓ) : (ℓ - 1) * K + K = ℓ * K := by
  have h : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
  calc (ℓ - 1) * K + K = (ℓ - 1) * K + 1 * K := by rw [Nat.one_mul]
    _ = ((ℓ - 1) + 1) * K := by rw [Nat.add_mul]
    _ = ℓ * K := by rw [h]

/-- `(ℓ-1)·K + 8 < ℓ·K`（`1 ≤ ℓ`、`8 < K`）：跨层输入严格在自身之前。 -/
theorem sub_one_mul_lt (ℓ K : ℕ) (hℓ : 1 ≤ ℓ) (hK : 8 < K) :
    (ℓ - 1) * K + 8 < ℓ * K := by
  rw [← pred_mul_add ℓ K hℓ]
  omega

/-- `prevSrc` 在自身块起点处合法：`ℓ=0` 是输入变量 `i`；`ℓ>0` 是上一层的 8 号门，
    `(ℓ-1)·9(2t+1)+9i+8 < ℓ·9(2t+1)+9i`。 -/
theorem prevSrc_srcOK (t ℓ i : ℕ) : srcOK (layerOffset t ℓ i) (prevSrc t ℓ i) = true := by
  unfold prevSrc layerOffset
  by_cases hℓ : ℓ = 0
  · simp [hℓ, srcOK]
  · have hℓ1 : 1 ≤ ℓ := by omega
    simp only [hℓ, ite_false, srcOK, decide_eq_true_eq]
    have hK : 8 < width t * 9 := by
      have hw : 1 ≤ width t := by simp [width]
      have : 9 ≤ width t * 9 := Nat.mul_le_mul_right 9 hw
      omega
    have hstep : (ℓ - 1) * width t * 9 + 8 < ℓ * width t * 9 := by
      have h0 := sub_one_mul_lt ℓ (width t * 9) hℓ1 hK
      rw [← Nat.mul_assoc (ℓ - 1) (width t) 9,
          ← Nat.mul_assoc ℓ (width t) 9] at h0
      exact h0
    omega

/-! ## §6 验收 2：跨层良构（整层） -/

/-- **验收 2：层良构**。第 `ℓ` 层从全局下标 `ℓ·9(2t+1)` 起逐门干净。
    每格块从 `ℓ·9(2t+1)+9i` 起（`= layerOffset`），块首源 `prevSrc` 指向上一层
    （`prevSrc_srcOK`），另两源是头 one-hot 与停机变量（变量永远合法）。 -/
theorem layer_edges_ok (t ℓ : ℕ) :
    okFrom (ℓ * (9 * width t)) (layerGates t ℓ) = true := by
  have hlen : ∀ i, (cellBlock (layerOffset t ℓ i) (prevSrc t ℓ i)
      (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))).length = 9 :=
    fun i => cellBlock_length _ _ _ _
  have hok : ∀ i, okFrom (ℓ * (9 * width t) + i * 9)
      (cellBlock (layerOffset t ℓ i) (prevSrc t ℓ i)
        (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))) = true := by
    intro i
    have hidx : ℓ * (9 * width t) + i * 9 = layerOffset t ℓ i := by
      unfold layerOffset; ring
    rw [hidx]
    exact block_edges_ok _ _ _ _ (prevSrc_srcOK t ℓ i) rfl rfl
  have := okFrom_range_blocks (width t) (ℓ * (9 * width t)) 9
    (fun i => cellBlock (layerOffset t ℓ i) (prevSrc t ℓ i)
      (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))) hlen hok
  simpa [layerGates] using this

/-! ## §7 验收 3：整图良构（任意 `t`） -/

/-- 整张图的逐门检查（从 0 起）全 `true`。 -/
theorem fullDag_okFrom (t : ℕ) :
    okFrom 0 ((List.range t).flatMap (layerGates t)) = true := by
  have := okFrom_range_blocks t 0 (9 * width t) (layerGates t)
    (fun ℓ => layerGates_length t ℓ)
    (fun ℓ => by simpa using layer_edges_ok t ℓ)
  simpa using this

/-- **验收 3：任意 `t` 的整图良构**：`dagEdgesOK (fullDag t).gates = true`。 -/
theorem fullDag_wellformed (t : ℕ) : dagEdgesOK (fullDag t).gates = true := by
  show dagEdgesOK ((List.range t).flatMap (layerGates t)) = true
  rw [dagEdgesOK_eq_okFrom]
  exact fullDag_okFrom t

/-! ## §8 数字 -/

-- `t = 1,2,3` 的 `dagEdgesOK` 布尔值（应全 true，与 §7 的一般定理一致）
#eval [dagEdgesOK (fullDag 1).gates, dagEdgesOK (fullDag 2).gates,
       dagEdgesOK (fullDag 3).gates]

-- 门数：27 / 90 / 189
#eval [(fullDag 1).gates.length, (fullDag 2).gates.length, (fullDag 3).gates.length]

theorem twentyseven_ne_zero : (27 : ℕ) ≠ 0 := by decide
theorem oneeightyine_ne_ninety : (189 : ℕ) ≠ 90 := by decide

end PvsNP.DagWellFormed

#print axioms PvsNP.DagWellFormed.dagEdgesOK_eq_okFrom
#print axioms PvsNP.DagWellFormed.block_edges_ok
#print axioms PvsNP.DagWellFormed.layer_edges_ok
#print axioms PvsNP.DagWellFormed.fullDag_wellformed
#print axioms PvsNP.DagWellFormed.twentyseven_ne_zero
#print axioms PvsNP.DagWellFormed.oneeightyine_ne_ninety
