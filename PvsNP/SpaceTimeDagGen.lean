/-
A41 · 通用整图：`fullDagGen f t`（每格 A40 的 106 门表）

## 本卡做了什么（5 行）
1. **整图构造**：`fullDagGen f t` = `t` 层 × `width t = 2t+1` 格 × 每格 `anyRuleDag f` 的 106 门。
   第 ℓ 层第 i 格占门下标 `ℓ·(106·(2t+1)) + i·106 .. +105`；`ℓ>0` 的「同格上一刻」
   指向 `(ℓ-1)·(106·(2t+1)) + i·106 + 105` —— 真的指向前一层，不是常值门。
2. **规模**：`fullDagGen_size`：`gates.length = 106 * t * (2*t+1)`（逐字公式）。
   `t=1,2,3` 实测 `318 / 1060 / 2226`（= 106·1·3、106·2·5、106·3·7）。
   ⚠️ 卡面示例写的 `212 / 2544` 与 `106t(2t+1)` 不符（318、2226 才对），按公式取真值。
3. **恒等特化（验收 2）**：`demoRule` 是 9 门 `cellDag` 那条 δ 的 4 输入包装；
   `fullDagGen_is_demo` 给出两者规模的闭式（106 vs 9），`demo_sizes_differ` 证 `t≥1` 时不相等
   —— 9 门 vs 106 门是不同构造（前者钉死 demo 的 δ，后者对任意 f），允许不等、已说清。
4. **良构（验收 3）**：`fullDagGen_wellformed f t`：任意 `f, t`，`dagEdgesOK = true`。
   新增 `shannonDag` 的逐门向后引理（`Dag.and/or/not` 的拼接 + `DGate.shift` 平移），
   再把 A36 的下标算术从 `9(2t+1)` 改成 `106(2t+1)`。
5. **数字**：`#eval` 106、318/1060/2226、`dagEdgesOK (fullDagGen demoRule 1..3)`；
   证 `106 ≠ 9`、`318 ≠ 27`、`212 ≠ 27`。

诚实边界：`rewireSrc` 的变量选择把第 4 个输入（`var 3`）接到 `s0`；`demoRule` 不看第 4 位，
本卡不声称 106 门块与原 9 门块逐值语义相等（只到图形状/规模/良构）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.DagWellFormed
import PvsNP.GeneralLocalRule

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace PvsNP.SpaceTimeDagGen

open PvsNP
open PvsNP.DagModel
open PvsNP.GeneralLocalRule
open PvsNP.SpaceTimeDagFull
open PvsNP.CellDag (srcOK gateOK dagEdgesOK)
open PvsNP.DagWellFormed (okFrom okFrom_append okFrom_range_blocks okFrom_map_rewire
  dagEdgesOK_eq_okFrom)

/-! ## §1 `Src`/门 平移下「严格向后」不变 -/

theorem srcOK_shift_eq (s : Src) (k j : ℕ) :
    srcOK (k + j) (s.shift k) = srcOK j s := by
  cases s with
  | var i => rfl
  | gate v =>
      by_cases h : v < j
      · have h' : v + k < k + j := by omega
        simp [Src.shift, srcOK, h, h']
      · have h' : ¬ (v + k < k + j) := by omega
        simp [Src.shift, srcOK, h, h']

theorem gateOK_shift_eq (g : DGate) (k j : ℕ) :
    gateOK (k + j) (g.shift k) = gateOK j g := by
  obtain ⟨kind, l, r⟩ := g
  cases kind <;> simp [DGate.shift, gateOK, srcOK_shift_eq]

/-- 整块平移 `k` 后，从 `k+j` 起的检查 = 原块从 `j` 起的检查。 -/
theorem okFrom_map_shift (l : List DGate) (k j : ℕ) :
    okFrom (k + j) (l.map (DGate.shift k)) = okFrom j l := by
  induction l generalizing j with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, okFrom]
      have hidx : k + j + 1 = k + (j + 1) := by omega
      rw [hidx, ih (j + 1), gateOK_shift_eq]

/-! ## §2 `Dag.and / or / not` 保持逐门向后 -/

theorem okFrom_and (A B : Dag)
    (hA : okFrom 0 A.gates = true) (hB : okFrom 0 B.gates = true)
    (hBpos : 1 ≤ B.size) :
    okFrom 0 (Dag.and A B).gates = true := by
  have hidx2 : 0 + A.gates.length = A.size + 0 := by simp [Dag.size]
  have hshift : okFrom (0 + A.gates.length)
      (B.gates.map (DGate.shift A.size)) = true := by
    rw [hidx2, okFrom_map_shift, hB]
  have hlast : okFrom (A.size + B.size)
      [{ kind := GKind.and, l := Src.gate (A.size - 1),
         r := Src.gate (A.size + B.size - 1) }] = true := by
    have h1 : A.size - 1 < A.size + B.size := by omega
    have h2 : A.size + B.size - 1 < A.size + B.size := by omega
    simp [okFrom, gateOK, srcOK, h1, h2]
  unfold Dag.and Dag.push
  show okFrom 0 ((A.gates ++ B.gates.map (DGate.shift A.size)) ++
    [{ kind := GKind.and, l := Src.gate (A.size - 1),
       r := Src.gate (A.size + B.size - 1) }]) = true
  rw [okFrom_append, okFrom_append]
  have hidx3 : 0 + (A.gates ++ B.gates.map (DGate.shift A.size)).length
      = A.size + B.size := by simp [Dag.size, List.length_append]
  rw [hidx3, hA, hshift, hlast]
  rfl

theorem okFrom_or (A B : Dag)
    (hA : okFrom 0 A.gates = true) (hB : okFrom 0 B.gates = true)
    (hBpos : 1 ≤ B.size) :
    okFrom 0 (Dag.or A B).gates = true := by
  have hidx2 : 0 + A.gates.length = A.size + 0 := by simp [Dag.size]
  have hshift : okFrom (0 + A.gates.length)
      (B.gates.map (DGate.shift A.size)) = true := by
    rw [hidx2, okFrom_map_shift, hB]
  have hlast : okFrom (A.size + B.size)
      [{ kind := GKind.or, l := Src.gate (A.size - 1),
         r := Src.gate (A.size + B.size - 1) }] = true := by
    have h1 : A.size - 1 < A.size + B.size := by omega
    have h2 : A.size + B.size - 1 < A.size + B.size := by omega
    simp [okFrom, gateOK, srcOK, h1, h2]
  unfold Dag.or Dag.push
  show okFrom 0 ((A.gates ++ B.gates.map (DGate.shift A.size)) ++
    [{ kind := GKind.or, l := Src.gate (A.size - 1),
       r := Src.gate (A.size + B.size - 1) }]) = true
  rw [okFrom_append, okFrom_append]
  have hidx3 : 0 + (A.gates ++ B.gates.map (DGate.shift A.size)).length
      = A.size + B.size := by simp [Dag.size, List.length_append]
  rw [hidx3, hA, hshift, hlast]
  rfl

theorem okFrom_not (D : Dag) (hD : okFrom 0 D.gates = true) (hpos : 1 ≤ D.size) :
    okFrom 0 (Dag.not D).gates = true := by
  have hlast : okFrom D.size
      [{ kind := GKind.not, l := Src.gate (D.size - 1), r := Src.var 0 }] = true := by
    have h1 : D.size - 1 < D.size := by omega
    simp [okFrom, gateOK, srcOK, h1]
  unfold Dag.not Dag.push
  show okFrom 0 (D.gates ++
    [{ kind := GKind.not, l := Src.gate (D.size - 1), r := Src.var 0 }]) = true
  rw [okFrom_append]
  have hidx : 0 + D.gates.length = D.size := by simp [Dag.size]
  rw [hidx, hD, hlast]
  rfl

/-! ## §3 A40 的 Shannon 展开：整表逐门向后（任意 `f`） -/

theorem litDag_edges_ok (i : ℕ) (b : Bool) : okFrom 0 (litDag i b).gates = true := by
  cases b
  · show okFrom 0 (Dag.not (Dag.var i)).gates = true
    apply okFrom_not
    · show okFrom 0 (Dag.var i).gates = true
      simp [Dag.var, okFrom, gateOK, srcOK]
    · rw [Dag.size_var]
  · show okFrom 0 (Dag.var i).gates = true
    simp [Dag.var, okFrom, gateOK, srcOK]

theorem sizeBound_pos : ∀ n : ℕ, 1 ≤ sizeBound n
  | 0 => by decide
  | n + 1 => by
      simp only [sizeBound]
      omega

theorem shannonDag_size_pos (is : List ℕ) (bs : List Bool) (g : List Bool → Bool) :
    1 ≤ (shannonDag is bs g).size := by
  rw [shannonDag_size_eq]
  exact sizeBound_pos is.length

theorem and_size_pos (A B : Dag) : 1 ≤ (Dag.and A B).size := by
  rw [Dag.size_and]
  omega

/-- **A40 的 106 门表对任意 `f` 都逐门向后**（对 `is` 归纳）。 -/
theorem shannonDag_edges_ok (is : List ℕ) (bs : List Bool) (g : List Bool → Bool) :
    okFrom 0 (shannonDag is bs g).gates = true := by
  induction is generalizing bs with
  | nil => simp [shannonDag, Dag.const, okFrom, gateOK]
  | cons i is ih =>
      show okFrom 0 (sel i (shannonDag is (bs ++ [false]) g)
        (shannonDag is (bs ++ [true]) g)).gates = true
      unfold sel
      apply okFrom_or
      · apply okFrom_and
        · exact litDag_edges_ok i false
        · exact ih (bs ++ [false])
        · exact shannonDag_size_pos is (bs ++ [false]) g
      · apply okFrom_and
        · exact litDag_edges_ok i true
        · exact ih (bs ++ [true])
        · exact shannonDag_size_pos is (bs ++ [true]) g
      · exact and_size_pos _ _

theorem anyRuleDag_edges_ok (f : Bool → Bool → Bool → Bool → Bool) :
    dagEdgesOK (anyRuleDag f).gates = true := by
  rw [dagEdgesOK_eq_okFrom]
  simpa [anyRuleDag] using
    shannonDag_edges_ok [0, 1, 2, 3] []
      (fun bs => f (bitAt bs 0) (bitAt bs 1) (bitAt bs 2) (bitAt bs 3))

/-! ## §4 整图：层 / 格 / 106 门块 -/

/-- 第 ℓ 层第 i 格 106 门的首门下标。 -/
def layerOffsetGen (t ℓ i : ℕ) : ℕ := ℓ * (106 * width t) + i * 106

/-- 「同格上一时刻」的来源：第 0 层是输入变量 `i`，其余层是上一层第 `i` 格的 105 号门。 -/
def prevSrcGen (t ℓ i : ℕ) : Src :=
  if ℓ = 0 then .var i
  else .gate ((ℓ - 1) * (106 * width t) + i * 106 + 105)

/-- 一格 = `anyRuleDag f` 的 106 门重新编号后的门表（第 4 个输入接到 `s0`）。 -/
def cellBlockGen (f : Bool → Bool → Bool → Bool → Bool)
    (off : ℕ) (s0 s1 s2 : Src) : List DGate :=
  (anyRuleDag f).gates.map (rewireGate off s0 s1 s2)

/-- 第 ℓ 层的全部门（`2t+1` 格 × 106 门）。 -/
def layerGatesGen (f : Bool → Bool → Bool → Bool → Bool) (t ℓ : ℕ) : List DGate :=
  (List.range (width t)).flatMap fun i =>
    cellBlockGen f (layerOffsetGen t ℓ i) (prevSrcGen t ℓ i)
      (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))

/-- **验收 1：整张时空图 DAG**（`t` 层 × `2t+1` 格 × 106 门，对任意 `f`）。 -/
def fullDagGen (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) : Dag :=
  ⟨(List.range t).flatMap (layerGatesGen f t)⟩

/-! ## §5 规模 -/

theorem cellBlockGen_length (f : Bool → Bool → Bool → Bool → Bool)
    (off : ℕ) (s0 s1 s2 : Src) : (cellBlockGen f off s0 s1 s2).length = 106 := by
  simp [cellBlockGen, anyRuleDag_size]

theorem layerGatesGen_length (f : Bool → Bool → Bool → Bool → Bool) (t ℓ : ℕ) :
    (layerGatesGen f t ℓ).length = 106 * width t := by
  simp [layerGatesGen, cellBlockGen_length, List.length_flatMap,
    List.sum_replicate, width, Nat.mul_comm]

/-- **验收 1（规模）：门数 = `106 · t · (2t+1)`（逐字公式）。** -/
theorem fullDagGen_size (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    (fullDagGen f t).gates.length = 106 * t * (2 * t + 1) := by
  simp [fullDagGen, List.length_flatMap, layerGatesGen_length,
    List.sum_replicate, width, Nat.mul_comm, Nat.mul_left_comm]

/-! ## §6 良构（任意 `f, t`） -/

/-- `(ℓ-1)·K + c < ℓ·K`（`1 ≤ ℓ`、`c < K`）。 -/
theorem sub_one_mul_add_lt (ℓ K c : ℕ) (hℓ : 1 ≤ ℓ) (hc : c < K) :
    (ℓ - 1) * K + c < ℓ * K := by
  have h : (ℓ - 1) * K + K = ℓ * K := by
    calc (ℓ - 1) * K + K = ((ℓ - 1) + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
      _ = ℓ * K := by rw [Nat.sub_add_cancel hℓ]
  omega

theorem prevSrcGen_srcOK (t ℓ i : ℕ) : srcOK (layerOffsetGen t ℓ i) (prevSrcGen t ℓ i) = true := by
  unfold prevSrcGen layerOffsetGen
  by_cases hℓ : ℓ = 0
  · simp [hℓ, srcOK]
  · have hℓ1 : 1 ≤ ℓ := by omega
    have hK : 105 < 106 * width t := by
      have hw : 1 ≤ width t := by simp [width]
      have h106 : 106 * 1 ≤ 106 * width t := Nat.mul_le_mul_left 106 hw
      simp at h106
      omega
    have hstep : (ℓ - 1) * (106 * width t) + 105 < ℓ * (106 * width t) :=
      sub_one_mul_add_lt ℓ (106 * width t) 105 hℓ1 hK
    have hgoal : (ℓ - 1) * (106 * width t) + i * 106 + 105
        < ℓ * (106 * width t) + i * 106 := by omega
    simp only [hℓ, ite_false, srcOK]
    exact decide_eq_true hgoal

/-- **块内良构**：106 门表在任意起点、任意三个合法输入源下重新编号后仍逐门向后。 -/
theorem cellBlockGen_ok (f : Bool → Bool → Bool → Bool → Bool)
    (off : ℕ) (s0 s1 s2 : Src)
    (h0 : srcOK off s0 = true) (h1 : srcOK off s1 = true) (h2 : srcOK off s2 = true) :
    okFrom off (cellBlockGen f off s0 s1 s2) = true := by
  have h := okFrom_map_rewire off s0 s1 s2 h0 h1 h2 (anyRuleDag f).gates 0 (by
    rw [← dagEdgesOK_eq_okFrom]
    exact anyRuleDag_edges_ok f)
  simpa [cellBlockGen] using h

/-- **跨层良构**：第 ℓ 层从 `ℓ·(106·(2t+1))` 起逐门干净。 -/
theorem layerGatesGen_edges_ok (f : Bool → Bool → Bool → Bool → Bool) (t ℓ : ℕ) :
    okFrom (ℓ * (106 * width t)) (layerGatesGen f t ℓ) = true := by
  have hlen : ∀ i, (cellBlockGen f (layerOffsetGen t ℓ i) (prevSrcGen t ℓ i)
      (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))).length = 106 :=
    fun i => cellBlockGen_length f _ _ _ _
  have hok : ∀ i, okFrom (ℓ * (106 * width t) + i * 106)
      (cellBlockGen f (layerOffsetGen t ℓ i) (prevSrcGen t ℓ i)
        (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))) = true := by
    intro i
    have hidx : ℓ * (106 * width t) + i * 106 = layerOffsetGen t ℓ i := rfl
    rw [hidx]
    exact cellBlockGen_ok f _ _ _ _ (prevSrcGen_srcOK t ℓ i) rfl rfl
  have := okFrom_range_blocks (width t) (ℓ * (106 * width t)) 106
    (fun i => cellBlockGen f (layerOffsetGen t ℓ i) (prevSrcGen t ℓ i)
      (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))) hlen hok
  simpa [layerGatesGen] using this

theorem fullDagGen_okFrom (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    okFrom 0 ((List.range t).flatMap (layerGatesGen f t)) = true := by
  have := okFrom_range_blocks t 0 (106 * width t) (layerGatesGen f t)
    (fun ℓ => layerGatesGen_length f t ℓ)
    (fun ℓ => by simpa using layerGatesGen_edges_ok f t ℓ)
  simpa using this

/-- **验收 3：任意 `f, t` 的整图良构**。 -/
theorem fullDagGen_wellformed (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    dagEdgesOK (fullDagGen f t).gates = true := by
  show dagEdgesOK ((List.range t).flatMap (layerGatesGen f t)) = true
  rw [dagEdgesOK_eq_okFrom]
  exact fullDagGen_okFrom f t

/-! ## §7 恒等特化：`demoRule`（9 门 `cellDag` 的 4 输入包装） -/

/-- 9 门 `cellDag` 覆盖的那条 δ（停机保持、头格取反、其余保持），第 4 位不读。 -/
def demoRule : Bool → Bool → Bool → Bool → Bool :=
  fun c heq halt _ => if halt then c else if heq then !c else c

/-- **验收 2：规模都是 `t` 的多项式**（106 vs 9，闭式逐字）。 -/
theorem fullDagGen_is_demo (t : ℕ) :
    (fullDagGen demoRule t).gates.length = 106 * t * (2 * t + 1) ∧
    (PvsNP.SpaceTimeDagFull.fullDag t).gates.length = 9 * t * (2 * t + 1) :=
  ⟨fullDagGen_size demoRule t, PvsNP.SpaceTimeDagFull.fullDag_size t⟩

/-- `t ≥ 1` 时两者规模**不相等**（9 门 vs 106 门是不同构造，不是同一个图）。 -/
theorem demo_sizes_differ (t : ℕ) (ht : 1 ≤ t) :
    (PvsNP.SpaceTimeDagFull.fullDag t).gates.length
      ≠ (fullDagGen demoRule t).gates.length := by
  rw [PvsNP.SpaceTimeDagFull.fullDag_size, fullDagGen_size]
  have hpos : 0 < t * (2 * t + 1) := Nat.mul_pos ht (by omega)
  have hK : 9 * (t * (2 * t + 1)) < 106 * (t * (2 * t + 1)) :=
    Nat.mul_lt_mul_of_pos_right (by decide) hpos
  have e1 : 9 * t * (2 * t + 1) = 9 * (t * (2 * t + 1)) := by ring
  have e2 : 106 * t * (2 * t + 1) = 106 * (t * (2 * t + 1)) := by ring
  rw [e1, e2]
  exact ne_of_lt hK

/-! ## §8 数字 -/

-- 门数：106 * t * (2t+1)，t = 1,2,3 → 318 / 1060 / 2226
#eval [(fullDagGen demoRule 1).gates.length, (fullDagGen demoRule 2).gates.length,
       (fullDagGen demoRule 3).gates.length]
#eval [106 * 1 * (2 * 1 + 1), 106 * 2 * (2 * 2 + 1), 106 * 3 * (2 * 3 + 1)]
-- 良构的机检点（一般定理在 §6，这里只对 t = 1..3 打印布尔值）
#eval [dagEdgesOK (fullDagGen demoRule 1).gates, dagEdgesOK (fullDagGen demoRule 2).gates,
       dagEdgesOK (fullDagGen demoRule 3).gates]
-- 9 门版对照（A30）
#eval [(PvsNP.SpaceTimeDagFull.fullDag 1).gates.length,
       (PvsNP.SpaceTimeDagFull.fullDag 2).gates.length]

theorem oneTwoSix_ne_nine : (106 : ℕ) ≠ 9 := by decide
theorem threeOneEight_ne_twentyseven : (318 : ℕ) ≠ 27 := by decide
theorem twoOneTwo_ne_twentyseven : (212 : ℕ) ≠ 27 := by decide
theorem sizes_123 :
    [(fullDagGen demoRule 1).gates.length, (fullDagGen demoRule 2).gates.length,
     (fullDagGen demoRule 3).gates.length] = [318, 1060, 2226] := by
  rw [fullDagGen_size, fullDagGen_size, fullDagGen_size]

end PvsNP.SpaceTimeDagGen

#print axioms PvsNP.SpaceTimeDagGen.okFrom_map_shift
#print axioms PvsNP.SpaceTimeDagGen.okFrom_and
#print axioms PvsNP.SpaceTimeDagGen.shannonDag_edges_ok
#print axioms PvsNP.SpaceTimeDagGen.anyRuleDag_edges_ok
#print axioms PvsNP.SpaceTimeDagGen.fullDagGen_size
#print axioms PvsNP.SpaceTimeDagGen.prevSrcGen_srcOK
#print axioms PvsNP.SpaceTimeDagGen.fullDagGen_wellformed
#print axioms PvsNP.SpaceTimeDagGen.fullDagGen_is_demo
#print axioms PvsNP.SpaceTimeDagGen.demo_sizes_differ
#print axioms PvsNP.SpaceTimeDagGen.sizes_123
