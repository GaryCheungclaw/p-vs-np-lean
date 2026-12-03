/-
A42 · 通用整图的求值语义（任意 `f`，不是 9 门 demo 那条）

## 本卡做了什么（6 行）
1. **单格（验收 1）**：`gen_block_eval`：把 `anyRuleDag f` 的 106 门重接到第 `ℓ` 层第 `i` 格后，
   在任意前缀 `acc`（长度 = `layerOffsetGen t ℓ i`）上求值 = `acc ++ blockOutGen f c heq h`
   （该格 106 门输出的全部值；末位 = `f c heq h c`）。**任意 `f`**，不引 demo。
2. **单格末位**：`blockOutGen_spec`：`blockOutGen f c heq h` 长度 106、末位 `= f c heq h c`
   （由 `anyRuleDag_ok` 直接读 `getLast?`，不重证 Shannon）。
3. **逐层（验收 2，核心）**：`gen_prefix_eval`：前 `ℓ` 层整段求值 = 逐层 106 门输出的显式列表
   `(List.range ℓ).flatMap layerValsGen`。对 `ℓ` 归纳，常数 `9(2t+1) → 106(2t+1)`。
4. **整行（验收 3）**：`gen_row_general`（任意 `f, t ≥ 1, i < 2t+1`）整行第 `i` 格读数
   `= cellValGen f t t i`；`gen_row_vector` 给出整行 `2t+1` 格的值向量与长度。
   `cellValGen` 是「同格上一刻 → f」的显式递归，层 0 = 输入变量 `inpAt t i`。
5. **数字**：`#eval` 对 `t=1,2` 打印「DAG 读数向量 vs 递归定义向量」两项对照（用具体 `f` 演示；
   定理本身对任意 `f`）；证 `(106:ℕ) ≠ 9`、`(318:ℕ) ≠ 27`。
6. **诚实边界**：`cellValGen` 就是本卡采用的整图语义（每格 = `f (上一刻) (头位) (停机位) (上一刻)`）；
   本卡不把 106 门块与 A33 的 9 门 `cellAt` 逐值比较（不同构造，见 A41 的边界），也不声称
   106 是本原语最优门数。头的 one-hot/停机位仍是**输入变量**，与 A30/A33 同一口径。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeDagGen
import PvsNP.SpaceTimeLayerInv

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace PvsNP.SpaceTimeDagGenEval

open PvsNP
open PvsNP.DagModel
open PvsNP.GeneralLocalRule
open PvsNP.SpaceTime
open PvsNP.SpaceTimeDagFull
open PvsNP.SpaceTimeDagGen
open PvsNP.SpaceTimeLayerInv (getElem?_flatMap_blocks)

/-! ## §1 四位输入表与源谓词（`var 3 ↦ s0`，与 `varSel` 一致） -/

/-- 四元素输入表：`var 0 ↦ c`、`var 1 ↦ heq`、`var 2 ↦ h`、`var 3 ↦ c`（第 4 位重复第 1 位）。 -/
def fourBits (c heq h : Bool) : ℕ → Bool
  | 0 => c
  | 1 => heq
  | 2 => h
  | 3 => c
  | _ => false

/-- `anyRuleDag f` 会出现的源：`var 0..3` 或任一 `gate j`。 -/
def src4B : Src → Bool
  | .var i => decide (i < 4)
  | .gate _ => true

/-- 在 `src4B` 范围内，重编号后的源求值 = 四元素输入表上的求值。 -/
theorem srcEval_rewire4 (x : ℕ → Bool) (acc mid : List Bool) (s0 s1 s2 : Src)
    (c0 c1 c2 : Bool)
    (h0 : srcEval x (acc ++ mid) s0 = some c0)
    (h1 : srcEval x (acc ++ mid) s1 = some c1)
    (h2 : srcEval x (acc ++ mid) s2 = some c2)
    (s : Src) (hs : src4B s = true) :
    srcEval x (acc ++ mid) (rewireSrc acc.length s0 s1 s2 s) =
      srcEval (fourBits c0 c1 c2) mid s := by
  cases s with
  | var i =>
      match i with
      | 0 => simpa [rewireSrc, varSel, srcEval, fourBits, List.getD] using h0
      | 1 => simpa [rewireSrc, varSel, srcEval, fourBits, List.getD] using h1
      | 2 => simpa [rewireSrc, varSel, srcEval, fourBits, List.getD] using h2
      | 3 => simpa [rewireSrc, varSel, srcEval, fourBits, List.getD] using h0
      | n + 4 => simp [src4B] at hs
  | gate j =>
      simp only [rewireSrc, srcEval]
      rw [List.getElem?_append_right (by omega)]
      congr 1
      omega

/-- 重编号后的单门求值不变（门型不变，只换源）。 -/
theorem gateEval_rewire4 (x : ℕ → Bool) (acc mid : List Bool) (s0 s1 s2 : Src)
    (c0 c1 c2 : Bool)
    (h0 : srcEval x (acc ++ mid) s0 = some c0)
    (h1 : srcEval x (acc ++ mid) s1 = some c1)
    (h2 : srcEval x (acc ++ mid) s2 = some c2)
    (g : DGate) (hl : src4B g.l = true) (hr : src4B g.r = true) :
    gateEval x (acc ++ mid) (rewireGate acc.length s0 s1 s2 g) =
      gateEval (fourBits c0 c1 c2) mid g := by
  obtain ⟨k, l, r⟩ := g
  cases k <;>
    simp only [gateEval, rewireGate,
      srcEval_rewire4 x acc mid s0 s1 s2 c0 c1 c2 h0 h1 h2 l hl,
      srcEval_rewire4 x acc mid s0 s1 s2 c0 c1 c2 h0 h1 h2 r hr]

/-- **整块求值**：重编号后的一段门，在 `acc` 之后算出 `acc ++ acc'`，
    其中 `acc'` 正是同一段门在「四元素输入表」上的求值结果。 -/
theorem evalList_blockGen (x : ℕ → Bool) (s0 s1 s2 : Src) (c0 c1 c2 : Bool)
    (gs : List DGate) (hsrc : gs.all (fun g => src4B g.l && src4B g.r) = true) :
    ∀ (acc mid acc' : List Bool),
      (∀ mid', srcEval x (acc ++ mid') s0 = some c0) →
      (∀ mid', srcEval x (acc ++ mid') s1 = some c1) →
      (∀ mid', srcEval x (acc ++ mid') s2 = some c2) →
      evalList (fourBits c0 c1 c2) mid gs = some acc' →
      evalList x (acc ++ mid) (gs.map (rewireGate acc.length s0 s1 s2)) =
        some (acc ++ acc') := by
  induction gs with
  | nil =>
      intro acc mid acc' _ _ _ hval
      simp only [List.map_nil, evalList, Option.some.injEq] at hval ⊢
      rw [hval]
  | cons g gs ih =>
      intro acc mid acc' h0 h1 h2 hval
      have hs' : (src4B g.l && src4B g.r) = true ∧
          gs.all (fun g => src4B g.l && src4B g.r) = true := by
        simpa [List.all_cons] using hsrc
      obtain ⟨hg1, hgtail⟩ := hs'
      obtain ⟨hl, hr⟩ := (Bool.and_eq_true ..).mp hg1
      simp only [evalList] at hval
      obtain ⟨v, hgv, hval'⟩ := Option.bind_eq_some_iff.mp hval
      simp only [List.map_cons, evalList]
      rw [gateEval_rewire4 x acc mid s0 s1 s2 c0 c1 c2 (h0 mid) (h1 mid) (h2 mid) g hl hr,
        hgv, opt_some_bind]
      have := ih hgtail acc (mid ++ [v]) acc' h0 h1 h2 hval'
      simpa [List.append_assoc] using this

/-! ## §2 `anyRuleDag f` 的源全在 `src4B` 里（对任意 `f`，结构不依赖 `f`） -/

theorem anyRuleDag_srcB (f : Bool → Bool → Bool → Bool → Bool) :
    (anyRuleDag f).gates.all (fun g => src4B g.l && src4B g.r) = true := by
  rfl

/-! ## §3 单格 106 门的输出表与它的末位门 -/

/-- 106 门在四元素输入 `(c, heq, h, c)` 下的全部门输出。 -/
def blockOutGen (f : Bool → Bool → Bool → Bool → Bool) (c heq h : Bool) : List Bool :=
  (DagModel.evalList (fourBits c heq h) [] (anyRuleDag f).gates).getD []

/-- `Dag.extend (bits4 c heq h c)` 就是 `fourBits c heq h`。 -/
theorem extend_bits4_eq (c heq h : Bool) :
    Dag.extend (bits4 c heq h c) = fourBits c heq h := by
  funext i
  match i with
  | 0 => exact extend_bits4_zero c heq h c
  | 1 => exact extend_bits4_one c heq h c
  | 2 => exact extend_bits4_two c heq h c
  | 3 => exact extend_bits4_three c heq h c
  | n + 4 =>
      have hn : ¬ (n + 4 < 4) := by omega
      simp [Dag.extend, fourBits, hn]

/-- `anyRuleDag f` 在 `fourBits` 上求值展开成的整串门输出（存在且等于 `blockOutGen`）。 -/
theorem evalList_anyRuleDag (f : Bool → Bool → Bool → Bool → Bool) (c heq h : Bool) :
    DagModel.evalList (fourBits c heq h) [] (anyRuleDag f).gates =
      some (blockOutGen f c heq h) := by
  have hok := anyRuleDag_ok f c heq h c
  unfold Dag.evalFin at hok
  rw [extend_bits4_eq] at hok
  unfold Dag.eval Dag.evalAux at hok
  obtain ⟨l, hl, -⟩ := Option.bind_eq_some_iff.mp hok
  unfold blockOutGen
  rw [hl]
  rfl

/-- **单格末位（核心）**：`blockOutGen f c heq h` 长度 = 106，末位 = `f c heq h c`。 -/
theorem blockOutGen_spec (f : Bool → Bool → Bool → Bool → Bool) (c heq h : Bool) :
    (blockOutGen f c heq h).length = 106 ∧
    (blockOutGen f c heq h).getLast? = some (f c heq h c) := by
  have hok := anyRuleDag_ok f c heq h c
  unfold Dag.evalFin at hok
  rw [extend_bits4_eq] at hok
  unfold Dag.eval Dag.evalAux at hok
  obtain ⟨l, hl, hlast⟩ := Option.bind_eq_some_iff.mp hok
  have hlen : l.length = 106 := by
    have h := DagModel.evalList_length (fourBits c heq h) (anyRuleDag f).gates [] l hl
    simpa [anyRuleDag_size f] using h
  constructor
  · unfold blockOutGen; rw [hl]; simpa using hlen
  · unfold blockOutGen; rw [hl]; simpa using hlast

theorem blockOutGen_length (f : Bool → Bool → Bool → Bool → Bool) (c heq h : Bool) :
    (blockOutGen f c heq h).length = 106 :=
  (blockOutGen_spec f c heq h).1

/-- 单格块的 105 号门（末门）读数 = `f c heq h c`（不展开整块，避免内核炸）。 -/
theorem blockOutGen_get105 (f : Bool → Bool → Bool → Bool → Bool) (c heq h : Bool) :
    (blockOutGen f c heq h)[105]? = some (f c heq h c) := by
  have hlen := blockOutGen_length f c heq h
  have h := (blockOutGen_spec f c heq h).2
  rw [List.getLast?_eq_getElem?] at h
  rw [hlen] at h
  simpa using h

/-! ## §4 整图语义：`cellValGen`（时刻 / 格）与每层输出表 `layerValsGen` -/

/-- 第 `ℓ` 层第 `i` 格的头 one-hot 位（就是输入变量）。 -/
def headBit (t ℓ i : ℕ) : Bool := inpAt t (headVarBase t ℓ + i)

/-- 第 `ℓ` 层的停机位（就是输入变量）。 -/
def haltBit (t ℓ : ℕ) : Bool := inpAt t (haltVar t ℓ)

/-- **整图语义**：时刻 `ℓ`、格 `i` 的带面值。层 0 = 输入变量；每步 `= f 上一刻 头位 停机位 上一刻`
    （第 4 位与第 1 位同源，与 `varSel` 的 `_ => s0` 一致）。 -/
def cellValGen (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) : ℕ → ℕ → Bool
  | 0, i => inpAt t i
  | ℓ + 1, i => f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ)
      (cellValGen f t ℓ i)

/-- 第 `ℓ` 层全部格子的 106 门输出（按格序拼接）。 -/
def layerValsGen (f : Bool → Bool → Bool → Bool → Bool) (t ℓ : ℕ) : List Bool :=
  (List.range (width t)).flatMap (fun i =>
    blockOutGen f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ))

/-! ## §5 单格求值（验收 1） -/

/-- **验收 1（单格，任意 `f`）**：第 `ℓ` 层第 `i` 格那 106 门求值 = `acc ++ blockOutGen f c heq h`，
    其中 `c` 是「同格上一刻」的读数，`heq`/`h` 是头位/停机位。 -/
theorem gen_block_eval (f : Bool → Bool → Bool → Bool → Bool) (t ℓ i : ℕ) (acc : List Bool)
    (hacc : acc.length = layerOffsetGen t ℓ i)
    (hprev : ∀ mid, srcEval (inpAt t) (acc ++ mid) (prevSrcGen t ℓ i) =
      some (cellValGen f t ℓ i)) :
    DagModel.evalList (inpAt t) acc
        (cellBlockGen f (layerOffsetGen t ℓ i) (prevSrcGen t ℓ i)
          (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))) =
      some (acc ++ blockOutGen f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ)) := by
  have hhead : ∀ mid', srcEval (inpAt t) (acc ++ mid') (.var (headVarBase t ℓ + i)) =
      some (headBit t ℓ i) := fun _ => by simp [srcEval, headBit]
  have hhalt : ∀ mid', srcEval (inpAt t) (acc ++ mid') (.var (haltVar t ℓ)) =
      some (haltBit t ℓ) := fun _ => by simp [srcEval, haltBit]
  have hb := evalList_blockGen (inpAt t) (prevSrcGen t ℓ i) (.var (headVarBase t ℓ + i))
    (.var (haltVar t ℓ)) (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ)
    (anyRuleDag f).gates (anyRuleDag_srcB f) acc [] _
    hprev hhead hhalt
    (evalList_anyRuleDag f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ))
  rw [← hacc]
  simpa [cellBlockGen] using hb

/-! ## §6 层内逐格：每格输出表拼接 -/

theorem flatMap_blockOutGen_length (f : Bool → Bool → Bool → Bool → Bool) (t ℓ k : ℕ) :
    ((List.range k).flatMap (fun i =>
      blockOutGen f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ))).length = 106 * k := by
  simp [List.length_flatMap, blockOutGen_length, List.sum_replicate, Nat.mul_comm]

/-- **逐格归纳**：给前缀 `acc`（长度 = `ℓ·(106·(2t+1))`），跑完本层前 `k` 格，
    得到 `acc ++ 前 k 格的 106 门输出`。 -/
theorem gen_layer_cells_eval (f : Bool → Bool → Bool → Bool → Bool) (t ℓ : ℕ) :
    ∀ (k : ℕ), k ≤ width t → ∀ (acc : List Bool), acc.length = ℓ * (106 * width t) →
      (∀ (i : ℕ), i < width t → ∀ mid,
        srcEval (inpAt t) (acc ++ mid) (prevSrcGen t ℓ i) =
          some (cellValGen f t ℓ i)) →
      evalList (inpAt t) acc ((List.range k).flatMap (fun i =>
          cellBlockGen f (layerOffsetGen t ℓ i) (prevSrcGen t ℓ i)
            (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ)))) =
        some (acc ++ (List.range k).flatMap (fun i =>
          blockOutGen f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ))) := by
  intro k
  induction k with
  | zero =>
      intro _ acc hacc hprev
      have h1 : List.range 0 = ([] : List ℕ) := by decide
      rw [h1]
      simp only [List.flatMap_nil, List.append_nil, evalList]
  | succ k ih =>
      intro hk acc hacc hprev
      have hlen1 : ((List.range k).flatMap (fun i =>
          blockOutGen f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ))).length = 106 * k :=
        flatMap_blockOutGen_length f t ℓ k
      have hacc1 : (acc ++ (List.range k).flatMap (fun i =>
          blockOutGen f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ))).length =
          layerOffsetGen t ℓ k := by
        rw [List.length_append, hacc, hlen1]
        unfold layerOffsetGen
        omega
      have hprev1 : ∀ (i : ℕ), i < width t → ∀ mid,
          srcEval (inpAt t) ((acc ++ (List.range k).flatMap (fun i =>
              blockOutGen f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ))) ++ mid)
            (prevSrcGen t ℓ i) = some (cellValGen f t ℓ i) := by
        intro i hi mid
        rw [List.append_assoc]
        exact hprev i hi _
      rw [List.range_succ, List.flatMap_append, evalList_append, ih (by omega) acc hacc hprev]
      simp only [opt_some_bind, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [gen_block_eval f t ℓ k (acc ++ (List.range k).flatMap (fun i =>
          blockOutGen f (cellValGen f t ℓ i) (headBit t ℓ i) (haltBit t ℓ))) hacc1
        (hprev1 k (by omega))]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]

/-! ## §7 层输出表与读出门 -/

theorem layerValsGen_length (f : Bool → Bool → Bool → Bool → Bool) (t ℓ : ℕ) :
    (layerValsGen f t ℓ).length = 106 * width t := by
  simp [layerValsGen, List.length_flatMap, blockOutGen_length, List.sum_replicate, Nat.mul_comm]

/-- 前 `n` 层共 `n · 106(2t+1)` 个输出。 -/
theorem flatMap_layerValsGen_length (f : Bool → Bool → Bool → Bool → Bool) (t n : ℕ) :
    ((List.range n).flatMap (fun ℓ => layerValsGen f t ℓ)).length = n * (106 * width t) := by
  simp [List.length_flatMap, layerValsGen_length, List.sum_replicate]

/-- 第 `m` 层第 `i` 格的输出门（第 105 号门）= 时刻 `m+1` 的带面值。 -/
theorem read_layerValsGen (f : Bool → Bool → Bool → Bool → Bool) (t m i : ℕ)
    (hi : i < width t) :
    (layerValsGen f t m)[i * 106 + 105]? = some (cellValGen f t (m + 1) i) := by
  have hj : i * 106 + 105 < 106 * width t := by
    have h1 : i * 106 + 105 < (i + 1) * 106 := by rw [Nat.mul_succ]; omega
    have h2 : (i + 1) * 106 ≤ width t * 106 := Nat.mul_le_mul_right 106 (by omega)
    calc i * 106 + 105 < (i + 1) * 106 := h1
      _ ≤ width t * 106 := h2
      _ = 106 * width t := by rw [Nat.mul_comm]
  unfold layerValsGen
  rw [getElem?_flatMap_blocks (List.range (width t))
    (fun a => blockOutGen f (cellValGen f t m a) (headBit t m a) (haltBit t m)) 106
    (fun a => blockOutGen_length f _ _ _) i 105 (by simpa using hi) (by omega)]
  rw [List.getElem?_range (by simpa using hi), opt_some_bind]
  rw [blockOutGen_get105]
  rfl

/-- 前 `n+1` 层里，第 `n` 层第 `j` 格的输出门读数。 -/
theorem gen_read_layers (f : Bool → Bool → Bool → Bool → Bool) (t n j : ℕ)
    (hj : j < width t) :
    ((List.range (n + 1)).flatMap (fun ℓ => layerValsGen f t ℓ))[
        n * (106 * width t) + (j * 106 + 105)]? =
      some (cellValGen f t (n + 1) j) := by
  have hj8 : j * 106 + 105 < 106 * width t := by
    have h1 : j * 106 + 105 < (j + 1) * 106 := by rw [Nat.mul_succ]; omega
    have h2 : (j + 1) * 106 ≤ width t * 106 := Nat.mul_le_mul_right 106 (by omega)
    calc j * 106 + 105 < (j + 1) * 106 := h1
      _ ≤ width t * 106 := h2
      _ = 106 * width t := by rw [Nat.mul_comm]
  rw [getElem?_flatMap_blocks (List.range (n + 1)) (fun ℓ => layerValsGen f t ℓ)
    (106 * width t) (layerValsGen_length f t) n (j * 106 + 105) (by simp) hj8]
  rw [List.getElem?_range (by simp), opt_some_bind]
  exact read_layerValsGen f t n j hj

/-! ## §8 上一层的输出作为本层的输入 -/

theorem prevSrcGen_zero (t i : ℕ) : prevSrcGen t 0 i = .var i := rfl

theorem prevSrcGen_succ (t m i : ℕ) :
    prevSrcGen t (m + 1) i = .gate (m * (106 * width t) + i * 106 + 105) := by
  simp [prevSrcGen]

/-- **跨层读数**：前缀 `k` 层里，`prevSrcGen t k i` 读出 `cellValGen f t k i`（任意 `f`）。 -/
theorem gen_prevSrc_at_prefix (f : Bool → Bool → Bool → Bool → Bool) (t k i : ℕ)
    (hi : i < width t) :
    ∀ mid, srcEval (inpAt t) (((List.range k).flatMap (fun ℓ => layerValsGen f t ℓ)) ++ mid)
      (prevSrcGen t k i) = some (cellValGen f t k i) := by
  cases k with
  | zero =>
      intro mid
      rw [prevSrcGen_zero]
      simp only [srcEval]
      rfl
  | succ m =>
      intro mid
      have hj : i * 106 + 105 < 106 * width t := by
        have h1 : i * 106 + 105 < (i + 1) * 106 := by rw [Nat.mul_succ]; omega
        have h2 : (i + 1) * 106 ≤ width t * 106 := Nat.mul_le_mul_right 106 (by omega)
        calc i * 106 + 105 < (i + 1) * 106 := h1
          _ ≤ width t * 106 := h2
          _ = 106 * width t := by rw [Nat.mul_comm]
      have hjlen : m * (106 * width t) + i * 106 + 105 <
          ((List.range (m + 1)).flatMap (fun ℓ => layerValsGen f t ℓ)).length := by
        rw [flatMap_layerValsGen_length]
        have hstep : (m + 1) * (106 * width t) = m * (106 * width t) + 106 * width t := by
          rw [Nat.succ_mul]
        rw [hstep]
        omega
      have hidx : m * (106 * width t) + i * 106 + 105 =
          m * (106 * width t) + (i * 106 + 105) := by ring
      rw [prevSrcGen_succ]
      simp only [srcEval]
      rw [List.getElem?_append_left hjlen, hidx]
      rw [getElem?_flatMap_blocks (List.range (m + 1)) (fun ℓ => layerValsGen f t ℓ)
        (106 * width t) (layerValsGen_length f t) m (i * 106 + 105) (by simp) hj]
      rw [List.getElem?_range (by simp), opt_some_bind]
      exact read_layerValsGen f t m i hi

/-! ## §9 前 `k` 层整段求值（验收 2，对 `k` 归纳） -/

/-- **验收 2（核心，任意 `f`、任意 `t`）**：前 `k` 层整段求值 = 逐层 106 门输出。 -/
theorem gen_prefix_eval (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    ∀ k, evalList (inpAt t) [] ((List.range k).flatMap (layerGatesGen f t)) =
      some ((List.range k).flatMap (fun ℓ => layerValsGen f t ℓ)) := by
  intro k
  induction k with
  | zero =>
      have h1 : List.range 0 = ([] : List ℕ) := by decide
      rw [h1]
      simp only [List.flatMap_nil, evalList]
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, evalList_append, ih]
      simp only [opt_some_bind, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hlen : ((List.range k).flatMap (fun ℓ => layerValsGen f t ℓ)).length =
          k * (106 * width t) := flatMap_layerValsGen_length f t k
      rw [show layerGatesGen f t k = (List.range (width t)).flatMap (fun i =>
          cellBlockGen f (layerOffsetGen t k i) (prevSrcGen t k i)
            (.var (headVarBase t k + i)) (.var (haltVar t k))) from rfl]
      rw [gen_layer_cells_eval f t k (width t) (le_refl _) _ hlen
        (fun i hi mid => gen_prevSrc_at_prefix f t k i hi mid)]
      simp only [layerValsGen, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]

/-! ## §10 整行（验收 3） -/

/-- 整图求值后在第 `t` 层第 `i` 格的输出门（105 号）处读数。 -/
def rowReadGen (f : Bool → Bool → Bool → Bool → Bool) (t i : ℕ) : Option Bool :=
  (DagModel.evalList (inpAt t) [] (fullDagGen f t).gates).bind
    (fun vs => vs[(t - 1) * (106 * width t) + i * 106 + 105]?)

/-- **验收 3（整行，任意 `f`、任意 `t ≥ 1`、任意格 `i < 2t+1`）**：
    整行第 `i` 格读数 = `cellValGen f t t i`。 -/
theorem gen_row_general (f : Bool → Bool → Bool → Bool → Bool) (t i : ℕ)
    (ht : 1 ≤ t) (hi : i < width t) :
    rowReadGen f t i = some (cellValGen f t t i) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  unfold rowReadGen
  rw [show (n + 1 - 1) * (106 * width (n + 1)) + i * 106 + 105
      = n * (106 * width (n + 1)) + (i * 106 + 105) by
    rw [Nat.add_sub_cancel]; ring]
  rw [show (fullDagGen f (n + 1)).gates
      = (List.range (n + 1)).flatMap (layerGatesGen f (n + 1)) from rfl, gen_prefix_eval]
  simp only [opt_some_bind]
  rw [gen_read_layers f (n + 1) n i hi]

/-- **验收 3（值向量）**：整行 `2t+1` 格的值向量 = `cellValGen f t t i`（逐格），且长度 = 总门数。 -/
theorem gen_row_vector (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) (ht : 1 ≤ t) :
    ∃ vs : List Bool,
      DagModel.evalList (inpAt t) [] (fullDagGen f t).gates = some vs ∧
      vs.length = 106 * t * (2 * t + 1) ∧
      ∀ i, i < width t →
        vs[(t - 1) * (106 * width t) + i * 106 + 105]? = some (cellValGen f t t i) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  refine ⟨(List.range (n + 1)).flatMap (fun ℓ => layerValsGen f (n + 1) ℓ),
    ?_, ?_, ?_⟩
  · simpa [fullDagGen] using gen_prefix_eval f (n + 1) (n + 1)
  · rw [flatMap_layerValsGen_length]
    simp only [width]
    ring
  · intro i hi
    rw [show (n + 1 - 1) * (106 * width (n + 1)) + i * 106 + 105
        = n * (106 * width (n + 1)) + (i * 106 + 105) by
      rw [Nat.add_sub_cancel]; ring]
    rw [gen_read_layers f (n + 1) n i hi]

/-! ## §11 数字 -/

/-- 演示用的具体 `f`（定理本身对任意 `f`，这里只是 `#eval` 要一个具体值）。 -/
def fDemo : Bool → Bool → Bool → Bool → Bool :=
  fun a b c d => (a && !b) || (c && d)

-- t=1：整行 3 格的 DAG 读数（左） vs 递归定义值（右），应逐项一致
#eval [(rowReadGen fDemo 1 0, cellValGen fDemo 1 1 0),
       (rowReadGen fDemo 1 1, cellValGen fDemo 1 1 1),
       (rowReadGen fDemo 1 2, cellValGen fDemo 1 1 2)]
-- t=2：整行 5 格对照
#eval [(rowReadGen fDemo 2 0, cellValGen fDemo 2 2 0),
       (rowReadGen fDemo 2 1, cellValGen fDemo 2 2 1),
       (rowReadGen fDemo 2 2, cellValGen fDemo 2 2 2),
       (rowReadGen fDemo 2 3, cellValGen fDemo 2 2 3),
       (rowReadGen fDemo 2 4, cellValGen fDemo 2 2 4)]
-- 整行向量逐项相等的机检（true 表示 DAG 读数与递归定义全等）
#eval ((List.range (width 1)).map (fun i => rowReadGen fDemo 1 i)) ==
       ((List.range (width 1)).map (fun i => some (cellValGen fDemo 1 1 i)))
#eval ((List.range (width 2)).map (fun i => rowReadGen fDemo 2 i)) ==
       ((List.range (width 2)).map (fun i => some (cellValGen fDemo 2 2 i)))
-- 门数：106·t·(2t+1)，t = 1,2 → 318 / 1060
#eval [(fullDagGen fDemo 1).gates.length, (fullDagGen fDemo 2).gates.length]

theorem oneTwoSix_ne_nine : (106 : ℕ) ≠ 9 := by decide
theorem threeOneEight_ne_twentyseven : (318 : ℕ) ≠ 27 := by decide

end PvsNP.SpaceTimeDagGenEval

#print axioms PvsNP.SpaceTimeDagGenEval.evalList_blockGen
#print axioms PvsNP.SpaceTimeDagGenEval.anyRuleDag_srcB
#print axioms PvsNP.SpaceTimeDagGenEval.blockOutGen_spec
#print axioms PvsNP.SpaceTimeDagGenEval.gen_block_eval
#print axioms PvsNP.SpaceTimeDagGenEval.gen_layer_cells_eval
#print axioms PvsNP.SpaceTimeDagGenEval.gen_prefix_eval
#print axioms PvsNP.SpaceTimeDagGenEval.gen_row_general
#print axioms PvsNP.SpaceTimeDagGenEval.gen_row_vector
