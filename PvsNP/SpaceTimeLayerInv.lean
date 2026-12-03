/-
A33 · 补 A30 缺的归纳步（层不变式）

## 本卡做了什么（4 行）
1. **单块不变（验收 1）**：`block_eval`：把 A24 的 9 门 `cellDag` 重新编号成
   第 `ℓ` 层第 `i` 格那 9 门后，在任意「已有输出」`acc`（长度 `= layerOffset t ℓ i`）上求值，
   得到的 9 个输出**恰是** `blockAt t ℓ i`，且其第 8 号门（输出门）= `cellAt (ℓ+1) (posAt t i)`。
   **直接复用** `CellDag.cellDag_value` + `DagCompile.extend_prevBits`（不重证 9 门）。
2. **层不变式（验收 2，核心）**：`layer_inv`：对**任意** `t`、**任意** `1 ≤ ℓ ≤ t` 与任意格 `j < 2t+1`，
   跑完第 `0 .. ℓ-1` 层后，第 `ℓ` 层的输出门 `(ℓ-1)·(2t+1)·9 + j·9 + 8` 读出 `cellAt ℓ (posAt t j)`。
   证明结构：`prefix_eval`（`ℓ` 层整段求值 = 逐层 9 门的显式列表，对 `ℓ` 归纳）
   + `prevSrc_at_prefix`（上一层的输出作为本层的输入，用 `getElem?_flatMap_blocks` 定位）。
3. **一般整行（验收 3，收口）**：`row_general`：任意 `t ≥ 1`、任意 `j < 2t+1`，
   `rowOut t j = some (cellAt t (-t + j))`。由 `prefix_eval` 取 `ℓ = t` + 同一套下标算术。
4. **数字**：`t=1,2,3` 门数 27/90/189；`#eval` 对照整行读数；证 `27 ≠ 9`、`90 ≠ 27`。

## 诚实边界（与 A30 同一口径）
- 头的 one-hot / 停机位仍是**输入变量**（`inpAt`），不是门算出来的；`row_general` 里的输入
  就是 `demo` 的真实轨迹。9 门子图是 A24 对 `demo` 的 δ 造死的，签名不带 `M`/`c`。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeDagFull
import PvsNP.CellDag
import PvsNP.DagCompile

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SpaceTimeLayerInv

open PvsNP
open PvsNP.DagModel
open PvsNP.SpaceTime
open PvsNP.SpaceTimeDagFull

/-! ## §1 重编号后的 9 门求值 = `cellDag` 求值

`cellDag` 的源只有 `var 0/1/2` 与 `gate j`；`cellSrcB` 把这一点写成 Bool 谓词，
便于用一个 `decide` 一次核完 9 门（不用逐门重证布线）。 -/

/-- 源是不是 `cellDag` 可能出现的那三种（`var 0/1/2` 或任一 `gate j`）。 -/
def cellSrcB : Src → Bool
  | .var 0 => true
  | .var 1 => true
  | .var 2 => true
  | .var _ => false
  | .gate _ => true

/-- **9 门的源全在 `cellSrcB` 里**（一次 `decide` 核完，不是抽查）。 -/
theorem cellDag_srcB :
    PvsNP.CellDag.cellDag.gates.all (fun g => cellSrcB g.l && cellSrcB g.r) = true := by
  decide

/-- 三位输入表 `(c, heq, h)`（越界读 `false`）。 -/
def threeBits (c heq h : Bool) : ℕ → Bool := fun i => [c, heq, h].getD i false



/-- 重编号后的源求值 = 把三个变量换成一个三元素表的取值。 -/
theorem srcEval_rewire (x : ℕ → Bool) (acc mid : List Bool) (s0 s1 s2 : Src)
    (c0 c1 c2 : Bool)
    (h0 : srcEval x (acc ++ mid) s0 = some c0)
    (h1 : srcEval x (acc ++ mid) s1 = some c1)
    (h2 : srcEval x (acc ++ mid) s2 = some c2)
    (s : Src) (hs : cellSrcB s = true) :
    srcEval x (acc ++ mid) (rewireSrc acc.length s0 s1 s2 s) =
      srcEval (threeBits c0 c1 c2) mid s := by
  cases s with
  | var i =>
      match i with
      | 0 => simpa [rewireSrc, varSel, srcEval, threeBits, List.getD] using h0
      | 1 => simpa [rewireSrc, varSel, srcEval, threeBits, List.getD] using h1
      | 2 => simpa [rewireSrc, varSel, srcEval, threeBits, List.getD] using h2
      | n + 3 => simp [cellSrcB] at hs
  | gate j =>
      simp only [rewireSrc, srcEval]
      rw [List.getElem?_append_right (by omega)]
      congr 1
      omega

/-- 重编号后的单门求值不变（门型不变，只换源）。 -/
theorem gateEval_rewire (x : ℕ → Bool) (acc mid : List Bool) (s0 s1 s2 : Src)
    (c0 c1 c2 : Bool)
    (h0 : srcEval x (acc ++ mid) s0 = some c0)
    (h1 : srcEval x (acc ++ mid) s1 = some c1)
    (h2 : srcEval x (acc ++ mid) s2 = some c2)
    (g : DGate) (hl : cellSrcB g.l = true) (hr : cellSrcB g.r = true) :
    gateEval x (acc ++ mid) (rewireGate acc.length s0 s1 s2 g) =
      gateEval (threeBits c0 c1 c2) mid g := by
  obtain ⟨k, l, r⟩ := g
  cases k <;>
    simp only [gateEval, rewireGate,
      srcEval_rewire x acc mid s0 s1 s2 c0 c1 c2 h0 h1 h2 l hl,
      srcEval_rewire x acc mid s0 s1 s2 c0 c1 c2 h0 h1 h2 r hr]

/-- **整块 9 门求值**：重编号后的一段 9 门，在 `acc` 之后算出 `acc ++ acc'`，
    其中 `acc'` 正是同一段门在「三元素输入表」上的求值结果。 -/
theorem evalList_block (x : ℕ → Bool) (s0 s1 s2 : Src) (c0 c1 c2 : Bool)
    (gs : List DGate) (hsrc : gs.all (fun g => cellSrcB g.l && cellSrcB g.r) = true) :
    ∀ (acc mid acc' : List Bool),
      (∀ mid', srcEval x (acc ++ mid') s0 = some c0) →
      (∀ mid', srcEval x (acc ++ mid') s1 = some c1) →
      (∀ mid', srcEval x (acc ++ mid') s2 = some c2) →
      evalList (threeBits c0 c1 c2) mid gs = some acc' →
      evalList x (acc ++ mid) (gs.map (rewireGate acc.length s0 s1 s2)) =
        some (acc ++ acc') := by
  induction gs with
  | nil =>
      intro acc mid acc' _ _ _ hval
      simp only [List.map_nil, evalList, Option.some.injEq] at hval ⊢
      rw [hval]
  | cons g gs ih =>
      intro acc mid acc' h0 h1 h2 hval
      have hs' : (cellSrcB g.l && cellSrcB g.r) = true ∧
          gs.all (fun g => cellSrcB g.l && cellSrcB g.r) = true := by
        simpa [List.all_cons] using hsrc
      obtain ⟨hg1, hgtail⟩ := hs'
      obtain ⟨hl, hr⟩ := (Bool.and_eq_true ..).mp hg1
      simp only [evalList] at hval
      obtain ⟨v, hgv, hval'⟩ := Option.bind_eq_some_iff.mp hval
      simp only [List.map_cons, evalList]
      rw [gateEval_rewire x acc mid s0 s1 s2 c0 c1 c2 (h0 mid) (h1 mid) (h2 mid) g hl hr,
        hgv, opt_some_bind]
      have := ih hgtail acc (mid ++ [v]) acc' h0 h1 h2 hval'
      simpa [List.append_assoc] using this

/-! ## §2 单格 9 门的输出表与它的第 8 号门

`blockOut c heq h` = 9 门在三位输入下的**全部**输出（9 个）。
`blockOut_spec`：长度 9，末位 = `if h then c else if heq then !c else c`（直接由 `cellDag_eval`）。 -/

/-- 9 门在三位输入 `(c, heq, h)` 下的全部 9 个门输出。 -/
def blockOut (c heq h : Bool) : List Bool :=
  (DagModel.evalList (threeBits c heq h) [] PvsNP.CellDag.cellDag.gates).getD []

/-- `cellDag.evalFin` 的求值链 = `evalList` 接 `getLast?`。 -/
theorem evalFin_bind (c heq h : Bool) :
    (DagModel.evalList (threeBits c heq h) []
        PvsNP.CellDag.cellDag.gates).bind List.getLast? =
      some (if h then c else if heq then !c else c) := by
  have h := PvsNP.CellDag.cellDag_eval c heq h
  unfold Dag.evalFin Dag.eval Dag.evalAux at h
  rw [DagCompile.extend_prevBits] at h
  exact h

/-- 9 门求值 = `blockOut`（不是 `getD` 的「假值」，是等式）。 -/
theorem evalList_cellDag (c heq h : Bool) :
    DagModel.evalList (threeBits c heq h) []
        PvsNP.CellDag.cellDag.gates = some (blockOut c heq h) := by
  obtain ⟨l, hl, -⟩ := Option.bind_eq_some_iff.mp (evalFin_bind c heq h)
  unfold blockOut
  rw [hl]
  rfl

/-- **`blockOut` 的两条硬性质**：长度 9，末位是局部一步规则。 -/
theorem blockOut_spec (c heq h : Bool) :
    (blockOut c heq h).length = 9 ∧
    (blockOut c heq h).getLast? = some (if h then c else if heq then !c else c) := by
  obtain ⟨l, hl, hlast⟩ := Option.bind_eq_some_iff.mp (evalFin_bind c heq h)
  have hlen : l.length = 9 := by
    have := DagModel.evalList_length (threeBits c heq h)
      PvsNP.CellDag.cellDag.gates [] l hl
    simpa [PvsNP.CellDag.cellDag_size] using this
  constructor
  · unfold blockOut; rw [hl]; simpa using hlen
  · unfold blockOut; rw [hl]; simpa using hlast

/-! ## §3 第 `ℓ` 层第 `i` 格：具体输入、输出表、输出门 -/

/-- 第 `ℓ` 层第 `i` 格那 9 门在真实轨迹下的 9 个输出。 -/
def blockAt (t ℓ i : ℕ) : List Bool :=
  blockOut (cellAt demo demoCfg ℓ (posAt t i))
    (decide (headAt demo demoCfg ℓ = posAt t i))
    (decide (demo.halted (demo.run ℓ demoCfg)))

/-- 每格 9 门。 -/
theorem blockAt_length (t ℓ i : ℕ) : (blockAt t ℓ i).length = 9 :=
  (blockOut_spec _ _ _).1

/-- **单块不变（验收 1）**：第 8 号门（输出门）= `cellAt (ℓ+1) (posAt t i)`。 -/
theorem blockAt_get8 (t ℓ i : ℕ) :
    (blockAt t ℓ i)[8]? = some (cellAt demo demoCfg (ℓ + 1) (posAt t i)) := by
  obtain ⟨hlen, hlast⟩ := blockOut_spec (cellAt demo demoCfg ℓ (posAt t i))
    (decide (headAt demo demoCfg ℓ = posAt t i))
    (decide (demo.halted (demo.run ℓ demoCfg)))
  have hif : (if decide (demo.halted (demo.run ℓ demoCfg)) then cellAt demo demoCfg ℓ (posAt t i)
      else if decide (headAt demo demoCfg ℓ = posAt t i) then !cellAt demo demoCfg ℓ (posAt t i)
      else cellAt demo demoCfg ℓ (posAt t i)) = cellAt demo demoCfg (ℓ + 1) (posAt t i) := by
    rw [PvsNP.CellDag.cellAt_succ_demo]
    by_cases hh : demo.halted (demo.run ℓ demoCfg)
    · simp [hh]
    · by_cases hp : headAt demo demoCfg ℓ = posAt t i
      · simp [hh, hp]
      · simp [hh, hp]
  have h8 : (8 : ℕ) = (blockAt t ℓ i).length - 1 := by rw [blockAt_length]
  rw [h8, ← List.getLast?_eq_getElem?]
  unfold blockAt
  rw [hlast, hif]

/-! ## §4 `inpAt` 的两条算术：头 one-hot 位与停机位 -/

/-- 第 `ℓ` 层第 `i` 格的头 one-hot 位 = `decide (headAt ℓ = posAt i)`。 -/
theorem inpAt_head (t ℓ i : ℕ) (hi : i < width t) :
    inpAt t (headVarBase t ℓ + i) = decide (headAt demo demoCfg ℓ = posAt t i) := by
  have hdiv : (ℓ * (width t + 1) + i) / (width t + 1) = ℓ := by
    rw [Nat.mul_comm ℓ (width t + 1), Nat.mul_add_div (by omega : 0 < width t + 1),
      Nat.div_eq_of_lt (by omega : i < width t + 1), Nat.add_zero]
  have hmod : (ℓ * (width t + 1) + i) % (width t + 1) = i := by
    rw [Nat.mul_comm ℓ (width t + 1), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : i < width t + 1)]
  unfold inpAt headVarBase
  split
  · omega
  · dsimp only
    rw [show width t + ℓ * (width t + 1) + i - width t = ℓ * (width t + 1) + i by omega]
    rw [hdiv, hmod]
    split
    · rfl
    · omega

/-- 第 `ℓ` 层的停机位 = `decide (halted ℓ)`。 -/
theorem inpAt_halt (t ℓ : ℕ) :
    inpAt t (haltVar t ℓ) = decide (demo.halted (demo.run ℓ demoCfg)) := by
  have hdiv : (ℓ * (width t + 1) + width t) / (width t + 1) = ℓ := by
    rw [Nat.mul_comm ℓ (width t + 1), Nat.mul_add_div (by omega : 0 < width t + 1),
      Nat.div_eq_of_lt (by omega : width t < width t + 1), Nat.add_zero]
  have hmod : (ℓ * (width t + 1) + width t) % (width t + 1) = width t := by
    rw [Nat.mul_comm ℓ (width t + 1), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : width t < width t + 1)]
  unfold inpAt haltVar headVarBase
  split
  · omega
  · dsimp only
    rw [show width t + ℓ * (width t + 1) + width t - width t = ℓ * (width t + 1) + width t
      by omega]
    rw [hdiv, hmod]
    split
    · omega
    · rfl

/-! ## §5 `block_eval`：单块（验收 1 的主体） -/

/-- **验收 1（主体）**：在第 `ℓ` 层第 `i` 格那 9 门上求值（前缀 `acc` 长度 = `layerOffset t ℓ i`），
    得到 `acc ++ blockAt t ℓ i`。 -/
theorem block_eval (t ℓ i : ℕ) (acc : List Bool)
    (hacc : acc.length = layerOffset t ℓ i)
    (hprev : ∀ mid, srcEval (inpAt t) (acc ++ mid) (prevSrc t ℓ i) =
      some (cellAt demo demoCfg ℓ (posAt t i)))
    (hhead : ∀ mid, srcEval (inpAt t) (acc ++ mid) (.var (headVarBase t ℓ + i)) =
      some (decide (headAt demo demoCfg ℓ = posAt t i)))
    (hhalt : ∀ mid, srcEval (inpAt t) (acc ++ mid) (.var (haltVar t ℓ)) =
      some (decide (demo.halted (demo.run ℓ demoCfg)))) :
    evalList (inpAt t) acc
        (cellBlock (layerOffset t ℓ i) (prevSrc t ℓ i)
          (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))) =
      some (acc ++ blockAt t ℓ i) := by
  have hb := evalList_block (inpAt t) (prevSrc t ℓ i) (.var (headVarBase t ℓ + i))
    (.var (haltVar t ℓ)) (cellAt demo demoCfg ℓ (posAt t i))
    (decide (headAt demo demoCfg ℓ = posAt t i))
    (decide (demo.halted (demo.run ℓ demoCfg)))
    PvsNP.CellDag.cellDag.gates cellDag_srcB acc [] (blockAt t ℓ i)
    hprev hhead hhalt (evalList_cellDag _ _ _)
  rw [← hacc]
  simpa [cellBlock] using hb

/-! ## §6 逐段拼接的下标算术（`flatMap` 定长块） -/

/-- **定长块 `flatMap` 的定位**：第 `n` 块的第 `j` 个 = `l[n]` 那一块的第 `j` 个。 -/
theorem getElem?_flatMap_blocks {α : Type} (l : List α) (f : α → List Bool) (k : ℕ)
    (hk : ∀ a, (f a).length = k) :
    ∀ (n j : ℕ), n < l.length → j < k →
      (l.flatMap f)[n * k + j]? = (l[n]?).bind (fun a => (f a)[j]?) := by
  induction l with
  | nil => intro n j hn; exact absurd hn (by simp)
  | cons a as ih =>
      intro n j hn hj
      cases n with
      | zero =>
          simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero]
          rw [opt_some_bind]
          rw [List.getElem?_append_left (by simpa [hk] using hj)]
      | succ q =>
          have hq : q < as.length := by simpa using hn
          have hka : (f a).length = k := hk a
          simp only [List.flatMap_cons, Nat.succ_mul, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by rw [hka]; omega)]
          rw [hka]
          rw [show q * k + k + j - k = q * k + j by omega]
          exact ih q j hq hj

/-! ## §7 层求值：`layerVals` 与逐格归纳 -/

/-- 第 `ℓ` 层全部格子的 9 门输出（按格序拼接）。 -/
def layerVals (t ℓ : ℕ) : List Bool :=
  (List.range (width t)).flatMap (fun i => blockAt t ℓ i)

/-- 前 `k` 格共 `9k` 个输出。 -/
theorem flatMap_blockAt_length (t ℓ k : ℕ) :
    ((List.range k).flatMap (fun i => blockAt t ℓ i)).length = 9 * k := by
  simp [List.length_flatMap, blockAt_length, List.sum_replicate, Nat.mul_comm]

/-- 一整层 `9 · (2t+1)` 个输出。 -/
theorem layerVals_length (t ℓ : ℕ) : (layerVals t ℓ).length = 9 * width t := by
  simp [layerVals, List.length_flatMap, blockAt_length, List.sum_replicate, Nat.mul_comm]

/-- **逐格归纳**：给前缀 `acc`（长度 = `ℓ·(2t+1)·9`）与本层「上一时刻」读数，
    跑完本层前 `k` 格，得到 `acc ++ 前 k 格的 9 门输出`。 -/
theorem layer_cells_eval (t ℓ : ℕ) :
    ∀ (k : ℕ), k ≤ width t → ∀ (acc : List Bool), acc.length = ℓ * width t * 9 →
      (∀ (i : ℕ), i < width t → ∀ mid,
        srcEval (inpAt t) (acc ++ mid) (prevSrc t ℓ i) =
          some (cellAt demo demoCfg ℓ (posAt t i))) →
      evalList (inpAt t) acc ((List.range k).flatMap (fun i =>
          cellBlock (layerOffset t ℓ i) (prevSrc t ℓ i)
            (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ)))) =
        some (acc ++ (List.range k).flatMap (fun i => blockAt t ℓ i)) := by
  intro k
  induction k with
  | zero =>
      intro _ acc hacc hprev
      have h1 : List.range 0 = ([] : List ℕ) := by decide
      rw [h1]
      simp only [List.flatMap_nil, List.append_nil, evalList]
  | succ k ih =>
      intro hk acc hacc hprev
      have hlen1 : ((List.range k).flatMap (fun i => blockAt t ℓ i)).length = 9 * k :=
        flatMap_blockAt_length t ℓ k
      have hacc1 : (acc ++ (List.range k).flatMap (fun i => blockAt t ℓ i)).length =
          layerOffset t ℓ k := by
        rw [List.length_append, hacc, hlen1]
        unfold layerOffset
        omega
      have hprev1 : ∀ (i : ℕ), i < width t → ∀ mid,
          srcEval (inpAt t) ((acc ++ (List.range k).flatMap (fun i => blockAt t ℓ i)) ++ mid)
            (prevSrc t ℓ i) = some (cellAt demo demoCfg ℓ (posAt t i)) := by
        intro i hi mid
        rw [List.append_assoc]
        exact hprev i hi ((List.range k).flatMap (fun i => blockAt t ℓ i) ++ mid)
      rw [List.range_succ, List.flatMap_append, evalList_append, ih (by omega) acc hacc hprev]
      simp only [opt_some_bind, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [block_eval t ℓ k (acc ++ (List.range k).flatMap (fun i => blockAt t ℓ i)) hacc1
        (hprev1 k (by omega))
        (fun mid => by
          simp only [srcEval]
          exact congrArg some (inpAt_head t ℓ k (by omega)))
        (fun mid => by
          simp only [srcEval]
          exact congrArg some (inpAt_halt t ℓ))]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]

/-! ## §8 前 `k` 层整段求值（对 `k` 归纳） -/

/-- 前 `n` 层共 `n · 9(2t+1)` 个输出。 -/
theorem flatMap_layerVals_length (t n : ℕ) :
    ((List.range n).flatMap (fun ℓ => layerVals t ℓ)).length = n * (9 * width t) := by
  simp [List.length_flatMap, layerVals_length, List.sum_replicate]

/-- 第 `m` 层第 `i` 格的输出门（第 8 号门）= `cellAt (m+1) (posAt i)`。 -/
theorem read_layerVals (t m i : ℕ) (hi : i < width t) :
    (layerVals t m)[i * 9 + 8]? = some (cellAt demo demoCfg (m + 1) (posAt t i)) := by
  have hj8 : i * 9 + 8 < 9 * width t := by
    have h1 : i * 9 + 8 < (i + 1) * 9 := by rw [Nat.mul_succ]; omega
    have h2 : (i + 1) * 9 ≤ width t * 9 := Nat.mul_le_mul_right 9 (by omega)
    calc i * 9 + 8 < (i + 1) * 9 := h1
      _ ≤ width t * 9 := h2
      _ = 9 * width t := by rw [Nat.mul_comm]
  unfold layerVals
  rw [getElem?_flatMap_blocks (List.range (width t)) (fun a => blockAt t m a) 9
    (blockAt_length t m) i 8 (by simpa using hi) (by omega)]
  rw [List.getElem?_range (by simpa using hi), opt_some_bind]
  exact blockAt_get8 t m i

/-- 前 `n+1` 层里，第 `n` 层第 `j` 格的输出门。 -/
theorem read_layers (t n j : ℕ) (hj : j < width t) :
    ((List.range (n + 1)).flatMap (fun ℓ => layerVals t ℓ))[
        n * (9 * width t) + (j * 9 + 8)]? =
      some (cellAt demo demoCfg (n + 1) (posAt t j)) := by
  have hj8 : j * 9 + 8 < 9 * width t := by
    have h1 : j * 9 + 8 < (j + 1) * 9 := by rw [Nat.mul_succ]; omega
    have h2 : (j + 1) * 9 ≤ width t * 9 := Nat.mul_le_mul_right 9 (by omega)
    calc j * 9 + 8 < (j + 1) * 9 := h1
      _ ≤ width t * 9 := h2
      _ = 9 * width t := by rw [Nat.mul_comm]
  rw [getElem?_flatMap_blocks (List.range (n + 1)) (fun ℓ => layerVals t ℓ) (9 * width t)
    (layerVals_length t) n (j * 9 + 8) (by simp) hj8]
  rw [List.getElem?_range (by simp), opt_some_bind]
  exact read_layerVals t n j hj

/-! ## §9 上一层的输出作为本层的输入 -/

/-- `prevSrc` 在 `ℓ = 0` 处就是输入变量 `i`。 -/
theorem prevSrc_zero (t i : ℕ) : prevSrc t 0 i = .var i := rfl

/-- `prevSrc` 在 `ℓ = m+1` 处指向前一层第 `i` 格的第 8 号门。 -/
theorem prevSrc_succ (t m i : ℕ) :
    prevSrc t (m + 1) i = .gate (m * width t * 9 + i * 9 + 8) := by
  simp [prevSrc]


/-- **上一层的输出作为本层的输入**：前缀里第 `k` 层第 `i` 格的输出门读出 `cellAt k (posAt i)`。 -/
theorem prevSrc_at_prefix (t k i : ℕ) (hi : i < width t) :
    ∀ mid, srcEval (inpAt t) (((List.range k).flatMap (fun ℓ => layerVals t ℓ)) ++ mid)
      (prevSrc t k i) = some (cellAt demo demoCfg k (posAt t i)) := by
  cases k with
  | zero =>
      intro mid
      rw [prevSrc_zero]
      simp only [srcEval]
      rw [show inpAt t i = cellAt demo demoCfg 0 (posAt t i) by simp [inpAt, hi]]
  | succ m =>
      intro mid
      have hj8 : i * 9 + 8 < 9 * width t := by
        have h1 : i * 9 + 8 < (i + 1) * 9 := by rw [Nat.mul_succ]; omega
        have h2 : (i + 1) * 9 ≤ width t * 9 := Nat.mul_le_mul_right 9 (by omega)
        calc i * 9 + 8 < (i + 1) * 9 := h1
          _ ≤ width t * 9 := h2
          _ = 9 * width t := by rw [Nat.mul_comm]
      have hjlen : m * width t * 9 + i * 9 + 8 <
          ((List.range (m + 1)).flatMap (fun ℓ => layerVals t ℓ)).length := by
        rw [flatMap_layerVals_length]
        have he : m * width t * 9 = m * (9 * width t) := by ring
        have hstep : (m + 1) * (9 * width t) = m * (9 * width t) + 9 * width t := by
          rw [Nat.succ_mul, Nat.add_comm]
        rw [he, hstep]
        omega
      have hidx : m * width t * 9 + i * 9 + 8 = m * (9 * width t) + (i * 9 + 8) := by ring
      rw [prevSrc_succ]
      simp only [srcEval]
      rw [List.getElem?_append_left hjlen, hidx]
      rw [getElem?_flatMap_blocks (List.range (m + 1)) (fun ℓ => layerVals t ℓ) (9 * width t)
        (layerVals_length t) m (i * 9 + 8) (by simp) hj8]
      rw [List.getElem?_range (by simp), opt_some_bind]
      exact read_layerVals t m i hi

/-- 前缀 `k` 层那一段求值 = 逐层 9 门的显式列表。 -/
theorem prefix_eval (t : ℕ) :
    ∀ k, evalList (inpAt t) [] ((List.range k).flatMap (layerGates t)) =
      some ((List.range k).flatMap (fun ℓ => layerVals t ℓ)) := by
  intro k
  induction k with
  | zero =>
      have h1 : List.range 0 = ([] : List ℕ) := by decide
      rw [h1]
      simp only [List.flatMap_nil, evalList]
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, evalList_append, ih]
      simp only [opt_some_bind, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hlen : ((List.range k).flatMap (fun ℓ => layerVals t ℓ)).length = k * width t * 9 := by
        rw [flatMap_layerVals_length]
        have he : k * (9 * width t) = k * width t * 9 := by ring
        exact he
      rw [show layerGates t k = (List.range (width t)).flatMap (fun i =>
          cellBlock (layerOffset t k i) (prevSrc t k i)
            (.var (headVarBase t k + i)) (.var (haltVar t k))) from rfl]
      rw [layer_cells_eval t k (width t) (le_refl _) _ hlen
        (fun i hi mid => prevSrc_at_prefix t k i hi mid)]
      simp only [layerVals, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]

/-! ## §10 层不变式（验收 2）与一般整行（验收 3） -/

/-- **验收 2（核心，任意 `t`、任意 `ℓ`）**：跑完第 `0..ℓ-1` 层后，
    第 `ℓ` 层第 `j` 格的输出门读出 `cellAt ℓ (posAt t j)`。 -/
theorem layer_inv (t ℓ j : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ t) (hj : j < width t) :
    (evalList (inpAt t) [] ((List.range ℓ).flatMap (layerGates t))).bind
      (fun vs => vs[(ℓ - 1) * width t * 9 + j * 9 + 8]?) =
    some (cellAt demo demoCfg ℓ (posAt t j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [prefix_eval]
  simp only [opt_some_bind]
  rw [show (n + 1 - 1) * width t * 9 + j * 9 + 8 = n * (9 * width t) + (j * 9 + 8) by
    rw [Nat.add_sub_cancel]; ring]
  exact read_layers t n j hj

/-- **验收 3（收口，任意 `t ≥ 1`、任意 `j < 2t+1`）**：整行读数 = `cellAt t (-t+j)`。 -/
theorem row_general (t j : ℕ) (ht : 1 ≤ t) (hj : j < width t) :
    rowOut t j = some (cellAt demo demoCfg t (-(t : ℤ) + (j : ℤ))) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  unfold rowOut cellOutIdx
  rw [show (n + 1 - 1) * width (n + 1) * 9 + j * 9 + 8
      = n * (9 * width (n + 1)) + (j * 9 + 8) by rw [Nat.add_sub_cancel]; ring]
  rw [show (fullDag (n + 1)).gates
      = (List.range (n + 1)).flatMap (layerGates (n + 1)) from rfl, prefix_eval]
  simp only [opt_some_bind]
  rw [read_layers (n + 1) n j hj]
  simp [posAt]

/-! ## §11 数字 -/

-- 门数：27 / 90 / 189，与 9t(2t+1) 逐列相等
#eval [(fullDag 1).gates.length, (fullDag 2).gates.length, (fullDag 3).gates.length]
#eval [9 * 1 * (2 * 1 + 1), 9 * 2 * (2 * 2 + 1), 9 * 3 * (2 * 3 + 1)]
-- 整行读数（t = 1 三格、t = 2 五格）对照 cellAt
#eval [rowOut 1 0, rowOut 1 1, rowOut 1 2]
#eval [cellAt demo demoCfg 1 (-1), cellAt demo demoCfg 1 0, cellAt demo demoCfg 1 1]
#eval [rowOut 2 0, rowOut 2 1, rowOut 2 2, rowOut 2 3, rowOut 2 4]
#eval [cellAt demo demoCfg 2 (-2), cellAt demo demoCfg 2 (-1), cellAt demo demoCfg 2 0,
        cellAt demo demoCfg 2 1, cellAt demo demoCfg 2 2]

theorem twentyseven_ne_nine : (27 : ℕ) ≠ 9 := by decide
theorem ninety_ne_twentyseven : (90 : ℕ) ≠ 27 := by decide
theorem sizes_123 : [(fullDag 1).gates.length, (fullDag 2).gates.length,
    (fullDag 3).gates.length] = [27, 90, 189] := by
  rw [fullDag_size 1, fullDag_size 2, fullDag_size 3]

end PvsNP.SpaceTimeLayerInv

#print axioms PvsNP.SpaceTimeLayerInv.block_eval
#print axioms PvsNP.SpaceTimeLayerInv.layer_inv
#print axioms PvsNP.SpaceTimeLayerInv.row_general
#print axioms PvsNP.SpaceTimeLayerInv.prefix_eval
#print axioms PvsNP.SpaceTimeLayerInv.sizes_123
