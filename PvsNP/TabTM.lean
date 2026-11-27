import PvsNP.HeadTM4
import PvsNP.CodeOracle

/-!
# G5f：表段读取机 `tabTM`（把一串一元数改写成计数块）

输入（右带）：`map inpB (encNats tbl) ++ rest`，也就是每段 `o^v z`（`unary v = 1^v 0` 的
`map inpB` 像，`v = 0` 时是空段 `[hz]`）。机器**逐段**扫描：段里的 `o` 改写成计数格 `hw`，
段尾 `hz` 原样写回，然后右移进入下一段；全部读完即停机，读头停在 `rest` 首格（`rest = []`
时停在空白格上）。

停机后左带（从读头往外）是 `pile tbl []`；**反过来**（左→右的整条带子）正好是
`blocks tbl = hw^{v₁} z hw^{v₂} z …`，与输入段一一对应。

## 为什么机器带「剩余段数」

`unary 0 = [false]`，所以 `encNats [0] = [false]` 与 `encNats [] = []` 在带子上**不可区分**
（`hz` 既是段终止符又是空白）。这与 `CodeBits.parseNs` 必须带段数 `E` 是同一件事。
因此机器把「还剩几段」编进状态：状态 `2c` 表示还要读 `c` 段，状态 `0` 停机
（`accept = reject = 0`）。`tabTM N` 的 `N` 只进 `start = 2*N`，转移函数 `tabδ` 与 `N` 无关。

步数：每段 `v` 用 `v + 1` 步（`v` 步改写 + 1 步收段尾），共 `tabSteps tbl = tbl.sum + tbl.length`。

本文件零 sorry，公理只用 `propext` / `Quot.sound`（`Classical.choice` 未用）。
-/

namespace PvsNP
namespace TabTM

open PvsNP.HeadTM3
open PvsNP.CodeBits (unary encNats)

set_option maxHeartbeats 1000000

/-! ## 1. 形态定义（输入侧 `segs` / 输出侧 `blocks` / 停机左带 `pile`） -/

/-- 输入侧形态：`tbl` 的每项写成一段 `o^v z`。 -/
def segs (tbl : List ℕ) : List ΓH :=
  tbl.foldr (fun v acc => List.replicate v ho ++ hz :: acc) []

/-- 输出侧形态：`tbl` 的每项写成计数块 `hw^v z`（左→右）。 -/
def blocks (tbl : List ℕ) : List ΓH :=
  tbl.foldr (fun v acc => List.replicate v hw ++ hz :: acc) []

/-- 停机左带（读头往外）。倒过来就是 `blocks`（见 `pile_rev`）。 -/
def pile (tbl : List ℕ) (L : List ΓH) : List ΓH :=
  tbl.foldl (fun L v => hz :: (List.replicate v hw ++ L)) L

/-- 精确步数：`Σ (v + 1)`。 -/
def tabSteps (tbl : List ℕ) : ℕ := tbl.sum + tbl.length

theorem sum_map_succ : ∀ (l : List ℕ), (l.map (fun v => v + 1)).sum = l.sum + l.length
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_succ vs]
    omega

/-! ## 2. 机器：状态 `2c`（还剩 `c` 段），`0` 停机 -/

/-- 转移：停机态外，读 `o` 记成 `hw` 右移（留在同一计数态），否则（段尾）写回并右移、
剩余段数减一。 -/
def tabδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then (0, g, Dir.stay)
  else if g = ho then (q, hw, Dir.right)
  else (q - 2, g, Dir.right)

/-- `tabTM N`：从「还剩 `N` 段」开始。`N` 只进 `start`。 -/
def tabTM (N : ℕ) : TM ℕ ΓH where
  start := 2 * N
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := tabδ

theorem tabTM_δ_o (N c : ℕ) (hc : 0 < c) :
    (tabTM N).δ (2 * c) ho = (2 * c, hw, Dir.right) := by
  have h : 2 * c ≠ 0 := by omega
  simp [tabTM, tabδ, h]

theorem tabTM_δ_z (N c : ℕ) (hc : 0 < c) :
    (tabTM N).δ (2 * c) hz = (2 * (c - 1), hz, Dir.right) := by
  have h : 2 * c ≠ 0 := by omega
  have h2 : 2 * c - 2 = 2 * (c - 1) := by omega
  simp [tabTM, tabδ, h, h2]

/-! ## 3. 主循环：对段数归纳 -/

/-- **主循环**（对 `tbl` 归纳）：从状态 `2*|tbl|`、左带 `L`、右带 `segs tbl ++ rest` 出发，
`tabSteps tbl` 步后停在状态 `0`，左带 `pile tbl L`，读头在 `rest` 首格。 -/
theorem run_gen (M : TM ℕ ΓH) (hacc : M.accept = 0) (hrej : M.reject = 0)
    (hbl : M.blank = hz)
    (hδo : ∀ c, 0 < c → M.δ (2 * c) ho = (2 * c, hw, Dir.right))
    (hδz : ∀ c, 0 < c → M.δ (2 * c) hz = (2 * (c - 1), hz, Dir.right)) :
    ∀ (tbl : List ℕ) (L rest : List ΓH),
      M.run (tabSteps tbl) (cfH (2 * tbl.length) L (segs tbl ++ rest))
        = cfH 0 (pile tbl L) rest
  | [], L, rest => rfl
  | v :: vs, L, rest => by
    have hpos : 0 < vs.length + 1 := by omega
    have h1 : M.run (v + 1)
        (cfH (2 * (v :: vs).length) L (segs (v :: vs) ++ rest))
        = cfH (2 * vs.length) (hz :: (List.replicate v hw ++ L)) (segs vs ++ rest) := by
      have hlen : (v :: vs).length = vs.length + 1 := rfl
      rw [hlen]
      have hseg : segs (v :: vs) ++ rest
          = List.replicate v ho ++ hz :: (segs vs ++ rest) := by
        simp [segs]
      rw [hseg]
      exact PvsNP.HeadTM4.scanGenAll M (2 * (vs.length + 1)) (2 * vs.length) hw hz
        (by omega) (by omega) hbl (hδo (vs.length + 1) hpos)
        (hδz (vs.length + 1) hpos) v L (segs vs ++ rest)
    have h2 : M.run (tabSteps vs)
        (cfH (2 * vs.length) (hz :: (List.replicate v hw ++ L)) (segs vs ++ rest))
        = cfH 0 (pile vs (hz :: (List.replicate v hw ++ L))) rest :=
      run_gen M hacc hrej hbl hδo hδz vs (hz :: (List.replicate v hw ++ L)) rest
    have hsteps : tabSteps (v :: vs) = (v + 1) + tabSteps vs := by
      simp only [tabSteps, List.sum_cons, List.length_cons]
      omega
    rw [hsteps, TM.run_add (M := M), h1, h2]
    show cfH 0 (pile vs (hz :: (List.replicate v hw ++ L))) rest
      = cfH 0 (pile (v :: vs) L) rest
    rw [show pile (v :: vs) L = pile vs (hz :: (List.replicate v hw ++ L)) from by
      simp [pile]]

/-! ## 4. `pile` 反过来就是 `blocks` -/

theorem pile_rev : ∀ (tbl : List ℕ) (L : List ΓH),
    (pile tbl L).reverse = L.reverse ++ blocks tbl
  | [], L => by simp [pile, blocks]
  | v :: vs, L => by
    have ih := pile_rev vs (hz :: (List.replicate v hw ++ L))
    have hstep : pile (v :: vs) L = pile vs (hz :: (List.replicate v hw ++ L)) := by
      simp [pile]
    rw [hstep, ih]
    show (hz :: (List.replicate v hw ++ L)).reverse ++ blocks vs
      = L.reverse ++ blocks (v :: vs)
    simp [blocks, List.reverse_cons, List.append_assoc]

/-! ## 5. 对齐引理：`map inpB` 与 `unary` / `encNats` -/

theorem map_inpB_unary : ∀ (v : ℕ),
    List.map inpB (PvsNP.CodeBits.unary v) = List.replicate v ho ++ [hz]
  | 0 => by simp [PvsNP.CodeBits.unary, inpB]
  | v + 1 => by
    have h : PvsNP.CodeBits.unary (v + 1) = true :: PvsNP.CodeBits.unary v := by
      simp [PvsNP.CodeBits.unary, List.replicate_succ]
    rw [h, List.map_cons, map_inpB_unary v]
    show inpB true :: (List.replicate v ho ++ [hz]) = List.replicate (v + 1) ho ++ [hz]
    rw [List.replicate_succ]
    rfl

/-- **对齐**：`map inpB (encNats tbl)` 就是 `segs tbl`。 -/
theorem map_inpB_encNats : ∀ (tbl : List ℕ),
    List.map inpB (PvsNP.CodeBits.encNats tbl) = segs tbl
  | [] => rfl
  | v :: vs => by
    have h : PvsNP.CodeBits.encNats (v :: vs)
        = PvsNP.CodeBits.unary v ++ PvsNP.CodeBits.encNats vs := rfl
    rw [h, List.map_append, map_inpB_unary, map_inpB_encNats vs]
    show List.replicate v ho ++ [hz] ++ segs vs
      = List.replicate v ho ++ hz :: segs vs
    rw [List.append_assoc, List.singleton_append]

/-! ## 6. 解码：`decW` 连读 `E` 段 -/

/-- 连读 `E` 个计数块（每块 `hw^v z`，`decW` 读 `hw` 串、遇 `hz` 停）。 -/
def decNats : ℕ → List ΓH → Option (List ℕ × List ΓH)
  | 0, r => some ([], r)
  | E + 1, r =>
    (decW r).bind (fun p => (decNats E p.2).map (fun q => (p.1 :: q.1, q.2)))

theorem decNats_blocks : ∀ (tbl : List ℕ) (r : List ΓH),
    decNats tbl.length (blocks tbl ++ r) = some (tbl, r)
  | [], r => by simp [blocks, decNats]
  | v :: vs, r => by
    have h : blocks (v :: vs) ++ r = List.replicate v hw ++ hz :: (blocks vs ++ r) := by
      simp [blocks]
    rw [h, List.length_cons, decNats, decW_rep]
    simp only [Option.bind_some]
    rw [decNats_blocks vs r]
    rfl

/-! ## 7. 主交付 -/

/-- **主规格**：输入 `map inpB (encNats tbl) ++ rest`，`tabSteps tbl` 步停机（状态 `0`），
左带 `pile tbl []`，读头停在 `rest` 首格（`rest = []` 时是空白格）。 -/
theorem tabTM_spec (tbl : List ℕ) (rest : List ΓH) :
    (tabTM tbl.length).run (tabSteps tbl)
      (cfH (2 * tbl.length) [] (List.map inpB (PvsNP.CodeBits.encNats tbl) ++ rest))
      = cfH 0 (pile tbl []) rest := by
  rw [map_inpB_encNats]
  exact run_gen (tabTM tbl.length) rfl rfl rfl
    (fun c hc => tabTM_δ_o tbl.length c hc)
    (fun c hc => tabTM_δ_z tbl.length c hc) tbl [] rest

/-- **停机带子（左→右）**：`rest` 非空时正好是 `blocks tbl` 接上 `rest`（读头压在 `rest` 首格）。 -/
theorem tabTM_tape (tbl : List ℕ) (a : ΓH) (r : List ΓH) :
    tapeBits ((tabTM tbl.length).run (tabSteps tbl)
      (cfH (2 * tbl.length) [] (List.map inpB (PvsNP.CodeBits.encNats tbl) ++ a :: r)))
      = blocks tbl ++ a :: r := by
  rw [tabTM_spec, tapeBits_cons, pile_rev]
  simp

/-- 空尾版主规格（`rest = []`）。 -/
theorem tabTM_spec_nil (tbl : List ℕ) :
    (tabTM tbl.length).run (tabSteps tbl)
      (cfH (2 * tbl.length) [] (List.map inpB (PvsNP.CodeBits.encNats tbl)))
      = cfH 0 (pile tbl []) [] := by
  simpa using tabTM_spec tbl []

/-- 空尾：读头落在空白格上，带子末尾是 `[hz]`（`tapeBits_nil` 的惯例）。 -/
theorem tabTM_tape_nil (tbl : List ℕ) :
    tapeBits ((tabTM tbl.length).run (tabSteps tbl)
      (cfH (2 * tbl.length) [] (List.map inpB (PvsNP.CodeBits.encNats tbl))))
      = blocks tbl ++ [hz] := by
  rw [tabTM_spec_nil, tapeBits_nil, pile_rev]
  simp

/-- **解码收口**：停机带子读 `|tbl|` 段回来正好是 `tbl`（读头那格与 `rest` 原样保留）。 -/
theorem tabTM_decodes (tbl : List ℕ) (a : ΓH) (r : List ΓH) :
    decNats tbl.length (tapeBits ((tabTM tbl.length).run (tabSteps tbl)
      (cfH (2 * tbl.length) [] (List.map inpB (PvsNP.CodeBits.encNats tbl) ++ a :: r))))
      = some (tbl, a :: r) := by
  rw [tabTM_tape, decNats_blocks]

/-- 空尾版：`rest = []` 时解码结果尾部是 `[hz]`（与 `tapeBits_nil` 一致）。 -/
theorem tabTM_decode_nil (tbl : List ℕ) :
    decNats tbl.length (tapeBits ((tabTM tbl.length).run (tabSteps tbl)
      (cfH (2 * tbl.length) [] (List.map inpB (PvsNP.CodeBits.encNats tbl)))))
      = some (tbl, [hz]) := by
  rw [tabTM_tape_nil, decNats_blocks]

end TabTM
end PvsNP

#print axioms PvsNP.TabTM.sum_map_succ
#print axioms PvsNP.TabTM.tabTM_δ_o
#print axioms PvsNP.TabTM.tabTM_δ_z
#print axioms PvsNP.TabTM.run_gen
#print axioms PvsNP.TabTM.pile_rev
#print axioms PvsNP.TabTM.map_inpB_encNats
#print axioms PvsNP.TabTM.decNats_blocks
#print axioms PvsNP.TabTM.tabTM_spec
#print axioms PvsNP.TabTM.tabTM_spec_nil
#print axioms PvsNP.TabTM.tabTM_tape
#print axioms PvsNP.TabTM.tabTM_tape_nil
#print axioms PvsNP.TabTM.tabTM_decodes
#print axioms PvsNP.TabTM.tabTM_decode_nil
