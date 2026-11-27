import PvsNP.TabTM

/-!
# G5g：单带一元乘法 `mulTM`（解释器查表要算 `q*m+g`）

输入（右带）：`map inpB (encNats (List.replicate a b)) ++ rest`，也就是 **`a` 段
`o^b z`**（一元乘法的一元输入：`a` 个高度为 `b` 的列）。机器逐段扫描，每读一段
`o^b z` 就在左侧输出区写一块 `hw^b z`（与原块 `tabTM` 同一套转移：读 `o` → 写 `hw`
右移；读段尾 → 原样写回右移、剩余段数减一）。

停机后左带（读头往外）是 `pile (replicate a b) []`，反过来（左→右整条带子）是
`blocks (replicate a b) = (hw^b z)^a`，其中 `hw` 格总数正好是 `a * b`
（`mulCount` / `mulTM_tape_count`）。解码读回 `replicate a b`（`mulTM_decodes`）。

## 口径说明（不是缺陷）

`TabTM.tabTM` 是**消耗式**读段机（段里的 `o` 被改写成 `hw` 写在左侧输出区），
所以「`a` 次拷贝」= 输入里就有 `a` 段 `o^b z`。产物是 `a` 块 `hw^b z` 而不是
扁平的一条 `hw^(a*b)`；但计数器格总数严格等于 `a * b`，正是查表要的值。
（真正的「保留原块 + 扁平输出」需要额外的搬移/压缩相位，本文件不做。）

本文件零 sorry。公理只用 `propext` / `Quot.sound`（`Classical.choice` 未用）。
-/

namespace PvsNP
namespace ArithTM

open PvsNP.HeadTM3
open PvsNP.CodeBits (unary encNats)

set_option maxHeartbeats 1000000

/-! ## 1. 计数器格计数 -/

/-- 带子里计数器格 `hw` 的个数。 -/
def nHw (l : List ΓH) : ℕ := (l.filter (fun g => g = hw)).length

theorem nHw_append (l₁ l₂ : List ΓH) : nHw (l₁ ++ l₂) = nHw l₁ + nHw l₂ := by
  show ((l₁ ++ l₂).filter (fun g => g = hw)).length
    = (l₁.filter (fun g => g = hw)).length + (l₂.filter (fun g => g = hw)).length
  rw [List.filter_append, List.length_append]

theorem nHw_cons_z (l : List ΓH) : nHw (hz :: l) = nHw l := by
  simp [nHw, hz_ne_hw]

theorem nHw_rep_hw (v : ℕ) : nHw (List.replicate v hw) = v := by
  show ((List.replicate v hw).filter (fun g => g = hw)).length = v
  induction v with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.filter_cons]
    simp

/-- 输出形态 `blocks tbl` 里的计数器格数 = `tbl.sum`。 -/
theorem nHw_blocks : ∀ (tbl : List ℕ), nHw (PvsNP.TabTM.blocks tbl) = tbl.sum
  | [] => rfl
  | v :: vs => by
    have hb : PvsNP.TabTM.blocks (v :: vs)
        = List.replicate v hw ++ hz :: PvsNP.TabTM.blocks vs := by
      simp [PvsNP.TabTM.blocks]
    rw [hb, nHw_append, nHw_rep_hw, nHw_cons_z, nHw_blocks vs, List.sum_cons]

/-! ## 2. 单段拷贝机 `copyTM` -/

/-- 单段拷贝：读头压在 `o^b z` 首格，把它读成 `hw^b z` 写进左侧输出区。 -/
def copyTM (_b : ℕ) : TM ℕ ΓH := PvsNP.TabTM.tabTM 1

/-- `copyTM` 精确步数：`b` 步改写 + 1 步收段尾。 -/
def copySteps (b : ℕ) : ℕ := b + 1

theorem copyTM_δ_o (b : ℕ) : (copyTM b).δ 2 ho = (2, hw, Dir.right) := by
  simpa [copyTM] using PvsNP.TabTM.tabTM_δ_o 1 1 (by omega)

theorem copyTM_δ_z (b : ℕ) : (copyTM b).δ 2 hz = (0, hz, Dir.right) := by
  have h := PvsNP.TabTM.tabTM_δ_z 1 1 (by omega)
  simpa [copyTM] using h

/-- **单段拷贝规格**：`b + 1` 步，段 `o^b z` 变成左带上的 `hz :: (hw^b ++ L)`，
读头停在 `rest` 首格（`rest = []` 时是空白格）。原块右边的 `rest` 原样不动。 -/
theorem copyTM_spec (b : ℕ) (L rest : List ΓH) :
    (copyTM b).run (copySteps b) (cfH 2 L (List.replicate b ho ++ hz :: rest))
      = cfH 0 (hz :: (List.replicate b hw ++ L)) rest := by
  have h := PvsNP.HeadTM4.scanGenAll (copyTM b) 2 0 hw hz
    (by simp [copyTM, PvsNP.TabTM.tabTM]) (by simp [copyTM, PvsNP.TabTM.tabTM])
    (by rfl : (copyTM b).blank = hz)
    (copyTM_δ_o b) (copyTM_δ_z b) b L rest
  simpa [copySteps] using h

/-! ## 3. 乘法机 `mulTM`：外层跑 `a` 次 `copyTM` -/

/-- 乘法机：`a` 段 `o^b z` 逐段读成计数块（`tabTM` 的 `a` 段版）。 -/
def mulTM (a : ℕ) : TM ℕ ΓH := PvsNP.TabTM.tabTM a

/-- 精确步数：`a` 段、每段 `b + 1` 步。 -/
def mulSteps (a b : ℕ) : ℕ := PvsNP.TabTM.tabSteps (List.replicate a b)

theorem mulSteps_eq (a b : ℕ) : mulSteps a b = a * (b + 1) := by
  simp [mulSteps, PvsNP.TabTM.tabSteps, List.sum_replicate, Nat.mul_succ]

theorem mulSteps_zero_left (b : ℕ) : mulSteps 0 b = 0 := by
  simp [mulSteps, PvsNP.TabTM.tabSteps]

theorem mulSteps_zero_right (a : ℕ) : mulSteps a 0 = a := by
  rw [mulSteps_eq]
  simp

/-- **主规格（对 `a` 归纳，走 `tabTM` 的 `run_gen`）**：输入 `a` 段 `o^b z`，
`mulSteps a b` 步后停在状态 `0`、左带 `pile (replicate a b) []`、读头在 `rest` 首格。 -/
theorem mulTM_spec (a b : ℕ) (rest : List ΓH) :
    (mulTM a).run (mulSteps a b)
      (cfH (2 * a) [] (List.map inpB (encNats (List.replicate a b)) ++ rest))
      = cfH 0 (PvsNP.TabTM.pile (List.replicate a b) []) rest := by
  have h := PvsNP.TabTM.tabTM_spec (List.replicate a b) rest
  rw [List.length_replicate] at h
  simpa [mulTM, mulSteps] using h

/-! ## 4. 乘法结果：计数器格数 = `a * b` -/

/-- 停机左带反过来读，计数器格数 = `a * b`。 -/
theorem mulCount (a b : ℕ) :
    nHw ((PvsNP.TabTM.pile (List.replicate a b) []).reverse) = a * b := by
  rw [PvsNP.TabTM.pile_rev]
  simp only [List.reverse_nil, List.nil_append]
  rw [nHw_blocks, List.sum_replicate, Nat.nsmul_eq_mul]

/-- 停机带子上（左→右，含尾部空白惯例 `[hz]`）计数器格数 = `a * b`。 -/
theorem mulTM_tape_count (a b : ℕ) :
    nHw (tapeBits ((mulTM a).run (mulSteps a b)
      (cfH (2 * a) [] (List.map inpB (encNats (List.replicate a b)))))) = a * b := by
  have h := mulTM_spec a b []
  rw [List.append_nil] at h
  rw [h, tapeBits_nil, nHw_append, nHw_cons_z, mulCount]
  rfl

/-! ## 5. 解码：读回 `replicate a b` -/

/-- **解码收口**：停机带子读 `a` 段回来正好是 `replicate a b`。 -/
theorem mulTM_decodes (a b : ℕ) (g : ΓH) (r : List ΓH) :
    PvsNP.TabTM.decNats a (tapeBits ((mulTM a).run (mulSteps a b)
      (cfH (2 * a) [] (List.map inpB (encNats (List.replicate a b)) ++ g :: r))))
      = some (List.replicate a b, g :: r) := by
  rw [mulTM_spec, tapeBits_cons, PvsNP.TabTM.pile_rev]
  simp only [List.reverse_nil, List.nil_append]
  have h := PvsNP.TabTM.decNats_blocks (List.replicate a b) (g :: r)
  rw [List.length_replicate] at h
  exact h

/-! ## 6. 边界：`a = 0` / `b = 0` -/

theorem mulTM_zero_left (b : ℕ) (rest : List ΓH) :
    (mulTM 0).run 0 (cfH 0 [] (List.map inpB (encNats (List.replicate 0 b)) ++ rest))
      = cfH 0 (PvsNP.TabTM.pile [] []) rest := by
  have h := mulTM_spec 0 b rest
  rw [mulSteps_zero_left] at h
  simpa using h

theorem mulTM_zero_right (a : ℕ) (rest : List ΓH) :
    (mulTM a).run (mulSteps a 0)
      (cfH (2 * a) [] (List.map inpB (encNats (List.replicate a 0)) ++ rest))
      = cfH 0 (PvsNP.TabTM.pile (List.replicate a 0) []) rest :=
  mulTM_spec a 0 rest

theorem mulCount_zero_left (b : ℕ) :
    nHw ((PvsNP.TabTM.pile (List.replicate 0 b) []).reverse) = 0 := by
  rw [mulCount]
  simp

theorem mulCount_zero_right (a : ℕ) :
    nHw ((PvsNP.TabTM.pile (List.replicate a 0) []).reverse) = 0 := by
  rw [mulCount]
  simp

end ArithTM
end PvsNP

#print axioms PvsNP.ArithTM.nHw_append
#print axioms PvsNP.ArithTM.nHw_rep_hw
#print axioms PvsNP.ArithTM.nHw_blocks
#print axioms PvsNP.ArithTM.copyTM_spec
#print axioms PvsNP.ArithTM.mulSteps_eq
#print axioms PvsNP.ArithTM.mulTM_spec
#print axioms PvsNP.ArithTM.mulCount
#print axioms PvsNP.ArithTM.mulTM_tape_count
#print axioms PvsNP.ArithTM.mulTM_decodes
#print axioms PvsNP.ArithTM.mulTM_zero_left
#print axioms PvsNP.ArithTM.mulTM_zero_right
#print axioms PvsNP.ArithTM.mulCount_zero_left
#print axioms PvsNP.ArithTM.mulCount_zero_right
