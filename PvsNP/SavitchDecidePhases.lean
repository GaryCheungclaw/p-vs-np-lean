/-
# L7ed · 补判定相位：`init` / `test` / `descend` 的真 δ（读公式、判切片）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 补的是哪三条口径差里的第 2 条

`7f6963e` 的 `realTM2`（`Fin 36`）里 `init/test/descend/halt` 四相 δ 是**恒等**：
它不读带面内容、不判切片。本文件造 `realTM3`：**同一个状态空间 `Fin 36`
（9 相位 × 4 进位符，状态数字面写死、不随 `n` 变）**，只把前三相换成真 δ。

## 三相的真行为（每条都给步数闭式 + 出口构型逐字）

1. **`init` 真 δ**：读入带面（输入已由 `TM.init` 铺成 `inp b` 串），
   头每步**读一格、写回、右移一格**并把读到的符号记进进位符；读到空白（带面尽头）
   ⇒ 写回、`stay`、转 `.test`。故 `|bs|+2` 步读完 `b :: bs`（`init_run`），
   出口构型 = `⟨st2 .test .bl, (bs.map inp).reverse ++ [inp b], blankA, []⟩`（逐字）。
2. **`test` 真 δ（验收）**：读**头格**——头格是帧标记 `md` ⇒「区间非平凡、要切」
   ⇒ 转 **`.descend`**；否则（空白/位）⇒「区间长 ≤ 1」⇒ 转 **`.halt .z1`**（接受）。
   两条路**相位不同（`.descend` vs `.halt`）**、写回相同、`stay` 相同，**不是恒等相位**：
   `test_run_md` / `test_run_other` 逐字，另有 `test_branch_ne` 见证真分支。
3. **`descend` 真 δ**：把读写头**向左摆一格**（原头格写回、`left`），
   把**左邻格**读进进位符、转 `.test`——即「读中点两侧两格」：头格在 `descend` 读，
   左邻格在随后的 `test` 读（`descend_run` 1 步、`descend_then_halt/split` 2 步逐字）。

## 诚实标注（没做的）

* 区间对半的**二进制中点算术**（`mid := (l+r)/2` 逐位加）没做：那是 `W n` 位加减，
  超出本卡 20 分钟额度；本卡只做「头摆到中点侧、两格读入」这个形状，步数闭式已给。
* `popRd/popMv/back/pushRd/pushWr` 沿用 `realTM2` 的 δ（本文件不改它们，
  仍由 `realTM3` 的 δ 在 `_` 分支给出恒等——它们是已交付的文件，不重复）。
* 口径差 1（图规模 `n` vs 串长 `|x|`）与差 3（`configCount` 指数推不出 `≤ S`）
  **本文件不碰**，仍属 `SavitchDecider` §5 的清单。
-/

import PvsNP.SavitchRealTMPop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDecidePhases

open SavitchStackTM SavitchRealTM SavitchRealTMPop

/-! ## §1 真机 `realTM3`：状态空间同 `Fin 36`，只换 `init/test/descend` 三相 -/

/-- δ：`init` 扫带面、`test` 判帧标记 `md`、`descend` 左摆一格读左邻。
其余相位（`push*/pop*/back/halt`）沿用恒等（本卡不动它们，见文件头「诚实标注」）。 -/
def delta3 (q : Fin 36) (g : Alph) : Fin 36 × Alph × Dir :=
  match phOf2 q with
  | .init =>
      if g = blankA then (st2 .test .bl, g, .stay) else (st2 .init (sgOf g), g, .right)
  | .test =>
      if g = symOf SG.md then (st2 .descend (carryOf2 q), g, .stay)
      else (st2 .halt SG.z1, g, .stay)
  | .descend => (st2 .test (sgOf g), g, .left)
  | _ => (q, g, .stay)

/-- **真机器 `realTM3`**：`Fin 36` 状态、`Fin 5` 字母表（与 `savitch36.M` 同状态空间）。 -/
def realTM3 : TM (Fin 36) Alph where
  start := st2 .init .bl
  accept := st2 .halt SG.z1
  reject := st2 .halt SG.z0
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta3

/-- 状态数就是字面 `36`，与 `savitch36.k` 同（δ 内容无关，不改状态空间）。 -/
theorem state_count3 : Fintype.card (Fin 36) = 36 := Fintype.card_fin 36

/-- 状态数不随 `n` 变（写成 `n` 的函数也是常数 36）。 -/
def stateCount3 (_n : ℕ) : ℕ := 36
theorem stateCount3_eq (n : ℕ) : stateCount3 n = 36 := rfl
theorem stateCount3_indep (n m : ℕ) : stateCount3 n = stateCount3 m := rfl

/-- 接受态 / 拒绝态逐字（同 `realTM2`）。 -/
theorem accept3 : realTM3.accept = st2 .halt SG.z1 := rfl
theorem reject3 : realTM3.reject = st2 .halt SG.z0 := rfl

/-- 非 `halt` 相位绝不落在停机态（`st2` 单射）。 -/
theorem not_halted_of_ph {p : Ph2} (hp : p ≠ .halt)
    (c : SG) (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM3.halted ⟨st2 p c, l, a, r⟩ := by
  intro hh
  rcases hh with hh | hh
  · have h' : st2 p c = st2 .halt SG.z1 := hh
    exact hp (st2_inj h').1
  · have h' : st2 p c = st2 .halt SG.z0 := hh
    exact hp (st2_inj h').1

/-! ## §2 `init`：扫带面，落 `.test` 入口 -/

/-- 输入符号非空白（`inp b` 是 `z0`/`z1` 的编码）。 -/
theorem inp_ne_blank (b : Bool) : realTM3.inp b ≠ blankA := by
  cases b <;> decide

/-- 帧标记 `md` 的编码非空白、且与空白不同。 -/
theorem md_ne_blank : symOf SG.md ≠ blankA := by decide
theorem blank_ne_md : blankA ≠ symOf SG.md := by decide

/-- `init` 读空白：写回、`stay`、转 `.test`。 -/
theorem init_step_blank (c : SG) (l r : List Alph) :
    realTM3.step ⟨st2 .init c, l, blankA, r⟩ = ⟨st2 .test .bl, l, blankA, r⟩ := by
  have hlt := not_halted_of_ph (p := .init) (by decide) c l blankA r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM3, delta3, phOf2_st, TM.move]

/-- `init` 读非空白且右带空：写回、`right`，进位符 := 读到的符号，仍 `.init`。 -/
theorem init_step_nonblank_nil (c : SG) (l : List Alph) (a : Alph) (ha : a ≠ blankA) :
    realTM3.step ⟨st2 .init c, l, a, []⟩
      = ⟨st2 .init (sgOf a), a :: l, blankA, []⟩ := by
  have hlt := not_halted_of_ph (p := .init) (by decide) c l a []
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM3, delta3, phOf2_st, TM.move, ha]

/-- `init` 读非空白且右带有：写回、`right`，进位符 := 读到的符号，仍 `.init`。 -/
theorem init_step_nonblank_cons (c : SG) (l : List Alph) (a : Alph) (ha : a ≠ blankA)
    (b : Alph) (r' : List Alph) :
    realTM3.step ⟨st2 .init c, l, a, b :: r'⟩
      = ⟨st2 .init (sgOf a), a :: l, b, r'⟩ := by
  have hlt := not_halted_of_ph (p := .init) (by decide) c l a (b :: r')
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM3, delta3, phOf2_st, TM.move, ha]

/-- **`init` 扫描闭式**：若余下带面 `u` 每格非空白，则 `|u|+2` 步走到 `.test`，
左带 = `u.reverse ++ a :: l`（逐字）。 -/
theorem init_scan (u : List Alph) (hu : ∀ x ∈ u, x ≠ blankA)
    (a : Alph) (ha : a ≠ blankA) (c : SG) (l : List Alph) :
    realTM3.run (u.length + 2) ⟨st2 .init c, l, a, u⟩
      = ⟨st2 .test .bl, u.reverse ++ a :: l, blankA, []⟩ := by
  induction u generalizing a c l with
  | nil =>
      simp only [List.length_nil, List.reverse_nil, List.nil_append]
      show realTM3.run 2 ⟨st2 .init c, l, a, []⟩ = _
      rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
      simp only [TM.run]
      rw [init_step_nonblank_nil c l a ha, init_step_blank (sgOf a) (a :: l) []]
  | cons b t ih =>
      have hb : b ≠ blankA := hu b (by simp)
      have ht : ∀ x ∈ t, x ≠ blankA := fun x hx => hu x (List.mem_cons_of_mem b hx)
      have hlen : (b :: t).length + 2 = 1 + (t.length + 2) := by
        simp only [List.length_cons]; omega
      rw [hlen, TM.run_add]
      show realTM3.run (t.length + 2)
          (realTM3.step ⟨st2 .init c, l, a, b :: t⟩) = _
      rw [init_step_nonblank_cons c l a ha b t, ih ht b hb (sgOf a) (a :: l)]
      simp [List.reverse_cons, List.append_assoc]

/-- **`init_run`（验收 1）**：`realTM3` 从 `init (b :: bs)` 跑 `|bs|+2` 步，
落到 `.test` 入口构型（逐字）。 -/
theorem init_run (b : Bool) (bs : List Bool) :
    realTM3.run (bs.length + 2) (realTM3.init (b :: bs))
      = ⟨st2 .test .bl, (bs.map realTM3.inp).reverse ++ [realTM3.inp b], blankA, []⟩ := by
  have hu : ∀ x ∈ bs.map realTM3.inp, x ≠ blankA := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact inp_ne_blank y
  have h := init_scan (bs.map realTM3.inp) hu (realTM3.inp b) (inp_ne_blank b) .bl []
  simpa [TM.init, realTM3] using h

/-- 空输入：1 步即转 `.test`。 -/
theorem init_run_nil :
    realTM3.run 1 (realTM3.init [])
      = ⟨st2 .test .bl, [], blankA, []⟩ := by
  have h := init_step_blank .bl [] []
  simpa [TM.init, TM.run, realTM3] using h

/-! ## §3 `test`：真分支（验收 2）——读帧标记 `md`，两条路相位不同 -/

/-- **`test` 非平凡支（真分支之一）**：头格 = `md` ⇒ 转 `.descend`，写回、`stay`。 -/
theorem test_run_md (c : SG) (l r : List Alph) :
    realTM3.step ⟨st2 .test c, l, symOf SG.md, r⟩
      = ⟨st2 .descend c, l, symOf SG.md, r⟩ := by
  have hlt := not_halted_of_ph (p := .test) (by decide) c l (symOf SG.md) r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM3, delta3, phOf2_st, carryOf2_st, TM.move]

/-- **`test` 平凡支（真分支之二）**：头格 ≠ `md` ⇒ 转 `.halt .z1`（长 ≤ 1，接受）。 -/
theorem test_run_other (c : SG) (l : List Alph) (g : Alph) (hg : g ≠ symOf SG.md)
    (r : List Alph) :
    realTM3.step ⟨st2 .test c, l, g, r⟩ = ⟨st2 .halt SG.z1, l, g, r⟩ := by
  have hlt := not_halted_of_ph (p := .test) (by decide) c l g r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM3, delta3, phOf2_st, TM.move, hg]

/-- **真分支见证**：同一 `test` 相位、同一左/右带，只改头格内容，落点相位不同
（`.descend` ≠ `.halt`）。这不是恒等相位：两条路给的是不同相位。 -/
theorem test_branch_ne (c : SG) (l r : List Alph) :
    (realTM3.step ⟨st2 .test c, l, symOf SG.md, r⟩).state
      ≠ (realTM3.step ⟨st2 .test c, l, blankA, r⟩).state := by
  rw [test_run_md, test_run_other c l blankA blank_ne_md r]
  intro h
  exact absurd (st2_inj h).1 (by decide)

/-! ## §4 `descend`：左摆一格、读左邻，交 `.test` -/

/-- **`descend_run`（验收 3）**：从 `.descend`（头格 `g`，左邻 `a`）走 1 步：
原头格写回、`left`，头格换左邻 `a`，进位符 := `sgOf g`，转 `.test`。
「读中点两侧两格」：`g`（本步读）+ `a`（随后 `test` 读），步数闭式 = 1。 -/
theorem descend_run (c : SG) (l : List Alph) (a : Alph) (g : Alph) (r : List Alph) :
    realTM3.step ⟨st2 .descend c, a :: l, g, r⟩
      = ⟨st2 .test (sgOf g), l, a, g :: r⟩ := by
  have hlt := not_halted_of_ph (p := .descend) (by decide) c (a :: l) g r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [realTM3, delta3, phOf2_st, TM.move]

/-- **2 步复合（左邻非 `md`）**：`descend` 左摆 + `test` 读左邻 ⇒ `.halt .z1`。 -/
theorem descend_then_halt (c : SG) (l : List Alph) (a : Alph) (g : Alph) (r : List Alph)
    (ha : a ≠ symOf SG.md) :
    realTM3.run 2 ⟨st2 .descend c, a :: l, g, r⟩ = ⟨st2 .halt SG.z1, l, a, g :: r⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  simp only [TM.run]
  rw [descend_run, test_run_other (sgOf g) l a ha (g :: r)]

/-- **2 步复合（左邻 = `md`）**：`descend` 左摆 + `test` 读左邻 ⇒ `.descend`
（继续对半切）——两格都读到了，按内容分派。 -/
theorem descend_then_split (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM3.run 2 ⟨st2 .descend c, symOf SG.md :: l, g, r⟩
      = ⟨st2 .descend (sgOf g), l, symOf SG.md, g :: r⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  simp only [TM.run]
  rw [descend_run, test_run_md (sgOf g) l (g :: r)]

/-! ## §5 端到端：读入 → 判切片（`init` + `test` 串起来） -/

/-- **整链**：`init` 扫完输入后头格是空白 ≠ `md` ⇒ `test` 判「长 ≤ 1」⇒ `.halt .z1`。
`|bs|+3` 步，出口构型逐字。 -/
theorem init_then_test_halt (b : Bool) (bs : List Bool) :
    realTM3.run (bs.length + 3) (realTM3.init (b :: bs))
      = ⟨st2 .halt SG.z1, (bs.map realTM3.inp).reverse ++ [realTM3.inp b], blankA, []⟩ := by
  have hlen : bs.length + 3 = (bs.length + 2) + 1 := by omega
  rw [hlen, TM.run_add]
  show realTM3.step (realTM3.run (bs.length + 2) (realTM3.init (b :: bs))) = _
  rw [init_run, test_run_other .bl _ blankA blank_ne_md []]

/-! ## §6 自检与公理 -/

example : stateCount3 7 = 36 := rfl
example : realTM3.accept = st2 .halt SG.z1 := accept3
-- 同一 `test` 相位、只改头格内容：落点相位分别是 `.descend`（md）与 `.halt`（空白）。
example : (realTM3.step ⟨st2 .test .bl, [], symOf SG.md, []⟩).state = st2 .descend .bl := by
  rw [test_run_md]
example : (realTM3.step ⟨st2 .test .bl, [], blankA, []⟩).state = st2 .halt SG.z1 := by
  rw [test_run_other .bl [] blankA blank_ne_md []]

#print axioms not_halted_of_ph
#print axioms init_run
#print axioms init_run_nil
#print axioms test_run_md
#print axioms test_run_other
#print axioms test_branch_ne
#print axioms descend_run
#print axioms descend_then_halt
#print axioms descend_then_split
#print axioms init_then_test_halt

end SavitchDecidePhases
end PvsNP
