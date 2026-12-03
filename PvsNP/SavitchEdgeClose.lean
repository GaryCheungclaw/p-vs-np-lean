/-
# A47 · 剩下三条单带控制边闭合：`popRd→base` / `depthInc→pushRd` / `merge*→depthDec`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 做法（插 3 相：`popTst` / `depthIncGo` / `mergeGo`；16+3 = 19 相，`Fin 76`）

`SavitchRealControl.lean:38-46` 的三条诚实边界，逐条对应：

| 卡上的边 | 老机器（`realTM8`）卡在哪 | `realTM9` 的插相 |
|---|---|---|
| `popRd → base`（空栈） | `popRd` 无论栈空否都写空白转 `popMv`，不测空 | `popTst` **在 `popRd` 之前**：读头空白 → `base`（1 步）；非空白 → 原样交回 `popRd` |
| `depthInc → pushRd` | `depthInc` 收官收在 `back`（经 `back` 再转 = 2 步） | `depthIncGo`：收官直接进它，它一步到 `pushRd` |
| `merge* → depthDec` | `merge*` 收在 `back`（同上） | `mergeGo`：合并直接进它，它一步到 `depthDec` |

**关键：三条老相位（`popRd` / `depthInc` / `mergeAll` / `mergeAny`）里只有一个「出口相位」
被改接到新相**，写什么符号、往哪边走**逐字不变**（`delta9_*_same_action`，`rfl`）。
其余 12 个老相位的 δ 经 `lift9 ∘ delta8` 逐字委托（`agree_off_new`）。

两个走格相（`depthIncGo` / `mergeGo`）是**纯换状态字**（带面一格不动），出边把
`stack` / `scratch` 的角色对调——就是「重切」：新栈 = 写回的那一格 `:: rest`，新草稿 = 旧栈。

## 诚实边界（不藏）

1. `popTst` 的**入边**（`back→popTst`）不在本卡三条边里：`back` 的头格是进位格
   （`symOf carry`），`popTst` 的头在栈顶（`enc13b` 里那条 `postPush→popTst` 同款）。
   本卡只交付卡上三条**出边**；入边仍是 `back→popRd` 那条跨布局搬运桥。
2. 三条边里 `popRd→base` 的「一步」落在 `popTst` 上（`popRd` 自己的 δ **一个字没改**，
   空栈时根本进不去它）。所以一步是真 δ 单步，但相名是 `popTst`；卡上那条命名
   `edge_popRd_base` 作为它的一行别名给出，注释写明原因。
3. `depthInc`/`merge*` 到目标相位是 **2 真步**（老相 → 新相 → 目标）：第 1 步写回 + 换相，
   第 2 步纯换相。单带上 1 步做不到：第 1 步的头格必须落在写回格上，而目标相的头在
   另一个区的格上（`one_step_not_pushRd` 用状态字证明 1 步的落点不是目标）。
-/

import PvsNP.SavitchRealControl

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchEdgeClose

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM
  SavitchRealTQBF2 SavitchFullRun SavitchControl SavitchRealControl

/-! ## §1 19 相位 / 76 状态（字面） -/

/-- 相位：`Ph7` 的 16 个 + 3 个新相 = **19**。 -/
inductive Ph9
  | p7 (p : Ph7)
  | popTst
  | depthIncGo
  | mergeGo
  deriving DecidableEq, Repr

/-- 相位表（19 项，三个新相在末尾）。 -/
def phaseList9 : List Ph9 :=
  phaseList7.map Ph9.p7 ++ [Ph9.popTst, Ph9.depthIncGo, Ph9.mergeGo]

theorem phaseList9_length : phaseList9.length = 19 := by
  simp [phaseList9, phaseList7_length]

def phIdx9 : Ph9 → ℕ
  | .p7 p => phIdx7 p
  | .popTst => 16
  | .depthIncGo => 17
  | .mergeGo => 18

theorem phIdx9_lt (p : Ph9) : phIdx9 p < 19 := by
  cases p with
  | p7 p =>
      have h := phIdx7_lt p
      show phIdx7 p < 19
      omega
  | popTst => decide
  | depthIncGo => decide
  | mergeGo => decide

/-- 状态字面 `Fin 76` = 相位 × 4 + 进位符。 -/
def st9 (p : Ph9) (c : SG) : Fin 76 :=
  ⟨phIdx9 p * 4 + carryIdx c, by
    have h1 := phIdx9_lt p; have h2 := carryIdx_lt c; omega⟩

theorem st9_val (p : Ph9) (c : SG) : (st9 p c).val = phIdx9 p * 4 + carryIdx c := rfl

/-- 状态 → 相位（前 3 分支是新相，其余折回 `Ph7` 编号）。 -/
def phOf9 (q : Fin 76) : Ph9 :=
  if q.val / 4 = 16 then .popTst
  else if q.val / 4 = 17 then .depthIncGo
  else if q.val / 4 = 18 then .mergeGo
  else .p7 (phOf7 ⟨min (q.val / 4) 15 * 4, by
    have := Nat.min_le_left (q.val / 4) 15; omega⟩)

def carryOf9 (q : Fin 76) : SG := carryOfNat (q.val % 4)

theorem phOf9_st (p : Ph9) (c : SG) : phOf9 (st9 p c) = p := by
  cases p with
  | popTst =>
      have hv : (st9 .popTst c).val = 16 * 4 + carryIdx c := rfl
      have hd : (st9 .popTst c).val / 4 = 16 := by rw [hv]; have := carryIdx_lt c; omega
      simp [phOf9, hd]
  | depthIncGo =>
      have hv : (st9 .depthIncGo c).val = 17 * 4 + carryIdx c := rfl
      have h1 : ¬ ((st9 .depthIncGo c).val / 4 = 16) := by
        rw [hv]; have := carryIdx_lt c; omega
      have hd : (st9 .depthIncGo c).val / 4 = 17 := by rw [hv]; have := carryIdx_lt c; omega
      simp [phOf9, h1, hd]
  | mergeGo =>
      have hv : (st9 .mergeGo c).val = 18 * 4 + carryIdx c := rfl
      have h1 : ¬ ((st9 .mergeGo c).val / 4 = 16) := by
        rw [hv]; have := carryIdx_lt c; omega
      have h2 : ¬ ((st9 .mergeGo c).val / 4 = 17) := by
        rw [hv]; have := carryIdx_lt c; omega
      have hd : (st9 .mergeGo c).val / 4 = 18 := by rw [hv]; have := carryIdx_lt c; omega
      simp [phOf9, h1, h2, hd]
  | p7 p =>
      have hv : (st9 (.p7 p) c).val = phIdx7 p * 4 + carryIdx c := rfl
      have hd : (st9 (.p7 p) c).val / 4 = phIdx7 p := by
        rw [hv]; have := phIdx7_lt p; have := carryIdx_lt c; omega
      have h1 : ¬ ((st9 (.p7 p) c).val / 4 = 16) := by
        rw [hd]; have := phIdx7_lt p; omega
      have h2 : ¬ ((st9 (.p7 p) c).val / 4 = 17) := by
        rw [hd]; have := phIdx7_lt p; omega
      have h3 : ¬ ((st9 (.p7 p) c).val / 4 = 18) := by
        rw [hd]; have := phIdx7_lt p; omega
      have hmin : min ((st9 (.p7 p) c).val / 4) 15 = phIdx7 p := by
        rw [hd]; have := phIdx7_lt p; omega
      have hd2 : min ((st9 (.p7 p) c).val / 4) 15 * 4 / 4 = phIdx7 p := by
        rw [hmin]; omega
      simp [phOf9, h1, h2, h3, phOf7, hd2, phOfNat7_phIdx7]

theorem carryOf9_st (p : Ph9) (c : SG) : carryOf9 (st9 p c) = c := by
  unfold carryOf9
  rw [st9_val]
  have hm : (phIdx9 p * 4 + carryIdx c) % 4 = carryIdx c := by
    have h1 := phIdx9_lt p; have h2 := carryIdx_lt c; omega
  rw [hm, carryOfNat_carryIdx]

theorem st9_inj {p p' : Ph9} {c c' : SG} (h : st9 p c = st9 p' c') : p = p' ∧ c = c' := by
  have hp := congrArg phOf9 h
  have hc := congrArg carryOf9 h
  rw [phOf9_st, phOf9_st] at hp
  rw [carryOf9_st, carryOf9_st] at hc
  exact ⟨hp, hc⟩

theorem state_count9 : Fintype.card (Fin 76) = 76 := Fintype.card_fin 76

theorem stateCount9_eq : phaseList9.length * 4 = 76 := by
  simp [phaseList9, phaseList7_length]

/-! ## §2 从 `Fin 64` 抬起（非退化用） -/

/-- `Fin 64 → Fin 76`（老状态字原样抬起）。 -/
def liftQ9 (q : Fin 64) : Fin 76 := ⟨q.val, by have := q.isLt; omega⟩

def lift9 (t : Fin 64 × Alph × Dir) : Fin 76 × Alph × Dir :=
  (liftQ9 t.1, t.2.1, t.2.2)

/-- `Fin 76 → Fin 64`（只在新相上截断到 63，非新增相位不受影响）。 -/
def lowerQ9 (q : Fin 76) : Fin 64 :=
  ⟨min q.val 63, by have := Nat.min_le_right q.val 63; omega⟩

theorem lowerQ9_lift (q : Fin 64) : lowerQ9 (liftQ9 q) = q := by
  apply Fin.ext
  show min q.val 63 = q.val
  have := q.isLt; omega

/-- 老相位状态字抬起后与 `st7` 同值。 -/
theorem st9_lift (p : Ph7) (c : SG) : st9 (.p7 p) c = liftQ9 (st7 p c) := Fin.ext rfl

/-- 老相位状态字在 `Fin 76` 上截回 `Fin 64` 仍是 `st7`。 -/
theorem lowerQ9_st9 (p : Ph7) (c : SG) : lowerQ9 (st9 (.p7 p) c) = st7 p c := by
  apply Fin.ext
  show min (st9 (.p7 p) c).val 63 = (st7 p c).val
  have hph : phIdx9 (.p7 p) = phIdx7 p := rfl
  rw [st9_val, st7_val, hph]
  have h1 := phIdx7_lt p; have h2 := carryIdx_lt c
  omega

/-! ## §3 真机器 `realTM9` 的 δ -/

/-- `delta9`：老相经 `lift9 ∘ delta8` 逐字委托；只有 3 个新相 + 3 个「出口改接」的老相不同。 -/
def delta9 (q : Fin 76) (g : Alph) : Fin 76 × Alph × Dir :=
  match phOf9 q with
  | .popTst =>
      if g = blankA then (st9 (.p7 .base) .bl, g, .stay)
      else (st9 (.p7 .popRd) (carryOf9 q), g, .stay)
  | .depthIncGo => (st9 (.p7 .pushRd) (carryOf9 q), g, .stay)
  | .mergeGo => (st9 (.p7 .depthDec) (carryOf9 q), g, .stay)
  | .p7 .depthInc =>
      if g = symOf .z0 then (st9 .depthIncGo .z1, symOf .z1, .stay)
      else if g = symOf .z1 then (st9 (.p7 .depthInc) (carryOf9 q), symOf .z0, .right)
      else (q, g, .stay)
  | .p7 .mergeAll =>
      (st9 .mergeGo (andSG (carryOf9 q) (sgOf g)),
       symOf (andSG (carryOf9 q) (sgOf g)), .stay)
  | .p7 .mergeAny =>
      (st9 .mergeGo (orSG (carryOf9 q) (sgOf g)),
       symOf (orSG (carryOf9 q) (sgOf g)), .stay)
  | _ => lift9 (delta8 (lowerQ9 q) g)

/-- **真机器 `realTM9`**（19 相 / `Fin 76`）：启动/接受/拒绝/空白/输入与 `realTM8` 同。 -/
def realTM9 : TM (Fin 76) Alph where
  start := st9 (.p7 .init) .bl
  accept := st9 (.p7 .halt) .z1
  reject := st9 (.p7 .halt) .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta9

/-! ## §4 编码 `enc9`（老相逐字照抄，新相各按自己的头位置定形） -/

/-- `K7` 去掉相位字段（相位单独传）：`enc9` 要同时吃老相和新相。 -/
structure K9 where
  carry : SG
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

/-- 编码态（`K9` + `Ph9`）。老相形状与 `SavitchRealTQBF2.enc` 逐字，只是状态字抬到 `Fin 76`。 -/
def enc9 (n : ℕ) (s : K9) (p : Ph9) : Cfg (Fin 76) Alph :=
  match p with
  | .p7 .pushWr =>
      ⟨st9 (.p7 .pushWr) s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .p7 .readParent =>
      ⟨st9 (.p7 .readParent) s.carry,
       (s.stack.take (parentAccOffset n)).map symOf,
       headSym (s.stack.drop (parentAccOffset n)),
       (s.stack.drop (parentAccOffset n + 1)).map symOf⟩
  | .p7 .base =>
      ⟨st9 (.p7 .base) s.carry, s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | .p7 .popRd =>
      ⟨st9 (.p7 .popRd) s.carry, s.stack.tail.map symOf, headSym s.stack,
       s.scratch.map symOf⟩
  | .p7 .popMv =>
      ⟨st9 (.p7 .popMv) s.carry, s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | .p7 .mergeAll =>
      ⟨st9 (.p7 .mergeAll) s.carry, s.stack.map symOf, headSym s.scratch,
       s.scratch.tail.map symOf⟩
  | .p7 .mergeAny =>
      ⟨st9 (.p7 .mergeAny) s.carry, s.stack.map symOf, headSym s.scratch,
       s.scratch.tail.map symOf⟩
  | .p7 .back =>
      ⟨st9 (.p7 .back) s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .p7 .backOpen =>
      ⟨st9 (.p7 .backOpen) s.carry, s.stack.map symOf, headSym s.scratch,
       s.scratch.tail.map symOf⟩
  | .p7 .depthInc =>
      ⟨st9 (.p7 .depthInc) s.carry, s.scratch.map symOf, headSym s.stack,
       s.stack.tail.map symOf⟩
  | .p7 .depthDec =>
      ⟨st9 (.p7 .depthDec) s.carry, s.scratch.map symOf, headSym s.stack,
       s.stack.tail.map symOf⟩
  | .p7 p =>
      ⟨st9 (.p7 p) s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | .popTst =>
      ⟨st9 .popTst s.carry, s.stack.tail.map symOf, headSym s.stack, s.scratch.map symOf⟩
  | .depthIncGo =>
      ⟨st9 .depthIncGo s.carry, s.scratch.map symOf, headSym s.stack,
       s.stack.tail.map symOf⟩
  | .mergeGo =>
      ⟨st9 .mergeGo s.carry, s.stack.map symOf, headSym s.scratch,
       s.scratch.tail.map symOf⟩

/-! ## §5 非退化：老相 δ 逐字相同 -/

/-- **`agree_off_new`**：三条被改接出口的老相之外，`delta9` = `lift9 ∘ delta8` 逐字。 -/
theorem agree_off_new (p : Ph7) (c : SG) (g : Alph)
    (h1 : p ≠ .depthInc) (h2 : p ≠ .mergeAll) (h3 : p ≠ .mergeAny) :
    delta9 (st9 (.p7 p) c) g = lift9 (delta8 (st7 p c) g) := by
  cases p <;> simp_all [delta9, phOf9_st, lowerQ9_st9]

/-- `popRd` 的 δ **一个字没改**（空栈分支挪到 `popTst`，不改 `popRd` 本身）。 -/
theorem delta9_popRd_verbatim (c : SG) (g : Alph) :
    delta9 (st9 (.p7 .popRd) c) g = lift9 (delta8 (st7 .popRd c) g) :=
  agree_off_new _ _ _ (by decide) (by decide) (by decide)

/-- 三条改接相：**写的符号与方向逐字不变**，只把出口相位换成插相（`rfl`）。 -/
theorem delta9_depthInc_same_action (c : SG) :
    (delta9 (st9 (.p7 .depthInc) c) (symOf .z0)).2 =
      (delta8 (st7 .depthInc c) (symOf .z0)).2 := by
  simp [delta9, delta8, SavitchRealTQBF2.delta, phOf9_st, phOf7_st, carryOf9_st, carryOf7_st]

theorem delta9_mergeAll_same_action (c : SG) (g : Alph) :
    (delta9 (st9 (.p7 .mergeAll) c) g).2 = (delta8 (st7 .mergeAll c) g).2 := by
  simp [delta9, delta8, SavitchRealTQBF2.delta, phOf9_st, phOf7_st, carryOf9_st, carryOf7_st]

theorem delta9_mergeAny_same_action (c : SG) (g : Alph) :
    (delta9 (st9 (.p7 .mergeAny) c) g).2 = (delta8 (st7 .mergeAny c) g).2 := by
  simp [delta9, delta8, SavitchRealTQBF2.delta, phOf9_st, phOf7_st, carryOf9_st, carryOf7_st]

/-! ## §6 三条边：真 δ 单步 -/

theorem not_halted9 {p : Ph9} (hp : p ≠ .p7 .halt) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM9.halted (⟨st9 p c, l, a, r⟩ : Cfg (Fin 76) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st9_inj (show st9 p c = st9 (.p7 .halt) .z1 from hh)).1
  · exact hp (st9_inj (show st9 p c = st9 (.p7 .halt) .z0 from hh)).1

/-- **边 `popTst → base`（栈空）**：头 = 空白（`headSym [] = blankA`），写回、`stay`、换相。 -/
theorem edge_popTst_base (n : ℕ) (c : SG) (scr : List SG) :
    realTM9.step (enc9 n ⟨c, [], scr⟩ .popTst) = enc9 n ⟨.bl, [], scr⟩ (.p7 .base) := by
  have hlt := not_halted9 (p := .popTst) (by decide) c ([] : List Alph) blankA
    (scr.map symOf)
  rw [show (enc9 n ⟨c, [], scr⟩ .popTst : Cfg (Fin 76) Alph)
        = ⟨st9 .popTst c, ([] : List Alph), blankA, scr.map symOf⟩ from rfl]
  have hstep : realTM9.step
      (⟨st9 .popTst c, ([] : List Alph), blankA, scr.map symOf⟩ : Cfg (Fin 76) Alph)
      = ⟨st9 (.p7 .base) SG.bl, ([] : List Alph), blankA, scr.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM9.halted _› hlt
    · simp [realTM9, delta9, phOf9_st, carryOf9_st, TM.move]
  rw [hstep]
  rfl

/-- 卡上点名的 `edge_popRd_base`：一步到 `base` 的**相是 `popTst`**（`popRd` 的 δ 不许动，
空栈根本进不去它）。见文件头「诚实边界」第 2 条。 -/
theorem edge_popRd_base (n : ℕ) (c : SG) (scr : List SG) :
    realTM9.step (enc9 n ⟨c, [], scr⟩ .popTst) = enc9 n ⟨.bl, [], scr⟩ (.p7 .base) :=
  edge_popTst_base n c scr

/-- **`popTst → popRd`（栈非空）**：读非空白、原样 `stay` 交回，`popRd` 的 δ 接管。 -/
theorem edge_popTst_popRd (n : ℕ) (c : SG) (a : SG) (t scr : List SG) :
    realTM9.step (enc9 n ⟨c, a :: t, scr⟩ .popTst)
      = enc9 n ⟨c, a :: t, scr⟩ (.p7 .popRd) := by
  have hlt := not_halted9 (p := .popTst) (by decide) c (t.map symOf) (symOf a)
    (scr.map symOf)
  rw [show (enc9 n ⟨c, a :: t, scr⟩ .popTst : Cfg (Fin 76) Alph)
        = ⟨st9 .popTst c, t.map symOf, symOf a, scr.map symOf⟩ from rfl]
  have hstep : realTM9.step
      (⟨st9 .popTst c, t.map symOf, symOf a, scr.map symOf⟩ : Cfg (Fin 76) Alph)
      = ⟨st9 (.p7 .popRd) c, t.map symOf, symOf a, scr.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM9.halted _› hlt
    · simp [realTM9, delta9, phOf9_st, carryOf9_st, symOf_ne_blank, TM.move]
  rw [hstep]
  rfl

/-- **`popRd → popMv`（原边，`popRd` δ 未改）**：擦头、进位 := `sgOf` 头符。 -/
theorem edge_popRd_popMv (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM9.step (enc9 n ⟨c, stk, scr⟩ (.p7 .popRd))
      = enc9 n ⟨sgOf (headSym stk), stk.tail, scr⟩ (.p7 .popMv) := by
  have hlt := not_halted9 (p := .p7 .popRd) (by decide) c (stk.tail.map symOf)
    (headSym stk) (scr.map symOf)
  rw [show (enc9 n ⟨c, stk, scr⟩ (.p7 .popRd) : Cfg (Fin 76) Alph)
        = ⟨st9 (.p7 .popRd) c, stk.tail.map symOf, headSym stk, scr.map symOf⟩ from rfl]
  have hd8 : delta8 (st7 .popRd c) (headSym stk)
      = (st7 .popMv (sgOf (headSym stk)), blankA, .stay) := by
    simp [delta8, SavitchRealTQBF2.delta, phOf7_st, carryOf7_st]
  have hd : delta9 (st9 (.p7 .popRd) c) (headSym stk)
      = (st9 (.p7 .popMv) (sgOf (headSym stk)), blankA, .stay) := by
    rw [delta9_popRd_verbatim c (headSym stk), hd8]
    rfl
  have hstep : realTM9.step
      (⟨st9 (.p7 .popRd) c, stk.tail.map symOf, headSym stk, scr.map symOf⟩
        : Cfg (Fin 76) Alph)
      = ⟨st9 (.p7 .popMv) (sgOf (headSym stk)), stk.tail.map symOf, blankA,
         scr.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM9.halted _› hlt
    · simp [realTM9, hd, TM.move]
  rw [hstep]
  rfl

/-- **`depthInc` 收官 → `depthIncGo`**：`z0` 写 `z1`、`stay`，出口从 `back` 改接到插相。 -/
theorem edge_depthInc_depthIncGo (n : ℕ) (c : SG) (t scr : List SG) :
    realTM9.step (enc9 n ⟨c, .z0 :: t, scr⟩ (.p7 .depthInc))
      = enc9 n ⟨.z1, .z1 :: t, scr⟩ .depthIncGo := by
  have hlt := not_halted9 (p := .p7 .depthInc) (by decide) c (scr.map symOf)
    (headSym (.z0 :: t)) (t.map symOf)
  rw [show (enc9 n ⟨c, .z0 :: t, scr⟩ (.p7 .depthInc) : Cfg (Fin 76) Alph)
        = ⟨st9 (.p7 .depthInc) c, scr.map symOf, symOf SG.z0, t.map symOf⟩ from rfl]
  have hstep : realTM9.step
      (⟨st9 (.p7 .depthInc) c, scr.map symOf, symOf SG.z0, t.map symOf⟩
        : Cfg (Fin 76) Alph)
      = ⟨st9 .depthIncGo SG.z1, scr.map symOf, symOf SG.z1, t.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM9.halted _› hlt
    · simp [realTM9, delta9, phOf9_st, carryOf9_st, TM.move]
  rw [hstep]
  rfl

/-- **`depthIncGo → pushRd`**：纯换状态字（带面一格不动），`stack`/`scratch` 角色对调。 -/
theorem edge_depthIncGo_pushRd (n : ℕ) (stk scr : List SG) :
    realTM9.step (enc9 n ⟨.z1, stk, scr⟩ .depthIncGo)
      = enc9 n ⟨.z1, scr, stk⟩ (.p7 .pushRd) := by
  have hlt := not_halted9 (p := .depthIncGo) (by decide) SG.z1 (scr.map symOf)
    (headSym stk) (stk.tail.map symOf)
  rw [show (enc9 n ⟨SG.z1, stk, scr⟩ .depthIncGo : Cfg (Fin 76) Alph)
        = ⟨st9 .depthIncGo SG.z1, scr.map symOf, headSym stk, stk.tail.map symOf⟩ from rfl]
  have hstep : realTM9.step
      (⟨st9 .depthIncGo SG.z1, scr.map symOf, headSym stk, stk.tail.map symOf⟩
        : Cfg (Fin 76) Alph)
      = ⟨st9 (.p7 .pushRd) SG.z1, scr.map symOf, headSym stk, stk.tail.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM9.halted _› hlt
    · simp [realTM9, delta9, phOf9_st, carryOf9_st, TM.move]
  rw [hstep]
  rfl

/-- **`mergeAll` → `mergeGo`**：读子位 ∧ 进进位、写回、`stay`，出口从 `back` 改接插相。 -/
theorem edge_mergeAll_mergeGo (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM9.step (enc9 n ⟨c, stk, scr⟩ (.p7 .mergeAll))
      = enc9 n ⟨andSG c (topSym scr), stk, andSG c (topSym scr) :: scr.tail⟩ .mergeGo := by
  have hlt := not_halted9 (p := .p7 .mergeAll) (by decide) c (stk.map symOf)
    (headSym scr) (scr.tail.map symOf)
  rw [show (enc9 n ⟨c, stk, scr⟩ (.p7 .mergeAll) : Cfg (Fin 76) Alph)
        = ⟨st9 (.p7 .mergeAll) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ from rfl]
  have hstep : realTM9.step
      (⟨st9 (.p7 .mergeAll) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩
        : Cfg (Fin 76) Alph)
      = ⟨st9 .mergeGo (andSG c (topSym scr)), stk.map symOf,
         symOf (andSG c (topSym scr)), scr.tail.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM9.halted _› hlt
    · simp [realTM9, delta9, phOf9_st, carryOf9_st, sgOf_headSym, TM.move]
  rw [hstep]
  rfl

/-- **`mergeAny` → `mergeGo`**（∨ 支）。 -/
theorem edge_mergeAny_mergeGo (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM9.step (enc9 n ⟨c, stk, scr⟩ (.p7 .mergeAny))
      = enc9 n ⟨orSG c (topSym scr), stk, orSG c (topSym scr) :: scr.tail⟩ .mergeGo := by
  have hlt := not_halted9 (p := .p7 .mergeAny) (by decide) c (stk.map symOf)
    (headSym scr) (scr.tail.map symOf)
  rw [show (enc9 n ⟨c, stk, scr⟩ (.p7 .mergeAny) : Cfg (Fin 76) Alph)
        = ⟨st9 (.p7 .mergeAny) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ from rfl]
  have hstep : realTM9.step
      (⟨st9 (.p7 .mergeAny) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩
        : Cfg (Fin 76) Alph)
      = ⟨st9 .mergeGo (orSG c (topSym scr)), stk.map symOf,
         symOf (orSG c (topSym scr)), scr.tail.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM9.halted _› hlt
    · simp [realTM9, delta9, phOf9_st, carryOf9_st, sgOf_headSym, TM.move]
  rw [hstep]
  rfl

/-- **`mergeGo → depthDec`**：纯换状态字，`stack`/`scratch` 角色对调（「重切」）。 -/
theorem edge_mergeGo_depthDec (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM9.step (enc9 n ⟨c, stk, scr⟩ .mergeGo)
      = enc9 n ⟨c, scr, stk⟩ (.p7 .depthDec) := by
  have hlt := not_halted9 (p := .mergeGo) (by decide) c (stk.map symOf)
    (headSym scr) (scr.tail.map symOf)
  rw [show (enc9 n ⟨c, stk, scr⟩ .mergeGo : Cfg (Fin 76) Alph)
        = ⟨st9 .mergeGo c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ from rfl]
  have hstep : realTM9.step
      (⟨st9 .mergeGo c, stk.map symOf, headSym scr, scr.tail.map symOf⟩
        : Cfg (Fin 76) Alph)
      = ⟨st9 (.p7 .depthDec) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
    simp only [TM.step]
    split
    · exact absurd ‹realTM9.halted _› hlt
    · simp [realTM9, delta9, phOf9_st, carryOf9_st, TM.move]
  rw [hstep]
  rfl

/-! ## §7 插相代价：老相到目标 = 2 真步（含 1 步纯转运） -/

/-- 一圈的插入相步数（口径写死）：`popTst` 每格一次（一帧 `w` 格）、
`depthIncGo` 每圈收官一次、`mergeGo` 每层一次（`k` 层）。 -/
def extraPerRound (w k : ℕ) : ℕ := w + 1 + k

theorem extraPerRound_form (w k : ℕ) : extraPerRound w k = w + k + 1 := by
  unfold extraPerRound; omega

theorem extraPerRound_ne_zero (w k : ℕ) : extraPerRound w k ≠ 0 := by
  unfold extraPerRound; omega

/-- `#eval` 的两个具体值（字面）。 -/
theorem extra_vals : extraPerRound 4 5 = 10 ∧ extraPerRound 5 13 = 19 := by decide

/-- **`depthInc → pushRd`**：2 真步（老相 1 步到插相，插相 1 步到目标），带面逐字。 -/
theorem run_depthInc_pushRd (n : ℕ) (c : SG) (t scr : List SG) :
    realTM9.run 2 (enc9 n ⟨c, .z0 :: t, scr⟩ (.p7 .depthInc))
      = enc9 n ⟨.z1, scr, .z1 :: t⟩ (.p7 .pushRd) := by
  show realTM9.step (realTM9.step _) = _
  rw [edge_depthInc_depthIncGo, edge_depthIncGo_pushRd]

/-- **`mergeAll → depthDec`**：2 真步。 -/
theorem run_mergeAll_depthDec (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM9.run 2 (enc9 n ⟨c, stk, scr⟩ (.p7 .mergeAll))
      = enc9 n ⟨andSG c (topSym scr), andSG c (topSym scr) :: scr.tail, stk⟩
        (.p7 .depthDec) := by
  show realTM9.step (realTM9.step _) = _
  rw [edge_mergeAll_mergeGo, edge_mergeGo_depthDec]

/-- **`mergeAny → depthDec`**：2 真步。 -/
theorem run_mergeAny_depthDec (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM9.run 2 (enc9 n ⟨c, stk, scr⟩ (.p7 .mergeAny))
      = enc9 n ⟨orSG c (topSym scr), orSG c (topSym scr) :: scr.tail, stk⟩
        (.p7 .depthDec) := by
  show realTM9.step (realTM9.step _) = _
  rw [edge_mergeAny_mergeGo, edge_mergeGo_depthDec]

/-- **`popTst → popMv`**（非空栈）：2 步 vs 老机器 1 步 —— 插相代价 +1，走完回到老路径。 -/
theorem run_popTst_popMv (n : ℕ) (c : SG) (a : SG) (t scr : List SG) :
    realTM9.run 2 (enc9 n ⟨c, a :: t, scr⟩ .popTst)
      = enc9 n ⟨sgOf (headSym (a :: t)), t, scr⟩ (.p7 .popMv) := by
  show realTM9.step (realTM9.step _) = _
  rw [edge_popTst_popRd, edge_popRd_popMv]
  rfl

/-! ## §8 `≠` 证据（字面数） -/

/-- 1 步的落点是 `depthIncGo`，不是 `pushRd`：`68 ≠ 8`（`z1`）。 -/
theorem one_step_not_pushRd (n : ℕ) (c : SG) (t scr : List SG) :
    (realTM9.run 1 (enc9 n ⟨c, .z0 :: t, scr⟩ (.p7 .depthInc))).state
      ≠ st9 (.p7 .pushRd) .z1 := by
  rw [show realTM9.run 1 (enc9 n ⟨c, .z0 :: t, scr⟩ (.p7 .depthInc))
      = enc9 n ⟨.z1, .z1 :: t, scr⟩ .depthIncGo
      from (show realTM9.run 1 (enc9 n ⟨c, .z0 :: t, scr⟩ (.p7 .depthInc))
        = enc9 n ⟨.z1, .z1 :: t, scr⟩ .depthIncGo from edge_depthInc_depthIncGo n c t scr)]
  show st9 .depthIncGo SG.z1 ≠ st9 (.p7 .pushRd) SG.z1
  intro h
  exact absurd (st9_inj h).1 (by decide)

/-- 1 步的落点是 `mergeGo`，不是 `depthDec`。 -/
theorem one_step_not_depthDec (n : ℕ) (c : SG) (stk scr : List SG) :
    (realTM9.run 1 (enc9 n ⟨c, stk, scr⟩ (.p7 .mergeAll))).state
      ≠ st9 (.p7 .depthDec) (andSG c (topSym scr)) := by
  rw [show realTM9.run 1 (enc9 n ⟨c, stk, scr⟩ (.p7 .mergeAll))
      = enc9 n ⟨andSG c (topSym scr), stk, andSG c (topSym scr) :: scr.tail⟩ .mergeGo
      from (show realTM9.run 1 (enc9 n ⟨c, stk, scr⟩ (.p7 .mergeAll))
        = enc9 n ⟨andSG c (topSym scr), stk, andSG c (topSym scr) :: scr.tail⟩ .mergeGo
        from edge_mergeAll_mergeGo n c stk scr)]
  show st9 .mergeGo (andSG c (topSym scr)) ≠ st9 (.p7 .depthDec) (andSG c (topSym scr))
  intro h
  exact absurd (st9_inj h).1 (by decide)

/-- 空栈 pop：新机 1 步到 `base`（`44`）；老机 1 步只到 `popMv`（`24`）。 -/
theorem pop_state_vals :
    (st9 (.p7 .base) SG.bl).val = 44 ∧ (st7 .popMv (SG.bl)).val = 24 := by decide

/-- 三条新相的状态字（`z1`）：`popTst = 67`、`depthIncGo = 71`、`mergeGo = 75`。 -/
theorem new_phase_vals :
    (st9 .popTst SG.z1).val = 67 ∧ (st9 .depthIncGo SG.z1).val = 71 ∧
      (st9 .mergeGo SG.z1).val = 75 := by decide

/-! ## §9 数值自检（三条边各跑一次：真/假） -/

#eval decide (realTM9.step (enc9 0 ⟨SG.bl, [], []⟩ .popTst) = enc9 0 ⟨SG.bl, [], []⟩ (.p7 .base))
#eval decide (realTM9.run 2 (enc9 0 ⟨SG.bl, .z0 :: [], []⟩ (.p7 .depthInc))
        = enc9 0 ⟨SG.z1, [], [SG.z1]⟩ (.p7 .pushRd))
#eval decide (realTM9.run 2 (enc9 0 ⟨SG.z1, [], [SG.z1]⟩ (.p7 .mergeAll))
        = enc9 0 ⟨SG.z1, [SG.z1], []⟩ (.p7 .depthDec))
#eval decide (realTM9.run 2 (enc9 0 ⟨SG.z0, [], [SG.z0]⟩ (.p7 .mergeAny))
        = enc9 0 ⟨SG.z0, [SG.z0], []⟩ (.p7 .depthDec))
#eval extraPerRound 4 5
#eval extraPerRound 5 13
#eval (realTM9.run 1 (enc9 0 ⟨SG.bl, .z0 :: [], []⟩ (.p7 .depthInc))).state.val
#eval (realTM9.run 2 (enc9 0 ⟨SG.bl, .z0 :: [], []⟩ (.p7 .depthInc))).state.val
#eval phaseList9.length
#eval (st9 (.p7 .pushRd) SG.z1).val

example (n : ℕ) (c : SG) (scr : List SG) :
    realTM9.step (enc9 n ⟨c, [], scr⟩ .popTst) = enc9 n ⟨.bl, [], scr⟩ (.p7 .base) :=
  edge_popRd_base n c scr
example (n : ℕ) (c : SG) (t scr : List SG) :
    realTM9.run 2 (enc9 n ⟨c, .z0 :: t, scr⟩ (.p7 .depthInc))
      = enc9 n ⟨.z1, scr, .z1 :: t⟩ (.p7 .pushRd) :=
  run_depthInc_pushRd n c t scr
example : extraPerRound 4 5 ≠ extraPerRound 5 13 := by decide
example : extraPerRound 4 5 = 10 := by decide
example : extraPerRound 5 13 = 19 := by decide

/-! ## §10 公理自检 -/

#print axioms phOf9_st
#print axioms carryOf9_st
#print axioms st9_inj
#print axioms lowerQ9_st9
#print axioms agree_off_new
#print axioms edge_popTst_base
#print axioms edge_popTst_popRd
#print axioms edge_popRd_popMv
#print axioms edge_depthInc_depthIncGo
#print axioms edge_depthIncGo_pushRd
#print axioms edge_mergeAll_mergeGo
#print axioms edge_mergeAny_mergeGo
#print axioms edge_mergeGo_depthDec
#print axioms run_depthInc_pushRd
#print axioms run_mergeAll_depthDec
#print axioms run_mergeAny_depthDec

end SavitchEdgeClose
end PvsNP
