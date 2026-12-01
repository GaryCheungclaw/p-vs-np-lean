/-
# S2-N117 · 格局编码 `Cfg Q Γ → ℕ`（Savitch 抬升的第三块拼图）

前置 `PvsNP/TuringMachine.lean`（`Cfg`/`Dir`）。`SavitchCore`（N111）的
`reachable_iff_doubling_bdd` 要 `hbound : ∀ a b, b ∈ adj a → b < n`；本文件提供这个 `n`。

## 做了什么

1. `encCfg : Cfg Q Γ → ℕ`：`Q`、`Γ` 用 `Fintype.equivFin` 编号（不手写哥德尔配对数论）。
   格局 = `state + |Q|*<带子数字串>`；带子串 = 左带（最近格在前）反转 + 头格 + 右带，每格
   一个 `cellBase = 2*(|Γ|+1)` 进制数字（普通格 `symCode a+1`，头格 `symBase+symCode a+1`）；
   数字全在 `[1,cellBase-1]`，故 0 是终止符、串长可复原。
2. 单射 `encCfg_injective`（由解码回代 `decCfg_encCfg` 得到）。
3. **显式**界（没有「存在某个 N」）：`encCfg c < |Q|*(cellBase^nS+1)`（`nS` = 带子总格数
   上界）；取 `nQ ≥ |Q|`、`nΓ ≥ |Γ|` 得 `encCfg c < 2 ^ (nQ*((2*(nΓ+1))^nS+1))`
   ——指数是 `nQ`/`nΓ`/`nS` 的确切函数。
4. `decCfg`：只保证 `decCfg (encCfg c) = some c`。
5. 接 `cfgAdj`：**S2-N123 已合并**——§7 不再自带 local `NTM`/`nmove`/`cfgAdj`，改用
   `PvsNP/NondetTM.lean` 的正式版 `NTM`。机检
   `cfgAdj_bound : b ∈ NTM.cfgAdj M encCfg decCfg (encCfg a) → b < 2 ^ (nQ*((2*(nΓ+1))^(nS+1)+1))`
   （一步只让带子总长 +1；接受态自环的落点是 `a` 本身，同样在界内）。

## 诚实登记

- **只做编码**。不含 Savitch 的空间模拟，不含 `NP ⊆ PSPACE` 的任何声称。
- 界是指数级显式式；`log₂(界) = O(nS·log nΓ + log nQ)` 这笔账**没有**写成定理。
- §7 的 `cfgAdj_bound` 现在陈述在 `NondetTM.cfgAdj` 上，而 `NStep` 的「接受态自环」需要
  `DecidableEq Q`，故该定理多一个 `[DecidableEq Q]` 实例假设（不是数学前提；`Fin n` 等具体
  状态集天然满足）。结论（显式界）强度不变。

## 边界（§8 机检）

`Q` 空 / `Γ` 空 ⇒ 不存在 `Cfg Q Γ`（`state : Q`、`head : Γ`），单射真空；不给 `Nonempty`
前提，直接机检 `IsEmpty`。全空带子 / 单格 / 左带非空 / 右带非空各自往返。

零 `sorry`/`admit`/新 `axiom`；公理只有 `propext`/`Classical.choice`/`Quot.sound`（文末自证）。
-/
import PvsNP.TuringMachine
import PvsNP.NondetTM
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace PvsNP
namespace CfgCode

noncomputable section

variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

/-! ## §1 状态与符号的编号（`Fintype.equivFin`） -/

/-- 符号编号：`Γ ≃ Fin |Γ|` 下的编号。 -/
def symCode (a : Γ) : ℕ := (Fintype.equivFin Γ a).val
/-- 状态编号：`Q ≃ Fin |Q|` 下的编号。 -/
def stateCode (q : Q) : ℕ := (Fintype.equivFin Q q).val
/-- 普通格数字的基（`= |Γ|+1`）；`Γ` 显式传参，避免隐式参数卡类型类。 -/
def symBase (Γ : Type) [Fintype Γ] : ℕ := Fintype.card Γ + 1
/-- 整条带子数字串的基（普通格与头格各占一段）。 -/
def cellBase (Γ : Type) [Fintype Γ] : ℕ := 2 * (Fintype.card Γ + 1)

theorem symCode_lt (a : Γ) : symCode a < Fintype.card Γ := (Fintype.equivFin Γ a).isLt
theorem stateCode_lt (q : Q) : stateCode q < Fintype.card Q := (Fintype.equivFin Q q).isLt
theorem two_le_cellBase : 2 ≤ cellBase Γ := by simp [cellBase]
/-- 编号的解码（越界返回 `none`）。 -/
def decSym (v : ℕ) : Option Γ :=
  if h : v < Fintype.card Γ then some ((Fintype.equivFin Γ).symm ⟨v, h⟩) else none
def decState (v : ℕ) : Option Q :=
  if h : v < Fintype.card Q then some ((Fintype.equivFin Q).symm ⟨v, h⟩) else none

theorem decSym_symCode (a : Γ) : decSym (symCode a) = some a := by
  unfold decSym symCode
  rw [dite_eq_left (Fintype.equivFin Γ a).isLt]
  exact congrArg some (Equiv.symm_apply_apply (Fintype.equivFin Γ) a)
theorem decState_stateCode (q : Q) : decState (stateCode q) = some q := by
  unfold decState stateCode
  rw [dite_eq_left (Fintype.equivFin Q q).isLt]
  exact congrArg some (Equiv.symm_apply_apply (Fintype.equivFin Q) q)

/-! ## §2 单格数字 -/

/-- 普通格 `symCode a+1`，头格 `symBase+symCode a+1`。 -/
def encDigit : Γ × Bool → ℕ
  | (a, false) => symCode a + 1
  | (a, true) => symBase Γ + symCode a + 1

theorem encDigit_pos (p : Γ × Bool) : 0 < encDigit p := by
  obtain ⟨a, b⟩ := p; cases b <;> simp [encDigit, symBase]
theorem encDigit_lt_cellBase (p : Γ × Bool) : encDigit p < cellBase Γ := by
  obtain ⟨a, b⟩ := p
  have h := symCode_lt a
  cases b <;> simp [encDigit, symBase, cellBase] <;> omega
/-- 数字解码：`[1,|Γ|]` 普通格，`[|Γ|+2,2|Γ|+1]` 头格，其余（含 0）返回 `none`。 -/
def decDigit (d : ℕ) : Option (Γ × Bool) :=
  if d = 0 then none
  else if d ≤ Fintype.card Γ then ((decSym (d - 1) : Option Γ)).map (fun a => (a, false))
  else if d ≤ 2 * Fintype.card Γ + 1 then
    ((decSym (d - (Fintype.card Γ + 2)) : Option Γ)).map (fun a => (a, true))
  else none

theorem decDigit_encDigit (p : Γ × Bool) : decDigit (encDigit p) = some p := by
  obtain ⟨a, b⟩ := p
  have hlt := symCode_lt a
  cases b
  · have h1 : symCode a + 1 ≤ Fintype.card Γ := by omega
    have hsub : symCode a + 1 - 1 = symCode a := by omega
    simp [decDigit, encDigit, h1, hsub, decSym_symCode]
  · have h1 : ¬ (symBase Γ + symCode a + 1 ≤ Fintype.card Γ) := by simp only [symBase]; omega
    have h2 : symBase Γ + symCode a + 1 ≤ 2 * Fintype.card Γ + 1 := by
      simp only [symBase]; omega
    have hsub : symBase Γ + symCode a + 1 - (Fintype.card Γ + 2) = symCode a := by
      simp only [symBase]; omega
    simp [decDigit, encDigit, h1, h2, hsub, decSym_symCode]

/-! ## §3 带子数字串 ↔ ℕ -/

/-- 格序列 → 数字串（首格是最低位；数字都 ≥ 1，故 0 是终止符）。 -/
def encCells : List (Γ × Bool) → ℕ
  | [] => 0
  | p :: l => encDigit p + cellBase Γ * encCells l

/-- `encCells l + 1 ≤ cellBase ^ l.length`（比 `<` 版更好用）。 -/
theorem encCells_add_one_le : ∀ l : List (Γ × Bool), encCells l + 1 ≤ cellBase Γ ^ l.length
  | [] => by simp [encCells]
  | p :: l => by
      have h3 : cellBase Γ * (encCells l + 1) ≤ cellBase Γ * cellBase Γ ^ l.length :=
        Nat.mul_le_mul_left _ (encCells_add_one_le l)
      rw [encCells, List.length_cons, pow_succ']
      calc encDigit p + cellBase Γ * encCells l + 1
          ≤ cellBase Γ + cellBase Γ * encCells l := by
            have := encDigit_lt_cellBase p; omega
        _ = cellBase Γ * (encCells l + 1) := by ring
        _ ≤ cellBase Γ * cellBase Γ ^ l.length := h3

/-- 每个非空格子至少贡献 1，故格子数 ≤ 编码值（解码燃料够用的依据）。 -/
theorem encCells_len_le : ∀ l : List (Γ × Bool), l.length ≤ encCells l
  | [] => by simp [encCells]
  | p :: l => by
      have h2 : 2 ≤ cellBase Γ := two_le_cellBase
      rw [encCells, List.length_cons]
      rcases eq_or_ne l [] with hl | hl
      · subst hl; simp [encCells]; have := encDigit_pos p; omega
      · obtain ⟨q, l', rfl⟩ := List.exists_cons_of_ne_nil hl
        have ih : (q :: l').length ≤ encCells (q :: l') := encCells_len_le (q :: l')
        have hih : l'.length + 1 ≤ encCells (q :: l') := by simpa using ih
        have hpos : 1 ≤ encCells (q :: l') := by
          have := encDigit_pos q; simp [encCells]; omega
        calc (q :: l').length + 1 = l'.length + 2 := by simp
          _ ≤ encCells (q :: l') + 1 := by omega
          _ ≤ encCells (q :: l') + encCells (q :: l') := by omega
          _ = 2 * encCells (q :: l') := by ring
          _ ≤ cellBase Γ * encCells (q :: l') := Nat.mul_le_mul_right _ h2
          _ ≤ encDigit p + cellBase Γ * encCells (q :: l') := Nat.le_add_left _ _

theorem encCells_mod (p : Γ × Bool) (t : ℕ) :
    (encDigit p + cellBase Γ * t) % cellBase Γ = encDigit p := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (encDigit_lt_cellBase p)]
theorem encCells_div (p : Γ × Bool) (t : ℕ) :
    (encDigit p + cellBase Γ * t) / cellBase Γ = t := by
  have hc : 0 < cellBase Γ := by have := two_le_cellBase (Γ := Γ); omega
  rw [Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt (encDigit_lt_cellBase p), Nat.zero_add]
/-- 带燃料的解码：每步除以 `cellBase`（≥2），燃料取编码值本身即可。 -/
def decCellsAux : ℕ → ℕ → Option (List (Γ × Bool))
  | 0, v => if v = 0 then some [] else none
  | fuel + 1, v =>
      if v = 0 then some []
      else
        match decDigit (v % cellBase Γ) with
        | none => none
        | some p => (decCellsAux fuel (v / cellBase Γ)).map (fun l => p :: l)

def decCells (v : ℕ) : Option (List (Γ × Bool)) := decCellsAux v v
theorem decCellsAux_encCells : ∀ (l : List (Γ × Bool)) (fuel : ℕ),
    l.length ≤ fuel → decCellsAux fuel (encCells l) = some l := by
  intro l
  induction l with
  | nil => intro fuel _; cases fuel <;> simp [decCellsAux, encCells]
  | cons p l ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
          have hlen : l.length ≤ f := by simp at hfuel; omega
          have hv : encCells (p :: l) ≠ 0 := by
            have := encDigit_pos p; simp [encCells]; omega
          have hmod : encCells (p :: l) % cellBase Γ = encDigit p := by
            simp only [encCells]; exact encCells_mod p _
          have hdiv : encCells (p :: l) / cellBase Γ = encCells l := by
            simp only [encCells]; exact encCells_div p _
          simp only [decCellsAux, ite_eq_right hv, hmod, hdiv, decDigit_encDigit]
          rw [ih f hlen]
          rfl

theorem decCells_encCells (l : List (Γ × Bool)) : decCells (encCells l) = some l :=
  decCellsAux_encCells l (encCells l) (encCells_len_le l)

/-! ## §4 带子词（左带反转 + 头格 + 右带）与按头格切分 -/

/-- 整条带子的词：最左格在前，头格带唯一的头标记。 -/
def tapeWord (c : Cfg Q Γ) : List (Γ × Bool) :=
  c.left.reverse.map (fun a => (a, false)) ++
    ([(c.head, true)] ++ c.right.map (fun a => (a, false)))

def hasMark : List (Γ × Bool) → Bool
  | [] => false
  | p :: l => p.2 || hasMark l
theorem hasMark_false_map (l : List Γ) : hasMark (l.map (fun a => (a, false))) = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hasMark, ih]
/-- 沿词走到头格：`acc` 是已走过前缀的反转（正好是「最近格在前」的左带）。 -/
def splitGo : List (Γ × Bool) → List Γ → Option (List Γ × Γ × List Γ)
  | [], _ => none
  | (a, true) :: rest, acc => if hasMark rest then none else some (acc, a, rest.map Prod.fst)
  | (a, false) :: rest, acc => splitGo rest (a :: acc)

def splitAtHead (w : List (Γ × Bool)) : Option (List Γ × Γ × List Γ) := splitGo w []
theorem splitGo_falses : ∀ (l : List Γ) (tl : List (Γ × Bool)) (acc : List Γ),
    splitGo (l.map (fun a => (a, false)) ++ tl) acc = splitGo tl (l.reverse ++ acc) := by
  intro l
  induction l with
  | nil => intro tl acc; simp
  | cons a l ih =>
      intro tl acc
      simp only [List.map_cons, List.cons_append, splitGo]
      rw [ih, List.reverse_cons, List.append_assoc]
      simp

theorem map_fst_map_false (l : List Γ) :
    (l.map (fun a => (a, false))).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem splitAtHead_tapeWord (c : Cfg Q Γ) :
    splitAtHead (tapeWord c) = some (c.left, c.head, c.right) := by
  have hmap := map_fst_map_false c.right
  simp only [splitAtHead, tapeWord]
  rw [splitGo_falses]
  simp [splitGo, hasMark_false_map, hmap]

/-! ## §5 格局编码 / 解码 -/

/-- 格局编码：状态是低位，带子词乘上 `|Q|`。 -/
def encCfg (c : Cfg Q Γ) : ℕ :=
  stateCode c.state + Fintype.card Q * encCells (tapeWord c)

def decCfg (k : ℕ) : Option (Cfg Q Γ) :=
  match decCells (Γ := Γ) (k / Fintype.card Q) with
  | none => none
  | some w =>
    match splitAtHead w with
    | none => none
    | some t =>
      match decState (Q := Q) (k % Fintype.card Q) with
      | none => none
      | some s => some { state := s, left := t.1, head := t.2.1, right := t.2.2 }

theorem decCfg_encCfg (c : Cfg Q Γ) : decCfg (encCfg c) = some c := by
  have hK : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨c.state⟩
  have hmod : encCfg c % Fintype.card Q = stateCode c.state := by
    unfold encCfg
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (stateCode_lt c.state)]
  have hdiv : encCfg c / Fintype.card Q = encCells (tapeWord c) := by
    unfold encCfg
    rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt (stateCode_lt c.state), Nat.zero_add]
  simp only [decCfg, hmod, hdiv, decCells_encCells, splitAtHead_tapeWord,
    decState_stateCode]

theorem encCfg_injective : Function.Injective (encCfg (Q := Q) (Γ := Γ)) := by
  intro a b h
  have ha : decCfg (Q := Q) (Γ := Γ) (encCfg b) = some a := by
    rw [← h]; exact decCfg_encCfg a
  have hb : decCfg (Q := Q) (Γ := Γ) (encCfg b) = some b := decCfg_encCfg b
  exact (Option.some.inj (hb.symm.trans ha)).symm
/-! ## §6 显式上界 -/

/-- 只用总格数上界 `nS` 的版本（`|Q|` 保留真实值）。 -/
theorem encCfg_lt (c : Cfg Q Γ) :
    encCfg c < Fintype.card Q * (cellBase Γ ^ (c.left.length + c.right.length + 1) + 1) := by
  have hlen : (tapeWord c).length = c.left.length + c.right.length + 1 := by
    simp [tapeWord]; omega
  have hcell : encCells (tapeWord c) + 1 ≤
      cellBase Γ ^ (c.left.length + c.right.length + 1) := by
    rw [← hlen]; exact encCells_add_one_le _
  unfold encCfg
  calc stateCode c.state + Fintype.card Q * encCells (tapeWord c)
      < Fintype.card Q + Fintype.card Q * encCells (tapeWord c) :=
        Nat.add_lt_add_right (stateCode_lt c.state) _
    _ = Fintype.card Q * (encCells (tapeWord c) + 1) := by ring
    _ ≤ Fintype.card Q * cellBase Γ ^ (c.left.length + c.right.length + 1) :=
        Nat.mul_le_mul_left _ hcell
    _ < Fintype.card Q * (cellBase Γ ^ (c.left.length + c.right.length + 1) + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
          (Fintype.card_pos_iff.mpr ⟨c.state⟩)

/-- `|Q| ≤ nQ`、总长 `≤ nS` 的乘积界（还没变成 2 的幂）。 -/
theorem encCfg_lt_nS {nQ nS : ℕ} (c : Cfg Q Γ) (hQ : Fintype.card Q ≤ nQ)
    (hS : c.left.length + c.right.length + 1 ≤ nS) :
    encCfg c < nQ * (cellBase Γ ^ nS + 1) := by
  refine lt_of_lt_of_le (encCfg_lt c) ?_
  have hpow : cellBase Γ ^ (c.left.length + c.right.length + 1) ≤ cellBase Γ ^ nS :=
    Nat.pow_le_pow_right (by have := two_le_cellBase (Γ := Γ); omega) hS
  calc Fintype.card Q * (cellBase Γ ^ (c.left.length + c.right.length + 1) + 1)
      ≤ nQ * (cellBase Γ ^ (c.left.length + c.right.length + 1) + 1) :=
        Nat.mul_le_mul_right _ hQ
    _ ≤ nQ * (cellBase Γ ^ nS + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hpow 1)

/-- **主界**：指数是 `nQ`、`nΓ`、`nS` 的确切函数。 -/
theorem encCfg_bound {nQ nΓ nS : ℕ} (c : Cfg Q Γ)
    (hQ : Fintype.card Q ≤ nQ) (hΓ : Fintype.card Γ ≤ nΓ)
    (hS : c.left.length + c.right.length + 1 ≤ nS) :
    encCfg c < 2 ^ (nQ * ((2 * (nΓ + 1)) ^ nS + 1)) := by
  have h1 : encCfg c < nQ * (cellBase Γ ^ nS + 1) := encCfg_lt_nS c hQ hS
  have hdb : cellBase Γ ≤ 2 * (nΓ + 1) := by simp [cellBase]; omega
  have hpow : cellBase Γ ^ nS ≤ (2 * (nΓ + 1)) ^ nS := Nat.pow_le_pow_left hdb nS
  have hmul : nQ * (cellBase Γ ^ nS + 1) ≤ nQ * ((2 * (nΓ + 1)) ^ nS + 1) :=
    Nat.mul_le_mul_left nQ (Nat.add_le_add_right hpow 1)
  exact lt_of_lt_of_le h1 (le_trans hmul (le_of_lt Nat.lt_two_pow_self))
/-! ## §7 接 `cfgAdj` 的有界性（用正式版 `PvsNP.NTM`，S2-N123 合并）

本段原来的 local `NTM`/`nmove`/`cfgAdj` 三件套已删（N117 当时 `NondetTM.lean` 还没落盘），
现改用 `PvsNP/NondetTM.lean` 的正式版 `NTM`：`stepN` 给后继表、`NStep` 是单步后继集、
`cfgAdj enc dec` 是编码顶点 `ℕ` 上的邻接表。

两套 `cfgAdj` 的语义差异（逐条）：

| 项 | N117 local 版 | N116 `NondetTM` |
|---|---|---|
| 顶点 | `Cfg Q Γ` | `ℕ`（`enc`/`dec` 是参数） |
| 后继来源 | `δ` 的每个转移 | `NStep`（= 接受态自环，否则 `stepN` 的每个转移） |
| 接受态 | 无特殊处理（跟着 `δ` 走） | **自环**：`NStep c = [c]` 当 `c.state = accept` |
| `reject` 字段 | 有（未用） | 无 |

差异只有「接受态自环」一条：非接受态上 `NStep` 与 local 版逐字一致（都是转移经 `move`）
；接受态上 N116 给 `[c]`、local 版跟 `δ`。对**界**而言两条都安全：自环落点是 `a` 本身，
`ha` 已保证它在 `nS`（进而在 `nS+1`）之内。

`cfgAdj_bound` 结论强度不降：原来是「`cfgAdj M a` 的每个后继 `b`，`encCfg b < B`」，
现在是「`cfgAdj M encCfg decCfg (encCfg a)` 的每个顶点 `b`，`b < B`」——后者正是前者在
`encCfg` 下的像（`mem_cfgAdj` + `decCfg_encCfg` 逐字对应），同一个 `B`、同一个 `nS+1`。 -/

/-- `NTM.move` 一步只可能让带子总格数至多 `+1`（在带子尽头写下新格）。 -/
theorem move_len (M : NTM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M.move s l a r d).left.length + (M.move s l a r d).right.length
      ≤ l.length + r.length + 1 := by
  cases d with
  | stay => simp [NTM.move]
  | left => cases l with
    | nil => simp [NTM.move]
    | cons b l' => simp [NTM.move]; omega
  | right => cases r with
    | nil => simp [NTM.move]
    | cons b r' => simp [NTM.move]; omega

/-- **验收点**：`NondetTM.cfgAdj` 从 `encCfg a` 出发的所有后继都落在同一显式界之下
（`nS` 换成 `nS+1`：一步最多让带子总长 +1）。

`NStep` 的接受态自环需要 `DecidableEq Q`（`if c.state = accept`），故多一个实例假设；
这是 `NondetTM` 的定义要求，不是数学前提。 -/
theorem cfgAdj_bound (M : NTM Q Γ) [DecidableEq Q] {nQ nΓ nS : ℕ}
    (hQ : Fintype.card Q ≤ nQ) (hΓ : Fintype.card Γ ≤ nΓ)
    {a : Cfg Q Γ} (ha : a.left.length + a.right.length + 1 ≤ nS) :
    ∀ b ∈ NTM.cfgAdj M encCfg decCfg (encCfg a),
      b < 2 ^ (nQ * ((2 * (nΓ + 1)) ^ (nS + 1) + 1)) := by
  intro b hb
  obtain ⟨c', hc', rfl⟩ :=
    (NTM.mem_cfgAdj M (enc := encCfg) (dec := decCfg) decCfg_encCfg).1 hb
  have hlen : c'.left.length + c'.right.length + 1 ≤ nS + 1 := by
    by_cases hacc : a.state = M.accept
    · rw [NTM.nstep_accept M hacc] at hc'
      have hc'a : c' = a := by simpa using hc'
      rw [hc'a]; omega
    · rw [NTM.nstep_not_accept M hacc] at hc'
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc'
      have h := move_len M p.1 a.left p.2.1 a.right p.2.2
      omega
  exact encCfg_bound c' hQ hΓ hlen

/-! ## §8 边界自检（空 `Q` / 空 `Γ` / 全空带子 / 单格 / 左带、右带非空） -/

/-- `Q` 空：不存在任何格局（单射性真空成立）。 -/
example : IsEmpty (Cfg (Fin 0) (Fin 1)) := ⟨fun c => Fin.elim0 c.state⟩
/-- `Γ` 空：不存在任何格局。 -/
example : IsEmpty (Cfg (Fin 1) (Fin 0)) := ⟨fun c => Fin.elim0 c.head⟩

/-- 带子全空（`left = right = []`，唯一一格是头格）：往返。 -/
example : decCfg (Q := Fin 2) (Γ := Fin 3)
    (encCfg (⟨0, [], 0, []⟩ : Cfg (Fin 2) (Fin 3))) = some ⟨0, [], 0, []⟩ := decCfg_encCfg _
/-- 单格带子 + 左带非空：往返。 -/
example : decCfg (Q := Fin 2) (Γ := Fin 3)
    (encCfg (⟨1, [2], 0, []⟩ : Cfg (Fin 2) (Fin 3))) = some ⟨1, [2], 0, []⟩ := decCfg_encCfg _
/-- 右带非空（头下还有尾巴）：往返。 -/
example : decCfg (Q := Fin 2) (Γ := Fin 3)
    (encCfg (⟨0, [], 2, [1, 0, 2]⟩ : Cfg (Fin 2) (Fin 3))) = some ⟨0, [], 2, [1, 0, 2]⟩ :=
  decCfg_encCfg _
/-- 空 `Q` 下解码器不出格局（`|Q| = 0` 时除法退化、带子词只能是空词）。 -/
example : decCfg (Q := Fin 0) (Γ := Fin 1) 7 = none := by
  simp [decCfg, decCells, decCellsAux, splitAtHead, splitGo]

/-! ## §9 公理自证 -/

#print axioms decCfg_encCfg
#print axioms encCfg_injective
#print axioms encCfg_bound
#print axioms cfgAdj_bound

end

end CfgCode
end PvsNP
