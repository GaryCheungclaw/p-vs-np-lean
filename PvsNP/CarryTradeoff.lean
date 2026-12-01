/-
# S2-N98 · 搬运三选一：口径定死 + A / B 两栏对照（具体数字，不是 `∃ C`）

同一动作（把 `a'` 搬到读头下），三条线各做了一条：

| 做法 | 状态数 | 步数 | 出处 |
|---|---|---|---|
| A 控制里存 `a'` | `2·c.m+1`（随字母表涨） | `\|left\|+3` | `FixedStateBlock.carryM` |
| B 控制里存 1 比特逐块搬 | 4（与 `\|Γ\|` 无关） | `D·s·(s+2)`（**这是 `def BSteps` 的定义式，不是 `run` 实测**；单格 `s+2` 有 `B_perCell`，`D·s` 格逐格复合无定理），`s=log₂\|Γ\|+1` | `SymEncoding.shiftM` |
| C 只送头过去读（导航） | 2 | `\|left\|+state+4`，搬不回来 | `OnTapeProgram.fetchM` |

**口径**：被模拟字母表 = `Fin c.m`（**有限**，§1 `Alphabet`）；`Sym` 只是 `TapeLayout` 的运输格式。
**不许越界声称**「状态数与字母表无关 ∧ 步数线性 ∧ 真搬任意符号」——§4 机检了那条下界
（`δ` 表在读同一个符号时映到 `m` 个不同符号 ⇒ 状态数 `≥ m`，`blind_write_needs_states`）。
C 栏写不出第二个符号的**真因是「读啥写啥」**（`C_write_is_read`），与它有 2 个状态无关。
零 `sorry`/`admit`/新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.SymEncoding
import PvsNP.OnTapeProgram

namespace PvsNP
namespace CarryTradeoff

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.SymEncoding

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## §1 口径：被模拟字母表 = `Fin c.m`（有限），`Sym` 只是运输格式 -/

/-- 解释器面向的口径：被模拟字母表 = `Fin c.m`。**有限**（`c` 是有限对象）。 -/
abbrev Alphabet (c : MachineCode) : Type := Fin c.m

/-- 口径定理（不是空前提、不是上界）：`|Alphabet c| = c.m`，**恰等**。 -/
theorem alphabet_card (c : MachineCode) : Fintype.card (Alphabet c) = c.m :=
  Fintype.card_fin c.m

/-- `Sym.data` 单射（运输格式不丢信息）。 -/
theorem data_inj {n k : ℕ} (h : (Sym.data n : Sym) = Sym.data k) : n = k := by
  cases h; rfl

/-- 有限字母表 → 带子符号的运输映射。 -/
def symOf {m : ℕ} (a : Fin m) : Sym := Sym.data a.val

/-- 运输映射**单射**（这是「`Sym` 只是运输格式」的确切含义）。 -/
theorem symOf_injective {m : ℕ} : Function.Injective (@symOf m) :=
  fun a b h => Fin.ext (data_inj h)

/-- B 栏的块宽：`Nat.log2 m + 1`。**不是** `⌈log₂ m⌉`（`blockWidth 4 = 3`，而 `⌈log₂4⌉ = 2`，
2 的幂处差 1）。机检过的刻画（`CarryTradeoffSharp.blockWidth_spec`，`m ≥ 1`）：
`blockWidth m` 是使 `m < 2^w` 的**最小** `w`。 -/
def blockWidth (m : ℕ) : ℕ := Nat.log2 m + 1

/-- **装得下**：`m` 个符号每个都 `< 2^blockWidth m`（非空前提：`0 < m`）。 -/
theorem alphabet_fits {m : ℕ} (hm : 0 < m) (a : Fin m) : a.val < 2 ^ blockWidth m := by
  have h2 : m < 2 ^ blockWidth m := by
    have := (Nat.log2_lt (n := m) (k := m.log2 + 1) (by omega)).mp
      (by omega : m.log2 < m.log2 + 1)
    simpa [blockWidth] using this
  have h1 : a.val < m := a.isLt
  omega

/-- 块宽不比字母表大（`log₂ m + 1 ≤ m`，`m ≥ 1`）——B 栏的多项式账靠它。 -/
theorem blockWidth_le {m : ℕ} (hm : 0 < m) : blockWidth m ≤ m := by
  have h : m.log2 < m := (Nat.log2_lt (n := m) (k := m) (by omega)).mpr Nat.lt_two_pow_self
  simp [blockWidth]; omega

/-- 编码**单射**：`symBits` 是 `Fin m → List Bool` 的单射（解码左逆，非空前提 `0 < m`）。 -/
theorem symBits_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun a : Fin m => symBits (blockWidth m) a.val) := by
  intro a b h
  have ha : bitsToNat (symBits (blockWidth m) a.val) = a.val := by
    rw [bitsToNat_symBits, Nat.mod_eq_of_lt (alphabet_fits hm a)]
  have hb : bitsToNat (symBits (blockWidth m) b.val) = b.val := by
    rw [bitsToNat_symBits, Nat.mod_eq_of_lt (alphabet_fits hm b)]
  have hab : a.val = b.val := by
    have := congrArg bitsToNat h
    rwa [ha, hb] at this
  exact Fin.ext hab

/-! ## §2 A 栏：控制里存 `a'`，状态数 `2·c.m + 1`（恰等），步数 `|left| + 3`（精确） -/

/-- 有限字母表上的搬符号控制：`scan a'` / `toCell a'` / `done`。
和 `FixedStateBlock.CarryCtrl` 同构，只是 `a'` 取遍**有限**的 `Fin m`（不是无限的 `Sym`）。 -/
inductive CarryCtrlF (m : ℕ) where
  | scan (a : Fin m)
  | toCell (a : Fin m)
  | done
  deriving DecidableEq, Repr, Fintype

/-- 状态集与 `Fin m ⊕ (Fin m ⊕ Unit)` 等势（显式双射，不是「≤」）。 -/
def ctrlEquiv (m : ℕ) : CarryCtrlF m ≃ Fin m ⊕ (Fin m ⊕ Unit) where
  toFun
    | .scan a => Sum.inl a
    | .toCell a => Sum.inr (Sum.inl a)
    | .done => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl a => .scan a
    | Sum.inr (Sum.inl a) => .toCell a
    | Sum.inr (Sum.inr _) => .done
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    intro x
    match x with
    | Sum.inl a => rfl
    | Sum.inr (Sum.inl a) => rfl
    | Sum.inr (Sum.inr u) => cases u; rfl

/-- **A 栏状态数（恰等，不是 `≤`）**：`2·c.m + 1`。 -/
theorem A_stateCount (m : ℕ) : Fintype.card (CarryCtrlF m) = 2 * m + 1 := by
  rw [Fintype.card_congr (ctrlEquiv m)]
  simp [Fintype.card_sum, Fintype.card_fin]
  omega

/-- A 栏状态数**严格随字母表涨**：`m` 加一，状态数加二。 -/
theorem A_stateCount_strict (m : ℕ) :
    Fintype.card (CarryCtrlF m) < Fintype.card (CarryCtrlF (m + 1)) := by
  rw [A_stateCount, A_stateCount]; omega

/-- 有限字母表版搬符号机：读相位停在 `sep` 上后，`.scan a'` 右扫到 `mark`，
`.toCell a'` 把 `Sym.data a'.val` 写到读头那格。`hm` 只用来给 `start` 一个元素。 -/
def carryMF (m : ℕ) (hm : 0 < m) : TM (CarryCtrlF m) Sym where
  start := .scan ⟨0, hm⟩
  accept := .done
  reject := .done
  blank := Sym.data 0
  inp := fun b => Sym.data (if b then 1 else 0)
  δ := fun s a =>
    match s with
    | .scan x => if a = Sym.mark then (.toCell x, a, Dir.right) else (.scan x, a, Dir.right)
    | .toCell x => (.done, Sym.data x.val, Dir.stay)
    | .done => (.done, a, Dir.stay)

/-- **A 栏能「盲写」**：读任何符号 `a`（`toCell` 里根本不看读到的符号）都写 `Sym.data a'.val`。
——这条是 §4 下界的**可达**侧（非空前提的见证）。 -/
theorem A_delivers (m : ℕ) (hm : 0 < m) (a : Sym) (x : Fin m) :
    ((carryMF m hm).δ (.toCell x) a).2.1 = Sym.data x.val := rfl

/-! A 栏机器就是 `FixedStateBlock.carryM` 限制到 `Fin m`：

`emb` 把有限控制映回上游的 `CarryCtrl`（`a' ↦ Sym.data a'.val`），
`step` / `run` 逐字交换 —— 于是上游的精确步数定理 `carrySymbol_run` 直接搬到 A 栏。 -/

/-- 有限控制 ↪ 上游控制（只换状态类型，**不动带子**）。 -/
def emb {m : ℕ} : CarryCtrlF m → FixedStateBlock.CarryCtrl
  | .scan a => .scan (Sym.data a.val)
  | .toCell a => .toCell (Sym.data a.val)
  | .done => .done

theorem emb_done_iff {m : ℕ} (s : CarryCtrlF m) :
    emb s = FixedStateBlock.CarryCtrl.done ↔ s = .done := by
  cases s <;> simp [emb]

/-- 只映状态，带子原样。 -/
def mapCfg {Q Q' : Type} (f : Q → Q') (c : Cfg Q Sym) : Cfg Q' Sym :=
  ⟨f c.state, c.left, c.head, c.right⟩

theorem halted_map {m : ℕ} (hm : 0 < m) (c : Cfg (CarryCtrlF m) Sym) :
    FixedStateBlock.carryM.halted (mapCfg emb c) ↔ (carryMF m hm).halted c := by
  simp [TM.halted, mapCfg, emb_done_iff, FixedStateBlock.carryM, carryMF]

theorem step_map {m : ℕ} (hm : 0 < m) (c : Cfg (CarryCtrlF m) Sym) :
    mapCfg emb ((carryMF m hm).step c) = FixedStateBlock.carryM.step (mapCfg emb c) := by
  obtain ⟨s, l, a, r⟩ := c
  cases r <;>
    (cases s with
     | scan x =>
         by_cases h : a = Sym.mark <;>
           simp [TM.step, TM.halted, TM.move, carryMF, FixedStateBlock.carryM, emb, mapCfg, h]
     | toCell x => simp [TM.step, TM.halted, TM.move, carryMF, FixedStateBlock.carryM, emb, mapCfg]
     | done => simp [TM.step, TM.halted, TM.move, carryMF, FixedStateBlock.carryM, emb, mapCfg])

theorem run_map {m : ℕ} (hm : 0 < m) (t : ℕ) (c : Cfg (CarryCtrlF m) Sym) :
    mapCfg emb ((carryMF m hm).run t c)
      = FixedStateBlock.carryM.run t (mapCfg emb c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      show mapCfg emb ((carryMF m hm).run t ((carryMF m hm).step c))
        = FixedStateBlock.carryM.run t (FixedStateBlock.carryM.step (mapCfg emb c))
      rw [ih, step_map hm]

/-- A 栏起点：与上游 `FixedStateBlock.probeCfg` 逐字相同，只是状态在 `CarryCtrlF m` 里。 -/
def probeCfgF {m : ℕ} (cfg : SimCfg) (a : Fin m) : Cfg (CarryCtrlF m) Sym :=
  ⟨.scan a, List.replicate cfg.state Sym.tick, Sym.sep,
    cfg.left.map Sym.data ++ Sym.mark :: Sym.data cfg.head :: cfg.right.map Sym.data⟩

theorem probeCfg_map {m : ℕ} (cfg : SimCfg) (a : Fin m) :
    mapCfg emb (probeCfgF (m := m) cfg a)
      = FixedStateBlock.probeCfg cfg (Sym.data a.val) := rfl

/-- **A 栏步数（精确）**：`|left| + 3` 步后头标右邻变成 `Sym.data a'.val`、状态 `done`、
左侧状态块一字不动。**构造里的 `a'` 是有限的 `Fin m`，不随带子无限涨。** -/
theorem A_steps_exact (m : ℕ) (hm : 0 < m) (cfg : SimCfg) (a : Fin m) :
    (carryMF m hm).run (cfg.left.length + 3) (probeCfgF cfg a)
      = ⟨CarryCtrlF.done,
          Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
            :: List.replicate cfg.state Sym.tick,
          Sym.data a.val, cfg.right.map Sym.data⟩ := by
  have hmap := run_map hm (cfg.left.length + 3) (probeCfgF cfg a)
  rw [probeCfg_map, FixedStateBlock.carrySymbol_run] at hmap
  generalize hrun : (carryMF m hm).run (cfg.left.length + 3) (probeCfgF cfg a) = c at hmap ⊢
  obtain ⟨s, l, hd, rt⟩ := c
  simp only [mapCfg] at hmap
  have hs : emb s = FixedStateBlock.CarryCtrl.done := congrArg Cfg.state hmap
  have hl : l = Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
      :: List.replicate cfg.state Sym.tick := congrArg Cfg.left hmap
  have hh : hd = Sym.data a.val := congrArg Cfg.head hmap
  have hr : rt = cfg.right.map Sym.data := congrArg Cfg.right hmap
  have hsd : s = CarryCtrlF.done := (emb_done_iff s).mp hs
  rw [hsd, hl, hh, hr]

/-! ## §3 B 栏：控制里存 1 比特，状态数恰 4（与 `c.m` 无关），步数 `D·s·(s+2)` -/

/-- 搬比特机状态与 `Option Bool ⊕ Unit` 等势（显式双射）。 -/
def shiftEquiv : ShiftCtrl ≃ Option Bool ⊕ Unit where
  toFun
    | .go p => Sum.inl p
    | .done => Sum.inr ()
  invFun
    | Sum.inl p => .go p
    | Sum.inr _ => .done
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    intro x
    match x with
    | Sum.inl p => rfl
    | Sum.inr u => cases u; rfl

/-- **B 栏状态数（恰等）**：4，**与 `m`（字母表）和 `s`（块宽）都无关**。
（上游 `shiftCtrl_card_four` 只证了 `≤ 4`；这里给等号。） -/
theorem B_stateCount : Fintype.card ShiftCtrl = 4 := by
  rw [Fintype.card_congr shiftEquiv]
  simp [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_unit]

/-- 同一句话的「无关」版本：`m` 随便取，状态数都是 4（陈述里根本没出现 `m`）。 -/
theorem B_stateCount_indep (m : ℕ) : Fintype.card ShiftCtrl = 4 := B_stateCount

/-- **B 栏单格成本（精确）**：一个 `s` 位块右移一格恰 `s + 2` 步；右带一格不掉、块整体右移。 -/
theorem B_perCell (s : ℕ) (b : Bool) (bs : List Bool) (rest : List Sym)
    (hlen : bs.length + 1 = s) :
    let cfg := shiftM.run (s + 2) ⟨ShiftCtrl.go none, [], bitSym b, bs.map bitSym ++ Sym.mark :: rest⟩
    cfg.state = ShiftCtrl.done ∧ cfg.right = rest
    ∧ cfg.left.reverse ++ cfg.head :: cfg.right
        = Sym.data 0 :: (bitSym b :: bs.map bitSym) ++ rest := by
  exact ⟨(carryBits_steps s b bs rest hlen).1, (carryBits_steps s b bs rest hlen).2.1,
    (carryBits_steps s b bs rest hlen).2.2.1⟩

/-- 编码后要走的**比特格数**：`D` 个符号格 ⇒ `D·s` 个比特格（真编码，不是定义）——来自上游
`tapeToBits_length`：`(tapeToBits s (replicate D 0)).length = D * s`。 -/
theorem BCells_eq (D s : ℕ) :
    (tapeToBits s (List.replicate D 0)).length = D * s := by
  rw [tapeToBits_length, List.length_replicate]

/-- **B 栏总成本**：`D·s` 个比特格 × `(s+2)` 步/格。 -/
def BSteps (D s : ℕ) : ℕ := D * s * (s + 2)

/-- 总成本 = 比特格数 × 单格成本（把 §3 的两个数字接上，不是恒真）。 -/
theorem BSteps_eq_encoded (D s : ℕ) :
    BSteps D s = (tapeToBits s (List.replicate D 0)).length * (s + 2) := by
  rw [BCells_eq]; rfl

/-- 每多走一格（符号格）成本恰加 `s·(s+2)` ⇒ 成本对 `D` **线性**。 -/
theorem BSteps_succ (D s : ℕ) :
    BSteps (D + 1) s = BSteps D s + s * (s + 2) := by
  simp [BSteps]; ring

/-- 上游真机器给的界 `s+2 ≤ 3s+5` 逐格搬上来。 -/
theorem BSteps_le (D s : ℕ) : BSteps D s ≤ D * s * (3 * s + 5) := by
  have h : s + 2 ≤ 3 * s + 5 := by omega
  exact Nat.mul_le_mul_left (D * s) h

/-- **B 栏是多项式**：`s = log₂ m + 1 ≤ m` ⇒ 成本 `≤ D·m·(3m+5)`（对 `D`、`m` 都多项式）。 -/
theorem BSteps_le_poly {m : ℕ} (hm : 0 < m) (D : ℕ) :
    BSteps D (blockWidth m) ≤ D * m * (3 * m + 5) := by
  have h1 : blockWidth m ≤ m := blockWidth_le hm
  have h2 : blockWidth m + 2 ≤ 3 * m + 5 := by omega
  calc BSteps D (blockWidth m) = D * blockWidth m * (blockWidth m + 2) := rfl
    _ ≤ D * m * (3 * m + 5) := Nat.mul_le_mul (Nat.mul_le_mul_left D h1) h2

/-! ## §4 不可兼得：状态数 `≥ 字母表大小` 的下界（机检的反证） -/

/-- **下界（非上界）**：若一台机器的 `δ` **表**在读**同一个**符号 `a` 时，把 `m` 个状态
映到 `m` 个互不相同的符号（`(M.δ (f i) a).2.1 = g i`，`g` 单射），则 `m ≤ |Q|`。
注意这只是 **`δ` 表的约束，不是「运行时真的写出」**：取 `f i := M.accept`（停机态）时，
`δ` 表照样可以映到任意 `g i`，而 `step` 在停机态是恒等——一格也没写。
**不是空前提**：§2 的 `A_delivers` 给出可达的正向见证；否证侧见下一条。 -/
theorem blind_write_needs_states {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    (M : TM Q Γ) (a : Γ) {m : ℕ} (f : Fin m → Q) (g : Fin m → Γ)
    (hg : Function.Injective g) (hd : ∀ i, (M.δ (f i) a).2.1 = g i) :
    m ≤ Fintype.card Q := by
  have hf : Function.Injective f := by
    intro i j hij
    apply hg
    rw [← hd i, ← hd j, hij]
  simpa using Fintype.card_le_of_injective f hf

/-- A 栏**恰好**踩到这条下界：它写得出 `m` 个符号，状态数 `2m+1 ≥ m`。 -/
theorem A_meets_lower_bound (m : ℕ) (hm : 0 < m) (a : Sym) :
    m ≤ Fintype.card (CarryCtrlF m) := by
  have := blind_write_needs_states (carryMF m hm) a
    (fun i : Fin m => CarryCtrlF.toCell i) (fun i => Sym.data i.val)
    (fun i j h => Fin.ext (data_inj h)) (fun i => A_delivers m hm a i)
  rw [A_stateCount] at this ⊢; exact this

/-! ## §5 C 栏：2 状态、只读不写 ⇒ 只能导航，不能搬运（把上游结论接进对照） -/

abbrev SymE : Type := OnTapeProgram.SymE
abbrev FetchCtrl : Type := OnTapeProgram.FetchCtrl
abbrev fetchM : TM FetchCtrl SymE := OnTapeProgram.fetchM

/-- C 栏状态数 = 2（上游已机检，这里接进对照）。 -/
theorem C_stateCount : OnTapeProgram.fetchStateCount = 2 :=
  OnTapeProgram.fetchStateCount_eq_two

/-- C 栏**写 = 读**：输出的符号永远是读到的那个（上游 `fetch_noWrite`）。 -/
theorem C_write_is_read (s : FetchCtrl) (a : SymE) : (fetchM.δ s a).2.1 = a :=
  OnTapeProgram.fetch_noWrite s a

/-- C 栏搬不动：头下不是 `a'` 时，它写不出 `a'`。 -/
theorem C_cannot_deliver (s : FetchCtrl) (a a' : SymE) (h : a' ≠ a) :
    (fetchM.δ s a).2.1 ≠ a' := by
  rw [C_write_is_read]; exact fun hh => h hh.symm

section CFintype
/-- 只为这条否证在本文件里登记 `FetchCtrl` 的 2 元状态集（`local`，不外泄）。 -/
local instance : Fintype FetchCtrl where
  elems := {OnTapeProgram.FetchCtrl.goL, OnTapeProgram.FetchCtrl.fin}
  complete := by intro x; cases x <;> simp

/-- C 栏的**机检否证**：它写不出 3 个互不相同的符号（读同一个 `a` 时）。
**真因是「读啥写啥」**（`C_write_is_read`：`δ` 只看读到的符号，写回的永远等于读到的），
与「只有 2 个状态」**无关**——`blind_write_needs_states` 只是恰好也能推出这条否证；
任何状态数的「只读不写」机器都写不出第二个符号。 -/
theorem C_cannot_deliver_three (a : SymE) :
    ¬ ∃ f : Fin 3 → FetchCtrl, ∀ i,
        (fetchM.δ (f i) a).2.1 = some (Sym.data i.val) := by
  rintro ⟨f, hf⟩
  have h := blind_write_needs_states fetchM a f (fun i => some (Sym.data i.val))
    (fun i j hij => Fin.ext (data_inj (Option.some.inj hij))) hf
  have hcard : Fintype.card FetchCtrl = 2 := rfl
  rw [hcard] at h
  omega
end CFintype

/-! ## §6 两栏对照（合成定理） -/

/-- 卡里 §1 要的形状：口径定死 = 「字母表有限、`Sym` 只是运输」+ A 栏状态数 `2·c.m+1`。 -/
theorem carry_finite_alphabet (c : MachineCode) (hm : 0 < c.m) :
    Fintype.card (Alphabet c) = c.m ∧ Fintype.card (CarryCtrlF c.m) = 2 * c.m + 1 :=
  ⟨alphabet_card c, A_stateCount c.m⟩

/-- **本定理不表达权衡**：它只是把 A/B 两栏各自的数字**并排**陈述——A 的状态数
`2·c.m+1`、B 的状态数 `4`、`BSteps` 的定义式、以及 `BSteps` 的多项式上界；四项互不相干
（第三项就是 `rfl`），结论里既没有 A 的步数，也没有任何「此消彼长」命题。
真正的同实例对照（同一 `m`、同一 `L`，两栏步数都来自 `run`）见
`PvsNP/CarryTradeoffSharp.lean` 的 `tradeoff_states` / `tradeoff_steps` /
`no_constant_exchange`。 -/
theorem carry_tradeoff (c : MachineCode) (hm : 0 < c.m) :
    Fintype.card (CarryCtrlF c.m) = 2 * c.m + 1
    ∧ Fintype.card ShiftCtrl = 4
    ∧ (∀ D : ℕ, BSteps D (blockWidth c.m) = D * blockWidth c.m * (blockWidth c.m + 2))
    ∧ (∀ D : ℕ, BSteps D (blockWidth c.m) ≤ D * c.m * (3 * c.m + 5)) :=
  ⟨A_stateCount c.m, B_stateCount, fun _ => rfl, fun D => BSteps_le_poly hm D⟩

/-- 具体一例（`m = 3`：状态 `7 vs 4`；`D = 10`：步 `13 vs 80`）。数字都是算出来的。 -/
theorem concrete_three :
    Fintype.card (CarryCtrlF 3) = 7 ∧ Fintype.card ShiftCtrl = 4
    ∧ BSteps 10 (blockWidth 3) = 80 ∧ blockWidth 3 = 2 := by
  refine ⟨by rw [A_stateCount], B_stateCount, ?_, ?_⟩
  · rw [show blockWidth 3 = 2 from by decide]; decide
  · decide

/-! ## §7 推荐：用 A 栏

**推荐 A**（控制里存 `a'`，`carryMF`），三条：

1. **步数最小**：`|left|+3` 一趟到位，没有 `s²` 因子，也不把带子拉长 `s` 倍；
   B 每走一格 `s+2` 步、要走 `D·s` 格 ⇒ 白付「带长 ×`s`」和「单格 ×`s`」两笔。
2. **状态数在本模型里便宜**：状态数不进空间/时间账；`2·c.m+1` 对**每一台** `c` 是常数
   （`c.m` 由 `c` 钉死，§1 口径）。「与字母表无关」只在**一台机器吃所有 `c`** 时才是硬约束。
3. A **踩到 §4 下界**（`A_meets_lower_bound`）：写 `m` 个符号至少要 `m` 个状态，`2m+1` 已是最优量级；
   B 的 4 个状态不是「省状态」，是把符号摊成比特、把账挪到步数（`D·s·(s+2)`）。

**什么时候选 B**：只有状态数被外部钉死（通用解释器一台吃所有 `c` / 状态表要塞定长块）时，
B 的「4 状态、与 `|Γ|` 无关」才是真收益，代价是 `log²` 因子 + 带长 ×`log`。
**C 永远不够**（`C_cannot_deliver_three`）：这台机器写不出「头下没有」的符号——真因是它
**读啥写啥**（`C_write_is_read`，`δ` 只看读到的符号），与状态数是 2 无关；换任何状态数都一样。
-/

/-! ## 公理自检 -/
#print axioms alphabet_card
#print axioms alphabet_fits
#print axioms symBits_injective
#print axioms A_stateCount
#print axioms A_steps_exact
#print axioms B_stateCount
#print axioms B_perCell
#print axioms BSteps_eq_encoded
#print axioms BSteps_le_poly
#print axioms blind_write_needs_states
#print axioms C_cannot_deliver_three
#print axioms carry_tradeoff
#print axioms concrete_three

end CarryTradeoff
end PvsNP
