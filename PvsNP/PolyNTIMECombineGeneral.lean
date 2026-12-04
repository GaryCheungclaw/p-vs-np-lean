/-
# E30：`MachineOrCombine` 的**一般化** —— 任意两台共享字母表的机器之并

E28（`PvsNP/PolyNTIMECombineInstance.lean`）只给出 `MachineOrCombine` 的**一对具体机器**
（`M1` 认 `{[]}`、`M2` 认 `{[true,true]}`，`nQ` 分别为 2 与 4）。本文件把那个构造
**整体参数化**：对**任意**两台 `NondetTM`（任意状态数 `nQ`、任意转移表 `stepN`、
任意接受集 `acc`、任意多项式时间界），只要它们的**字母表/空白符/输入编码一致**，
就构造出合并机并证明 E28 的核心模拟引理的一般版。

## 做了什么（全部机器检验，零 `sorry`）

1. **状态布局一般化**：`cNQ P = M1.nQ + M2.nQ + 2`（状态数 `1 + (nQ₁+1) + (nQ₂+1)`），
   首态 `0` 一步非确定分派到 `emb1 M1.start` / `emb2 M2.start`；
   `emb1 i = 1 + i`、`emb2 j = M1.nQ + 2 + j`，逆映射 `dec1/dec2`（带钳制），
   并证 `dec1 ∘ emb1 = id`、`dec2 ∘ emb2 = id`（`dec1_emb1` / `dec2_emb2`）。
2. **转移表逐条落地**：`stepN_combine_zero` / `stepN_combine_emb1` /
   `stepN_combine_emb2` —— 子机状态上的转移就是子机自己的转移表
   （分支二的符号经 `up21/up12` 在两个字母表间搬运）。
3. **格局级模拟**：`step_combine_emb1/2`、`halted_mapCfg1/2`、
   `acc12_mapCfg1/2`，以及**核心模拟引理**

       run (combine P) (t+1) (init (combine P) x)
         = (run P.M1 t (init P.M1 x)).map (mapCfg1 P)
         ++ (run P.M2 t (init P.M2 x)).map (mapCfg2 P)

   即「先分派一步，此后两支各自逐字模拟」。（`run_combine`）
4. **总性**：若 `M1` 在 `T1 x` 步内全停机、`M2` 在 `T2 x` 步内全停机，
   则合成机在 `max (T1 x) (T2 x) + 1` 步内全停机（`combine_total_fun`）；
   对多项式界得到 `(c₁+c₂+1)(n+1)^(max k₁ k₂)`（`combine_total_poly`，算术见 `poly_bound`）。
5. **接受性**：`AcceptsWithin (combine P) acc12 x (max T1 T2 + 1) ↔
   AcceptsWithin M1 acc1 x (T1 x) ∨ AcceptsWithin M2 acc2 x (T2 x)`
   （`combine_accepts_fun`；多项式版 `combine_accepts_poly`）。
6. **语言层收口**：`union_mem_PolyNTIME` —— 任意两台**共享字母表的机器**
   所接受的两个语言之并仍属于 `PolyNTIME`（时间界 `(c₁+c₂+1)(n+1)^(max k₁ k₂)`）。
7. **`MachineOrCombine` 形状**：`machineOrCombine_compat`（E25 的字段结构，
   额外带「两台机各自在该界内总停机」与「字母表兼容」两条前提 —— 见下面的边界说明）。
8. **防退化 / 新实例**：`N1` 认「以 `true` 开头」、`N2` 认「以 `false,false` 开头」
   （**不是** E28 的那一对），证 `n1_accepts_iff` / `n2_accepts_iff` /
   `n1_total_one` / `n2_total_two`，并给出 `union_instance`：
   该并语言属于 `PolyNTIME`；另用 `combine_accepts_true` / `combine_accepts_ff` /
   `combine_rejects_false` 三条定理锁住接受/拒绝，且 §12 的 `#eval` 给出
   真实计算出的格局状态序列。

## 边界（必读，和 E25 的假设口径对齐）

* **字母表兼容是硬前提**。本构造让两条分支共用同一条物理带；分支二的符号必须
  就是分支一的符号，所以要求 `M1.nΓ = M2.nΓ`、空白符一致、`inp` 一致
  （打包成 `CompatPair`）。若两台机的字母表/输入编码不同，直接共用带子会
  读错符号；正确做法是先在带上做一次编码转换（或双轨乘积字母表），
  这需要额外的重写相位与更复杂的模拟关系，**本文件不做**。
  因此本文件**没有**证明 E25 字面上的全称 `MachineOrCombine`
  （它对任意字母表、且**不假设**子机总停机）。
* **总停机前提**。E25 的 `MachineOrCombine` 定义里没有「`M1`/`M2` 在给定界内
  全停机」这一条；但对非总停机机器，该等价式一般不成立（子机可能在界外才接受，
  而合成机的界更大）。E25 的实际使用（`PolyNTIME_union_of_combine`）里两台机
  都来自 `PolyNTIME`，总停机是现成的。所以本文件把总性写成显式前提，
  给出的是**可直接用于 `PolyNTIME` 并封闭**的形式，而不是逐字复刻 E25 的定义。
* 因此 `PolyNTIME` 对**任意**两语言的并无条件封闭，仍差「任意字母表 → 共享字母表」
  这一步（机器重编码）。本文件把它作为唯一剩余缺口明确登记，不假称已证。
* 不碰 `MachineAndCombine`（交）、不碰重编码。
* 零 `sorry` / `admit` / 新增 `axiom`；公理足迹见 §13。
-/

import PvsNP.PolyNTIMEClosure
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PvsNP.PolyNTIMECombineGeneral

open PvsNP.NondetTMReal
open PvsNP.PolyNTIMESingle (PolyNTIME)

/-! ## 1. 字母表之间的符号搬运 -/

/-- `h : a = b` 时，把 `b` 侧符号搬到 `a` 侧（`Fin (b+1) → Fin (a+1)`）。 -/
def up12 {a b : Nat} (h : a = b) : Fin (b + 1) → Fin (a + 1) :=
  fun x => Fin.cast (by omega) x

/-- 反方向：把 `a` 侧符号搬到 `b` 侧（`Fin (a+1) → Fin (b+1)`）。 -/
def up21 {a b : Nat} (h : a = b) : Fin (a + 1) → Fin (b + 1) :=
  fun x => Fin.cast (by omega) x

theorem up12_up21 {a b : Nat} (h : a = b) (x : Fin (a + 1)) :
    up12 h (up21 h x) = x := by
  apply Fin.ext
  rfl

theorem up21_up12 {a b : Nat} (h : a = b) (x : Fin (b + 1)) :
    up21 h (up12 h x) = x := by
  apply Fin.ext
  rfl

/-! ## 2. 兼容对：共享同一条带子的两台机 -/

/-- 一台机器对：两台机字母表大小相同，且空白符与输入编码在搬运后一致。
只有满足这一条的机器对才能共用一条物理带子。 -/
structure CompatPair where
  M1 : NondetTM
  M2 : NondetTM
  hΓ : M1.nΓ = M2.nΓ
  hblank : up12 hΓ M2.blank = M1.blank
  hinp : ∀ b : Bool, up12 hΓ (M2.inp b) = M1.inp b

/-! ## 3. 状态布局与嵌入 -/

/-- 合并机的 `nQ`：状态总数 `1 + (nQ₁+1) + (nQ₂+1)` 减去 1。 -/
@[reducible] def cNQ (P : CompatPair) : Nat := P.M1.nQ + P.M2.nQ + 2

/-- `M1` 的状态嵌入：`i ↦ 1 + i`。 -/
def emb1 (P : CompatPair) (i : Fin (P.M1.nQ + 1)) : Fin (cNQ P + 1) :=
  ⟨1 + (i : Nat), by have := i.isLt; simp [cNQ]; omega⟩

/-- `M2` 的状态嵌入：`j ↦ nQ₁ + 2 + j`。 -/
def emb2 (P : CompatPair) (j : Fin (P.M2.nQ + 1)) : Fin (cNQ P + 1) :=
  ⟨P.M1.nQ + 2 + (j : Nat), by have := j.isLt; simp [cNQ]; omega⟩

/-- `emb1` 的左逆（带钳制，只在前像上有意义）。 -/
def dec1 (P : CompatPair) (q : Fin (cNQ P + 1)) : Fin (P.M1.nQ + 1) :=
  ⟨min ((q : Nat) - 1) P.M1.nQ,
    by have := Nat.min_le_right ((q : Nat) - 1) P.M1.nQ; omega⟩

/-- `emb2` 的左逆（带钳制）。 -/
def dec2 (P : CompatPair) (q : Fin (cNQ P + 1)) : Fin (P.M2.nQ + 1) :=
  ⟨min ((q : Nat) - (P.M1.nQ + 2)) P.M2.nQ,
    by have := Nat.min_le_right ((q : Nat) - (P.M1.nQ + 2)) P.M2.nQ; omega⟩

theorem dec1_emb1 (P : CompatPair) (i : Fin (P.M1.nQ + 1)) :
    dec1 P (emb1 P i) = i := by
  apply Fin.ext
  show min (1 + (i : Nat) - 1) P.M1.nQ = (i : Nat)
  rw [show 1 + (i : Nat) - 1 = (i : Nat) by omega,
    Nat.min_eq_left (by have := i.isLt; omega)]

theorem dec2_emb2 (P : CompatPair) (j : Fin (P.M2.nQ + 1)) :
    dec2 P (emb2 P j) = j := by
  apply Fin.ext
  show min (P.M1.nQ + 2 + (j : Nat) - (P.M1.nQ + 2)) P.M2.nQ = (j : Nat)
  rw [show P.M1.nQ + 2 + (j : Nat) - (P.M1.nQ + 2) = (j : Nat) by omega,
    Nat.min_eq_left (by have := j.isLt; omega)]

/-! ## 4. 合并机 -/

/-- **合并机**：首态一步非确定分派到两支；`emb1` 区间复制 `M1` 的转移，
`emb2` 区间复制 `M2` 的转移（符号经 `up21` 读入、`up12` 写出）。 -/
@[reducible] def combine (P : CompatPair) : NondetTM where
  nQ := cNQ P
  nΓ := P.M1.nΓ
  start := ⟨0, by simp [cNQ]⟩
  blank := P.M1.blank
  inp := P.M1.inp
  stepN := fun q a =>
    if _h0 : (q : Nat) = 0 then
      [(emb1 P P.M1.start, a, Dir.stay), (emb2 P P.M2.start, a, Dir.stay)]
    else if _h1 : (q : Nat) ≤ P.M1.nQ + 1 then
      (P.M1.stepN (dec1 P q) a).map (fun p => (emb1 P p.1, p.2.1, p.2.2))
    else
      (P.M2.stepN (dec2 P q) (up21 P.hΓ a)).map
        (fun p => (emb2 P p.1, up12 P.hΓ p.2.1, p.2.2))

theorem combine_nQ (P : CompatPair) : (combine P).nQ = P.M1.nQ + P.M2.nQ + 2 := rfl
theorem combine_nG (P : CompatPair) : (combine P).nΓ = P.M1.nΓ := rfl
theorem combine_start (P : CompatPair) : (combine P).start = (0 : Fin (cNQ P + 1)) := rfl
theorem combine_blank (P : CompatPair) : (combine P).blank = P.M1.blank := rfl
theorem combine_inp (P : CompatPair) : (combine P).inp = P.M1.inp := rfl

/-! ## 5. 转移表还原 -/

theorem stepN_combine_zero (P : CompatPair) (a : Fin (P.M1.nΓ + 1)) :
    (combine P).stepN (0 : Fin (cNQ P + 1)) a =
      [(emb1 P P.M1.start, a, Dir.stay), (emb2 P P.M2.start, a, Dir.stay)] := by
  rfl

theorem stepN_combine_emb1 (P : CompatPair) (i : Fin (P.M1.nQ + 1))
    (a : Fin (P.M1.nΓ + 1)) :
    (combine P).stepN (emb1 P i) a =
      (P.M1.stepN i a).map (fun p => (emb1 P p.1, p.2.1, p.2.2)) := by
  simp only [combine]
  have hv : ((emb1 P i : Fin (cNQ P + 1)) : Nat) = 1 + (i : Nat) := rfl
  rw [hv]
  have h0 : ¬ (1 + (i : Nat) = 0) := by omega
  rw [dif_neg h0]
  have h1 : 1 + (i : Nat) ≤ P.M1.nQ + 1 := by have := i.isLt; omega
  rw [dif_pos h1, dec1_emb1]

theorem stepN_combine_emb2 (P : CompatPair) (j : Fin (P.M2.nQ + 1))
    (a : Fin (P.M1.nΓ + 1)) :
    (combine P).stepN (emb2 P j) a =
      (P.M2.stepN j (up21 P.hΓ a)).map
        (fun p => (emb2 P p.1, up12 P.hΓ p.2.1, p.2.2)) := by
  simp only [combine]
  have hv : ((emb2 P j : Fin (cNQ P + 1)) : Nat) = P.M1.nQ + 2 + (j : Nat) := rfl
  rw [hv]
  have h0 : ¬ (P.M1.nQ + 2 + (j : Nat) = 0) := by omega
  rw [dif_neg h0]
  have h1 : ¬ (P.M1.nQ + 2 + (j : Nat) ≤ P.M1.nQ + 1) := by omega
  rw [dif_neg h1, dec2_emb2]

/-! ## 6. 格局映射 -/

/-- `M1` 的格局进合并机：只换状态，带子原样保留。 -/
def mapCfg1 (P : CompatPair) (c : C P.M1) : C (combine P) :=
  ⟨emb1 P c.state, c.left, c.head, c.right⟩

/-- `M2` 的格局进合并机：换状态，并把带子符号经 `up12` 搬到合并机字母表。 -/
def mapCfg2 (P : CompatPair) (c : C P.M2) : C (combine P) :=
  ⟨emb2 P c.state, c.left.map (up12 P.hΓ), up12 P.hΓ c.head,
    c.right.map (up12 P.hΓ)⟩

/-! ## 7. 带头移动与单步 -/

/-- 分支一：`move` 与 `mapCfg1` 交换（合并机空白符就是 `M1.blank`）。 -/
theorem move_combine_emb1 (P : CompatPair) (s : Fin (P.M1.nQ + 1))
    (l : List (Fin (P.M1.nΓ + 1))) (a : Fin (P.M1.nΓ + 1))
    (r : List (Fin (P.M1.nΓ + 1))) (d : Dir) :
    move (combine P) (emb1 P s) l a r d = mapCfg1 P (move P.M1 s l a r d) := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- 分支二：`move` 与 `mapCfg2` 交换；越界写空白时用 `hblank`。 -/
theorem move_combine_emb2 (P : CompatPair) (s : Fin (P.M2.nQ + 1))
    (l : List (Fin (P.M2.nΓ + 1))) (a : Fin (P.M2.nΓ + 1))
    (r : List (Fin (P.M2.nΓ + 1))) (d : Dir) :
    move (combine P) (emb2 P s) (l.map (up12 P.hΓ)) (up12 P.hΓ a)
        (r.map (up12 P.hΓ)) d =
      mapCfg2 P (move P.M2 s l a r d) := by
  cases d with
  | stay => rfl
  | left =>
      cases l with
      | nil =>
          show (⟨emb2 P s, [], (combine P).blank,
              up12 P.hΓ a :: List.map (up12 P.hΓ) r⟩ : C (combine P)) =
            ⟨emb2 P s, [], up12 P.hΓ P.M2.blank,
              up12 P.hΓ a :: List.map (up12 P.hΓ) r⟩
          rw [show up12 P.hΓ P.M2.blank = (combine P).blank from
            P.hblank.trans (combine_blank P).symm]
      | cons b l' => rfl
  | right =>
      cases r with
      | nil =>
          show (⟨emb2 P s, up12 P.hΓ a :: List.map (up12 P.hΓ) l,
              (combine P).blank, []⟩ : C (combine P)) =
            ⟨emb2 P s, up12 P.hΓ a :: List.map (up12 P.hΓ) l,
              up12 P.hΓ P.M2.blank, []⟩
          rw [show up12 P.hΓ P.M2.blank = (combine P).blank from
            P.hblank.trans (combine_blank P).symm]
      | cons b r' => rfl

theorem step_combine_emb1 (P : CompatPair) (c : C P.M1) :
    step (combine P) (mapCfg1 P c) = (step P.M1 c).map (mapCfg1 P) := by
  have hstep : step P.M1 c =
      (P.M1.stepN c.state c.head).map
        (fun p : Fin (P.M1.nQ + 1) × Fin (P.M1.nΓ + 1) × Dir =>
          move P.M1 p.1 c.left p.2.1 c.right p.2.2) := rfl
  have h12 : step (combine P) (mapCfg1 P c) =
      (P.M1.stepN c.state c.head).map
        ((fun p : Fin ((combine P).nQ + 1) × Fin ((combine P).nΓ + 1) × Dir =>
            move (combine P) p.1 c.left p.2.1 c.right p.2.2) ∘
         (fun p : Fin (P.M1.nQ + 1) × Fin (P.M1.nΓ + 1) × Dir =>
            (emb1 P p.1, p.2.1, p.2.2))) := by
    show ((combine P).stepN (emb1 P c.state) c.head).map
        (fun p : Fin ((combine P).nQ + 1) × Fin ((combine P).nΓ + 1) × Dir =>
          move (combine P) p.1 c.left p.2.1 c.right p.2.2) = _
    rw [stepN_combine_emb1]
    exact List.map_map
  rw [h12, hstep, List.map_map]
  apply List.map_congr_left
  intro p _
  exact move_combine_emb1 P p.1 c.left p.2.1 c.right p.2.2

theorem step_combine_emb2 (P : CompatPair) (c : C P.M2) :
    step (combine P) (mapCfg2 P c) = (step P.M2 c).map (mapCfg2 P) := by
  have hstep : step P.M2 c =
      (P.M2.stepN c.state c.head).map
        (fun p : Fin (P.M2.nQ + 1) × Fin (P.M2.nΓ + 1) × Dir =>
          move P.M2 p.1 c.left p.2.1 c.right p.2.2) := rfl
  have h12 : step (combine P) (mapCfg2 P c) =
      (P.M2.stepN c.state c.head).map
        ((fun p : Fin ((combine P).nQ + 1) × Fin ((combine P).nΓ + 1) × Dir =>
            move (combine P) p.1 (c.left.map (up12 P.hΓ)) p.2.1
              (c.right.map (up12 P.hΓ)) p.2.2) ∘
         (fun p : Fin (P.M2.nQ + 1) × Fin (P.M2.nΓ + 1) × Dir =>
            (emb2 P p.1, up12 P.hΓ p.2.1, p.2.2))) := by
    show ((combine P).stepN (emb2 P c.state) (up12 P.hΓ c.head)).map
        (fun p : Fin ((combine P).nQ + 1) × Fin ((combine P).nΓ + 1) × Dir =>
          move (combine P) p.1 (c.left.map (up12 P.hΓ)) p.2.1
            (c.right.map (up12 P.hΓ)) p.2.2) = _
    rw [stepN_combine_emb2 P c.state (up12 P.hΓ c.head)]
    rw [up21_up12]
    exact List.map_map
  rw [h12, hstep, List.map_map]
  apply List.map_congr_left
  intro p _
  exact move_combine_emb2 P p.1 c.left p.2.1 c.right p.2.2

/-! ## 8. 停机与接受的搬运 -/

theorem halted_mapCfg1 (P : CompatPair) (c : C P.M1) :
    Halted (combine P) (mapCfg1 P c) ↔ Halted P.M1 c := by
  show ((combine P).stepN (emb1 P c.state) c.head = []) ↔
    (P.M1.stepN c.state c.head = [])
  rw [stepN_combine_emb1]
  exact List.map_eq_nil_iff

theorem halted_mapCfg2 (P : CompatPair) (c : C P.M2) :
    Halted (combine P) (mapCfg2 P c) ↔ Halted P.M2 c := by
  show ((combine P).stepN (emb2 P c.state) (up12 P.hΓ c.head) = []) ↔
    (P.M2.stepN c.state c.head = [])
  rw [stepN_combine_emb2 P c.state (up12 P.hΓ c.head), up21_up12]
  exact List.map_eq_nil_iff

/-- 合并机的接受集：分派态拒绝，两支各自转交子机接受集。 -/
def acc12 (P : CompatPair) (acc1 : Fin (P.M1.nQ + 1) → Bool)
    (acc2 : Fin (P.M2.nQ + 1) → Bool) : Fin ((combine P).nQ + 1) → Bool :=
  fun q =>
    if (q : Nat) = 0 then false
    else if (q : Nat) ≤ P.M1.nQ + 1 then acc1 (dec1 P q)
    else acc2 (dec2 P q)

theorem acc12_mapCfg1 (P : CompatPair) (acc1 : Fin (P.M1.nQ + 1) → Bool)
    (acc2 : Fin (P.M2.nQ + 1) → Bool) (c : C P.M1) :
    acc12 P acc1 acc2 (mapCfg1 P c).state = acc1 c.state := by
  have hv : ((emb1 P c.state : Fin (cNQ P + 1)) : Nat) = 1 + (c.state : Nat) := rfl
  have h0 : ¬ (1 + (c.state : Nat) = 0) := by omega
  have h1 : 1 + (c.state : Nat) ≤ P.M1.nQ + 1 := by have := c.state.isLt; omega
  simp only [acc12, mapCfg1, hv, h0, h1, if_false, if_true]
  rw [dec1_emb1]

theorem acc12_mapCfg2 (P : CompatPair) (acc1 : Fin (P.M1.nQ + 1) → Bool)
    (acc2 : Fin (P.M2.nQ + 1) → Bool) (c : C P.M2) :
    acc12 P acc1 acc2 (mapCfg2 P c).state = acc2 c.state := by
  have hv : ((emb2 P c.state : Fin (cNQ P + 1)) : Nat) = P.M1.nQ + 2 + (c.state : Nat) := rfl
  have h0 : ¬ (P.M1.nQ + 2 + (c.state : Nat) = 0) := by omega
  have h1 : ¬ (P.M1.nQ + 2 + (c.state : Nat) ≤ P.M1.nQ + 1) := by omega
  simp only [acc12, mapCfg2, hv, h0, h1, if_false]
  rw [dec2_emb2]

/-! ## 9. 运行级模拟 -/

theorem run_combine_one (P : CompatPair) (x : List Bool) :
    run (combine P) 1 (init (combine P) x) =
      [mapCfg1 P (init P.M1 x), mapCfg2 P (init P.M2 x)] := by
  cases x with
  | nil =>
      simp only [run_succ, run_zero, List.flatMap_singleton]
      simp [step, combine, init, mapCfg1, mapCfg2, move, P.hblank]
  | cons b bs =>
      simp only [run_succ, run_zero, List.flatMap_singleton]
      simp [step, combine, init, mapCfg1, mapCfg2, move, P.hinp]

/-- **核心模拟引理（一般版）**：先分派一步，此后两支各自逐字模拟。 -/
theorem run_combine (P : CompatPair) (x : List Bool) (t : Nat) :
    run (combine P) (t + 1) (init (combine P) x) =
      (run P.M1 t (init P.M1 x)).map (mapCfg1 P) ++
      (run P.M2 t (init P.M2 x)).map (mapCfg2 P) := by
  induction t with
  | zero => simpa using run_combine_one P x
  | succ t ih =>
      rw [show t + 1 + 1 = (t + 1) + 1 from rfl, run_succ, ih, List.flatMap_append]
      congr 1
      · rw [List.flatMap_map]
        rw [show (fun a => step (combine P) (mapCfg1 P a))
              = (fun a => (step P.M1 a).map (mapCfg1 P)) from
            funext (fun a => step_combine_emb1 P a)]
        rw [run_succ, List.map_flatMap]
      · rw [List.flatMap_map]
        rw [show (fun a => step (combine P) (mapCfg2 P a))
              = (fun a => (step P.M2 a).map (mapCfg2 P)) from
            funext (fun a => step_combine_emb2 P a)]
        rw [run_succ, List.map_flatMap]

/-- 分派态不是停机态（它恰有两个后继）。 -/
theorem combine_not_halted_init (P : CompatPair) (x : List Bool) :
    ¬ Halted (combine P) (init (combine P) x) := by
  intro h
  cases x with
  | nil =>
      have h' : (combine P).stepN (0 : Fin (cNQ P + 1)) (combine P).blank = [] := h
      rw [stepN_combine_zero] at h'
      exact absurd h' (by simp)
  | cons b bs =>
      have h' : (combine P).stepN (0 : Fin (cNQ P + 1)) ((combine P).inp b) = [] := h
      rw [stepN_combine_zero] at h'
      exact absurd h' (by simp)

/-! ## 10. 总性与接受性 -/

/-- 若在 `T` 时刻全都停机，则更晚时刻的运行集为空（因而「全停机」仍成立）。 -/
theorem halted_at_later (M : NondetTM) (x : List Bool) {T t : Nat}
    (hT : ∀ c ∈ run M T (init M x), Halted M c) (ht : T ≤ t) :
    ∀ c ∈ run M t (init M x), Halted M c := by
  intro c hc
  rcases Nat.lt_or_ge T t with h | h
  · have hnil : run M t (init M x) = [] := by
      have hk : t = T + 1 + (t - (T + 1)) := by omega
      rw [hk]
      exact run_nil_of_all_halted M (init M x) hT (t - (T + 1))
    rw [hnil] at hc
    exact absurd hc (by simp)
  · have heq : T = t := le_antisymm ht h
    rw [heq] at hT
    exact hT c hc

/-- **总性（一般版）**：两支分别在 `T1 x` / `T2 x` 步内全停机 ⇒
合成机在 `max (T1 x) (T2 x) + 1` 步内全停机。 -/
theorem combine_total_fun (P : CompatPair)
    (acc1 : Fin (P.M1.nQ + 1) → Bool) (acc2 : Fin (P.M2.nQ + 1) → Bool)
    (T1 T2 : List Bool → Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run P.M1 (T1 x) (init P.M1 x), Halted P.M1 c)
    (h2 : ∀ x : List Bool, ∀ c ∈ run P.M2 (T2 x) (init P.M2 x), Halted P.M2 c)
    (x : List Bool) :
    ∀ c ∈ run (combine P) (max (T1 x) (T2 x) + 1) (init (combine P) x),
      Halted (combine P) c := by
  intro c hc
  rw [run_combine P x (max (T1 x) (T2 x))] at hc
  rcases List.mem_append.mp hc with hmem | hmem
  · rcases List.mem_map.mp hmem with ⟨c1, hc1, rfl⟩
    exact (halted_mapCfg1 P c1).mpr
      (halted_at_later P.M1 x (h1 x) (Nat.le_max_left _ _) c1 hc1)
  · rcases List.mem_map.mp hmem with ⟨c2, hc2, rfl⟩
    exact (halted_mapCfg2 P c2).mpr
      (halted_at_later P.M2 x (h2 x) (Nat.le_max_right _ _) c2 hc2)

/-- **接受性（一般版）**：合成机在 `max T1 T2 + 1` 步内接受 ⟺ 两支之一在各自界内接受。 -/
theorem combine_accepts_fun (P : CompatPair)
    (acc1 : Fin (P.M1.nQ + 1) → Bool) (acc2 : Fin (P.M2.nQ + 1) → Bool)
    (T1 T2 : List Bool → Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run P.M1 (T1 x) (init P.M1 x), Halted P.M1 c)
    (h2 : ∀ x : List Bool, ∀ c ∈ run P.M2 (T2 x) (init P.M2 x), Halted P.M2 c)
    (x : List Bool) :
    AcceptsWithin (combine P) (acc12 P acc1 acc2) x (max (T1 x) (T2 x) + 1) ↔
      AcceptsWithin P.M1 acc1 x (T1 x) ∨ AcceptsWithin P.M2 acc2 x (T2 x) := by
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    rcases s with _ | t
    · rw [run_zero] at hc
      have hc' : c = init (combine P) x := by simpa using hc
      rw [hc'] at hh
      exact absurd hh (combine_not_halted_init P x)
    · rw [run_combine P x t] at hc
      rcases List.mem_append.mp hc with hmem | hmem
      · rcases List.mem_map.mp hmem with ⟨c1, hc1, rfl⟩
        have hh1 : Halted P.M1 c1 := (halted_mapCfg1 P c1).mp hh
        have ha1 : acc1 c1.state = true := by
          rw [← acc12_mapCfg1 P acc1 acc2 c1]; exact ha
        have hAcc : AcceptsWithin P.M1 acc1 x t := ⟨t, le_rfl, c1, hc1, hh1, ha1⟩
        refine Or.inl ?_
        by_cases hle : t ≤ T1 x
        · exact acceptsWithin_mono P.M1 acc1 x hle hAcc
        · push_neg at hle
          exact acceptsWithin_of_le_of_total P.M1 acc1 x (t := T1 x) (t' := t)
            (h1 x) (by omega) hAcc
      · rcases List.mem_map.mp hmem with ⟨c2, hc2, rfl⟩
        have hh2 : Halted P.M2 c2 := (halted_mapCfg2 P c2).mp hh
        have ha2 : acc2 c2.state = true := by
          rw [← acc12_mapCfg2 P acc1 acc2 c2]; exact ha
        have hAcc : AcceptsWithin P.M2 acc2 x t := ⟨t, le_rfl, c2, hc2, hh2, ha2⟩
        refine Or.inr ?_
        by_cases hle : t ≤ T2 x
        · exact acceptsWithin_mono P.M2 acc2 x hle hAcc
        · push_neg at hle
          exact acceptsWithin_of_le_of_total P.M2 acc2 x (t := T2 x) (t' := t)
            (h2 x) (by omega) hAcc
  · rintro (h | h)
    · obtain ⟨s, hs, c1, hc1, hh1, ha1⟩ := h
      refine ⟨s + 1, by omega, mapCfg1 P c1, ?_, (halted_mapCfg1 P c1).mpr hh1, ?_⟩
      · rw [run_combine P x s]
        exact List.mem_append_left _ (List.mem_map.2 ⟨c1, hc1, rfl⟩)
      · rw [acc12_mapCfg1 P acc1 acc2 c1]; exact ha1
    · obtain ⟨s, hs, c2, hc2, hh2, ha2⟩ := h
      refine ⟨s + 1, by omega, mapCfg2 P c2, ?_, (halted_mapCfg2 P c2).mpr hh2, ?_⟩
      · rw [run_combine P x s]
        exact List.mem_append_right _ (List.mem_map.2 ⟨c2, hc2, rfl⟩)
      · rw [acc12_mapCfg2 P acc1 acc2 c2]; exact ha2

/-! ## 11. 多项式界 -/

/-- 算术：`max (c₁ n^k₁) (c₂ n^k₂) + 1 ≤ (c₁+c₂+1) n^(max k₁ k₂)`，其中 `n = x.length + 1 ≥ 1`。 -/
theorem poly_bound (c1 k1 c2 k2 n : Nat) :
    max (c1 * (n + 1) ^ k1) (c2 * (n + 1) ^ k2) + 1 ≤
      (c1 + c2 + 1) * (n + 1) ^ (max k1 k2) := by
  set P := (n + 1) ^ (max k1 k2)
  have h1 : (n + 1) ^ k1 ≤ P :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ k2 ≤ P :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hp : 1 ≤ P := by
    have hpos : 0 < P := pow_pos (by omega) _
    omega
  have e1 : c1 * (n + 1) ^ k1 ≤ c1 * P := Nat.mul_le_mul_left c1 h1
  have e2 : c2 * (n + 1) ^ k2 ≤ c2 * P := Nat.mul_le_mul_left c2 h2
  have hmax : max (c1 * (n + 1) ^ k1) (c2 * (n + 1) ^ k2) ≤ c1 * P + c2 * P :=
    max_le (by omega) (by omega)
  have hfin : (c1 + c2 + 1) * P = c1 * P + c2 * P + P := by
    rw [show c1 + c2 + 1 = (c1 + c2) + 1 from rfl, Nat.add_mul, Nat.add_mul, one_mul]
  rw [hfin]
  omega

/-- 多项式版总性。 -/
theorem combine_total_poly (P : CompatPair)
    (acc1 : Fin (P.M1.nQ + 1) → Bool) (acc2 : Fin (P.M2.nQ + 1) → Bool)
    (c1 k1 c2 k2 : Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run P.M1 (c1 * (x.length + 1) ^ k1) (init P.M1 x),
      Halted P.M1 c)
    (h2 : ∀ x : List Bool, ∀ c ∈ run P.M2 (c2 * (x.length + 1) ^ k2) (init P.M2 x),
      Halted P.M2 c)
    (x : List Bool) :
    ∀ c ∈ run (combine P) ((c1 + c2 + 1) * (x.length + 1) ^ (max k1 k2))
        (init (combine P) x), Halted (combine P) c := by
  have hS : ∀ c ∈ run (combine P)
      (max (c1 * (x.length + 1) ^ k1) (c2 * (x.length + 1) ^ k2) + 1)
      (init (combine P) x), Halted (combine P) c :=
    combine_total_fun P acc1 acc2 _ _ h1 h2 x
  exact halted_at_later (combine P) x hS (poly_bound c1 k1 c2 k2 x.length)

/-- 多项式版接受性。 -/
theorem combine_accepts_poly (P : CompatPair)
    (acc1 : Fin (P.M1.nQ + 1) → Bool) (acc2 : Fin (P.M2.nQ + 1) → Bool)
    (c1 k1 c2 k2 : Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run P.M1 (c1 * (x.length + 1) ^ k1) (init P.M1 x),
      Halted P.M1 c)
    (h2 : ∀ x : List Bool, ∀ c ∈ run P.M2 (c2 * (x.length + 1) ^ k2) (init P.M2 x),
      Halted P.M2 c)
    (x : List Bool) :
    AcceptsWithin (combine P) (acc12 P acc1 acc2) x
        ((c1 + c2 + 1) * (x.length + 1) ^ (max k1 k2)) ↔
      AcceptsWithin P.M1 acc1 x (c1 * (x.length + 1) ^ k1) ∨
      AcceptsWithin P.M2 acc2 x (c2 * (x.length + 1) ^ k2) := by
  have hle : max (c1 * (x.length + 1) ^ k1) (c2 * (x.length + 1) ^ k2) + 1 ≤
      (c1 + c2 + 1) * (x.length + 1) ^ (max k1 k2) :=
    poly_bound c1 k1 c2 k2 x.length
  have htot : ∀ c ∈ run (combine P)
      (max (c1 * (x.length + 1) ^ k1) (c2 * (x.length + 1) ^ k2) + 1)
      (init (combine P) x), Halted (combine P) c :=
    combine_total_fun P acc1 acc2 _ _ h1 h2 x
  have hiff := combine_accepts_fun P acc1 acc2
    (fun x => c1 * (x.length + 1) ^ k1) (fun x => c2 * (x.length + 1) ^ k2) h1 h2 x
  constructor
  · intro h
    exact hiff.mp (acceptsWithin_of_le_of_total (combine P) (acc12 P acc1 acc2) x
      htot hle h)
  · intro h
    exact acceptsWithin_mono (combine P) (acc12 P acc1 acc2) x hle (hiff.mpr h)

/-! ## 12. `MachineOrCombine` 形状与语言层收口 -/

/-- **`MachineOrCombine` 的兼容版**：E25 的字段结构（合成机、接受集、多项式界、
总性、接受等价），前提是两机字母表兼容、且各自在给定界内总停机。 -/
theorem machineOrCombine_compat (P : CompatPair)
    (acc1 : Fin (P.M1.nQ + 1) → Bool) (acc2 : Fin (P.M2.nQ + 1) → Bool)
    (c1 k1 c2 k2 : Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run P.M1 (c1 * (x.length + 1) ^ k1) (init P.M1 x),
      Halted P.M1 c)
    (h2 : ∀ x : List Bool, ∀ c ∈ run P.M2 (c2 * (x.length + 1) ^ k2) (init P.M2 x),
      Halted P.M2 c) :
    ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (c k : Nat),
      (∀ x : List Bool, ∀ c' ∈ run M (c * (x.length + 1) ^ k) (init M x), Halted M c') ∧
      (∀ x : List Bool,
        AcceptsWithin M acc x (c * (x.length + 1) ^ k) ↔
          AcceptsWithin P.M1 acc1 x (c1 * (x.length + 1) ^ k1) ∨
          AcceptsWithin P.M2 acc2 x (c2 * (x.length + 1) ^ k2)) :=
  ⟨combine P, acc12 P acc1 acc2, c1 + c2 + 1, max k1 k2,
    combine_total_poly P acc1 acc2 c1 k1 c2 k2 h1 h2,
    fun x => combine_accepts_poly P acc1 acc2 c1 k1 c2 k2 h1 h2 x⟩

/-- **语言层主定理**：两台共享字母表的机器所接受的语言之并仍属于 `PolyNTIME`。 -/
theorem union_mem_PolyNTIME {L1 L2 : Lang} (P : CompatPair)
    (acc1 : Fin (P.M1.nQ + 1) → Bool) (acc2 : Fin (P.M2.nQ + 1) → Bool)
    (c1 k1 c2 k2 : Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run P.M1 (c1 * (x.length + 1) ^ k1) (init P.M1 x),
      Halted P.M1 c)
    (hm1 : ∀ x : List Bool, L1 x ↔
      AcceptsWithin P.M1 acc1 x (c1 * (x.length + 1) ^ k1))
    (h2 : ∀ x : List Bool, ∀ c ∈ run P.M2 (c2 * (x.length + 1) ^ k2) (init P.M2 x),
      Halted P.M2 c)
    (hm2 : ∀ x : List Bool, L2 x ↔
      AcceptsWithin P.M2 acc2 x (c2 * (x.length + 1) ^ k2)) :
    PvsNP.PolyNTIMESingle.PolyNTIME (fun x : List Bool => L1 x ∨ L2 x) := by
  refine ⟨combine P, acc12 P acc1 acc2, c1 + c2 + 1, max k1 k2,
    combine_total_poly P acc1 acc2 c1 k1 c2 k2 h1 h2, fun x => ?_⟩
  rw [combine_accepts_poly P acc1 acc2 c1 k1 c2 k2 h1 h2 x]
  exact ⟨fun h => h.elim (fun h1' => Or.inl ((hm1 x).mp h1'))
      (fun h2' => Or.inr ((hm2 x).mp h2')),
    fun h => h.elim (fun h1' => Or.inl ((hm1 x).mpr h1'))
      (fun h2' => Or.inr ((hm2 x).mpr h2'))⟩

/-! ## 13. 防退化：一对**新**机器（不是 E28 的那一对） -/

/-- 输入位到带符号：`false ↦ 1`、`true ↦ 2`；空白是 `0`。 -/
def bitSym (b : Bool) : Fin 3 := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩

def a0 : Fin 3 := ⟨0, by omega⟩
def a1 : Fin 3 := ⟨1, by omega⟩
def a2 : Fin 3 := ⟨2, by omega⟩

def q0 : Fin 3 := ⟨0, by omega⟩
def q1 : Fin 3 := ⟨1, by omega⟩
def q2 : Fin 3 := ⟨2, by omega⟩

def r0 : Fin 4 := ⟨0, by omega⟩
def r1 : Fin 4 := ⟨1, by omega⟩
def r2 : Fin 4 := ⟨2, by omega⟩
def r3 : Fin 4 := ⟨3, by omega⟩

/-- `N1`：认「以 `true` 开头」的输入。一步定胜负（读到 `true` 立刻接受）。 -/
def N1 : NondetTM where
  nQ := 2
  nΓ := 2
  start := q0
  blank := a0
  inp := bitSym
  stepN := fun q a =>
    if (q : Nat) = 0 then
      (if (a : Nat) = 2 then [(q1, a, Dir.stay)] else [(q2, a, Dir.stay)])
    else []

/-- `N2`：认「以 `false,false` 开头」的输入。两步定胜负。 -/
def N2 : NondetTM where
  nQ := 3
  nΓ := 2
  start := r0
  blank := a0
  inp := bitSym
  stepN := fun q a =>
    if (q : Nat) = 0 then
      (if (a : Nat) = 1 then [(r1, a, Dir.right)] else [(r3, a, Dir.stay)])
    else if (q : Nat) = 1 then
      (if (a : Nat) = 1 then [(r2, a, Dir.stay)] else [(r3, a, Dir.stay)])
    else []

def accN1 : Fin (N1.nQ + 1) → Bool := fun q => (q : Nat) = 1
def accN2 : Fin (N2.nQ + 1) → Bool := fun q => (q : Nat) = 2

/-- 两台机共享同一字母表/空白符/输入编码，构成兼容对。 -/
@[reducible] def Pex : CompatPair where
  M1 := N1
  M2 := N2
  hΓ := rfl
  hblank := rfl
  hinp := fun _ => rfl

/-! ### 13.1 两台新机器的语言刻画 -/

theorem n1_not_halted_init (x : List Bool) : ¬ Halted N1 (init N1 x) := by
  cases x with
  | nil => simp [Halted, init, N1, a0, q0]
  | cons b bs => cases b <;> simp [Halted, init, N1, bitSym, a0, a1, a2, q0]

theorem n1_run_one_nil : run N1 1 (init N1 []) = [⟨q2, [], a0, []⟩] := rfl

theorem n1_run_one_true (bs : List Bool) :
    run N1 1 (init N1 (true :: bs)) = [⟨q1, [], a2, bs.map bitSym⟩] := rfl

theorem n1_run_one_false (bs : List Bool) :
    run N1 1 (init N1 (false :: bs)) = [⟨q2, [], a1, bs.map bitSym⟩] := rfl

theorem n1_total_one (x : List Bool) :
    ∀ c ∈ run N1 1 (init N1 x), Halted N1 c := by
  cases x with
  | nil =>
      intro c hc
      rw [n1_run_one_nil] at hc
      have hc' : c = ⟨q2, [], a0, []⟩ := by simpa using hc
      rw [hc']; rfl
  | cons b bs =>
      intro c hc
      cases b with
      | true =>
          rw [n1_run_one_true] at hc
          have hc' : c = ⟨q1, [], a2, bs.map bitSym⟩ := by simpa using hc
          rw [hc']; rfl
      | false =>
          rw [n1_run_one_false] at hc
          have hc' : c = ⟨q2, [], a1, bs.map bitSym⟩ := by simpa using hc
          rw [hc']; rfl

/-- `N1` 一步内接受 ⟺ 输入以 `true` 开头。 -/
theorem n1_accepts_iff (x : List Bool) :
    AcceptsWithin N1 accN1 x 1 ↔ ∃ r : List Bool, x = true :: r := by
  constructor
  · rintro ⟨s, hs, c, hc, _hh, ha⟩
    interval_cases s
    · rw [run_zero] at hc
      have hc' : c = init N1 x := by simpa using hc
      rw [hc'] at _hh
      exact absurd _hh (n1_not_halted_init x)
    · cases x with
      | nil =>
          rw [n1_run_one_nil] at hc
          have hc' : c = ⟨q2, [], a0, []⟩ := by simpa using hc
          rw [hc'] at ha
          exact absurd ha (by simp [accN1, q2])
      | cons b bs =>
          cases b with
          | false =>
              rw [n1_run_one_false] at hc
              have hc' : c = ⟨q2, [], a1, bs.map bitSym⟩ := by simpa using hc
              rw [hc'] at ha
              exact absurd ha (by simp [accN1, q2])
          | true => exact ⟨bs, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨1, le_rfl, ⟨q1, [], a2, r.map bitSym⟩,
      by rw [n1_run_one_true]; simp, rfl, rfl⟩

theorem n2_not_halted_init (x : List Bool) : ¬ Halted N2 (init N2 x) := by
  cases x with
  | nil => simp [Halted, init, N2, a0, r0]
  | cons b bs => cases b <;> simp [Halted, init, N2, bitSym, a0, a1, a2, r0]

theorem n2_run_one_nil : run N2 1 (init N2 []) = [⟨r3, [], a0, []⟩] := rfl

theorem n2_run_one_true (bs : List Bool) :
    run N2 1 (init N2 (true :: bs)) = [⟨r3, [], a2, bs.map bitSym⟩] := rfl

theorem n2_run_one_false_nil :
    run N2 1 (init N2 [false]) = [⟨r1, [a1], a0, []⟩] := rfl

theorem n2_run_one_false_true (bs : List Bool) :
    run N2 1 (init N2 (false :: true :: bs)) = [⟨r1, [a1], a2, bs.map bitSym⟩] := rfl

theorem n2_run_one_false_false (bs : List Bool) :
    run N2 1 (init N2 (false :: false :: bs)) = [⟨r1, [a1], a1, bs.map bitSym⟩] := rfl

/-- `N2` 两步内接受 ⟺ 输入以 `false,false` 开头。 -/
theorem n2_accepts_iff (x : List Bool) :
    AcceptsWithin N2 accN2 x 2 ↔ ∃ r : List Bool, x = false :: false :: r := by
  constructor
  · rintro ⟨s, hs, c, hc, _hh, ha⟩
    interval_cases s
    · rw [run_zero] at hc
      have hc' : c = init N2 x := by simpa using hc
      rw [hc'] at _hh
      exact absurd _hh (n2_not_halted_init x)
    · -- s = 1：只有 r1 / r3，均不接受
      cases x with
      | nil =>
          rw [n2_run_one_nil] at hc
          have hc' : c = ⟨r3, [], a0, []⟩ := by simpa using hc
          rw [hc'] at ha; exact absurd ha (by simp [accN2, r1, r3])
      | cons b bs =>
          cases b with
          | true =>
              rw [n2_run_one_true] at hc
              have hc' : c = ⟨r3, [], a2, bs.map bitSym⟩ := by simpa using hc
              rw [hc'] at ha; exact absurd ha (by simp [accN2, r1, r3])
          | false =>
              cases bs with
              | nil =>
                  rw [n2_run_one_false_nil] at hc
                  have hc' : c = ⟨r1, [a1], a0, []⟩ := by simpa using hc
                  rw [hc'] at ha; exact absurd ha (by simp [accN2, r1, r3])
              | cons b' bs' =>
                  cases b' with
                  | true =>
                      rw [n2_run_one_false_true] at hc
                      have hc' : c = ⟨r1, [a1], a2, bs'.map bitSym⟩ := by simpa using hc
                      rw [hc'] at ha; exact absurd ha (by simp [accN2, r1, r3])
                  | false =>
                      rw [n2_run_one_false_false] at hc
                      have hc' : c = ⟨r1, [a1], a1, bs'.map bitSym⟩ := by simpa using hc
                      rw [hc'] at ha; exact absurd ha (by simp [accN2, r1, r3])
    · -- s = 2
      cases x with
      | nil =>
          rw [show run N2 2 (init N2 []) = [] from rfl] at hc
          exact absurd hc (by simp)
      | cons b bs =>
          cases b with
          | true =>
              rw [show run N2 2 (init N2 (true :: bs)) = [] from rfl] at hc
              exact absurd hc (by simp)
          | false =>
              cases bs with
              | nil =>
                  rw [show run N2 2 (init N2 [false]) = [⟨r3, [a1], a0, []⟩] from rfl] at hc
                  have hc' : c = ⟨r3, [a1], a0, []⟩ := by simpa using hc
                  rw [hc'] at ha; exact absurd ha (by simp [accN2, r1, r3])
              | cons b' bs' =>
                  cases b' with
                  | true =>
                      rw [show run N2 2 (init N2 (false :: true :: bs')) =
                        [⟨r3, [a1], a2, bs'.map bitSym⟩] from rfl] at hc
                      have hc' : c = ⟨r3, [a1], a2, bs'.map bitSym⟩ := by simpa using hc
                      rw [hc'] at ha; exact absurd ha (by simp [accN2, r1, r3])
                  | false =>
                      rw [show run N2 2 (init N2 (false :: false :: bs')) =
                        [⟨r2, [a1], a1, bs'.map bitSym⟩] from rfl] at hc
                      have hc' : c = ⟨r2, [a1], a1, bs'.map bitSym⟩ := by
                        simpa using hc
                      rw [hc'] at ha
                      exact ⟨bs', rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨2, le_rfl, ⟨r2, [a1], a1, r.map bitSym⟩,
      by rw [show run N2 2 (init N2 (false :: false :: r)) =
        [⟨r2, [a1], a1, r.map bitSym⟩] from rfl]; simp, rfl, rfl⟩

theorem n2_total_two (x : List Bool) :
    ∀ c ∈ run N2 2 (init N2 x), Halted N2 c := by
  cases x with
  | nil =>
      intro c hc
      rw [show run N2 2 (init N2 []) = [] from rfl] at hc
      exact absurd hc (by simp)
  | cons b bs =>
      cases b with
      | true =>
          intro c hc
          rw [show run N2 2 (init N2 (true :: bs)) = [] from rfl] at hc
          exact absurd hc (by simp)
      | false =>
          cases bs with
          | nil =>
              intro c hc
              rw [show run N2 2 (init N2 [false]) = [⟨r3, [a1], a0, []⟩] from rfl] at hc
              have hc' : c = ⟨r3, [a1], a0, []⟩ := by simpa using hc
              rw [hc']; rfl
          | cons b' bs' =>
              cases b' with
              | true =>
                  intro c hc
                  rw [show run N2 2 (init N2 (false :: true :: bs')) =
                    [⟨r3, [a1], a2, bs'.map bitSym⟩] from rfl] at hc
                  have hc' : c = ⟨r3, [a1], a2, bs'.map bitSym⟩ := by simpa using hc
                  rw [hc']; rfl
              | false =>
                  intro c hc
                  rw [show run N2 2 (init N2 (false :: false :: bs')) =
                    [⟨r2, [a1], a1, bs'.map bitSym⟩] from rfl] at hc
                  have hc' : c = ⟨r2, [a1], a1, bs'.map bitSym⟩ := by simpa using hc
                  rw [hc']; rfl

/-! ### 13.2 实例收口 -/

/-- `N1` 的语言属于 `PolyNTIME`（界 `1 * (n+1)^0`）。 -/
theorem n1_mem_PolyNTIME :
    PvsNP.PolyNTIMESingle.PolyNTIME (fun x : List Bool => ∃ r : List Bool, x = true :: r) :=
  ⟨N1, accN1, 1, 0,
    fun x c hc => by
      rw [show 1 * (x.length + 1) ^ 0 = 1 from by simp] at hc
      exact n1_total_one x c hc,
    fun x => by
      rw [show 1 * (x.length + 1) ^ 0 = 1 from by simp]
      exact (n1_accepts_iff x).symm⟩

/-- `N2` 的语言属于 `PolyNTIME`（界 `2 * (n+1)^0`）。 -/
theorem n2_mem_PolyNTIME :
    PvsNP.PolyNTIMESingle.PolyNTIME
      (fun x : List Bool => ∃ r : List Bool, x = false :: false :: r) :=
  ⟨N2, accN2, 2, 0,
    fun x c hc => by
      rw [show 2 * (x.length + 1) ^ 0 = 2 from by simp] at hc
      exact n2_total_two x c hc,
    fun x => by
      rw [show 2 * (x.length + 1) ^ 0 = 2 from by simp]
      exact (n2_accepts_iff x).symm⟩

/-- **`MachineOrCombine` 的具体见证**（新的一对机器 `N1, N2`）。 -/
theorem machineOrCombine_instance :
    ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (c k : Nat),
      (∀ x : List Bool, ∀ c' ∈ run M (c * (x.length + 1) ^ k) (init M x), Halted M c') ∧
      (∀ x : List Bool,
        AcceptsWithin M acc x (c * (x.length + 1) ^ k) ↔
          AcceptsWithin N1 accN1 x (1 * (x.length + 1) ^ 0) ∨
          AcceptsWithin N2 accN2 x (2 * (x.length + 1) ^ 0)) :=
  machineOrCombine_compat Pex accN1 accN2 1 0 2 0 n1_total_one n2_total_two

/-- **新实例**：`{以 true 开头} ∪ {以 false,false 开头} ∈ PolyNTIME`。 -/
theorem union_instance :
    PvsNP.PolyNTIMESingle.PolyNTIME (fun x : List Bool =>
      (∃ r : List Bool, x = true :: r) ∨
      (∃ r : List Bool, x = false :: false :: r)) := by
  refine union_mem_PolyNTIME Pex accN1 accN2 1 0 2 0 ?_ ?_ ?_ ?_
  · intro x c hc
    rw [show 1 * (x.length + 1) ^ 0 = 1 from by simp] at hc
    exact n1_total_one x c hc
  · intro x
    rw [show 1 * (x.length + 1) ^ 0 = 1 from by simp]
    exact (n1_accepts_iff x).symm
  · intro x c hc
    rw [show 2 * (x.length + 1) ^ 0 = 2 from by simp] at hc
    exact n2_total_two x c hc
  · intro x
    rw [show 2 * (x.length + 1) ^ 0 = 2 from by simp]
    exact (n2_accepts_iff x).symm

/-- 合并机确实接受 `[true]`（界 `(1+2+1)(n+1)^0 = 4`）。 -/
theorem combine_accepts_true :
    AcceptsWithin (combine Pex) (acc12 Pex accN1 accN2) [true] 4 := by
  rw [show (4 : Nat) = (1 + 2 + 1) * ([true].length + 1) ^ (max 0 0) from by simp]
  rw [combine_accepts_poly Pex accN1 accN2 1 0 2 0
    (fun x c hc => by
      rw [show 1 * (x.length + 1) ^ 0 = 1 from by simp] at hc
      exact n1_total_one x c hc)
    (fun x c hc => by
      rw [show 2 * (x.length + 1) ^ 0 = 2 from by simp] at hc
      exact n2_total_two x c hc) [true]]
  exact Or.inl ((n1_accepts_iff [true]).mpr ⟨[], rfl⟩)

/-- 合并机确实接受 `[false,false]`。 -/
theorem combine_accepts_ff :
    AcceptsWithin (combine Pex) (acc12 Pex accN1 accN2) [false, false] 4 := by
  rw [show (4 : Nat) = (1 + 2 + 1) * ([false, false].length + 1) ^ (max 0 0) from by simp]
  rw [combine_accepts_poly Pex accN1 accN2 1 0 2 0
    (fun x c hc => by
      rw [show 1 * (x.length + 1) ^ 0 = 1 from by simp] at hc
      exact n1_total_one x c hc)
    (fun x c hc => by
      rw [show 2 * (x.length + 1) ^ 0 = 2 from by simp] at hc
      exact n2_total_two x c hc) [false, false]]
  exact Or.inr ((n2_accepts_iff [false, false]).mpr ⟨[], rfl⟩)

/-- 合并机**不**接受 `[false]`（防「全接受」退化）。 -/
theorem combine_rejects_false :
    ¬ AcceptsWithin (combine Pex) (acc12 Pex accN1 accN2) [false] 4 := by
  rw [show (4 : Nat) = (1 + 2 + 1) * ([false].length + 1) ^ (max 0 0) from by simp]
  rw [combine_accepts_poly Pex accN1 accN2 1 0 2 0
    (fun x c hc => by
      rw [show 1 * (x.length + 1) ^ 0 = 1 from by simp] at hc
      exact n1_total_one x c hc)
    (fun x c hc => by
      rw [show 2 * (x.length + 1) ^ 0 = 2 from by simp] at hc
      exact n2_total_two x c hc) [false]]
  rw [show 1 * ([false].length + 1) ^ 0 = 1 from by simp,
      show 2 * ([false].length + 1) ^ 0 = 2 from by simp,
      n1_accepts_iff, n2_accepts_iff]
  rintro (⟨r, hr⟩ | ⟨r, hr⟩) <;> exact absurd hr (by simp)

/-! ### 13.3 `#eval`：真实计算的格局状态序列

`combine Pex` 的状态布局：`0` 分派，`1 + i` 是 `N1` 的状态 `i`，`N1.nQ + 2 + j = 4 + j`
是 `N2` 的状态 `j`。下面直接跑合并机的 `run`，打印各时刻格局的状态编号。 -/

-- `[true]`：第 1 步分成两支（状态 1 = emb1 0，状态 4 = emb2 0）
#eval (run (combine Pex) 1 (init (combine Pex) [true])).map (fun c => (c.state : Nat))
-- 第 2 步：N1 进接受态 1（→ 2）；N2 读到开头的 true 直接进拒绝态 3（→ 7）
#eval (run (combine Pex) 2 (init (combine Pex) [true])).map (fun c => (c.state : Nat))
-- 第 3 步：两支都已停机消失，运行集为空
#eval (run (combine Pex) 3 (init (combine Pex) [true])).map (fun c => (c.state : Nat))

-- `[false,false]`：第 3 步 N2 落到接受态 2（→ 6）
#eval (run (combine Pex) 3 (init (combine Pex) [false, false])).map (fun c => (c.state : Nat))
-- `[false]`：N1 进拒绝态 2（→ 3），N2 进状态 1（→ 5）
#eval (run (combine Pex) 2 (init (combine Pex) [false])).map (fun c => (c.state : Nat))

/-! ## 14. 边界（必读）

* 本文件证成的是：**任意两台共享字母表（`nΓ`、`blank`、`inp` 一致）的机器**，
  无论状态数、转移表、接受集、多项式界如何，都能合成为一台机器，
  且模拟引理、总性、接受等价全部成立（`run_combine` / `combine_total_poly` /
  `combine_accepts_poly` / `union_mem_PolyNTIME`）。
* **未证**：任意字母表（`nΓ` 不同或 `inp` 不一致）的机器合成。共用一条带子时
  两支必须对同一串符号给出一致的解释；字母表不同就需要带上的编码转换相位，
  本文件不做。这是 `PolyNTIME` 对任意两语言并无条件封闭的唯一剩余缺口。
* **未证**：E25 字面上的全称 `MachineOrCombine`（它不假设子机总停机）。
  本文件给出的是带总性前提的可用形式 `machineOrCombine_compat`；
  E25 的实际用法（`PolyNTIME_union_of_combine`）中总性是现成的。
* 不碰 `MachineAndCombine`（交）、不碰 `PolyRecodeClosed`。
* 零 `sorry` / `admit` / 新增 `axiom`。
-/

/-! ## 15. 公理足迹 -/

#print axioms dec1_emb1
#print axioms dec2_emb2
#print axioms stepN_combine_emb1
#print axioms stepN_combine_emb2
#print axioms step_combine_emb1
#print axioms step_combine_emb2
#print axioms run_combine
#print axioms halted_at_later
#print axioms combine_total_fun
#print axioms combine_accepts_fun
#print axioms poly_bound
#print axioms combine_total_poly
#print axioms combine_accepts_poly
#print axioms machineOrCombine_compat
#print axioms union_mem_PolyNTIME
#print axioms n1_accepts_iff
#print axioms n2_accepts_iff
#print axioms n1_mem_PolyNTIME
#print axioms n2_mem_PolyNTIME
#print axioms machineOrCombine_instance
#print axioms union_instance
#print axioms combine_accepts_true
#print axioms combine_accepts_ff
#print axioms combine_rejects_false

end PvsNP.PolyNTIMECombineGeneral
