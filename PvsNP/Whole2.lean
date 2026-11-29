/-
# E12 · 两接缝 + `bridgeWhole2` 整趟

E11 交了 `sixWrite_run`（六段 ▸ 写回，逐字）和右重铺机 `reemitTM`（`fillW (2W)`）。
本文件补三件：

1. **接缝 A 的几何**（§1）：`readHdr` 出口右文长 `(W-1) + W|t|`，重铺要吃掉「头 + 右文头 `2W` 格」，
   等价于 `|t| ≥ 2`。
2. **左侧对称重铺机**（§2）：`reemitL = fillL W (w^(W-1) ++ [x])`，`reemitL_run` 逐字 + `noHalt`。
3. **整趟**（§3–§4）：`readHdr ▸ relayR ▸ relayL ▸ sixWrite`。

   * 关键几何：`readHdr` 出口头压在格子区第一格（`o`）上，而**六段入口也要头压在那里**。
     `fillW`/`fillL` 都会把「经过的格子」写掉并把头留在区间外，所以两台重铺机都必须
     **写完后走回锚点**：`relayR = fillW (2W+1) ▸ leftBy (2W+1)`（共 `4W+2` 步），
     `relayL = fillL (W+2) ▸ rightBy (W+2)`（共 `2W+4` 步）。
   * 两台重铺机都把「保头」写进字面：`relayRStr` 首格是 `o`（= 现状），`relayLStr` 前两格是 `[o,s]`
     （= 现状），所以回程之后头符号与锚点一字不差。

判据：零 sorry、零 admit；公理只 `propext` / `Quot.sound` / `Classical.choice`。
没改任何已存在的 `.lean`。
-/
import PvsNP.SixWrite

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false

namespace PvsNP
namespace Whole2

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.BridgeWhole (sixWrite sixExit_meets_bwcIn encCellW_tail_eq)
open PvsNP.BridgeFull (brInRight brP1 brP1_run brP1_accept bridgeSteps tSeg backLen Qbr
  getD_app_cons0 getD_app_self drop_cons_at leftBy_run_succ leftBy_run_state)
open PvsNP.StepBridge (fillW fillL fillW_run fillW_run_state fillL_run fillL_run_state
  encCellW_tail_length rightBy rightBy_run rightBy_run_state cfg_mk_eq leftBy navR navR_run
  navR_run_state)
open PvsNP.SixWrite (reemitStr reemitStr_length reemit_run reemit_noHalt sixWrite_run
  writeBackClean_noHalt)
open PvsNP.WriteBack (writeBackSteps)
open PvsNP.CopyFinish (writeBackClean)

/-! ## 1. 接缝 A 的几何

`readHdr` 出口右文 = `(那格的 tail，长 W-1) ++ 剩余格子区（长 W·|t|）`。
`fillW (2W+1)`（`relayR` 的第一段）要「头格 + 右文头 `2W` 格」，所以右文至少要 `2W+1` 格。 -/

/-- **接缝 A（充分条件）**：`|t| ≥ 2` ⇒ 出口右文至少 `2W+1` 格（`W ≥ 2`）。 -/
theorem seamA_ge (W n : ℕ) (hW : 2 ≤ W) (hn : 2 ≤ n) :
    2 * W + 1 ≤ (W - 1) + W * n := by
  have h2 : W * 2 ≤ W * n := Nat.mul_le_mul_left W hn
  omega

/-- **接缝 A（充要）**：出口右文 ≥ `2W` 格 ⇔ 格子区 `|t| ≥ 2`。 -/
theorem seamA_iff (W n : ℕ) (hW : 1 ≤ W) :
    (2 * W ≤ (W - 1) + W * n) ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra hc
    have hn1 : n ≤ 1 := by omega
    have hle : W * n ≤ W * 1 := Nat.mul_le_mul_left W hn1
    omega
  · intro hn
    have h2 : W * 2 ≤ W * n := Nat.mul_le_mul_left W hn
    omega

/-- `k < |L|` 时，`L` 在 `k` 处切开：`L = L.take k ++ L[k] :: L.drop (k+1)`。 -/
theorem split_at_getD (L : List ΓL) (k : ℕ) (hk : k < L.length) :
    L = L.take k ++ L.getD k z :: L.drop (k + 1) := by
  have h : L.getD k z :: L.drop (k + 1) = L.drop k := by
    induction L generalizing k with
    | nil => simp at hk
    | cons a t ih =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.getD_cons_succ, List.drop_succ_cons]
        simp only [List.length_cons] at hk
        exact ih k (by omega)
  rw [h, List.take_append_drop]

/-! ## 2. 左侧对称重铺机（`fillL` 版，E11 `reemitTM` 的镜像）

字面 `w^(W-1) ++ [x]`（长 `W`）：把「头那一格 + 左边 `W-1` 格」原地改写成它（回读序 `x :: w^(W-1)`），
`W` 步走到接受态，状态 = 已写格数（无计数器）。 -/

/-- 左重铺机的字面。 -/
def reemitLStr (W : ℕ) : List ΓL := List.replicate (W - 1) w ++ [x]

/-- **左重铺机**：把头上 `W` 格（含头格，向左）改写成 `reemitLStr W`（回读序 `x :: w^(W-1)`）。 -/
def reemitL (W : ℕ) : TM (Fin (W + 2)) ΓL := fillL W (reemitLStr W)

theorem reemitLStr_length (W : ℕ) (hW : 1 ≤ W) : (reemitLStr W).length = W := by
  simp only [reemitLStr, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-- **`reemitL_run`**（逐字）：`W` 步写到接受态、头落在区间左邻那一格（符号 `t`），
写过的 `W` 格在右文里以 `x :: w^(W-1)` 出现。 -/
theorem reemitL_run (W : ℕ) (hW : 1 ≤ W) (Ys : List ΓL) (hY : Ys.length + 1 = W)
    (L : List ΓL) (a t : ΓL) (R : List ΓL) :
    (reemitL W).run W ⟨(0 : Fin (W + 2)), Ys ++ t :: L, a, R⟩
      = ⟨⟨W, by omega⟩, L, t, (reemitLStr W).reverse ++ R⟩ :=
  fillL_run W (by omega) (reemitLStr W) (reemitLStr_length W hW) Ys hY t L a R

/-- **`reemitL_noHalt`**：接受前（严格 `< W` 步）不撞两个出口。 -/
theorem reemitL_noHalt (W : ℕ) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ∀ i < W,
      ((reemitL W).run i ⟨(0 : Fin (W + 2)), L, a, R⟩).state ≠ (reemitL W).accept
      ∧ ((reemitL W).run i ⟨(0 : Fin (W + 2)), L, a, R⟩).state ≠ (reemitL W).reject :=
  fun i hi => fillL_run_state W (reemitLStr W) i hi L a R

/-- `(l.reverse ++ x :: M)` 的第 `|l|` 格就是 `x`。 -/
theorem getD_at_reverse_concat (l : List ΓL) (x : ΓL) (M : List ΓL) :
    (l.reverse ++ x :: M).getD l.reverse.length z = x :=
  getD_app_cons0 l.reverse x M

/-- `(l.reverse ++ x :: M)` 的前 `|l|` 格反转回来就是 `l`。 -/
theorem take_reverse_concat (l : List ΓL) (x : ΓL) (M : List ΓL) :
    ((l.reverse ++ x :: M).take l.reverse.length).reverse = l := by
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, List.reverse_reverse]

/-! ## 3. 两台「写完回锚点」的重铺机

### 3.1 `relayR`：右重铺（`fillW (2W+1)` 写 `2W+1` 格，`leftBy (2W+1)` 走回锚点） -/

/-- 右重铺的字面：**保住头格 `o`**，后面 `2W` 格 = `tail ++ s :: o :: tail`。 -/
def relayRStr (W mb : ℕ) : List ΓL := o :: reemitStr W mb

theorem relayRStr_length (W mb : ℕ) (hmb : mb + 2 ≤ W) : (relayRStr W mb).length = 2 * W + 1 := by
  simp only [relayRStr, List.length_cons, reemitStr_length W mb hmb]

/-- **右重铺机**：`fillW (2W+1)` ▸ `leftBy (2W+1)`（共 `4W+3` 步，头回到锚点）。 -/
def relayR (W mb : ℕ) : TM (Fin (2 * W + 1 + 2) ⊕ Fin (2 * W + 1 + 2)) ΓL :=
  (fillW (2 * W + 1) (relayRStr W mb)).seq (leftBy (2 * W + 1))

/-- 前段（`fillW`）在 `2W+1` 步里不停机。 -/
theorem relayR_fill_noHalt (W mb : ℕ) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ∀ i < 2 * W + 1,
      ((fillW (2 * W + 1) (relayRStr W mb)).run i ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).state
          ≠ (fillW (2 * W + 1) (relayRStr W mb)).accept
      ∧ ((fillW (2 * W + 1) (relayRStr W mb)).run i ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).state
          ≠ (fillW (2 * W + 1) (relayRStr W mb)).reject :=
  fun i hi => fillW_run_state (2 * W + 1) (relayRStr W mb) i hi L a R

/-- **`relayR_run`**（逐字）：入口「头 `o`、右文 `Lg ++ b :: R`（`|Lg| = 2W`）」，
`4W+3` 步后头回到锚点 `o`，右文 = `reemitStr W mb ++ (b :: R)`，左文不动。 -/
theorem relayR_run (W mb : ℕ) (hmb : mb + 2 ≤ W) (Lg : List ΓL)
    (hLg : Lg.length = 2 * W) (X : List ΓL) (b : ΓL) (R : List ΓL) :
    (relayR W mb).run (4 * W + 3)
        ⟨Sum.inl (0 : Fin (2 * W + 1 + 2)), X, o, Lg ++ b :: R⟩
      = ⟨Sum.inr (⟨2 * W + 1, by omega⟩ : Fin (2 * W + 1 + 2)), X, o,
          reemitStr W mb ++ (b :: R)⟩ := by
  have hfill : (fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
      ⟨(0 : Fin (2 * W + 1 + 2)), X, o, Lg ++ b :: R⟩
      = ⟨⟨2 * W + 1, by omega⟩, (relayRStr W mb).reverse ++ X, b, R⟩ :=
    fillW_run (2 * W + 1) (by omega) (relayRStr W mb) (relayRStr_length W mb hmb) Lg
      (by omega) X o b R
  have hmain := TM.seq_run_accept_from' (M := fillW (2 * W + 1) (relayRStr W mb))
    (N := leftBy (2 * W + 1)) (hbl := rfl)
    (c := (⟨(0 : Fin (2 * W + 1 + 2)), X, o, Lg ++ b :: R⟩ : Cfg (Fin (2 * W + 1 + 2)) ΓL))
    (c' := (⟨⟨2 * W + 1, by omega⟩, (relayRStr W mb).reverse ++ X, b, R⟩ :
      Cfg (Fin (2 * W + 1 + 2)) ΓL))
    hfill (relayR_fill_noHalt W mb X o (Lg ++ b :: R)) rfl (2 * W + 1)
    (fun i hi => leftBy_run_state (2 * W + 1) i hi ((relayRStr W mb).reverse ++ X) b R
      (by rw [List.length_append, List.length_reverse, relayRStr_length W mb hmb]; omega))
  rw [show (2 * W + 1) + 1 + (2 * W + 1) = 4 * W + 3 from by omega] at hmain
  simp only [relayR]
  rw [hmain]
  -- 回程：`leftBy (2W+1)` 从 `[(relayRStr).reverse ++ X]` 左走 `2W+1` 步
  have hrev : (relayRStr W mb).reverse = (reemitStr W mb).reverse ++ [o] := by
    simp only [relayRStr, List.reverse_cons]
  have hlenL : ((relayRStr W mb).reverse ++ X).length = 2 * W + 1 + X.length := by
    rw [List.length_append, List.length_reverse, relayRStr_length W mb hmb]
  have hdrop : ((relayRStr W mb).reverse ++ X).drop (2 * W + 1) = X := by
    rw [show 2 * W + 1 = ((relayRStr W mb).reverse).length from by
      rw [List.length_reverse, relayRStr_length W mb hmb]]
    exact List.drop_left
  have hlenR : (reemitStr W mb).reverse.length = 2 * W := by
    rw [List.length_reverse, reemitStr_length W mb hmb]
  have hget : ((relayRStr W mb).reverse ++ X).getD (2 * W) z = o := by
    rw [hrev, show 2 * W = (reemitStr W mb).reverse.length from by omega, List.append_assoc]
    exact getD_at_reverse_concat (reemitStr W mb) o X
  have htake : (((relayRStr W mb).reverse ++ X).take (2 * W)).reverse = reemitStr W mb := by
    rw [hrev, show 2 * W = (reemitStr W mb).reverse.length from by omega, List.append_assoc]
    exact take_reverse_concat (reemitStr W mb) o X
  have hback : (leftBy (2 * W + 1)).run (2 * W + 1)
      ⟨(0 : Fin (2 * W + 1 + 2)), (relayRStr W mb).reverse ++ X, b, R⟩
      = ⟨⟨2 * W + 1, by omega⟩, X, o, reemitStr W mb ++ (b :: R)⟩ := by
    rw [leftBy_run_succ (2 * W + 1) (2 * W) (0 : Fin (2 * W + 1 + 2)) _
      b R (by simp only [Fin.val_zero]; omega) (by rw [hlenL]; omega)]
    rw [hdrop, hget, htake]
    exact cfg_mk_eq (Fin.ext (by simp)) rfl rfl rfl
  rw [show (⟨(leftBy (2 * W + 1)).start, (relayRStr W mb).reverse ++ X, b, R⟩ :
        Cfg (Fin (2 * W + 1 + 2)) ΓL)
      = ⟨(0 : Fin (2 * W + 1 + 2)), (relayRStr W mb).reverse ++ X, b, R⟩ from rfl,
    hback]

/-! ### 3.2 `relayL`：左重铺（`fillL (W+2)` 写 `W+2` 格，`rightBy (W+2)` 走回锚点）

锚点左边 `W+2` 格现状是 `[s] ++ tail(q) ++ [o]`（回头读），目标：头格 `o` 与紧邻的 `s` 不动，
再往左 `w^(W-1)`，再左一格 `x`。字面（回读序）= `x :: w^(W-1) ++ [s, o]`，
即**写序** `[o, s] ++ w^(W-1) ++ [x]`（长 `W+2`）。 -/

/-- 左重铺的字面（`W+2` 格：头格 `o`、`s` 保留，`w^(W-1)`，`x`）。 -/
def relayLStr (W : ℕ) : List ΓL := o :: s :: List.replicate (W - 1) w ++ [x]

theorem relayLStr_length (W : ℕ) (hW : 1 ≤ W) : (relayLStr W).length = W + 2 := by
  simp only [relayLStr, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil]
  omega

/-- **左重铺机**：`fillL (W+2)` ▸ `rightBy (W+2)`（共 `2W+5` 步，头回到锚点）。 -/
def relayL (W : ℕ) : TM (Fin (W + 2 + 2) ⊕ Fin (W + 2 + 2)) ΓL :=
  (fillL (W + 2) (relayLStr W)).seq (rightBy (W + 2))

theorem relayL_fill_noHalt (W : ℕ) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ∀ i < W + 2,
      ((fillL (W + 2) (relayLStr W)).run i ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).state
          ≠ (fillL (W + 2) (relayLStr W)).accept
      ∧ ((fillL (W + 2) (relayLStr W)).run i ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).state
          ≠ (fillL (W + 2) (relayLStr W)).reject :=
  fun i hi => fillL_run_state (W + 2) (relayLStr W) i hi L a R

/-- `rightBy (W+2)` 从「左文 `L`、头 `t`、右文 `(relayLStr).reverse ++ R`」右走 `W+2` 步回到锚点。 -/
theorem rightBy_back_relayL (W : ℕ) (hW : 1 ≤ W) (L : List ΓL) (t : ΓL) (R : List ΓL) :
    (rightBy (W + 2)).run (W + 2)
        ⟨(0 : Fin (W + 2 + 2)), L, t, (relayLStr W).reverse ++ R⟩
      = ⟨⟨W + 2, by omega⟩, s :: (List.replicate (W - 1) w ++ (x :: t :: L)), o, R⟩ := by
  have hrev : (relayLStr W).reverse = x :: (List.replicate (W - 1) w ++ [s, o]) := by
    simp [relayLStr]
  rw [rightBy_run (W + 2) (W + 2) (0 : Fin (W + 2 + 2)) L t _
    (by simp only [Fin.val_zero]; omega) (by
      rw [List.length_append, List.length_reverse, relayLStr_length W hW]; omega)]
  rw [hrev]
  have hpre : (t :: x :: (List.replicate (W - 1) w ++ [s])).length = W + 2 := by
    simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  have hsplit : (t :: (x :: (List.replicate (W - 1) w ++ [s, o]) ++ R))
      = (t :: x :: (List.replicate (W - 1) w ++ [s])) ++ (o :: R) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hrev2 : (t :: x :: (List.replicate (W - 1) w ++ [s])).reverse
      = s :: (List.replicate (W - 1) w ++ (x :: t :: [])) := by
    simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate,
      List.reverse_nil, List.singleton_append, List.nil_append, List.append_assoc,
      List.cons_append]
  have hgetd : ((t :: x :: (List.replicate (W - 1) w ++ [s])) ++ (o :: R)).getD (W + 2) z = o := by
    rw [show W + 2 = (t :: x :: (List.replicate (W - 1) w ++ [s])).length from by rw [hpre]]
    exact getD_app_cons0 _ _ _
  have hdr : ((t :: x :: (List.replicate (W - 1) w ++ [s])) ++ (o :: R)).drop (W + 3) = R := by
    rw [show W + 3 = (t :: x :: (List.replicate (W - 1) w ++ [s])).length + 1 from by rw [hpre]]
    exact drop_cons_at _ _ _
  rw [hsplit, List.take_append_of_le_length (by rw [hpre]),
    List.take_of_length_le (by rw [hpre]), hgetd, hdr, hrev2]
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  exact cfg_mk_eq (Fin.ext (by simp)) rfl rfl rfl

/-- **`relayL_run`**（逐字）：入口「头 `o`、左文 `Ys ++ t :: L`（`|Ys| = W+1`）」，
`2W+5` 步后头回到锚点 `o`、右文不动，左文 = `s :: w^(W-1) ++ x :: t :: L`
（`Ys` 的**内容**被重铺掉，只剩 `t` 之后的 `L` 逐字保留）。 -/
theorem relayL_run (W : ℕ) (hW : 1 ≤ W) (Ys : List ΓL) (hYs : Ys.length + 1 = W + 2)
    (L : List ΓL) (t : ΓL) (R : List ΓL) :
    (relayL W).run (2 * W + 5)
        ⟨Sum.inl (0 : Fin (W + 2 + 2)), Ys ++ t :: L, o, R⟩
      = ⟨Sum.inr (⟨W + 2, by omega⟩ : Fin (W + 2 + 2)),
          s :: (List.replicate (W - 1) w ++ (x :: t :: L)), o, R⟩ := by
  have hfill : (fillL (W + 2) (relayLStr W)).run (W + 2)
      ⟨(0 : Fin (W + 2 + 2)), Ys ++ t :: L, o, R⟩
      = ⟨⟨W + 2, by omega⟩, L, t, (relayLStr W).reverse ++ R⟩ :=
    fillL_run (W + 2) (by omega) (relayLStr W) (relayLStr_length W hW) Ys hYs t L o R
  have hmain := TM.seq_run_accept_from' (M := fillL (W + 2) (relayLStr W))
    (N := rightBy (W + 2)) (hbl := rfl)
    (c := (⟨(0 : Fin (W + 2 + 2)), Ys ++ t :: L, o, R⟩ : Cfg (Fin (W + 2 + 2)) ΓL))
    (c' := (⟨⟨W + 2, by omega⟩, L, t, (relayLStr W).reverse ++ R⟩ :
      Cfg (Fin (W + 2 + 2)) ΓL))
    hfill (relayL_fill_noHalt W (Ys ++ t :: L) o R) rfl (W + 2)
    (fun i hi => rightBy_run_state (W + 2) i hi L t ((relayLStr W).reverse ++ R))
  rw [show (W + 2) + 1 + (W + 2) = 2 * W + 5 from by omega] at hmain
  simp only [relayL]
  rw [hmain]
  rw [show (⟨(rightBy (W + 2)).start, L, t, (relayLStr W).reverse ++ R⟩ :
        Cfg (Fin (W + 2 + 2)) ΓL)
      = ⟨(0 : Fin (W + 2 + 2)), L, t, (relayLStr W).reverse ++ R⟩ from rfl,
    rightBy_back_relayL W hW L t R]

#print axioms PvsNP.Whole2.seamA_ge
#print axioms PvsNP.Whole2.seamA_iff
#print axioms PvsNP.Whole2.reemitL_run
#print axioms PvsNP.Whole2.reemitL_noHalt
#print axioms PvsNP.Whole2.relayR_run
#print axioms PvsNP.Whole2.relayL_run

end Whole2
end PvsNP
