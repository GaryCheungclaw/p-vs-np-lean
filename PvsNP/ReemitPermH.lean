/-
# `ReemitPermH`：把 `ReemitSwapH` 的三机接力（标定 → 交换 → 还原）串成
「任意段排列 π」的冒泡脚本

## 为什么能任意排列

`ReemitSwapH` 的 `relay_le`/`relay_ge` 给出的出口带串是

    hx :: permTape (L ++ [b, a] ++ M) D

也就是说：**在位置 `|L|` 交换相邻两段**之后，源区带串仍然是同一种形状
（`hx :: permTape ns' D`），只把段表 `ns` 换成了 `L ++ [b,a] ++ M`。
所以「串起来」只需要一个东西：把上一步出口的带串当作下一步的入口带串。
本文件把这一步写成 `stageCfg`（三台机，入口由 `(ns, D)` 与上一步的配置给出），
再把脚本递归成 `runScript`。

## 索引编码

脚本用**一元**位置表 `List ℕ`（每个元素 = 这一步交换的位置 `i`，即前缀长度）：

* `swapAt i ns`：把 `ns` 的第 `i`、`i+1` 段互换（可计算，长度不变）；
* `ValidScript σ ns`：逐步校验 `i + 1 < |ns_t|`（`decide` 可判）；
* `applyScript σ ns`：逐步换位后的段表；
* `scriptCost σ ns`：逐步代价之和（每步 = 标定 + 交换 + 还原，闭式见 `stageCost`）。

## 交付（零 sorry、零 admit）

`swapAt`/`swapAt_length`/`swapAt_split` · `AtEntry` · `drop_two` ·
`swapOut_eq_le/ge`（接力的配置形）· `stageCfg`/`stageCfg_eq`（一步整段）·
`runScript`/`runScript_tape` · **`reemitPerm_run`**（任意脚本）·
`stageCost`/`scriptCost` 闭式 · `decide` 小实例（k=2、k=3）。
-/

import PvsNP.ReemitSwapH

namespace PvsNP
namespace ReemitPermH

open PvsNP.HeadTM3
open PvsNP.ReemitSwapH

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## 1. 段表上的相邻换位（可计算） -/

/-- 第 `i`、`i+1` 段互换。 -/
def swapAt (i : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | a :: b :: rest =>
      if i = 0 then b :: a :: rest else a :: swapAt (i - 1) (b :: rest)

theorem swapAt_zero (a b : ℕ) (rest : List ℕ) :
    swapAt 0 (a :: b :: rest) = b :: a :: rest := by
  simp [swapAt]

theorem swapAt_succ (k a b : ℕ) (rest : List ℕ) :
    swapAt (k + 1) (a :: b :: rest) = a :: swapAt k (b :: rest) := by
  simp [swapAt]

/-- 换位不改段数。 -/
theorem swapAt_length : ∀ (i : ℕ) (ns : List ℕ), (swapAt i ns).length = ns.length
  | _, [] => rfl
  | _, [_] => rfl
  | 0, a :: b :: rest => rfl
  | k + 1, a :: b :: rest => by
    rw [swapAt_succ, List.length_cons, List.length_cons, swapAt_length k (b :: rest)]

/-- **位置 `|L|` 的换位**：`L ++ [a,b] ++ M ↦ L ++ [b,a] ++ M`。 -/
theorem swapAt_split : ∀ (L : List ℕ) (a b : ℕ) (M : List ℕ),
    swapAt L.length (L ++ [a, b] ++ M) = L ++ [b, a] ++ M
  | [], a, b, M => by
    show swapAt 0 (a :: b :: M) = b :: a :: M
    rw [swapAt_zero]
  | [x], a, b, M => by
    show swapAt 1 (x :: (a :: b :: M)) = x :: (b :: a :: M)
    rw [swapAt_succ, swapAt_zero]
  | x :: y :: rest, a, b, M => by
    rw [show (x :: y :: rest) ++ [a, b] ++ M = x :: y :: (rest ++ [a, b] ++ M) from rfl]
    rw [show (x :: y :: rest).length = (y :: rest).length + 1 from rfl]
    rw [show swapAt ((y :: rest).length + 1) (x :: y :: (rest ++ [a, b] ++ M))
        = x :: swapAt (y :: rest).length (y :: (rest ++ [a, b] ++ M)) from
      swapAt_succ (y :: rest).length x y (rest ++ [a, b] ++ M)]
    rw [show y :: (rest ++ [a, b] ++ M) = (y :: rest) ++ [a, b] ++ M from rfl]
    rw [swapAt_split (y :: rest) a b M]
    rfl

/-! ## 2. 接力的配置形（带串口径之外，再给出口配置） -/

/-- 接力出口（`a ≤ b`）：整块配置。 -/
theorem swapOut_eq_le (L : List ℕ) (a b : ℕ) (hab : a ≤ b) (M : List ℕ) (D : List ΓH) :
    unmarkTM.run (b + (markLeft L).length + 3) (unmarkIn L a b M D)
      = ⟨(9, 0), [], hx, permTape (L ++ [b, a] ++ M) D⟩ := by
  rw [relay_le L a b hab M D]
  rw [show List.replicate (dsegs (L ++ [a, b] ++ M)).length hz
      = List.replicate (dsegs (L ++ [b, a] ++ M)).length hz from by
    rw [dsegs_length_swap]]
  rfl

/-- 接力出口（`b ≤ a`）。 -/
theorem swapOut_eq_ge (L : List ℕ) (a b : ℕ) (hba : b ≤ a) (M : List ℕ) (D : List ΓH) :
    unmarkTM.run (b + (markLeft L).length + 3) (unmarkInGe L a b M D)
      = ⟨(9, 0), [], hx, permTape (L ++ [b, a] ++ M) D⟩ := by
  rw [relay_ge L a b hba M D]
  rw [show List.replicate (dsegs (L ++ [a, b] ++ M)).length hz
      = List.replicate (dsegs (L ++ [b, a] ++ M)).length hz from by
    rw [dsegs_length_swap]]
  rfl

/-! ## 3. 入口谓词与拆段 -/

/-- 「源区入口」：左栈空、读头在左墙、右边正好是 `permTape ns D`。 -/
def AtEntry (c : Cfg (ℕ × ℕ) ΓH) (ns : List ℕ) (D : List ΓH) : Prop :=
  c.left = [] ∧ c.head = hx ∧ c.right = permTape ns D

/-- 位置 `i` 之后至少还有两段 ⇒ `drop i` 是两段打头。 -/
theorem drop_two (ns : List ℕ) (i : ℕ) (hi : i + 1 < ns.length) :
    ∃ (x : ℕ) (y : ℕ) (rest : List ℕ), ns.drop i = x :: y :: rest := by
  have hlen : 2 ≤ (ns.drop i).length := by
    rw [List.length_drop]; omega
  obtain ⟨x, t, hdt⟩ : ∃ (x : ℕ) (t : List ℕ), ns.drop i = x :: t := by
    cases h : ns.drop i with
    | nil => rw [h] at hlen; simp at hlen
    | cons x t => exact ⟨x, t, rfl⟩
  have hlen1 : 1 ≤ t.length := by rw [hdt] at hlen; simpa using hlen
  obtain ⟨y, rest, hdt2⟩ : ∃ (y : ℕ) (rest : List ℕ), t = y :: rest := by
    cases h : t with
    | nil => rw [h] at hlen1; simp at hlen1
    | cons y rest => exact ⟨y, rest, rfl⟩
  exact ⟨x, y, rest, by rw [hdt, hdt2]⟩

/-! ## 4. 一步整段（标定 → 交换 → 还原），入口由段表 + 上一步配置给出 -/

/-- **一步**：设在源区 `(ns, D)` 上、上一步出口是 `prev`（其带串是 `permTape ns D`）。
本步在位置 `i` 交换相邻两段，跑三台机（标定 / 交换 / 还原）。 -/
noncomputable def stageCfg (prev : Cfg (ℕ × ℕ) ΓH) (i : ℕ) (ns : List ℕ)
    (D : List ΓH) : Cfg (ℕ × ℕ) ΓH :=
  let hd := ns.drop i
  let a := hd.headD 0
  let b := hd.tail.headD 0
  let M := hd.tail.tail
  let L := ns.take i
  let mIn : Cfg (ℕ × ℕ) ΓH :=
    (markTMj L.length).run (L.sum + L.length + a + 3) { prev with state := (0, i) }
  let sIn : Cfg (ℕ × ΓH) ΓH := ⟨(0, hz), mIn.left, mIn.head, mIn.right⟩
  let sInG : Cfg (ℕ × ΓH) ΓH := { sIn with state := (3, hz) }
  if a ≤ b then
    unmarkTM.run (b + (markLeft L).length + 3)
      ⟨(0, 0),
        (LayoutSegH.swapSegTM.run (3 * (b - a)) sIn).left,
        (LayoutSegH.swapSegTM.run (3 * (b - a)) sIn).head,
        (LayoutSegH.swapSegTM.run (3 * (b - a)) sIn).right⟩
  else
    unmarkTM.run (b + (markLeft L).length + 3)
      ⟨(0, 0),
        (LayoutSegH.swapSegTM.run (3 * (a - b)) sInG).left,
        (LayoutSegH.swapSegTM.run (3 * (a - b)) sInG).head,
        (LayoutSegH.swapSegTM.run (3 * (a - b)) sInG).right⟩

/-- **一步的出口**：仍是源区入口形，段表换成 `swapAt i ns`。 -/
theorem stageCfg_eq (prev : Cfg (ℕ × ℕ) ΓH) (i : ℕ) (ns : List ℕ) (D : List ΓH)
    (hi : i + 1 < ns.length) (h : AtEntry prev ns D) :
    stageCfg prev i ns D = ⟨(9, 0), [], hx, permTape (swapAt i ns) D⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨x, y, rest, hd⟩ := drop_two ns i hi
  have hpart : ns.take i ++ ns.drop i = ns := List.take_append_drop i ns
  have hns : ns = ns.take i ++ [x, y] ++ rest := by
    conv_lhs => rw [← hpart]
    rw [hd]
    simp
  have ha : (ns.drop i).headD 0 = x := by rw [hd, List.headD_cons]
  have hb : (ns.drop i).tail.headD 0 = y := by rw [hd, List.tail_cons, List.headD_cons]
  have hlt : (ns.take i).length = i := by
    rw [List.length_take]; omega
  have hent : ({ prev with state := (0, i) } : Cfg (ℕ × ℕ) ΓH) = permEntry ns i D := by
    rw [h1, h2, h3]; rfl
  have hsw : swapAt i ns = ns.take i ++ [y, x] ++ rest := by
    nth_rewrite 1 [← hlt]
    nth_rewrite 2 [hns]
    exact swapAt_split (ns.take i) x y rest
  have hentry : permEntry ns i D
      = permEntry ((ns.take i) ++ [x, y] ++ rest) (ns.take i).length D := by
    nth_rewrite 1 [← hlt]
    nth_rewrite 1 [hns]
    rfl
  simp only [stageCfg]
  rw [ha, hb, hent, hentry, hsw]
  by_cases hxy : x ≤ y
  · rw [if_pos hxy]
    rw [mark_exit (ns.take i) x y rest D]
    rw [show (⟨(0, hz),
        (⟨(9, 0), List.replicate x ho ++ hx :: (markLeft (ns.take i) ++ [hx]), hz,
          List.replicate y ho ++ hz :: swapSuffix (ns.take i) x y rest D⟩
            : Cfg (ℕ × ℕ) ΓH).left,
        (⟨(9, 0), List.replicate x ho ++ hx :: (markLeft (ns.take i) ++ [hx]), hz,
          List.replicate y ho ++ hz :: swapSuffix (ns.take i) x y rest D⟩
            : Cfg (ℕ × ℕ) ΓH).head,
        (⟨(9, 0), List.replicate x ho ++ hx :: (markLeft (ns.take i) ++ [hx]), hz,
          List.replicate y ho ++ hz :: swapSuffix (ns.take i) x y rest D⟩
            : Cfg (ℕ × ℕ) ΓH).right⟩ : Cfg (ℕ × ΓH) ΓH) = swapMidLe (ns.take i) x y rest D from by
      simp [swapMidLe]]
    exact swapOut_eq_le (ns.take i) x y hxy rest D
  · rw [if_neg hxy]
    have hyx : y ≤ x := by omega
    rw [mark_exit (ns.take i) x y rest D]
    rw [show (⟨(3, hz),
        (⟨(9, 0), List.replicate x ho ++ hx :: (markLeft (ns.take i) ++ [hx]), hz,
          List.replicate y ho ++ hz :: swapSuffix (ns.take i) x y rest D⟩
            : Cfg (ℕ × ℕ) ΓH).left,
        (⟨(9, 0), List.replicate x ho ++ hx :: (markLeft (ns.take i) ++ [hx]), hz,
          List.replicate y ho ++ hz :: swapSuffix (ns.take i) x y rest D⟩
            : Cfg (ℕ × ℕ) ΓH).head,
        (⟨(9, 0), List.replicate x ho ++ hx :: (markLeft (ns.take i) ++ [hx]), hz,
          List.replicate y ho ++ hz :: swapSuffix (ns.take i) x y rest D⟩
            : Cfg (ℕ × ℕ) ΓH).right⟩ : Cfg (ℕ × ΓH) ΓH) = swapMidGe (ns.take i) x y rest D from by
      simp [swapMidGe, swapMidLe]]
    exact swapOut_eq_ge (ns.take i) x y hyx rest D

/-! ## 5. 脚本：逐步跑 `stageCfg` -/

/-- 脚本：逐步在位置 `i` 交换，机器从「上一步出口」重新起机（状态重置）。 -/
noncomputable def runScript : List ℕ → List ℕ → List ΓH → Cfg (ℕ × ℕ) ΓH →
    Cfg (ℕ × ℕ) ΓH
  | [], _, _, c => c
  | i :: rest, ns, D, c => runScript rest (swapAt i ns) D (stageCfg c i ns D)

/-- 脚本的段表效果。 -/
def applyScript : List ℕ → List ℕ → List ℕ
  | [], ns => ns
  | i :: rest, ns => applyScript rest (swapAt i ns)

/-- 脚本合法性（逐步校验位置）。 -/
def ValidScript : List ℕ → List ℕ → Prop
  | [], _ => True
  | i :: rest, ns => i + 1 < ns.length ∧ ValidScript rest (swapAt i ns)

/-- `ValidScript` 的展开（`rfl`）。 -/
theorem validScript_cons (i : ℕ) (rest : List ℕ) (ns : List ℕ) :
    ValidScript (i :: rest) ns ↔ (i + 1 < ns.length ∧ ValidScript rest (swapAt i ns)) :=
  Iff.rfl

theorem validScript_nil (ns : List ℕ) : ValidScript [] ns := trivial

/-- **任意脚本定理**：只要脚本逐步合法，整条脚本跑完后源区带串就是
`hx :: permTape (applyScript σ ns) D`。 -/
theorem runScript_tape (σ : List ℕ) (ns : List ℕ) (D : List ΓH)
    (h : ValidScript σ ns) (c : Cfg (ℕ × ℕ) ΓH) (hc : AtEntry c ns D) :
    UniformCell.tapeStr (runScript σ ns D c) = hx :: permTape (applyScript σ ns) D := by
  induction σ generalizing ns D c with
  | nil =>
    obtain ⟨h1, h2, h3⟩ := hc
    simp [runScript, applyScript, h1, h2, h3, UniformCell.tapeStr]
  | cons i rest ih =>
    obtain ⟨hi, hrest⟩ := h
    rw [show runScript (i :: rest) ns D c
        = runScript rest (swapAt i ns) D (stageCfg c i ns D) from rfl]
    rw [show applyScript (i :: rest) ns = applyScript rest (swapAt i ns) from rfl]
    refine ih (swapAt i ns) D hrest (stageCfg c i ns D) ?_
    rw [stageCfg_eq c i ns D hi hc]
    exact ⟨rfl, rfl, rfl⟩

/-- **主定理**：任意合法脚本从源区入口（相 0、左墙）起跑，出口带串 = 排列后的源区带串。 -/
theorem reemitPerm_run (σ : List ℕ) (ns : List ℕ) (D : List ΓH)
    (h : ValidScript σ ns) :
    UniformCell.tapeStr (runScript σ ns D (permEntry ns 0 D))
      = hx :: permTape (applyScript σ ns) D := by
  refine runScript_tape σ ns D h (permEntry ns 0 D) ?_
  simp [AtEntry, permEntry, UniformCell.tapeStr]

/-! ## 6. 代价闭式 -/

/-- 一步的代价（闭式）：标定 `L.sum + |L| + a + 3` · 交换 `3·|a−b|` · 还原 `b + |markLeft L| + 3`。 -/
def stageCost (i : ℕ) (ns : List ℕ) : ℕ :=
  let L := ns.take i
  let a := (ns.drop i).headD 0
  let b := (ns.drop i).tail.headD 0
  (L.sum + L.length + a + 3) + 3 * (if a ≤ b then b - a else a - b)
    + (b + (markLeft L).length + 3)

/-- `stageCost` 的展开（与三台机的预算逐项对齐）。 -/
theorem stageCost_eq (i : ℕ) (ns : List ℕ) :
    stageCost i ns
      = ((ns.take i).sum + (ns.take i).length + (ns.drop i).headD 0 + 3)
        + 3 * (if (ns.drop i).headD 0 ≤ (ns.drop i).tail.headD 0
            then (ns.drop i).tail.headD 0 - (ns.drop i).headD 0
            else (ns.drop i).headD 0 - (ns.drop i).tail.headD 0)
        + ((ns.drop i).tail.headD 0 + (markLeft (ns.take i)).length + 3) := rfl

/-- `markLeft` 的长度闭式：`L.sum + |L|`（= `|dsegs L| - 1`）。 -/
theorem markLeft_length (L : List ℕ) : (markLeft L).length = L.sum + L.length := by
  induction L with
  | nil => rfl
  | cons n rest ih =>
    rw [show markLeft (n :: rest) = markLeft rest ++ List.replicate n ho ++ [hz] from rfl,
      List.length_append, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, ih, List.sum_cons, List.length_cons]
    omega

/-- **一步代价的全闭式**：`2·(L.sum + |L|) + a + b + 3·|a−b| + 6`（`L = take i`）。 -/
theorem stageCost_closed (i : ℕ) (ns : List ℕ) :
    stageCost i ns
      = 2 * ((ns.take i).sum + (ns.take i).length)
        + (ns.drop i).headD 0 + (ns.drop i).tail.headD 0
        + 3 * (if (ns.drop i).headD 0 ≤ (ns.drop i).tail.headD 0
            then (ns.drop i).tail.headD 0 - (ns.drop i).headD 0
            else (ns.drop i).headD 0 - (ns.drop i).tail.headD 0) + 6 := by
  simp only [stageCost, markLeft_length]
  omega

/-- 脚本总代价（逐步累加，段表随步更新）。 -/
def scriptCost : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | i :: rest, ns => stageCost i ns + scriptCost rest (swapAt i ns)

theorem scriptCost_cons (i : ℕ) (rest : List ℕ) (ns : List ℕ) :
    scriptCost (i :: rest) ns = stageCost i ns + scriptCost rest (swapAt i ns) := rfl

/-! ## 7. 小实例（`decide`） -/

/-- k = 2：`[a, b] ↦ [b, a]`（任意两段长）。 -/
theorem perm_k2 (a b : ℕ) : applyScript [0] [a, b] = [b, a] := rfl

/-- k = 2 的脚本合法。 -/
theorem valid_k2 (a b : ℕ) : ValidScript [0] [a, b] := by
  refine ⟨?_, validScript_nil _⟩
  simp

/-- k = 3 的具体排列：`[1,2,3]` 经 `[1,0]` ↦ `[3,1,2]`。 -/
theorem perm_k3 : applyScript [1, 0] [1, 2, 3] = [3, 1, 2] := by decide

/-- k = 3 的脚本合法性（逐步 `decide`）。 -/
theorem valid_k3 : ValidScript [1, 0] [1, 2, 3] :=
  ⟨by decide, ⟨by decide, validScript_nil _⟩⟩

/-- k = 2 的出口带串（直接用主定理）。 -/
theorem tape_k2 (a b : ℕ) (D : List ΓH) :
    UniformCell.tapeStr (runScript [0] [a, b] D (permEntry [a, b] 0 D))
      = hx :: permTape [b, a] D :=
  reemitPerm_run [0] [a, b] D (valid_k2 a b)

/-- k = 3 的出口带串。 -/
theorem tape_k3 (D : List ΓH) :
    UniformCell.tapeStr (runScript [1, 0] [1, 2, 3] D (permEntry [1, 2, 3] 0 D))
      = hx :: permTape [3, 1, 2] D :=
  reemitPerm_run [1, 0] [1, 2, 3] D valid_k3

end ReemitPermH
end PvsNP
