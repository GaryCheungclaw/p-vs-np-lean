import PvsNP.InterpBEncInvariant

/-!
# L218 · 换掉 `iota`：`ιlive` 嵌入 + 「为什么三符号仍然不够」

L213（`6601d5f`）证否了规范嵌入 `iota`（像 ⊆ `{0,1,2}`）能给 5′→6′ 带形，
非空性用 `m=1,B=2` 的具体 `ιlive` 展示了 `t = []` 时可满足。

本文件把这条线做到底，给出**一般 `m, B`** 的结论：

| § | 内容 | 结论 |
|---|---|---|
| §1 | `ιlive`（`B ≥ 2`，`none ↦ wmL`、`some false ↦ wmR`、`some true ↦ bitEmbed false`） | **单射**，像含 `wmL`/`wmR` |
| §2 | `band_holds_live_empty` | `t = []` 时带形**真成立**（`rfl` 级） |
| §3 | `routeStepWrite_live_empty` | 空内层区的 5′→6′ 路由**真闭合**（无任何带形假设） |
| §4 | `no_band_with_content` / `band_fails_with_both_bits` | **证否（关键）**：内层区同时出现 `bitEmbed false` 与 `bitEmbed true` 时，**任何** `ι : Option Bool → Γ` 都拼不出带形（4 个互异值 vs 3 元素定义域） |
| §5 | `band_needs_four_symbols` | 带形 ⇒ `4 ≤ Fintype.card (Option Bool)` ⇒ **矛盾**：`TranscribeSpec` 的源字母表（3 符号）**必须扩到 ≥ 4** |

⇒ 精确结论：缺口不是「再证一条」，而是 **字母表基数不够**。5′ 出口带在 `pack t` 非空时
需要 4 个互异格值（`wmL`、`wmR`、两个位格），而 `Option Bool` 只有 3 个元素。
这正是 L213 §8 说的「设计义务」，现在它有了**硬的下界**：源字母表 ≥ 4。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace InterpBRouteFinal

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlankNorm
open PvsNP.InterpBSeg2
open PvsNP.InterpBSeg2c
open PvsNP.InterpBMachineWrite
open PvsNP.InterpBEncInvariant

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k m P ki ctrl B : ℕ}

/-! ## §1 `ιlive`：把两个标记纳入像的三符号嵌入（一般 `m, B`，`B ≥ 2`） -/

/-- 三符号嵌入：`none ↦ wmL`、`some false ↦ wmR`、`some true ↦ bitEmbed false`。
与 L213 §6 的 `m=1,B=2` 实例同形，但**对任意 `m, B`（`B ≥ 2`）**。 -/
def ιlive (B2 : 2 ≤ B) : Option Bool → Fin (altCount m B)
  | none => wmL (m := m) (B := B) B2
  | some false => wmR (m := m) (B := B) B2
  | some true => bitEmbed (m := m) (B := B) false

@[simp] theorem ιlive_none (B2 : 2 ≤ B) :
    ιlive (m := m) (B := B) B2 none = wmL (m := m) (B := B) B2 := rfl

@[simp] theorem ιlive_some_false (B2 : 2 ≤ B) :
    ιlive (m := m) (B := B) B2 (some false) = wmR (m := m) (B := B) B2 := rfl

@[simp] theorem ιlive_some_true (B2 : 2 ≤ B) :
    ιlive (m := m) (B := B) B2 (some true) = bitEmbed (m := m) (B := B) false := rfl

theorem wmL_val (B2 : 2 ≤ B) : (wmL (m := m) (B := B) B2).val = m + 2 := rfl

theorem wmR_val (B2 : 2 ≤ B) : (wmR (m := m) (B := B) B2).val = m + 3 := by
  simp [wmR, markEmbed]

theorem bitEmbed_false_val : (bitEmbed (m := m) (B := B) false).val = m := rfl

theorem bitEmbed_true_val : (bitEmbed (m := m) (B := B) true).val = m + 1 := rfl

/-- `ιlive` 三点的值：`m+2`（`none`）、`m+3`（`some false`）、`m`（`some true`）。 -/
theorem ιlive_none_val (B2 : 2 ≤ B) :
    (ιlive (m := m) (B := B) B2 none).val = m + 2 := rfl

theorem ιlive_some_false_val (B2 : 2 ≤ B) :
    (ιlive (m := m) (B := B) B2 (some false)).val = m + 3 := by
  show (wmR (m := m) (B := B) B2).val = m + 3
  exact wmR_val B2

theorem ιlive_some_true_val (B2 : 2 ≤ B) :
    (ιlive (m := m) (B := B) B2 (some true)).val = m := rfl

theorem ιlive_ne_none_false (B2 : 2 ≤ B) :
    ιlive (m := m) (B := B) B2 none ≠ ιlive (m := m) (B := B) B2 (some false) := by
  intro h
  have hv := congrArg Fin.val h
  rw [ιlive_none_val, ιlive_some_false_val] at hv
  omega

theorem ιlive_ne_none_true (B2 : 2 ≤ B) :
    ιlive (m := m) (B := B) B2 none ≠ ιlive (m := m) (B := B) B2 (some true) := by
  intro h
  have hv := congrArg Fin.val h
  rw [ιlive_none_val, ιlive_some_true_val] at hv
  omega

theorem ιlive_ne_false_true (B2 : 2 ≤ B) :
    ιlive (m := m) (B := B) B2 (some false)
      ≠ ιlive (m := m) (B := B) B2 (some true) := by
  intro h
  have hv := congrArg Fin.val h
  rw [ιlive_some_false_val, ιlive_some_true_val] at hv
  omega

/-- **`ιlive` 单射**（三个像值 `m`、`m+2`、`m+3` 两两不等）。 -/
theorem ιlive_injective (B2 : 2 ≤ B) :
    Function.Injective (ιlive (m := m) (B := B) B2) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => cases b with
      | false => exact absurd h (ιlive_ne_none_false B2)
      | true => exact absurd h (ιlive_ne_none_true B2)
  | some a =>
    cases y with
    | none => cases a with
      | false => exact absurd h.symm (ιlive_ne_none_false B2)
      | true => exact absurd h.symm (ιlive_ne_none_true B2)
    | some b => cases a with
      | false => cases b with
        | false => rfl
        | true => exact absurd h (ιlive_ne_false_true B2)
      | true => cases b with
        | false => exact absurd h.symm (ιlive_ne_false_true B2)
        | true => rfl

/-- 像含 `wmL`。 -/
theorem wmL_mem_range_live (B2 : 2 ≤ B) :
    ∃ x, ιlive (m := m) (B := B) B2 x = wmL (m := m) (B := B) B2 :=
  ⟨none, rfl⟩

/-- 像含 `wmR`。 -/
theorem wmR_mem_range_live (B2 : 2 ≤ B) :
    ∃ x, ιlive (m := m) (B := B) B2 x = wmR (m := m) (B := B) B2 :=
  ⟨some false, rfl⟩

/-! ## §2 空内层区：带形对 `ιlive` **真成立**（`t = []`） -/

/-- `t = []` 时右带 `[none, some false]` 在 `ιlive` 下的像恰为 `wmL :: wmR :: []`。 -/
theorem band_holds_live_empty (B2 : 2 ≤ B) :
    ([none, some false] : List (Option Bool)).map (ιlive (m := m) (B := B) B2)
      = wmL (m := m) (B := B) B2
          :: pack (m := m) (B := B) ([] : List G10)
            ++ wmR (m := m) (B := B) B2 :: [] := by
  simp [pack]

/-! ## §3 空内层区的 5′→6′ 路由**真闭合**（不带任何带形假设，只给源带具体形） -/

/-- **无假设版 5′→6′ 路由（空内层区）**：源带右半恰为 `[none, some false]` 时，
`ιlive` 把 5′ 出口直接送到 6′ 入口（`qc = ⟨3,·⟩`，`t = []`）。
没有任何 `hq3`/`hband` 前提——带形由 `band_holds_live_empty` 真算出。 -/
theorem routeStepWrite_live_empty
    (hc : 4 ≤ ctrl) (B2 : 2 ≤ B)
    {Qs Γs : Type} [DecidableEq Qs] [DecidableEq Γs]
    (γ : Cfg (BState Qs Γs) (Option Bool))
    (hγ : γ.right = [none, some false]) :
    ∃ (qc : Fin ctrl) (t : List G10) (L₀ : List (Fin (altCount m B)))
      (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
      InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
          Qs Γs (ιlive (m := m) (B := B) B2) qc γ
        = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B)
            hc B2 t L₀ a tl :=
  ⟨⟨3, by omega⟩, [], γ.left.map (ιlive (m := m) (B := B) B2),
    ιlive (m := m) (B := B) B2 γ.head, [],
    landing_of_right_eq (k := k) (P := P) (ki := ki) hc B2 γ
      (ιlive (m := m) (B := B) B2) [] [] (by
        rw [hγ]
        exact band_holds_live_empty (m := m) (B := B) B2)⟩

/-! ## §4 关键证否：四个互异格值 vs 三个源符号

`pack t`（`t ≠ []` 且含 `true` 位）里同时出现 `bitEmbed false` 与 `bitEmbed true`；
连同 `wmL`、`wmR` 共 **4 个互异格值**。带形要求每个格值都是 `ι` 的像，
而 `Option Bool` 只有 **3** 个元素 ⇒ 鸽笼矛盾。 -/

theorem wmL_ne_bitEmbed_false (B2 : 2 ≤ B) :
    wmL (m := m) (B := B) B2 ≠ bitEmbed (m := m) (B := B) false := by
  intro h
  have hv : (wmL (m := m) (B := B) B2).val = (bitEmbed (m := m) (B := B) false).val :=
    congrArg Fin.val h
  rw [wmL_val, bitEmbed_false_val] at hv
  omega

theorem wmL_ne_bitEmbed_true (B2 : 2 ≤ B) :
    wmL (m := m) (B := B) B2 ≠ bitEmbed (m := m) (B := B) true := by
  intro h
  have hv : (wmL (m := m) (B := B) B2).val = (bitEmbed (m := m) (B := B) true).val :=
    congrArg Fin.val h
  rw [wmL_val, bitEmbed_true_val] at hv
  omega

theorem wmR_ne_bitEmbed_false (B2 : 2 ≤ B) :
    wmR (m := m) (B := B) B2 ≠ bitEmbed (m := m) (B := B) false := by
  intro h
  have hv : (wmR (m := m) (B := B) B2).val = (bitEmbed (m := m) (B := B) false).val :=
    congrArg Fin.val h
  rw [wmR_val, bitEmbed_false_val] at hv
  omega

theorem wmR_ne_bitEmbed_true (B2 : 2 ≤ B) :
    wmR (m := m) (B := B) B2 ≠ bitEmbed (m := m) (B := B) true := by
  intro h
  have hv : (wmR (m := m) (B := B) B2).val = (bitEmbed (m := m) (B := B) true).val :=
    congrArg Fin.val h
  rw [wmR_val, bitEmbed_true_val] at hv
  omega

theorem bitEmbed_false_ne_true :
    bitEmbed (m := m) (B := B) false ≠ bitEmbed (m := m) (B := B) true := by
  intro h
  have hv : (bitEmbed (m := m) (B := B) false).val
      = (bitEmbed (m := m) (B := B) true).val := congrArg Fin.val h
  rw [bitEmbed_false_val, bitEmbed_true_val] at hv
  omega

/-- **四个互异值的像不可能来自三元素定义域**。 -/
theorem no_four_preimages (B2 : 2 ≤ B) (ι : Option Bool → Fin (altCount m B))
    (h1 : ∃ x, ι x = wmL (m := m) (B := B) B2)
    (h2 : ∃ x, ι x = wmR (m := m) (B := B) B2)
    (h3 : ∃ x, ι x = bitEmbed (m := m) (B := B) false)
    (h4 : ∃ x, ι x = bitEmbed (m := m) (B := B) true) : False := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h3
  obtain ⟨d, hd⟩ := h4
  have hab : a ≠ b := by
    intro h
    subst h
    exact wmL_ne_wmR B2 (ha.symm.trans hb)
  have hac : a ≠ c := by
    intro h
    subst h
    exact wmL_ne_bitEmbed_false B2 (ha.symm.trans hc)
  have had : a ≠ d := by
    intro h
    subst h
    exact wmL_ne_bitEmbed_true B2 (ha.symm.trans hd)
  have hbc : b ≠ c := by
    intro h
    subst h
    exact wmR_ne_bitEmbed_false B2 (hb.symm.trans hc)
  have hbd : b ≠ d := by
    intro h
    subst h
    exact wmR_ne_bitEmbed_true B2 (hb.symm.trans hd)
  have hcd : c ≠ d := by
    intro h
    subst h
    exact bitEmbed_false_ne_true (m := m) (B := B) (hc.symm.trans hd)
  have hinj : Function.Injective (fun i : Fin 4 =>
      if i = 0 then a else if i = 1 then b else if i = 2 then c else d) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hle : Fintype.card (Fin 4) ≤ Fintype.card (Option Bool) :=
    Fintype.card_le_of_injective _ hinj
  have h4 : Fintype.card (Fin 4) = 4 := by simp
  have h3 : Fintype.card (Option Bool) = 3 := by simp
  omega

/-- **`pack t` 含两个位格时，任何源带都拼不出带形**（对一切 `ι`、一切 `l`）。 -/
theorem no_band_with_content (B2 : 2 ≤ B) (ι : Option Bool → Fin (altCount m B))
    (t : List G10) (tl : List (Fin (altCount m B)))
    (h0 : bitEmbed (m := m) (B := B) false ∈ pack (m := m) (B := B) t)
    (h1 : bitEmbed (m := m) (B := B) true ∈ pack (m := m) (B := B) t) :
    ¬ ∃ l : List (Option Bool),
        l.map ι = wmL (m := m) (B := B) B2
            :: pack (m := m) (B := B) t
              ++ wmR (m := m) (B := B) B2 :: tl := by
  rintro ⟨l, hl⟩
  have hmem : ∀ c ∈ (wmL (m := m) (B := B) B2
      :: pack (m := m) (B := B) t ++ wmR (m := m) (B := B) B2 :: tl), ∃ x, ι x = c := by
    intro c hc
    have hc' : c ∈ l.map ι := by rw [hl]; exact hc
    obtain ⟨x, -, hx⟩ := List.mem_map.mp hc'
    exact ⟨x, hx⟩
  have m1 : wmL (m := m) (B := B) B2 ∈ (wmL (m := m) (B := B) B2
      :: pack (m := m) (B := B) t ++ wmR (m := m) (B := B) B2 :: tl) := by simp
  have m2 : wmR (m := m) (B := B) B2 ∈ (wmL (m := m) (B := B) B2
      :: pack (m := m) (B := B) t ++ wmR (m := m) (B := B) B2 :: tl) := by simp
  have m3 : bitEmbed (m := m) (B := B) false ∈ (wmL (m := m) (B := B) B2
      :: pack (m := m) (B := B) t ++ wmR (m := m) (B := B) B2 :: tl) := by simp [h0]
  have m4 : bitEmbed (m := m) (B := B) true ∈ (wmL (m := m) (B := B) B2
      :: pack (m := m) (B := B) t ++ wmR (m := m) (B := B) B2 :: tl) := by simp [h1]
  exact no_four_preimages (m := m) (B := B) B2 ι
    (hmem _ m1) (hmem _ m2) (hmem _ m3) (hmem _ m4)

/-- **配置版**：任意 `γ` 的右带若满足带形且 `pack t` 含两位格，则带形假。 -/
theorem band_fails_with_both_bits (B2 : 2 ≤ B)
    {Qs Γs : Type} (γ : Cfg (BState Qs Γs) (Option Bool))
    (ι : Option Bool → Fin (altCount m B))
    (t : List G10) (tl : List (Fin (altCount m B)))
    (h : γ.right.map ι = wmL (m := m) (B := B) B2
          :: pack (m := m) (B := B) t
            ++ wmR (m := m) (B := B) B2 :: tl)
    (h0 : bitEmbed (m := m) (B := B) false ∈ pack (m := m) (B := B) t)
    (h1 : bitEmbed (m := m) (B := B) true ∈ pack (m := m) (B := B) t) : False :=
  no_band_with_content (m := m) (B := B) B2 ι t tl h0 h1 ⟨γ.right, h⟩

/-! ## §5 结论：源字母表必须 ≥ 4 个符号

`no_four_preimages` 的核心是基数：`4 ≤ |Option Bool| = 3` 矛盾。
于是「带形存在」蕴含「源字母表基数 ≥ 4」——这是对 `TranscribeSpec` 的**硬下界**，
不是可以再补证的形式条件。 -/

/-- **硬下界**：带形（`pack t` 含两位格）⇒ 源字母表基数 ≥ 4。 -/
theorem band_needs_four_symbols (B2 : 2 ≤ B) (ι : Option Bool → Fin (altCount m B))
    (t : List G10) (tl : List (Fin (altCount m B)))
    (h0 : bitEmbed (m := m) (B := B) false ∈ pack (m := m) (B := B) t)
    (h1 : bitEmbed (m := m) (B := B) true ∈ pack (m := m) (B := B) t)
    (l : List (Option Bool))
    (h : l.map ι = wmL (m := m) (B := B) B2
          :: pack (m := m) (B := B) t
            ++ wmR (m := m) (B := B) B2 :: tl) :
    4 ≤ Fintype.card (Option Bool) :=
  absurd ⟨l, h⟩ (no_band_with_content (m := m) (B := B) B2 ι t tl h0 h1)

/-- **对照**：`Option Bool` 基数恰为 3，故带形在非空内层区**恒假**（同上，换个说法）。 -/
theorem option_bool_card : Fintype.card (Option Bool) = 3 := by simp

end InterpBRouteFinal
end PvsNP

#print axioms PvsNP.InterpBRouteFinal.ιlive_injective
#print axioms PvsNP.InterpBRouteFinal.wmL_mem_range_live
#print axioms PvsNP.InterpBRouteFinal.wmR_mem_range_live
#print axioms PvsNP.InterpBRouteFinal.band_holds_live_empty
#print axioms PvsNP.InterpBRouteFinal.routeStepWrite_live_empty
#print axioms PvsNP.InterpBRouteFinal.no_four_preimages
#print axioms PvsNP.InterpBRouteFinal.no_band_with_content
#print axioms PvsNP.InterpBRouteFinal.band_fails_with_both_bits
#print axioms PvsNP.InterpBRouteFinal.band_needs_four_symbols
#print axioms PvsNP.InterpBRouteFinal.option_bool_card
