/-
# L59 · 链侧空间账（`hCsp` 槽：从交接带起跑的 `chainTM` 空间界）

对应 `NOTES_L59_CHAINSPACE.md`。上游缺口来源：`NOTES_L54_SPACE.md` §1.3 第 4 条 +
`NOTES_L58_FRONTSPACE.md` 结论表 —— `SliceFamilySpace.sliceMachineForAll_space` 的
机器层前提 `hCsp`（枚举链**从交接带**起跑、每步 `space ≤ 预算`）一直没填。

## 为什么能填（一条链、三块）

1. **链自己（理想入口）已有空间界**：`EnumChain.chainTM_space_le_accept`（抽象前提版）、
   `HaltBound.chainTM_space_le_accept_Bpar_configCount_S`（真 `Bpar`、无前提版）。
   它管的是 `chainTM.init (encInput m tab 0^m)` 起跑 —— 正好是 `EnumChainFull.entryTape`。
2. **交接带只差远端空白**：前端交出的带子与 `entryTape` 是 `PaddedTape`
   （`ChainFront` 的 `export` 字段直接给）。`Padded` 的格数差沿 `run` 不增
   （`EnumChain.padded_space_run`），所以
   `space(链 从交接带 第 j 步) ≤ space(链 从理想入口 第 j 步) + (交接带格数 - 理想入口格数)`。
3. **那截差值白给**：交接带的格数 = 前端最后一步的格数（同一块带子），
   于是它 ≤ 前端空间预算 `Bf`（`hPsp` 那一槽）。

合起来：`hCsp` 成立，预算 `Bsp := (理想链预算) + Bf`。

## 交付（零 sorry / 零假定理）

1. `init_state` / `ofTap_entryTape`：`entryTape` 与 `chainTM.init` 的逐字换算。
2. `padded_of_paddedTape`：三元组的 `PaddedTape` ⇒ 格局的 `Padded`。
3. `chainTM_space_padded_entry`：**核心**。理想入口空间 `≤ Bsp` + 交接带 `Padded`
   ⇒ 交接带起跑的空间 `≤ Bsp + 交接带格数`。
4. `chainTM_handoff_space_Bpar`：真 `Bpar` 实例化（理想预算 = `n^dT5 + dT5`）。
5. `chain_total_bound`：算术 `n^d + d + n^e ≤ n^D + D`（`d+1 ≤ D`、`e+1 ≤ D`）。
6. `chainTM_handoff_space_Bpar_pow`：`hCsp` 的多项式形状（预算 `n^D + D`）。
7. `frontChain_space_le_handoff`：把上面塞进 `frontChain_space_le` 的 `hCsp` 槽，
   整链（前端 ▸ 枚举链）全程 `≤ Bsp0 + Bf`。**这就是 `sliceMachineForAll_space` 的
   `hCsp` 槽被填满后的形状**（`hPsp` 槽仍由 `CT`/前端那条线供给，本文件不抢）。
-/

import PvsNP.HaltBound
import PvsNP.SliceFamilySpace

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyChainSpace

open PvsNP.EnumChainFull (Triple tap ofTap ofTap_tap PaddedTape entryTape ChainFront)
open PvsNP.EnumChain (chainTM chainTM_blank padded_space_run)
open PvsNP.EnumLoop (Padded encInput Bpar)
open PvsNP.SliceFamilySpace (frontChain_space_le)

/-! ## 1. 换算：`entryTape` 与 `chainTM.init` -/

/-- `TM.init` 的状态恒为 `start`（`init` 对 `[]`/`b :: bs` 两种都从 `start` 出发）。 -/
theorem init_state {Q Γ : Type} (M : TM Q Γ) (x : List Bool) :
    (M.init x).state = M.start := by
  cases x <;> rfl

/-- `entryTape` 抬成格局，正好就是 `chainTM.init (encInput m tab 0^m)`。 -/
theorem ofTap_entryTape {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    ofTap (chainTM B l.length).start (entryTape B l m)
      = (chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)) := by
  unfold entryTape
  have hs : (chainTM B l.length).start
      = ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))).state :=
    (init_state (chainTM B l.length) _).symm
  rw [hs]
  exact ofTap_tap _

/-- 三元组的「只差远端空白」⇒ 格局的 `Padded`（同状态 `s`）。 -/
theorem padded_of_paddedTape {Q : Type} (s : Q) {t t' : Triple} (h : PaddedTape t t') :
    Padded (ofTap s t) (ofTap s t') := by
  obtain ⟨hhd, p, q, hl, hr⟩ := h
  exact ⟨rfl, hhd, p, q, hl, hr⟩

/-! ## 2. 核心：交接带起跑的链空间 ≤ 理想链空间 + 交接带格数 -/

section ChainSpace

variable {Qb : Type} [DecidableEq Qb]

/-- **链侧空间账（换入口版）**：若理想入口 `chainTM.init (encInput …)` 起跑 `N` 步内
每步装进 `Bsp`，且交接带 `⟨L, hd, R⟩` 与 `entryTape` 只差远端空白，
则链从交接带起跑 `j ≤ N` 步内装进 `Bsp + (L.length + 1 + R.length)`。

证明是三行：`Padded` ⇒ 格数差沿 run 不增（`padded_space_run`），
再用「差 ≤ 交接带格数」把它变成加法界。 -/
theorem chainTM_space_padded_entry (B : TM Qb (Option Bool))
    (l : List ℕ) {m : ℕ} {Bsp : ℕ} {N : ℕ}
    (hideal : ∀ j ≤ N, ((chainTM B l.length).run j
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space ≤ Bsp)
    {L : List (Option Bool)} {hd : Option Bool} {R : List (Option Bool)}
    (hpad : PaddedTape (entryTape B l m) ⟨L, hd, R⟩)
    {j : ℕ} (hj : j ≤ N) :
    ((chainTM B l.length).run j
      (⟨(chainTM B l.length).start, L, hd, R⟩ : Cfg _ (Option Bool))).space
        ≤ Bsp + (L.length + 1 + R.length) := by
  -- 交接带与理想入口是 `Padded`
  have hP : Padded
      ((chainTM B l.length).init
        (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))
      (⟨(chainTM B l.length).start, L, hd, R⟩ : Cfg _ (Option Bool)) := by
    rw [← ofTap_entryTape B l m]
    exact padded_of_paddedTape _ hpad
  -- 格数差沿 run 不增
  have h := padded_space_run (chainTM B l.length) (chainTM_blank B l.length) hP j
  have h1 := hideal j hj
  -- 交接带格数
  have h2 : (⟨(chainTM B l.length).start, L, hd, R⟩ : Cfg _ (Option Bool)).space
      = L.length + 1 + R.length := rfl
  have hsub : (⟨(chainTM B l.length).start, L, hd, R⟩ : Cfg _ (Option Bool)).space
      - ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))).space
      ≤ L.length + 1 + R.length := by
    calc (⟨(chainTM B l.length).start, L, hd, R⟩ : Cfg _ (Option Bool)).space
          - ((chainTM B l.length).init
              (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))).space
        ≤ (⟨(chainTM B l.length).start, L, hd, R⟩ : Cfg _ (Option Bool)).space :=
          Nat.sub_le _ _
      _ = L.length + 1 + R.length := h2
  omega

end ChainSpace

/-! ## 3. 真 `Bpar` 实例化 -/

/-- **`hCsp`（真 `Bpar`，抽象预算）**：理想链预算 `n^dT5 + dT5`
（`HaltBound.chainTM_space_le_accept_Bpar_configCount_S`），
从交接带起跑 `j ≤ 该步数` 时装进 `n^dT5 + dT5 + Bf`，只要交接带格数 `≤ Bf`。 -/
theorem chainTM_handoff_space_Bpar (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (htab : l.flatMap CodeBits.unary = a :: as)
    {Bf : ℕ} {L : List (Option Bool)} {hd : Option Bool} {R : List (Option Bool)}
    (hpad : PaddedTape (entryTape Bpar l m) ⟨L, hd, R⟩)
    (hBf : L.length + 1 + R.length ≤ Bf) :
    ∀ j ≤ (m + 1) + (l.sum + l.length) + 1 + configCount (l.length + 23) 3
        ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
          + T5.dT5),
      ((chainTM Bpar l.length).run j
        (⟨(chainTM Bpar l.length).start, L, hd, R⟩ : Cfg _ (Option Bool))).space
        ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
          + T5.dT5 + Bf := by
  intro j hj
  have hideal :=
    HaltBound.chainTM_space_le_accept_Bpar_configCount_S m hm l hl a as htab
  have hb := chainTM_space_padded_entry Bpar l (m := m)
    (Bsp := (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
      + T5.dT5)
    (N := (m + 1) + (l.sum + l.length) + 1 + configCount (l.length + 23) 3
      ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
        + T5.dT5))
    hideal hpad hj
  omega

/-! ## 4. 算术：`n^d + d + n^e ≤ n^D + D` -/

/-- **指数 + 常数吸收**：`1 ≤ d`、`1 ≤ e`、`d + 1 ≤ D`、`e + 1 ≤ D`
⇒ `n^d + d + n^e ≤ n^D + D`。

`n ≤ 1` 靠 `D` 吸收（`n^0` 的 `0^0 = 1` 由 `1 ≤ d, 1 ≤ e` 排除）；
`n ≥ 2` 走 `n^d + n^e ≤ 2·n^(max d e) ≤ n^(max d e + 1) ≤ n^D`，常数 `d ≤ D`。 -/
theorem chain_total_bound {n d e D : ℕ} (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hdD : d + 1 ≤ D) (heD : e + 1 ≤ D) :
    n ^ d + d + n ^ e ≤ n ^ D + D := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega), Nat.zero_pow (by omega)]
      omega
    · rw [Nat.one_pow, Nat.one_pow, Nat.one_pow]; omega
  · have hM1 : max d e + 1 ≤ D := by omega
    have hMpos : 0 < n := by omega
    have h1 : n ^ d ≤ n ^ max d e := Nat.pow_le_pow_right hMpos (le_max_left _ _)
    have h2 : n ^ e ≤ n ^ max d e := Nat.pow_le_pow_right hMpos (le_max_right _ _)
    have h3 : n ^ max d e + n ^ max d e ≤ n ^ (max d e + 1) := by
      calc n ^ max d e + n ^ max d e = 2 * n ^ max d e := (Nat.two_mul _).symm
        _ ≤ n * n ^ max d e := Nat.mul_le_mul_right _ hn
        _ = n ^ (max d e + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4 : n ^ (max d e + 1) ≤ n ^ D := Nat.pow_le_pow_right hMpos hM1
    have h5 : d ≤ D := by omega
    have h6 : n ^ d + n ^ e ≤ n ^ max d e + n ^ max d e := add_le_add h1 h2
    omega

/-- **`hCsp`（真 `Bpar`，多项式预算 `n^D + D`）**：只要交接带格数 `≤ n^e`
（正是前端空间账 `hPsp`），链从交接带起跑全程装进 `n^D + D`。 -/
theorem chainTM_handoff_space_Bpar_pow (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (htab : l.flatMap CodeBits.unary = a :: as)
    {e D : ℕ} (he : 1 ≤ e) (hD1 : T5.dT5 + 1 ≤ D) (hD2 : e + 1 ≤ D)
    {L : List (Option Bool)} {hd : Option Bool} {R : List (Option Bool)}
    (hpad : PaddedTape (entryTape Bpar l m) ⟨L, hd, R⟩)
    (hBf : L.length + 1 + R.length
      ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ e) :
    ∀ j ≤ (m + 1) + (l.sum + l.length) + 1 + configCount (l.length + 23) 3
        ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
          + T5.dT5),
      ((chainTM Bpar l.length).run j
        (⟨(chainTM Bpar l.length).start, L, hd, R⟩ : Cfg _ (Option Bool))).space
        ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ D + D := by
  intro j hj
  have hd1 : 1 ≤ T5.dT5 := by have := T5.two_le_dT5; omega
  have h1 := chainTM_handoff_space_Bpar m hm l hl a as htab (Bf := _) hpad hBf j hj
  have h2 := chain_total_bound (n := (encInput m (l.flatMap CodeBits.unary)
    (List.replicate m false)).length) (d := T5.dT5) (e := e) (D := D) hd1 he hD1 hD2
  exact le_trans h1 h2

/-! ## 5. 装配：把 `hCsp` 塞进 `frontChain_space_le` 的槽

`frontChain_space_le`（`SliceFamilySpace`）要两条终点账：
`hPsp`（前端空间 `≤ Bsp`）与 `hCsp`（链从交接带 `≤ Bsp`）。
本文件的 `chainTM_space_padded_entry` 正好供给后一条 —— 唯一新增的量是交接带格数，
而它就是前端最后一步的格数（同一块带子），由 `hPsp` 兜住。 -/

/-- **整链空间账（`hCsp` 已填、`hPsp` 留给前端线）**：前端 `p x` 步把 `x` 送到 `entryTape`
（`PaddedTape` 级）、链从理想入口 `s` 步内 `≤ Bsp0`，则整链
`p x + 1 + s` 步内全程 `≤ Bsp0 + Bf`（`Bf` 是前端空间预算，`hPsp` 供给）。 -/
theorem frontChain_space_le_handoff {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]
    {B : TM Qb (Option Bool)} {l : List ℕ} {mOf : List Bool → ℕ}
    {P : TM QP (Option Bool)} {p : List Bool → ℕ} {dom : List Bool → Prop}
    (hfront : ChainFront B l mOf dom P p) {x : List Bool} (hx : dom x)
    {s Bsp0 Bf : ℕ}
    (hideal : ∀ j ≤ s, ((chainTM B l.length).run j
        ((chainTM B l.length).init
          (encInput (mOf x) (l.flatMap CodeBits.unary)
            (List.replicate (mOf x) false)))).space ≤ Bsp0)
    (hPsp : (P.run (p x) (P.init x)).space ≤ Bf) :
    ∀ t ≤ p x + 1 + s,
      (((P.seq (chainTM B l.length)).run t
        ((P.seq (chainTM B l.length)).init x)).space ≤ Bsp0 + Bf) := by
  have hexp := hfront.2
  obtain ⟨L, a, R, hrunP, hpad, hsafe⟩ := hexp x hx
  -- 交接带格数 = 前端最后一步的格数 ≤ Bf
  have hBf : L.length + 1 + R.length ≤ Bf := by
    have h := hPsp
    rw [hrunP] at h
    simpa [Cfg.space] using h
  -- `hCsp` 槽：链从交接带 ≤ Bsp0 + Bf
  have hCsp : ∀ j ≤ s, ((chainTM B l.length).run j
      (⟨(chainTM B l.length).start, (P.run (p x) (P.init x)).left,
        (P.run (p x) (P.init x)).head, (P.run (p x) (P.init x)).right⟩ :
          Cfg _ (Option Bool))).space ≤ Bsp0 + Bf := by
    intro j hj
    have hb := chainTM_space_padded_entry B l (m := mOf x) (Bsp := Bsp0) (N := s)
      hideal hpad hj
    rw [hrunP]
    refine le_trans hb ?_
    omega
  exact frontChain_space_le hfront hx (by omega) hCsp

/-! ## 6. 公理审计 -/

#print axioms PvsNP.SliceFamilyChainSpace.init_state
#print axioms PvsNP.SliceFamilyChainSpace.ofTap_entryTape
#print axioms PvsNP.SliceFamilyChainSpace.padded_of_paddedTape
#print axioms PvsNP.SliceFamilyChainSpace.chainTM_space_padded_entry
#print axioms PvsNP.SliceFamilyChainSpace.chainTM_handoff_space_Bpar
#print axioms PvsNP.SliceFamilyChainSpace.chain_total_bound
#print axioms PvsNP.SliceFamilyChainSpace.chainTM_handoff_space_Bpar_pow
#print axioms PvsNP.SliceFamilyChainSpace.frontChain_space_le_handoff

end SliceFamilyChainSpace
end PvsNP
