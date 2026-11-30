import PvsNP.InterpBRouteStepWrite
import PvsNP.InterpBTranscribe

/-!
# L213 · 5′→6′ 路由的两条「缺失约束」到底是不是假设？

L209（`1d849ec`，`InterpBRouteStepWrite.lean`）证明了 L208 的 `RouteStepWrite` **按原样是假命题**，
并给出修正版 `routeStepWrite_pinned_of_band`，它带两条假设：

* `hq3 : qc = ⟨3, ·⟩` —— 5′ 出口状态必须就是 6′ 入口控制态；
* `hband` —— 补白后的右带（经 `ι`）能切成 `wmL · pack t · wmR · tl`。

本文件回答：**这两条到底是「还没证」还是「陈述欠约束」？**

| § | 内容 | 结论 |
|---|---|---|
| §1 | `route_iff_band_generic` | 路由（任取 `qc`）⇔ 右带 `ι`-像形如 `wmL·pack t·wmR·tl`。**精确等价** |
| §2 | `route_state_pinned` | 路由成立 ⇒ `qc = ⟨3, ·⟩`。`hq3` 是**定理**（由状态分量 + `ctrlState` 单射） |
| §3 | `route_iff_band_block` | 把 §1 落到 `stepPhaseOut` 上，得到与 L209 `hband` **逐字同形**的等价 |
| §4 | `routeStepWrite_true` / `routeStepWrite_no_assumption` | 自由 `qc` 量化 **WLOG 可钉成** `⟨3⟩`；带形约束一给，路由即成立（无额外假设） |
| §5 | `iota_ne_wmL` / `band_fails_iota` / `no_route_iota` | **证否**：`TranscribeSpec` 现用的规范嵌入 `iota`（`0/1/2`）**永远**满足不了 `hband`（`wmL = m+2 ≥ 3`）⇒ 5′→6′ 必须专门设计编码+嵌入，不能白拿 |
| §6 | `route_live` | 非空性：带形真的成立时路由**无条件**闭合 |

## 一句话结论

1. **`hq3` 不是假设**：它由「路由落到 6′ 入口」这一结论本身被迫（`ctrlState` 单射）。
   所以 L209 的修正版**没有削弱**任何东西——任何真路由自动满足它。
2. **`hband` 也不是「多要的假设」，而是路由的等价重述**（§1/§3 的 `↔`）。
   但它**不能对 `ι` 白拿**：规范嵌入 `iota` 的像 ⊆ `{0,1,2}`，而 `wmL` 的下标 `= m+2 ≥ 3`
   ⇒ **对任意编码器 `e` 都失败**（§5）。缺口因此精确地是：
   *「找一个 `ι` 与 `e`，使 `wmL`/`wmR` 落在 `ι` 的像里且物理地夹住 `pack t`」*——
   这是一条**设计义务**，不是可省的形式假设。
3. 剩下的真活：L206 的 `TranscribeSpec` 必须**换掉** `iota`（它的像里没有标记），
   并把「内层区两侧紧贴 `mL`/`mR`」写进编码器（L209 NOTES §6 说的那条不变量）。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；
**不改任何已存在 `.lean`**。
-/

namespace PvsNP
namespace InterpBEncInvariant

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlankNorm
open PvsNP.InterpBSeg2
open PvsNP.InterpBSeg2c
open PvsNP.InterpBMachineWrite

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k m P ki ctrl B : ℕ}

/-! ## §1 路由 ⇔ 右带带形（**精确等价**，纯数据层）

`lift5 ι qc γ` 把状态换成 `ctrlState qc`、三栈逐格过 `ι`；`writePhaseIn … t L₀ a tl` 的形状是
`⟨q3, L₀, a, wmL :: pack t ++ wmR :: tl⟩`。两个结构字面量相等时，**左带与头格自动对上**
（取 `L₀ := γ.left.map ι`、`a := ι γ.head`），只有**右带**留下实质约束。

故「存在 `qc, t, L₀, a, tl` 使两边相等」**当且仅当**「右带的 `ι`-像形如 `wmL · pack t · wmR · tl`」。
这正是 L209 `hband` 的后半，且在**任意状态分量**下都与路由等价。 -/

/-- **带形 ⇒ 路由**（给定右带切分，构造 `qc := ⟨3,·⟩` 的落点）。 -/
theorem landing_of_right_eq
    {Qs Γs : Type} [DecidableEq Qs] [DecidableEq Γs]
    (hc : 4 ≤ ctrl) (B2 : 2 ≤ B)
    (γ : Cfg (BState Qs Γs) (Option Bool))
    (ι : Option Bool → Fin (altCount m B))
    (t : List G10) (tl : List (Fin (altCount m B)))
    (h : γ.right.map ι
        = wmL (m := m) (B := B) B2
            :: pack (m := m) (B := B) t
              ++ wmR (m := m) (B := B) B2 :: tl) :
    InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
        Qs Γs ι ⟨3, by omega⟩ γ
      = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B)
          hc B2 t (γ.left.map ι) (ι γ.head) tl := by
  simp only [InterpBEntryBridge.lift5, writePhaseIn, q3]
  rw [h]

/-- **路由 ⇔ 右带带形**（`qc` 自由量化）。 -/
theorem route_iff_band_generic
    {Qs Γs : Type} [DecidableEq Qs] [DecidableEq Γs]
    (hc : 4 ≤ ctrl) (B2 : 2 ≤ B)
    (γ : Cfg (BState Qs Γs) (Option Bool))
    (ι : Option Bool → Fin (altCount m B)) :
    (∃ (qc : Fin ctrl) (t : List G10) (L₀ : List (Fin (altCount m B)))
        (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
        InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            Qs Γs ι qc γ
          = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B)
              hc B2 t L₀ a tl)
      ↔ (∃ (t : List G10) (tl : List (Fin (altCount m B))),
            γ.right.map ι
              = wmL (m := m) (B := B) B2
                  :: pack (m := m) (B := B) t
                    ++ wmR (m := m) (B := B) B2 :: tl) := by
  constructor
  · rintro ⟨qc, t, L₀, a, tl, heq⟩
    exact ⟨t, tl, by
      simpa [InterpBEntryBridge.lift5, writePhaseIn] using congrArg Cfg.right heq⟩
  · rintro ⟨t, tl, h⟩
    exact ⟨⟨3, by omega⟩, t, γ.left.map ι, ι γ.head, tl,
      landing_of_right_eq hc B2 γ ι t tl h⟩

/-! ## §2 `hq3` 是**定理**：状态分量强迫 `qc = ⟨3, ·⟩`

`lift5` 的状态分量恒为 `ctrlState qc`，`writePhaseIn` 的恒为 `q3 = ctrlState ⟨3,·⟩`。
两者相等 + `ctrlState` 单射 ⇒ `qc.val = 3`。**不需要任何额外假设**。 -/

/-- **`hq3` 的定理版**：任何落到 6′ 入口的 5′ 提升都必须用控制态 `⟨3, ·⟩`。 -/
theorem route_state_pinned
    (hc : 4 ≤ ctrl) (B2 : 2 ≤ B)
    (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (ι : Option Bool → Fin (altCount m B))
    (c' : Cfg (Fin k) (Fin m)) (i j : ℕ) (qc : Fin ctrl)
    (h : ∃ (t : List G10) (L₀ : List (Fin (altCount m B)))
        (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
        InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            (Fin k) (Fin m) ι qc
            (InterpBMachineStep.stepPhaseOut M.toTM e c' i j)
          = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B)
              hc B2 t L₀ a tl) :
    qc = ⟨3, by omega⟩ := by
  obtain ⟨t, L₀, a, tl, heq⟩ := h
  have hs : ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) qc
      = ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨3, by omega⟩ := by
    simpa [InterpBEntryBridge.lift5, writePhaseIn, q3] using congrArg Cfg.state heq
  have hv : qc.val = 3 := by
    have := congrArg Fin.val (ctrlState_injective hs)
    simpa using this
  exact Fin.ext (by simpa using hv)

/-! ## §3 落到 `stepPhaseOut`：与 L209 `hband` **逐字同形**的等价

`stepPhaseOut M e c' i j = bz M e (padCfg M c' i j)`，其右带由 `bz_padCfg_right` 展开成
`c1 :: c2 :: c3 :: encList4 e (c'.right ++ ε^j)`。代进 §1 的右带等式，剥掉最外层一个 `cons`
就得到 L209 的 `hband` 两个合取项。**双向**都成立。 -/

/-- **路由 ⇔ `hband`**（在 `stepPhaseOut` 上；`hband` 与 L209 里那条逐字同形）。 -/
theorem route_iff_band_block
    (hc : 4 ≤ ctrl) (B2 : 2 ≤ B)
    (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (ι : Option Bool → Fin (altCount m B))
    (c' : Cfg (Fin k) (Fin m)) (i j : ℕ) :
    (∃ (qc : Fin ctrl) (t : List G10) (L₀ : List (Fin (altCount m B)))
        (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
        InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            (Fin k) (Fin m) ι qc
            (InterpBMachineStep.stepPhaseOut M.toTM e c' i j)
          = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B)
              hc B2 t L₀ a tl)
      ↔ (ι ((e c'.head).c1) = wmL (m := m) (B := B) B2
          ∧ ∃ (t : List G10) (tl : List (Fin (altCount m B))),
              ι ((e c'.head).c2) :: ι ((e c'.head).c3)
                  :: (encList4 e (c'.right ++ List.replicate j M.toTM.blank)).map ι
                = pack (m := m) (B := B) t
                    ++ wmR (m := m) (B := B) B2 :: tl) := by
  have hright : (InterpBMachineStep.stepPhaseOut M.toTM e c' i j).right
      = (e c'.head).c1 :: (e c'.head).c2 :: (e c'.head).c3
          :: (encList4 e c'.right ++ encList4 e (List.replicate j M.toTM.blank)) :=
    InterpBRouteStepWrite.bz_padCfg_right M.toTM e c' i j
  rw [route_iff_band_generic (Qs := Fin k) (Γs := Fin m) hc B2 _ ι]
  constructor
  · rintro ⟨t, tl, h⟩
    rw [hright, ← InterpBRouteStepWrite.encList4_append] at h
    simp only [List.map_cons] at h
    injection h with h1 h2
    exact ⟨h1, t, tl, h2⟩
  · rintro ⟨h1, t, tl, h2⟩
    refine ⟨t, tl, ?_⟩
    rw [hright, ← InterpBRouteStepWrite.encList4_append]
    simp only [List.map_cons]
    rw [h1, h2, List.cons_append]

/-- **带形的直接推论**：`wmL` 必在 `ι` 的像里（4′ 头块的 `c1` 格映到它）。 -/
theorem wmL_mem_image_of_band
    (B2 : 2 ≤ B) (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (ι : Option Bool → Fin (altCount m B))
    (c' : Cfg (Fin k) (Fin m)) (i j : ℕ)
    (hband : ι ((e c'.head).c1) = wmL (m := m) (B := B) B2
      ∧ ∃ (t : List G10) (tl : List (Fin (altCount m B))),
          ι ((e c'.head).c2) :: ι ((e c'.head).c3)
              :: (encList4 e (c'.right ++ List.replicate j M.toTM.blank)).map ι
            = pack (m := m) (B := B) t
                ++ wmR (m := m) (B := B) B2 :: tl) :
    ∃ x : Option Bool, ι x = wmL (m := m) (B := B) B2 :=
  ⟨(e c'.head).c1, hband.1⟩

/-! ## §4 交付：无假设版 5′→6′ 路由

两件事：
1. 自由 `qc` 量化 **WLOG 可钉成** `⟨3,·⟩`（由 §2，双向）；
2. 一旦 `hband`（= 右带带形，§3 已证与路由**等价**）给出，路由**无条件**成立。 -/

/-- **自由 `qc` ⇔ 钉死 `qc = ⟨3,·⟩`**：L208 的全称量化不损失任何东西。 -/
theorem routeStepWrite_true
    (hc : 4 ≤ ctrl) (B2 : 2 ≤ B)
    (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (ι : Option Bool → Fin (altCount m B))
    (c' : Cfg (Fin k) (Fin m)) (i j : ℕ) :
    (∃ (qc : Fin ctrl) (t : List G10) (L₀ : List (Fin (altCount m B)))
        (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
        InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            (Fin k) (Fin m) ι qc
            (InterpBMachineStep.stepPhaseOut M.toTM e c' i j)
          = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B)
              hc B2 t L₀ a tl)
      ↔ (∃ (t : List G10) (L₀ : List (Fin (altCount m B)))
          (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
          InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
              (Fin k) (Fin m) ι ⟨3, by omega⟩
              (InterpBMachineStep.stepPhaseOut M.toTM e c' i j)
            = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B)
                hc B2 t L₀ a tl) := by
  constructor
  · rintro ⟨qc, t, L₀, a, tl, heq⟩
    have hp : qc = ⟨3, by omega⟩ :=
      route_state_pinned hc B2 M e ι c' i j qc ⟨t, L₀, a, tl, heq⟩
    exact ⟨t, L₀, a, tl, by rw [← hp]; exact heq⟩
  · rintro ⟨t, L₀, a, tl, heq⟩
    exact ⟨⟨3, by omega⟩, t, L₀, a, tl, heq⟩

/-- **无假设版路由**：给定带形（§3 证明它与路由等价），落点**无条件**存在且状态为 `q3`。 -/
theorem routeStepWrite_no_assumption
    (hc : 4 ≤ ctrl) (B2 : 2 ≤ B)
    (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (ι : Option Bool → Fin (altCount m B))
    (c' : Cfg (Fin k) (Fin m)) (i j : ℕ)
    (hband : ι ((e c'.head).c1) = wmL (m := m) (B := B) B2
      ∧ ∃ (t : List G10) (tl : List (Fin (altCount m B))),
          ι ((e c'.head).c2) :: ι ((e c'.head).c3)
              :: (encList4 e (c'.right ++ List.replicate j M.toTM.blank)).map ι
            = pack (m := m) (B := B) t
                ++ wmR (m := m) (B := B) B2 :: tl) :
    ∃ (t : List G10) (L₀ : List (Fin (altCount m B)))
      (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
      InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
          (Fin k) (Fin m) ι ⟨3, by omega⟩
          (InterpBMachineStep.stepPhaseOut M.toTM e c' i j)
        = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B)
            hc B2 t L₀ a tl :=
  routeStepWrite_true hc B2 M e ι c' i j |>.mp
    ((route_iff_band_block hc B2 M e ι c' i j).mpr hband)

/-! ## §5 证否：规范嵌入 `iota` 永远给不出带形 ⇒ 5′→6′ 必须专门设计

`TranscribeSpec`（L206，`InterpBTranscribe.lean`）用一个**显式单射**
`iota : none ↦ 0, some false ↦ 1, some true ↦ 2` 作为 `ι` 的见证。
但 6′ 入口的右带要求 `ι` 把某格映到 `wmL = markEmbed ⟨0⟩ = m+2`。
`m ≥ 1 ⇒ m + 2 ≥ 3 > 2 ≥ iota _` ⇒ **`iota x ≠ wmL` 对一切 `x`**。

所以 L206 的 `iota` **不可能**满足 `hband`；带形条件是一条真正的、可能失败的约束
（不是「补个证明就行」的形式尾巴）。这正是为什么「`ι` 必须把标记纳入像、且物理夹住 `pack t`」
得是一条**编码器设计义务**。 -/

/-- 规范嵌入的下标上界：`iota` 的值域 ⊆ `{0,1,2}`。 -/
theorem iota_val_le_two (h : 1 ≤ m + B) (x : Option Bool) :
    (InterpBTranscribe.iota (m := m) (B := B) h x).val ≤ 2 := by
  cases x with
  | none => exact Nat.zero_le 2
  | some b =>
      cases b with
      | false => exact Nat.le_succ 1
      | true => exact Nat.le_refl 2

/-- `wmL` 的下标恰是 `m + 2`。 -/
theorem wmL_val (B2 : 2 ≤ B) :
    (wmL (m := m) (B := B) B2).val = m + 2 := rfl

/-- 规范嵌入的值域是 `{0,1,2}`，而 `wmL` 的下标是 `m+2`（`m ≥ 1` ⇒ ≥ 3）。 -/
theorem iota_ne_wmL (hm : 1 ≤ m) (h : 1 ≤ m + B) (x : Option Bool) (B2 : 2 ≤ B) :
    InterpBTranscribe.iota (m := m) (B := B) h x
      ≠ wmL (m := m) (B := B) B2 := by
  intro hh
  have hv : (InterpBTranscribe.iota (m := m) (B := B) h x).val
      = (wmL (m := m) (B := B) B2).val := congrArg Fin.val hh
  rw [wmL_val] at hv
  have := iota_val_le_two h x
  omega

/-- **带形对规范嵌入恒假**（任意编码器 `e`、任意配置、任意补白）。 -/
theorem band_fails_iota (hm : 1 ≤ m) (h : 1 ≤ m + B) (B2 : 2 ≤ B)
    (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (c' : Cfg (Fin k) (Fin m)) (i j : ℕ) :
    ¬ (InterpBTranscribe.iota (m := m) (B := B) h ((e c'.head).c1)
          = wmL (m := m) (B := B) B2
        ∧ ∃ (t : List G10) (tl : List (Fin (altCount m B))),
            InterpBTranscribe.iota (m := m) (B := B) h ((e c'.head).c2)
                :: InterpBTranscribe.iota (m := m) (B := B) h ((e c'.head).c3)
                :: (encList4 e (c'.right ++ List.replicate j M.toTM.blank)).map
                    (InterpBTranscribe.iota (m := m) (B := B) h)
              = pack (m := m) (B := B) t
                  ++ wmR (m := m) (B := B) B2 :: tl) :=
  fun hband => iota_ne_wmL hm h _ B2 hband.1

/-- **`iota` 下 5′→6′ 路由不存在**（对任意输入配置/编码器/补白）。 -/
theorem no_route_iota
    (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (hB : 1 ≤ m + B)
    (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (c' : Cfg (Fin k) (Fin m)) (i j : ℕ) :
    ¬ (∃ (qc : Fin ctrl) (t : List G10) (L₀ : List (Fin (altCount m B)))
        (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
        InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            (Fin k) (Fin m) (InterpBTranscribe.iota (m := m) (B := B) hB) qc
            (InterpBMachineStep.stepPhaseOut M.toTM e c' i j)
          = writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B)
              hc B2 t L₀ a tl) := by
  have hm : 1 ≤ m := by
    have := M.toTM.blank.isLt
    omega
  intro hroute
  exact band_fails_iota hm hB B2 M e c' i j
    ((route_iff_band_block hc B2 M e _ c' i j).mp hroute)

/-! ## §6 非空性：带形条件**可满足**（与 §5 的不可满足性对照）

§5 说规范嵌入 `iota` 不行；但 `hband` 本身**不是**自相矛盾的条件——只要 `ι` 把
`wmL`/`wmR` 纳入像（`iota` 恰恰没有），带形就能真地拼出来。下面给一个
`m = 1, B = 2` 的具体实例（`ι`：`none ↦ wmL = 3`、`some false ↦ wmR = 4`、`some true ↦ 1`）。
⇒ 缺口是**设计义务**（换嵌入 + 让编码器把标记摆在 `pack t` 两侧），不是不可能性。 -/

/-- 具体可用的嵌入：把两个标记都放进像（`none ↦ 3 = wmL`、`some false ↦ 4 = wmR`）。 -/
def ιlive : Option Bool → Fin (altCount 1 2)
  | none => ⟨3, by decide⟩
  | some false => ⟨4, by decide⟩
  | some true => ⟨1, by decide⟩

/-- **`hband` 可满足**：存在嵌入与带子使右带切分等式成立（`t = []`，`tl = [ι (some true)]`）。 -/
theorem band_satisfiable :
    ιlive none = wmL (m := 1) (B := 2) (by norm_num)
      ∧ ∃ (t : List G10) (tl : List (Fin (altCount 1 2))),
          ιlive (some false) :: ιlive (some true) :: []
            = pack (m := 1) (B := 2) t
                ++ wmR (m := 1) (B := 2) (by norm_num) :: tl :=
  ⟨rfl, [], [ιlive (some true)], rfl⟩

end InterpBEncInvariant
end PvsNP

#print axioms PvsNP.InterpBEncInvariant.landing_of_right_eq
#print axioms PvsNP.InterpBEncInvariant.route_iff_band_generic
#print axioms PvsNP.InterpBEncInvariant.route_state_pinned
#print axioms PvsNP.InterpBEncInvariant.route_iff_band_block
#print axioms PvsNP.InterpBEncInvariant.wmL_mem_image_of_band
#print axioms PvsNP.InterpBEncInvariant.routeStepWrite_true
#print axioms PvsNP.InterpBEncInvariant.routeStepWrite_no_assumption
#print axioms PvsNP.InterpBEncInvariant.iota_ne_wmL
#print axioms PvsNP.InterpBEncInvariant.band_fails_iota
#print axioms PvsNP.InterpBEncInvariant.no_route_iota
#print axioms PvsNP.InterpBEncInvariant.band_satisfiable
#print axioms PvsNP.InterpBEncInvariant.iota_val_le_two
