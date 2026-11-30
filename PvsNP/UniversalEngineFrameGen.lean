/-
# L124 · 引擎帧 `EngineFrameGen`：左帧任意 `Sym6`、右尾首格 `g ↦ f6 (dec6 g)`

新文件，不改任何已存在 `.lean`。**零 sorry / 零假定理**。

## 分解（本文件按相交付，每相单独 gate）

| 相 | 内容 | 作用 |
|---|---|---|
| §1 | `deltaEngine_run_any`：投影引擎跑 `7w+3` 步，**右哨兵格 `b` 任意**（不限于 `none`） | 装配要 `b = dec6 g`（`g` 可以是裸锚、也可以是像） |
| §2 | `mapTM_step_frameS` / `mapTM_run_frameS`：**守卫版帧引理**（把 L117 的「左长 `>` 帧长」换成「在窗口左边界上时不左移」） | 这是 L120 §2 说的「帧引理归纳真正吃的条件」，L120 只把条件写成 `Prop` 没用上 |
| §3 | `engineFrameGen_of_guard`：守卫 ⇒ `EngineFrameGen`（右尾首格那一格由**末两步显式走**：`wr (3w-1) → wr 3w → halt`，末步 `stay` 写 `f6 (dec6 g)`） | 本卡主交付 |
| §4 | 守卫本身：`EngineGuard` 的精确形 + 已证的相（`back` 相位置 = 计数器、`δ` 方向判据） | 剩余义务诚实记账 |

**关键结构点**（与 L122 的判词一致）：帧引理的窗口必须整条是 `f6` 像，而 `EngineFrameGen` 的
右尾首格 `g` 可以是裸锚 ⇒ **窗口不能含 `g`**。所以 §3 的分解是：
帧引理跑 `7w+1` 步（此时头在窗口第 `3w-1` 格，仍是像；`g :: rest` 整个当**右帧**），
然后**再走两步**：`(wr q a (3w-1))` 右移（写像，头落到 `g`），`(wr q a (3w))` `stay`（写 `f6 (dec6 g)`、停机）。
-/
import PvsNP.UniversalStep6RouteA
import PvsNP.UniversalEngineConfined
import PvsNP.UniversalDelta

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivEngineFrameGen

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivEngineFrame
open PvsNP.UnivEngineConfined
open PvsNP.UnivStep6
open PvsNP.UnivStep6RouteA

/-! ## §1 `wr` 相与整跑的**任意哨兵**版（投影层）

`UniversalDelta.wr_run` / `deltaEngine_run` 都把右哨兵格写死成 `none`。装配需要 `b = dec6 g`，
所以这里原样重抄一遍，只把 `none` 换成变量 `b`（其余一字不改；`step_wr_done` 本就对任意符号通用）。 -/

/-- **`wr` 写回（哨兵任意）**：`cells` = 待覆写的格（位置 `j..3w-1`），其后 `b :: post`。 -/
theorem wr_run_any {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (he' : EntFits w (entryOf U q a)) (cells : List (Option Bool)) :
    ∀ (j : ℕ) (l : List (Option Bool)) (post : List (Option Bool)) (b : Option Bool)
      (hd : Option Bool) (rest : List (Option Bool)),
    j + cells.length = 3 * w → hd :: rest = cells ++ b :: post →
    (deltaEngineTM U w).run (cells.length + 1) ⟨DSt.wr q a j, l, hd, rest⟩
      = ⟨DSt.haltAccept, ((bitsList w (entryOf U q a)).drop j).reverse ++ l, b, post⟩ := by
  have hlen3 : (bitsList w (entryOf U q a)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he']
  induction cells with
  | nil =>
    intro j l post b hd rest hj hshape
    simp only [List.length_nil, List.nil_append] at hj hshape
    injection hshape with hhd hrest
    rw [hrest, hhd]
    have hj3 : j = 3 * w := by omega
    subst hj3
    simp only [List.length_nil]
    rw [show (deltaEngineTM U w).run (0 + 1) ⟨DSt.wr q a (3 * w), l, b, post⟩
          = (deltaEngineTM U w).step ⟨DSt.wr q a (3 * w), l, b, post⟩ from rfl]
    rw [step_wr_done U q a l b post]
    rw [List.drop_eq_nil_of_le (by rw [hlen3])]
    simp
  | cons c0 cells' ih =>
    intro j l post b hd rest hj hshape
    rw [List.length_cons] at hj
    have hj' : j + 1 + cells'.length = 3 * w := by omega
    have hshape' : hd :: rest = c0 :: (cells' ++ b :: post) := hshape
    injection hshape' with hhd hrest
    rw [hrest, hhd]
    have hjw : j ≠ 3 * w := by omega
    rw [show ((c0 :: cells').length + 1 : ℕ) = 1 + (cells'.length + 1) from by
      simp only [List.length_cons]; ring]
    rw [TM.run_add]
    rw [show (deltaEngineTM U w).run 1 ⟨DSt.wr q a j, l, c0, cells' ++ b :: post⟩
          = (deltaEngineTM U w).step ⟨DSt.wr q a j, l, c0, cells' ++ b :: post⟩ from rfl]
    rw [step_wr_go U q a hjw l c0 (cells' ++ b :: post)]
    have hshape2 : ((cells' ++ b :: post).headD none) :: ((cells' ++ b :: post).tailD [])
        = cells' ++ b :: post := by cases cells' <;> simp
    rw [ih (j + 1) (some (bitAt U w q a j) :: l) post b _ _ hj' hshape2]
    have hlt : j < (bitsList w (entryOf U q a)).length := by rw [hlen3]; omega
    have hdrop : (bitsList w (entryOf U q a)).drop j
        = some (bitAt U w q a j) :: (bitsList w (entryOf U q a)).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hlt,
        bitsList_getElem U q a (j := j) (by rw [padEnt_length w _ he']; omega)]
    rw [hdrop, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **δ 引擎主定理（哨兵任意）**：读 `padEnt w ⟨q,a,d₀⟩`、右哨兵格 `b`，
`7w+3` 步后逐字改写为 `padEnt w (U.δ q a)`，**哨兵格原样留在头上**（`stay` 写回）。 -/
theorem deltaEngine_run_any {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (pre post : List (Option Bool)) (b : Option Bool) :
    (deltaEngineTM U w).run (7 * w + 3)
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ b :: post⟩
      = ⟨DSt.haltAccept, (bitsList w (entryOf U q a)).reverse ++ pre, b, post⟩ := by
  rw [bitsList_tail_decomp]
  simp only [List.append_assoc]
  -- 相 1：field1（`w` 步）
  rw [show (deltaEngineTM U w).run (7 * w + 3) ⟨DSt.go1 0, pre, some true,
          ((padU w (q:ℕ)).map some).tail ++ ((padU w (a:ℕ)).map some ++ ((padU w d0).map some ++ b :: post))⟩
        = (deltaEngineTM U w).run (w + (w + (1 + (2*w + (1 + (3*w+1)))))) ⟨DSt.go1 0, pre, some true,
          ((padU w (q:ℕ)).map some).tail ++ ((padU w (a:ℕ)).map some ++ ((padU w d0).map some ++ b :: post))⟩ from
      congrArg (fun n => (deltaEngineTM U w).run n ⟨DSt.go1 0, pre, some true,
          ((padU w (q:ℕ)).map some).tail ++ ((padU w (a:ℕ)).map some ++ ((padU w d0).map some ++ b :: post))⟩) (by omega)]
  rw [TM.run_add]
  rw [field1_run U q hq pre (((padU w (a:ℕ)).map some) ++ ((padU w d0).map some ++ b :: post))]
  rw [headD_append_map_padU, tailD_append_map_padU]
  -- 相 2：field2（`w` 步）
  rw [TM.run_add]
  rw [field2_run U q a ha (((padU w (q:ℕ)).map some).reverse ++ pre)
        (((padU w d0).map some) ++ b :: post)]
  rw [headD_append_map_padU, tailD_append_map_padU]
  -- 相 3：skip2_true（1 步）
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ b :: post⟩
      = (deltaEngineTM U w).step
        ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ b :: post⟩ from rfl]
  rw [step_skip2_true U q a _ _]
  -- 相 4：back（`2w` 步）
  rw [TM.run_add]
  rw [show 2 * w = List.length (((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse) from by
        rw [List.length_append, List.length_reverse, List.length_reverse,
          length_map_padU w (a:ℕ) (by omega), length_map_padU w (q:ℕ) (by omega)]
        ring]
  rw [← List.append_assoc]
  rw [back_run_gen U q a (((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse) pre (some true)
        (((padU w d0).map some).tail ++ b :: post)
        (by intro h; have hh := congrArg List.length h
            rw [List.length_append, List.length_reverse, List.length_reverse,
              length_map_padU w (a:ℕ) (by omega), length_map_padU w (q:ℕ) (by omega)] at hh
            simp at hh; omega)]
  -- 相 5：back_zero（1 步，`stay`）
  have hLrev : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse)
      = ((padU w (q:ℕ)).map some) ++ ((padU w (a:ℕ)).map some) := by
    rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse]
  have hhead : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse).headD none = some true := by
    rw [hLrev]; exact headD_append_map_padU ((padU w (a:ℕ)).map some) w (q:ℕ)
  rw [show ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse).headD none = some true from hhead]
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.back q a 0, pre, some true,
          ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
            ++ some true :: (((padU w d0).map some).tail ++ b :: post)⟩
      = (deltaEngineTM U w).step
        ⟨DSt.back q a 0, pre, some true,
          ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
            ++ some true :: (((padU w d0).map some).tail ++ b :: post)⟩ from rfl]
  rw [step_back_zero U q a pre (some true) _]
  -- 相 6：wr（`3w+1` 步）
  have hlen : (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he]
  rw [show 3 * w + 1 = (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).length + 1 from by rw [hlen]]
  have hrest : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
        ++ some true :: (((padU w d0).map some).tail ++ b :: post)
      = ((padU w (q:ℕ)).map some).tail ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ b :: post)) := by
    rw [dropLast_reverse_tail, hLrev, tail_append_map_padU]
    have hd0 : some true :: (((padU w d0).map some).tail ++ b :: post)
        = ((padU w d0).map some) ++ b :: post := by
      rw [← List.cons_append, ← padU_map_cons]
    rw [hd0]
    simp only [List.append_assoc]
  have hshape : some true ::
        (((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
          ++ some true :: (((padU w d0).map some).tail ++ b :: post))
      = (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) ++ b :: post := by
    rw [hrest]
    have hq0 : some true :: (((padU w (q:ℕ)).map some).tail ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ b :: post)))
        = ((padU w (q:ℕ)).map some) ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ b :: post)) := by
      rw [← List.cons_append, ← padU_map_cons]
    rw [hq0, bitsList_eq]
    simp only [List.append_assoc]
  rw [wr_run_any U q a he' (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) 0 pre post b (some true) _ (by rw [hlen]; ring) hshape]
  simp only [List.drop_zero]

/-! ## §2 守卫版帧引理（`mapTM` 单步 / `n` 步）

L117 的 `mapTM_step_frame` 侧条件是 `X = [] → Lp = []`：这在起点 `X = []`、`Lp ≠ []` 时**直接假**
（L120 §1 的反例）。真正需要的不是「窗口非空」，而是「**在窗口左边界上时这一步不左移**」——
因为帧 `Lp` 只在「左移且窗口空」时才会被弹出去改写。本节的守卫就是这条方向条件（内容无关：
引擎里只有 `back (r ≠ 0)` 会左移）。 -/

/-- **一步（守卫版）**：只要「`X = []` 时本步不左移」「`Y = []` 时本步不右移」，帧两侧同步一步、帧一字不动。 -/
theorem mapTM_step_frameS {Q Γ Γ' : Type} [DecidableEq Q]
    (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) (hg : ∀ x, g (f x) = x)
    (s : Q) (X Y : List Γ) (a : Γ) (Lp Rp : List Γ')
    (hh : ¬ M.halted ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩)
    (hgl : X = [] → (M.δ s a).2.2 ≠ Dir.left)
    (hgr : Y = [] → (M.δ s a).2.2 ≠ Dir.right) :
    ∃ (X₁ Y₁ : List Γ),
      (PvsNP.UnivFinS6.mapTM f g M).step ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩
        = ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state, X₁.map f ++ Lp,
           f (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head, Y₁.map f ++ Rp⟩
      ∧ (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).left = X₁ ++ Lp.map g
      ∧ (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).right = Y₁ ++ Rp.map g := by
  have hh' : ¬ (PvsNP.UnivFinS6.mapTM f g M).halted
      ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩ := hh
  cases hδ : M.δ s a with
  | mk s' p =>
    obtain ⟨a₀, d⟩ := p
    have hδ' : (PvsNP.UnivFinS6.mapTM f g M).δ s (f a) = (s', f a₀, d) := by
      show (let r := M.δ s (g (f a)); (r.1, f r.2.1, r.2.2)) = (s', f a₀, d)
      rw [hg a, hδ]
    simp only [TM.step, if_neg hh, if_neg hh', hδ, hδ']
    cases d with
    | stay => exact ⟨X, Y, by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM]⟩
    | left =>
      cases X with
      | nil => exact absurd (by rw [hδ]) (hgl rfl)
      | cons x X' =>
        exact ⟨X', a₀ :: Y, by simp [TM.move, PvsNP.UnivFinS6.mapTM],
          by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM]⟩
    | right =>
      cases Y with
      | nil => exact absurd (by rw [hδ]) (hgr rfl)
      | cons y Y' =>
        exact ⟨a₀ :: X, Y', by simp [TM.move, PvsNP.UnivFinS6.mapTM],
          by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM]⟩

/-- **★ 守卫版帧引理（`n` 步）**：若投影机上「在左/右边界上时不朝边界外走」，
则 `Sym6` 侧第 `n` 步配置 = 投影配置换 `f`，且**两侧帧 `Lp`/`Rp` 一字不动**。 -/
theorem mapTM_run_frameS {Q Γ Γ' : Type} [DecidableEq Q]
    (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) (hg : ∀ x, g (f x) = x)
    (Lp Rp : List Γ') :
    ∀ (n : ℕ) (s : Q) (X Y : List Γ) (a : Γ),
      (∀ i, i ≤ n → (M.run i ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).left.length = Lp.length →
        (M.δ (M.run i ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state
             (M.run i ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head).2.2 ≠ Dir.left) →
      (∀ i, i ≤ n → (M.run i ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).right.length = Rp.length →
        (M.δ (M.run i ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state
             (M.run i ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head).2.2 ≠ Dir.right) →
      ∃ (X' Y' : List Γ),
        (PvsNP.UnivFinS6.mapTM f g M).run n ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩
          = ⟨(M.run n ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state, X'.map f ++ Lp,
             f (M.run n ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head, Y'.map f ++ Rp⟩
        ∧ (M.run n ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).left = X' ++ Lp.map g
        ∧ (M.run n ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).right = Y' ++ Rp.map g := by
  intro n
  induction n with
  | zero =>
    intro s X Y a hgl hgr
    exact ⟨X, Y, rfl, rfl, rfl⟩
  | succ n ih =>
    intro s X Y a hgl hgr
    have hgl0 : X = [] → (M.δ s a).2.2 ≠ Dir.left := by
      intro hX
      refine hgl 0 (Nat.zero_le _) ?_
      rw [hX]
      show (List.map g Lp).length = Lp.length
      rw [List.length_map]
    have hgr0 : Y = [] → (M.δ s a).2.2 ≠ Dir.right := by
      intro hY
      refine hgr 0 (Nat.zero_le _) ?_
      rw [hY]
      show (List.map g Rp).length = Rp.length
      rw [List.length_map]
    by_cases hh : M.halted ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩
    · -- 已停机：两侧都不动
      have hc' : (PvsNP.UnivFinS6.mapTM f g M).halted
          ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩ := hh
      refine ⟨X, Y, ?_, ?_, ?_⟩
      · rw [(PvsNP.UnivFinS6.mapTM f g M).run_of_halted hc' (n + 1),
          M.run_of_halted hh (n + 1)]
      · rw [M.run_of_halted hh (n + 1)]
      · rw [M.run_of_halted hh (n + 1)]
    · -- 未停机：走一步（守卫版），再用归纳假设
      obtain ⟨X₁, Y₁, hA, hB, hC⟩ :=
        mapTM_step_frameS f g M hg s X Y a Lp Rp hh hgl0 hgr0
      have hcfg : (⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩ : Cfg Q Γ)
          = M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩ := by
        rw [← hB, ← hC]
      have hid : ∀ k, M.run (k + 1) ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩
          = M.run k (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩) := fun k => rfl
      have hgl' : ∀ i, i ≤ n →
          (M.run i ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩).left.length = Lp.length →
          (M.δ (M.run i ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩).state
             (M.run i ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩).head).2.2 ≠ Dir.left := by
        intro i hi
        have h1 := hgl (i + 1) (by omega)
        rw [hid i, ← hcfg] at h1
        exact h1
      have hgr' : ∀ i, i ≤ n →
          (M.run i ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩).right.length = Rp.length →
          (M.δ (M.run i ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩).state
             (M.run i ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩).head).2.2 ≠ Dir.right := by
        intro i hi
        have h1 := hgr (i + 1) (by omega)
        rw [hid i, ← hcfg] at h1
        exact h1
      obtain ⟨X₂, Y₂, h2a, h2b, h2c⟩ :=
        ih (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state X₁ Y₁
          (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head hgl' hgr'
      have hgoal : M.run (n + 1) ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩
          = M.run n ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state, X₁ ++ Lp.map g,
              (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head, Y₁ ++ Rp.map g⟩ :=
        congrArg (fun c => M.run n c) hcfg.symm
      refine ⟨X₂, Y₂, ?_, ?_, ?_⟩
      · show (PvsNP.UnivFinS6.mapTM f g M).run n
            ((PvsNP.UnivFinS6.mapTM f g M).step ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩) = _
        rw [hA, h2a, ← hgoal]
      · rw [hgoal]
        exact h2b
      · rw [hgoal]
        exact h2c

/-! ## §3 守卫 ⇒ `EngineFrameGen`（本卡主交付） -/

/-! ### §3.0 列表簿记 -/

/-- `f (末元) :: (dropLast).reverse.map f = (map f).reverse`。 -/
theorem cons_dropLast_reverse_map {α β : Type} (f : α → β) (l : List α) (h : l ≠ []) :
    f (l.getLast h) :: (l.dropLast.reverse).map f = (l.map f).reverse := by
  conv_rhs => rw [← List.map_reverse]
  conv_rhs => rw [← List.dropLast_append_getLast h]
  simp only [List.reverse_append, List.reverse_singleton, List.map_append, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append]

/-! ### §3.1 `wr` 相中途（哨兵任意）：`m` 步后的配置 -/

theorem wr_run_any_mid {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (he' : EntFits w (entryOf U q a)) :
    ∀ (m j : ℕ) (cells : List (Option Bool)) (l post : List (Option Bool)) (b hd : Option Bool)
      (rest : List (Option Bool)),
      j + cells.length = 3 * w → hd :: rest = cells ++ b :: post → m ≤ cells.length →
      (deltaEngineTM U w).run m ⟨DSt.wr q a j, l, hd, rest⟩
        = ⟨DSt.wr q a (j + m), (((bitsList w (entryOf U q a)).drop j).take m).reverse ++ l,
           (cells.drop m ++ b :: post).headD b, (cells.drop m ++ b :: post).tail⟩ := by
  intro m
  induction m with
  | zero =>
    intro j cells l post b hd rest hj hshape _
    rw [TM.run]
    simp only [List.take_zero, List.reverse_nil, List.nil_append, List.drop_zero, Nat.add_zero]
    rw [← hshape]
    simp
  | succ m ih =>
    intro j cells l post b hd rest hj hshape hm
    have hm' : m < cells.length := by omega
    have hcell : cells ≠ [] := by intro hh; rw [hh] at hm'; simp at hm'
    have hrest : rest = cells.tail ++ b :: post := by
      have h2 := hshape
      rw [← List.cons_head_tail hcell] at h2
      injection h2 with _ hh
    have hjw : j ≠ 3 * w := by omega
    have hdrop : cells.tail.drop m = cells.drop (m + 1) := by
      match cells with
      | [] => simp
      | _ :: _ => rfl
    rw [show (deltaEngineTM U w).run (m + 1) ⟨DSt.wr q a j, l, hd, rest⟩
          = (deltaEngineTM U w).run m
              ((deltaEngineTM U w).step ⟨DSt.wr q a j, l, hd, rest⟩) from rfl,
      step_wr_go U q a hjw l hd rest]
    rw [ih (j + 1) cells.tail (some (bitAt U w q a j) :: l) post b
          (rest.headD none) (rest.tailD [])
          (by rw [← List.cons_head_tail hcell, List.length_cons] at hj; omega)
          (by rw [hrest]; cases cells.tail <;> simp)
          (by rw [List.length_tail]; omega)]
    have hlen3 : (bitsList w (entryOf U q a)).length = 3 * w := by
      rw [bitsList, List.length_map, padEnt_length w _ he']
    have hX : (bitsList w (entryOf U q a)).drop j
        = some (bitAt U w q a j) :: (bitsList w (entryOf U q a)).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (h := by rw [hlen3]; omega),
        bitsList_getElem U q a (j := j) (by rw [padEnt_length w _ he']; omega)]
    have hleft : ((bitsList w (entryOf U q a)).drop j).take (m + 1)
        = some (bitAt U w q a j) :: ((bitsList w (entryOf U q a)).drop (j + 1)).take m := by
      rw [hX, List.take_succ_cons]
    have hst : j + 1 + m = j + (m + 1) := by omega
    rw [hleft, List.reverse_cons, List.append_assoc, List.singleton_append, hst, hdrop]

/-! ### §3.2 引擎在 `7w+1` 步（进入 `wr` 相、写到第 `3w-1` 格前）的投影配置 -/

theorem deltaEngine_run_any_pen {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (pre post : List (Option Bool)) (b : Option Bool) :
    (deltaEngineTM U w).run (7 * w + 1)
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ b :: post⟩
      = ⟨DSt.wr q a (3 * w - 1),
          ((bitsList w (entryOf U q a)).dropLast).reverse ++ pre,
          ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 1)).headD b,
          b :: post⟩ := by
  rw [bitsList_tail_decomp]
  simp only [List.append_assoc]
  rw [show 7 * w + 1 = w + (w + (1 + (2*w + (1 + (3*w - 1))))) from by omega]
  rw [TM.run_add]
  rw [field1_run U q hq pre (((padU w (a:ℕ)).map some) ++ ((padU w d0).map some ++ b :: post)),
    headD_append_map_padU, tailD_append_map_padU]
  rw [TM.run_add]
  rw [field2_run U q a ha (((padU w (q:ℕ)).map some).reverse ++ pre)
        (((padU w d0).map some) ++ b :: post), headD_append_map_padU, tailD_append_map_padU]
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ b :: post⟩
      = (deltaEngineTM U w).step ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ b :: post⟩ from rfl]
  rw [step_skip2_true U q a _ _]
  rw [TM.run_add]
  rw [show 2 * w = List.length (((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse) from by
        rw [List.length_append, List.length_reverse, List.length_reverse,
          length_map_padU w (a:ℕ) (by omega), length_map_padU w (q:ℕ) (by omega)]
        ring]
  rw [← List.append_assoc]
  rw [back_run_gen U q a (((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse) pre (some true)
        (((padU w d0).map some).tail ++ b :: post)
        (by intro h; have hh := congrArg List.length h
            rw [List.length_append, List.length_reverse, List.length_reverse,
              length_map_padU w (a:ℕ) (by omega), length_map_padU w (q:ℕ) (by omega)] at hh
            simp at hh; omega)]
  have hLrev : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse)
      = ((padU w (q:ℕ)).map some) ++ ((padU w (a:ℕ)).map some) := by
    rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse]
  have hhead : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse).headD none = some true := by
    rw [hLrev]; exact headD_append_map_padU ((padU w (a:ℕ)).map some) w (q:ℕ)
  rw [show ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse).headD none = some true from hhead]
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.back q a 0, pre, some true,
          ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
            ++ some true :: (((padU w d0).map some).tail ++ b :: post)⟩
      = (deltaEngineTM U w).step
        ⟨DSt.back q a 0, pre, some true,
          ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
            ++ some true :: (((padU w d0).map some).tail ++ b :: post)⟩ from rfl]
  rw [step_back_zero U q a pre (some true) _]
  -- 相位 6 的前 `3w-1` 步（哨兵任意）
  have hlen : (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he]
  have hrest : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
        ++ some true :: (((padU w d0).map some).tail ++ b :: post)
      = ((padU w (q:ℕ)).map some).tail ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ b :: post)) := by
    rw [dropLast_reverse_tail, hLrev, tail_append_map_padU]
    have hd0 : some true :: (((padU w d0).map some).tail ++ b :: post)
        = ((padU w d0).map some) ++ b :: post := by
      rw [← List.cons_append, ← padU_map_cons]
    rw [hd0]
    simp only [List.append_assoc]
  have hshape : some true ::
        (((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
          ++ some true :: (((padU w d0).map some).tail ++ b :: post))
      = (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) ++ b :: post := by
    rw [hrest]
    have hq0 : some true :: (((padU w (q:ℕ)).map some).tail ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ b :: post)))
        = ((padU w (q:ℕ)).map some) ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ b :: post)) := by
      rw [← List.cons_append, ← padU_map_cons]
    rw [hq0, bitsList_eq]
    simp only [List.append_assoc]
  rw [wr_run_any_mid U q a he' (3 * w - 1) 0 (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) pre post b
        (some true)
        (((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
          ++ some true :: (((padU w d0).map some).tail ++ b :: post))
        (by rw [hlen]; omega) hshape (by rw [hlen]; omega)]
  have hlen' : (bitsList w (entryOf U q a)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he']
  have htail0 : ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 1)).tail = [] := by
    rw [List.tail_drop, show 3 * w - 1 + 1 = 3 * w from by omega,
      List.drop_eq_nil_of_le (by rw [hlen])]
  have hne : (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 1) ≠ [] := by
    intro hh
    have h0 : ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 1)).length = 0 := by
      rw [hh]; rfl
    rw [List.length_drop, hlen] at h0
    omega
  rw [List.tail_append_of_ne_nil hne, htail0, List.nil_append, List.drop_zero,
    show 3 * w - 1 = (bitsList w (entryOf U q a)).length - 1 from by rw [hlen'],
    ← List.dropLast_eq_take]
  simp

/-! ## §5 `EngineFrameGen` 总陈述的**判决**（L132）

L124 把目标形固定成 `EngineFrameGen`（`UniversalStep6RouteA:140`）。**它字面上缺 `EntFits` 假设**：
`d0 : ℕ` 完全任意，但 `bitsList w ⟨q,a,d0⟩` 的长度只有在 `EntFits w ⟨q,a,d0⟩`（即 `d0 + 1 < w`）时
才等于 `3w`。`d0 ≥ w` 时第三段 `padU w d0` 长 `d0 + 1 > w`，整条入口长 `2w + d0 + 1 ≠ 3w`，
而引擎固定只走 `7w+3` 步 ⇒ 落点不可能逐字等于「整条 `padEnt w (entryOf U q a)` 反向 ++ `L`」。

### §5.0 机制引理（一般）

-/

/-- `padU` 在「装不下」时长度是 `n + 1`（定宽就失效了）。 -/
theorem padU_length_of_le {w n : ℕ} (h : w ≤ n) : (padU w n).length = n + 1 := by
  unfold padU
  rw [List.length_append, List.length_replicate, List.length_replicate,
    Nat.sub_eq_zero_of_le (by omega)]

/-! ### §5.1 机检反例：`EngineFrameGen` 是**假**的

取 `w = 3`、`d0 = 99`（第三段长 `100 > 3`），`U` 取 `δ ≡ (0,0,stay)` 的平凡机。
此时入口串长 `3 + 3 + 100 = 106 ≠ 9 = 3w`，引擎只走 `24` 步，落点与声称式不同。
用纯 `decide`（无 `native_decide`、无 `sorry`、axioms ⊆ `[propext, Classical.choice, Quot.sound]`）机检。
-/

/-- 反例里用的平凡 TM：`δ` 恒返回 `(0, 0, stay)`。 -/
def testU : TM (Fin 1) (Fin 3) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

/-- 入口串长度：`w = 3, d0 = 99` 时是 `106`（而不是 `3w = 9`）。 -/
theorem bitsList_99_len :
    (bitsList 3 (⟨(0 : ℕ), (0 : ℕ), (99 : ℕ)⟩ : Ent)).length = 106 := by decide

/-- 声称式的左边（`w = 3, d0 = 99`，左帧/尾皆空、裸哨兵 `0`）。 -/
def lhsCfg : Cfg (DSt 1) Sym6 :=
  (deltaEngine6 testU 3).run (7 * 3 + 3)
    ⟨DSt.go1 0, [], f6 (some true),
      (bitsList 3 (⟨(0 : ℕ), (0 : ℕ), (99 : ℕ)⟩ : Ent)).tail.map f6 ++ (0 : Sym6) :: []⟩

/-- 声称式的右边。 -/
def rhsCfg : Cfg (DSt 1) Sym6 :=
  ⟨DSt.haltAccept, ((bitsList 3 (entryOf testU 0 0)).map f6).reverse ++ [],
    f6 (dec6 (0 : Sym6)), []⟩

/-- 两边确实不等（机检）。 -/
theorem lhsCfg_ne_rhsCfg : lhsCfg ≠ rhsCfg := by decide

/-- **★ `EngineFrameGen` 字面上为假**：`w = 3, d0 = 99` 时结论式不成立。
⇒ `engineFrameGen_proof : EngineFrameGen k w U q a d0` **不存在**（不是「难证」，是命题假）。 -/
theorem engineFrameGen_false : ¬ EngineFrameGen 1 3 testU 0 0 99 := by
  intro h
  exact lhsCfg_ne_rhsCfg (h [] 0 [])

/-! ### §5.2 正确的「像窗口」版（无条件成立）

把 `L`、`g`、`rest` 都取成 `f6` 的像（`L0.map f6`、`f6 b`、`rest0.map f6`），
`EngineFrameGen` 的**结论完全成立**，且**不需要任何守卫/帧引理**——
直接由 `mapTM_run`（像窗口下轨迹逐字交换）+ 本文件 `deltaEngine_run_any`（哨兵任意 `b`）给出。
这就是 `EngineFrameGen` 唯一可无条件兑现的形态；剩下的「裸 `g` + 任意左帧」才是 §3 的守卫账（相 3b）。
-/

theorem engineFrameGen_image {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (L0 : List (Option Bool)) (b : Option Bool) (rest0 : List (Option Bool)) :
    (deltaEngine6 U w).run (7 * w + 3)
        ⟨DSt.go1 0, L0.map f6, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 b :: rest0.map f6⟩
      = ⟨DSt.haltAccept, ((bitsList w (entryOf U q a)).map f6).reverse ++ L0.map f6,
          f6 b, rest0.map f6⟩ := by
  have h := PvsNP.UnivFinS6.mapTM_run f6 dec6 (deltaEngineTM U w) dec6_f6 (7 * w + 3)
    ⟨DSt.go1 0, L0, some true,
      (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ b :: rest0⟩
  rw [deltaEngine_run_any U q a d0 he he' hq ha L0 rest0 b] at h
  simp only [cfgSym, List.map_append, List.map_cons] at h
  unfold deltaEngine6
  rw [← h]
  simp only [List.map_reverse]

end UnivEngineFrameGen
end PvsNP

#print axioms PvsNP.UnivEngineFrameGen.engineFrameGen_false
#print axioms PvsNP.UnivEngineFrameGen.engineFrameGen_image
#print axioms PvsNP.UnivEngineFrameGen.wr_run_any
#print axioms PvsNP.UnivEngineFrameGen.deltaEngine_run_any
#print axioms PvsNP.UnivEngineFrameGen.mapTM_step_frameS
#print axioms PvsNP.UnivEngineFrameGen.mapTM_run_frameS
#print axioms PvsNP.UnivEngineFrameGen.cons_dropLast_reverse_map
#print axioms PvsNP.UnivEngineFrameGen.wr_run_any_mid
#print axioms PvsNP.UnivEngineFrameGen.deltaEngine_run_any_pen
