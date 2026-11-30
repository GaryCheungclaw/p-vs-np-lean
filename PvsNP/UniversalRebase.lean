import PvsNP.UniversalStep6

/-!
# L70 · 把搬运段**重基到 `Sym6`**：`copySpan6n` —— 以及「哪一段必须重基」的精确划界

L68（`UniversalStep6.lean`）证否了「用 `mapTM f6 _` 抬升的段机直接焊进布局」这条路：
`copySpan6_not_layOf6` 说搬运段跑完的带子**一定不含 `mkA`**，而布局**一定含**。

本文件做三件事（全在 `Sym6` 上，不改任何已存在 `.lean`）：

* **§1 把 L68 的证否从一台机器升到一整类**：`mapTM f _` 的**每一次** `δ` 都只写 `f _`，
  而 `f6` 的像不含 `mkA`；`move` 不会凭空造符号。于是**任意** `mapTM` 抬升、**任意**步数，
  从一条「无锚带子」出发**永远**造不出锚 ⇒ 永远落不到布局。这解释了 L68 的证否**与
  `copySpanTM` 的具体五趟无关**，是「基底字母表」问题。
* **§2 重基构造**：`copySpan6n` 的 `δ : Sym6 → Sym6` **直接定义**（不经 `mapTM`）。
  关键一招：写回时**保留原格**（`writeBack`）而不是无条件写 `f6 (dec6 ·)`,
  于是非目标格上的锚**一字不动**。
* **§3 划界（本文件的价值）**：锚在**哪些状态**下被踩碎？定理
  `copyD6_mkA_iff`：`δ q mkA` 保留 `mkA` ⟺ `q ≠ 2+d ∧ q ≠ 2+2d`。
  这两个例外恰好是「写目标格」的两个状态。⇒ **只有「写目标格」那两格会吞锚**；
  布局里目标区是 `replicate (d-5w) (f6 none)`（无锚），所以段界上的锚**必然存活**。
  这条就是「哪一段必须重基、哪一段能沿用 `mapTM` 版」的机器级判据。

步数账：`copySpan6n` 与 `copySpan6` 的**控制流逐字相同**（纯区 `run` 相等，
定理 `copySpan6n_run_image`），所以重新定基**不改步数**：`K6` 仍是 `11d+23`（§4）。

判据：零 sorry / 零 admit / 零新 axiom。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivRebase

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS8
open PvsNP.UnivFinS10
open PvsNP.UnivStep6
open PvsNP.UnivDelta

/-! ## §0 前置小事实 -/

/-- `dec6 mkA = none`（`mkA = emb5 mk5`，`dec65 mk5 = mk5`，`dec5 mk5 = none`）。 -/
theorem dec6_mkA : dec6 mkA = none := by
  unfold dec6
  rw [← emb5_mk5, dec65_emb5, dec5_mk5]

/-! ## §1 一般定理：`mapTM` 抬升**永不**造锚（任意步数）

这一节把 L68 的 `copySpan6_not_layOf6` 从「一台搬运机、一个固定步数」升成
「**任何** `mapTM f g M`、**任何** `n`」。核心两步：
1. `δ` 只写 `f _`（`mapTM` 的定义式）；
2. `move` 只会搬动/添空白，不发明符号（`tapeOf_move`）。 -/

/-- `M.move` 不改变摊平带子的**符号多重集**（只会把 `M.blank` 添到一端）。 -/
theorem tapeOf_move {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) :
    PvsNP.UnivFinS4.tapeOf (M.move s l a r d)
      = PvsNP.UnivFinS4.tapeOf (⟨s, l, a, r⟩ : Cfg Q Γ)
    ∨ PvsNP.UnivFinS4.tapeOf (M.move s l a r d)
      = M.blank :: PvsNP.UnivFinS4.tapeOf (⟨s, l, a, r⟩ : Cfg Q Γ)
    ∨ PvsNP.UnivFinS4.tapeOf (M.move s l a r d)
      = PvsNP.UnivFinS4.tapeOf (⟨s, l, a, r⟩ : Cfg Q Γ) ++ [M.blank] := by
  cases d with
  | stay => exact Or.inl rfl
  | left =>
    cases l with
    | nil =>
      refine Or.inr (Or.inl ?_)
      simp [TM.move, PvsNP.UnivFinS4.tapeOf]
    | cons b l' =>
      refine Or.inl ?_
      simp [TM.move, PvsNP.UnivFinS4.tapeOf, List.reverse_cons]
  | right =>
    cases r with
    | nil =>
      refine Or.inr (Or.inr ?_)
      simp [TM.move, PvsNP.UnivFinS4.tapeOf, List.reverse_cons, List.append_assoc]
    | cons b r' =>
      refine Or.inl ?_
      simp [TM.move, PvsNP.UnivFinS4.tapeOf, List.reverse_cons]

/-- `mapTM` 的 `δ` 只写 `f _`（定义式的分量形式）。 -/
theorem mapTM_delta_snd {Q Γ Γ' : Type} (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ)
    (q : Q) (a : Γ') :
    ((PvsNP.UnivFinS6.mapTM f g M).δ q a).2.1 = f ((M.δ q (g a)).2.1) := rfl

/-- **一步不造锚**：若带子上没有 `★`（`★` 不在 `f` 的像里），`mapTM` 一步后仍没有。 -/
theorem mapTM_step_no_anchor {Q Γ Γ' : Type} [DecidableEq Q] (f : Γ → Γ') (g : Γ' → Γ)
    (M : TM Q Γ) (star : Γ') (hstar : ∀ x, f x ≠ star)
    (c : Cfg Q Γ') (hc : ∀ x ∈ PvsNP.UnivFinS4.tapeOf c, x ≠ star) :
    ∀ x ∈ PvsNP.UnivFinS4.tapeOf ((PvsNP.UnivFinS6.mapTM f g M).step c), x ≠ star := by
  have hhalt : (PvsNP.UnivFinS6.mapTM f g M).halted c ↔ (PvsNP.UnivFinS6.mapTM f g M).halted c :=
    Iff.rfl
  unfold TM.step
  by_cases h : (PvsNP.UnivFinS6.mapTM f g M).halted c
  · rw [if_pos h]; exact hc
  · rw [if_neg h]
    cases hδ : (PvsNP.UnivFinS6.mapTM f g M).δ c.state c.head with
    | mk s p =>
      obtain ⟨a', dd⟩ := p
      simp only [hδ]
      have hblank : (PvsNP.UnivFinS6.mapTM f g M).blank = f M.blank := rfl
      have hw : a' ≠ star := by
        have h2 : ((PvsNP.UnivFinS6.mapTM f g M).δ c.state c.head).2.1 = a' := by rw [hδ]
        rw [mapTM_delta_snd] at h2
        exact fun hc' => hstar _ (h2.trans hc')
      have ht : ∀ x ∈ PvsNP.UnivFinS4.tapeOf (⟨s, c.left, a', c.right⟩ : Cfg Q Γ'), x ≠ star := by
        intro x hx
        rw [PvsNP.UnivFinS4.tapeOf] at hx
        rw [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact hc x (List.mem_append_left _ hx)
        · exact hw
        · exact hc x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      rcases tapeOf_move (PvsNP.UnivFinS6.mapTM f g M) s c.left a' c.right dd with h1 | h1 | h1
      · rw [h1]; exact ht
      · rw [h1]
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [hblank]; exact hstar _
        · exact ht x hx
      · rw [h1]
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ht x hx
        · rw [hblank]; exact hstar _

/-- **任意步数都不造锚**。 -/
theorem mapTM_run_no_anchor {Q Γ Γ' : Type} [DecidableEq Q] (f : Γ → Γ') (g : Γ' → Γ)
    (M : TM Q Γ) (star : Γ') (hstar : ∀ x, f x ≠ star)
    (n : ℕ) (c : Cfg Q Γ') (hc : ∀ x ∈ PvsNP.UnivFinS4.tapeOf c, x ≠ star) :
    ∀ x ∈ PvsNP.UnivFinS4.tapeOf ((PvsNP.UnivFinS6.mapTM f g M).run n c), x ≠ star := by
  induction n generalizing c with
  | zero => exact hc
  | succ n ih =>
    exact ih _ (mapTM_step_no_anchor f g M star hstar c hc)

/-- `cfgSym f c` 的带子上没有 `★`（只要 `f` 的像不含 `★`）。 -/
theorem cfgSym_no_anchor {Q Γ' : Type} (c : Cfg Q (Option Bool)) (f : Option Bool → Γ')
    (star : Γ') (hstar : ∀ x, f x ≠ star) :
    ∀ x ∈ PvsNP.UnivFinS4.tapeOf (PvsNP.UnivFinS5b.cfgSym f c), x ≠ star := by
  intro x hx
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym] at hx
  rw [List.mem_map] at hx
  obtain ⟨a, -, ha⟩ := hx
  rw [← ha]; exact hstar a

/-- **★ 一般证否**：任何 `mapTM f6 _` 抬升的机器，从 `cfgSym f6 _` 出发跑**任意** `n`，
其带子都落不到布局（布局必含 `mkA`，而这条带子永不含）。

这条把 L68 的 `copySpan6_not_layOf6`（一台机器、一个固定步数）**升成整类**。 -/
theorem mapTM_never_layOf6 {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (n : ℕ)
    (c : Cfg Q (Option Bool)) (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    PvsNP.UnivFinS4.tapeOf
        ((PvsNP.UnivFinS6.mapTM f6 dec6 M).run n (PvsNP.UnivFinS5b.cfgSym f6 c))
      ≠ layOf6 w d e L R := by
  intro h
  have hno := mapTM_run_no_anchor f6 dec6 M mkA f6_ne_mkA n (PvsNP.UnivFinS5b.cfgSym f6 c)
    (cfgSym_no_anchor c f6 mkA f6_ne_mkA)
  have hmem : mkA ∈ PvsNP.UnivFinS4.tapeOf
      ((PvsNP.UnivFinS6.mapTM f6 dec6 M).run n (PvsNP.UnivFinS5b.cfgSym f6 c)) := by
    rw [h]; exact PvsNP.UnivStep6.mkA_mem_layOf6 w d e L R
  exact hno mkA hmem rfl

/-! ## §2 重基：`copySpan6n`（`δ : Sym6 → Sym6` 直接定义）

L68 的病根：`mapTM` 的 `δ = fun q a' => let r := M.δ q (dec6 a'); (r.1, f6 r.2.1, r.2.2)`。
它无条件把结果写成 `f6 r.2.1`，所以哪怕 `copySpanTM` 本身是「原地写回」（`R`/`L` 段
的转移 `(…, a, dir)` 都写回原值），一旦经过 `f6` 也变成 `f6 (dec6 a)`,把 `mkA` 抹平。

修法（本节的**唯一**改动，一行）：写回时若「新值 = 旧值的解码」则**保留旧格**
（`writeBack`），否则才写 `f6 _`。于是：
* 在**全像带子**上，`writeBack (f6 o) o' = f6 o'`，与 `mapTM` 版**逐字相同**（`writeBack_f6`）；
* 在**带锚带子**上，`copySpanTM` 的「原地写回」状态把锚**原样保存**。 -/

/-- 写回的保守版：若要求写的符号恰是原格的解码，就保留原格（保住锚）。 -/
def writeBack (a : Sym6) (o : Option Bool) : Sym6 := if o = dec6 a then a else f6 o

/-- 在全像格 `f6 o` 上，`writeBack` 与无条件写 `f6 _` **完全一致**。 -/
theorem writeBack_f6 (o o' : Option Bool) : writeBack (f6 o) o' = f6 o' := by
  unfold writeBack
  rw [dec6_f6]
  by_cases h : o' = o
  · rw [if_pos h, h]
  · rw [if_neg h]

/-- `copySpan6n` 的转移函数：`copySpanTM` 的转移 + 保守写回。 -/
def copyD6 (d : ℕ) (i : ℕ) (a : Sym6) : Fin (3 * d + 5) × Sym6 × Dir :=
  let r := copyD d i (dec6 a)
  (r.1, writeBack a r.2.1, r.2.2)

/-- **重基后的搬运机**：状态集 / 步数与 `copySpan6` 相同，`δ` 直接落在 `Sym6`。 -/
def copySpan6n (d : ℕ) : TM (Fin (3 * d + 5)) Sym6 where
  start := ⟨0, by omega⟩
  accept := ⟨1, by omega⟩
  reject := ⟨2, by omega⟩
  blank := f6 none
  inp := fun b => f6 (some b)
  δ := fun q a => copyD6 d (q : ℕ) a

theorem copySpan6n_states (d : ℕ) : Fintype.card (Fin (3 * d + 5)) = 3 * d + 5 :=
  Fintype.card_fin _

/-- `copySpan6`（`mapTM` 版）的 `δ` 展开式。 -/
theorem copySpan6_delta (d : ℕ) (q : Fin (3 * d + 5)) (a : Sym6) :
    (copySpan6 d).δ q a
      = ((copyD d (q:ℕ) (dec6 a)).1, f6 (copyD d (q:ℕ) (dec6 a)).2.1,
          (copyD d (q:ℕ) (dec6 a)).2.2) := rfl

/-- `copySpan6n` 的 `δ` 展开式。 -/
theorem copySpan6n_delta (d : ℕ) (q : Fin (3 * d + 5)) (a : Sym6) :
    (copySpan6n d).δ q a = copyD6 d (q:ℕ) a := rfl

/-- 在全像格上 `copyD6` = `mapTM` 版写的同一个三元组。 -/
theorem copyD6_f6 (d i : ℕ) (o : Option Bool) :
    copyD6 d i (f6 o) = ((copyD d i o).1, f6 (copyD d i o).2.1, (copyD d i o).2.2) := by
  cases h : copyD d i o with
  | mk q' rest =>
    obtain ⟨s', dd⟩ := rest
    simp only [copyD6, h, dec6_f6, writeBack_f6]

/-- **纯区逐字相同**：`copySpan6n` 与 `copySpan6` 在像格上的 `δ` 值相等。 -/
theorem copySpan6n_delta_image (d : ℕ) (q : Fin (3 * d + 5)) (o : Option Bool) :
    (copySpan6n d).δ q (f6 o) = (copySpan6 d).δ q (f6 o) := by
  have h1 : (copySpan6n d).δ q (f6 o)
      = ((copyD d (q:ℕ) o).1, f6 (copyD d (q:ℕ) o).2.1, (copyD d (q:ℕ) o).2.2) := by
    rw [copySpan6n_delta, copyD6_f6]
  have h2 : (copySpan6 d).δ q (f6 o)
      = ((copyD d (q:ℕ) o).1, f6 (copyD d (q:ℕ) o).2.1, (copyD d (q:ℕ) o).2.2) := by
    rw [copySpan6_delta, dec6_f6]
  rw [h1, h2]

/-! ### §2.1 「全像带子」的不变性 ⇒ 纯区 `run` 相等

`AllImg6 c` 说 `c` 摊平带子每格都是某个 `f6 o`。在纯区（无锚），`copySpan6n` 与
`copySpan6` **逐步同值**，因此 `run` 也相等 —— 这就是「引擎/纯区段能沿用 `mapTM` 版」的形式化。 -/

/-- 摊平带子每格都是 `f6` 的像。 -/
def AllImg6 {Q : Type} (c : Cfg Q Sym6) : Prop :=
  ∀ x ∈ PvsNP.UnivFinS4.tapeOf c, ∃ o, x = f6 o

/-- `f6` 的像是 `move` 封闭的（只会添 `f6 none`）。 -/
theorem allImg6_of_move {Q : Type} (M : TM Q Sym6) (hb : M.blank = f6 none)
    (s : Q) (l : List Sym6) (a : Sym6) (r : List Sym6) (d : Dir)
    (h : ∀ x ∈ PvsNP.UnivFinS4.tapeOf (⟨s, l, a, r⟩ : Cfg Q Sym6), ∃ o, x = f6 o) :
    ∀ x ∈ PvsNP.UnivFinS4.tapeOf (M.move s l a r d), ∃ o, x = f6 o := by
  rcases tapeOf_move M s l a r d with h1 | h1 | h1
  · rw [h1]; exact h
  · rw [h1]
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨none, hb⟩
    · exact h x hx
  · rw [h1]
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h x hx
    · exact ⟨none, hb⟩

/-- `copySpan6`（`mapTM` 版）一步保持「全像」。 -/
theorem allImg6_step (d : ℕ) (c : Cfg (Fin (3 * d + 5)) Sym6) (hc : AllImg6 c) :
    AllImg6 ((copySpan6 d).step c) := by
  unfold TM.step
  by_cases h : (copySpan6 d).halted c
  · rw [if_pos h]; exact hc
  · rw [if_neg h]
    cases hδ : (copySpan6 d).δ c.state c.head with
    | mk s p =>
      obtain ⟨a', dd⟩ := p
      simp only [hδ]
      have ha' : ∃ o, a' = f6 o := by
        have h2 : ((copySpan6 d).δ c.state c.head).2.1 = a' := by rw [hδ]
        rw [copySpan6_delta] at h2
        exact ⟨_, h2.symm⟩
      refine allImg6_of_move (copySpan6 d) rfl s c.left a' c.right dd ?_
      intro x hx
      rw [PvsNP.UnivFinS4.tapeOf] at hx
      rw [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hc x (List.mem_append_left _ hx)
      · exact ha'
      · exact hc x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))

/-- **纯区一步同值**（`AllImg6` ⇒ 两机 `step` 相等）。 -/
theorem step_eq_of_allImg6 (d : ℕ) (c : Cfg (Fin (3 * d + 5)) Sym6) (hc : AllImg6 c) :
    (copySpan6n d).step c = (copySpan6 d).step c := by
  have hhead : ∃ o, c.head = f6 o := hc c.head (by simp [PvsNP.UnivFinS4.tapeOf])
  obtain ⟨o, ho⟩ := hhead
  have hδ : (copySpan6n d).δ c.state c.head = (copySpan6 d).δ c.state c.head := by
    rw [ho]; exact copySpan6n_delta_image d c.state o
  by_cases h : (copySpan6n d).halted c
  · rw [TM.step_of_halted (copySpan6n d) h, TM.step_of_halted (copySpan6 d) h]
  · have h2 : ¬ (copySpan6 d).halted c := h
    unfold TM.step
    simp only [h, h2, hδ, if_neg, ite_false]
    rfl

/-- **纯区 `run` 相等**：全像起始 ⇒ `copySpan6n` 与 `copySpan6` 跑任意步数同值。 -/
theorem copySpan6n_run_image (d : ℕ) (n : ℕ) (c : Cfg (Fin (3 * d + 5)) Sym6)
    (hc : AllImg6 c) :
    (copySpan6n d).run n c = (copySpan6 d).run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show (copySpan6n d).run n ((copySpan6n d).step c) = (copySpan6 d).run n ((copySpan6 d).step c)
    rw [step_eq_of_allImg6 d c hc]
    exact ih ((copySpan6 d).step c) (allImg6_step d c hc)

/-- `cfgSym f6 c` 是全像的。 -/
theorem allImg6_cfgSym {Q : Type} (c : Cfg Q (Option Bool)) :
    AllImg6 (PvsNP.UnivFinS5b.cfgSym f6 c) := by
  intro x hx
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym] at hx
  rw [List.mem_map] at hx
  obtain ⟨a, -, ha⟩ := hx
  exact ⟨a, ha.symm⟩

/-- **★ 重基后搬运段的纯区落点**：与 `copySpan6` 逐字相同（于是原有五趟结论原样继承）。 -/
theorem copySpan6n_run (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d) (hpw : bs.length + 1 = p * w)
    (ha : 1 ≤ after.length) :
    (copySpan6n d).run (p * roundSteps w d)
        (PvsNP.UnivFinS5b.cfgSym f6 ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate d none ++ after)⟩)
      = PvsNP.UnivFinS5b.cfgSym f6 ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ := by
  rw [copySpan6n_run_image d _ _ (allImg6_cfgSym _)]
  exact copySpan6_run d p w hd hp b bs l after hlen hpw ha

/-! ## §3 划界：锚在**哪两个状态**被踩碎（`copyD` 的完整分析）

`copySpanTM` 一回合的状态表（`d ≥ 1`）：

| 段 | 状态号 |
|---|---|
| `S`（回合起点）| `0` |
| accept / reject | `1` / `2` |
| `R k`（`false`）| `3 … 2+d`（写目标在 `2+d`）|
| `R k`（`true`）| `3+d … 2+2d`（写目标在 `2+2d`）|
| `L k`（回程）| `3+2d … 2+3d`；之后回 `S` |

除 `2+d` / `2+2d` 两个「写目标格」状态外，**所有**状态都是**原地写回**（写回 `a`）。
于是 `copySpan6n` 在这些状态下把 `mkA` **原样保留**。这两个例外就是「必须重基」的精确位置。 -/

/-- `copyD` 在 `a = none` 时，除两个写目标状态外都写回 `none`。 -/
theorem copyD_none_sym (d i : ℕ) (h1 : i ≠ 2 + d) (h2 : i ≠ 2 + 2 * d) :
    (copyD d i none).2.1 = none := by
  unfold copyD
  by_cases h0 : i = 0
  · rw [dif_pos h0]
  · rw [dif_neg h0]
    by_cases hA : 3 ≤ i ∧ i < 3 + d
    · rw [dif_pos hA]
      have hlt : i < 2 + d := by omega
      rw [dif_pos hlt]
    · rw [dif_neg hA]
      by_cases hB : 3 + d ≤ i ∧ i < 3 + 2 * d
      · rw [dif_pos hB]
        have hlt : i < 2 + 2 * d := by omega
        rw [dif_pos hlt]
      · rw [dif_neg hB]
        by_cases hC : 3 + 2 * d ≤ i ∧ i < 3 + 3 * d
        · rw [dif_pos hC]
          by_cases hlt : i < 2 + 3 * d
          · rw [dif_pos hlt]
          · rw [dif_neg hlt]
        · rw [dif_neg hC]

/-- 第一个写目标状态：写 `some false`（吞锚）。 -/
theorem copyD_none_W1 (d : ℕ) (hd : 1 ≤ d) : (copyD d (2 + d) none).2.1 = some false := by
  rw [copyD_W_false hd rfl none]

/-- 第二个写目标状态：写 `some true`（吞锚）。 -/
theorem copyD_none_W2 (d : ℕ) (hd : 1 ≤ d) : (copyD d (2 + 2 * d) none).2.1 = some true := by
  rw [copyD_W_true hd rfl none]

/-- `copyD6` 在 `mkA` 上的写回式。 -/
theorem copyD6_mkA_sym (d i : ℕ) :
    (copyD6 d i mkA).2.1
      = (if (copyD d i none).2.1 = none then mkA else f6 (copyD d i none).2.1) := by
  unfold copyD6 writeBack
  rw [dec6_mkA]

/-- **★ 锚存活判据**：`δ q mkA` 保留 `mkA` ⟺ `q` 不是两个写目标状态。 -/
theorem copyD6_mkA_iff (d : ℕ) (hd : 1 ≤ d) (i : ℕ) :
    (copyD6 d i mkA).2.1 = mkA ↔ i ≠ 2 + d ∧ i ≠ 2 + 2 * d := by
  rw [copyD6_mkA_sym]
  constructor
  · intro h
    constructor
    · intro hi
      rw [hi, copyD_none_W1 d hd] at h
      simp only [if_neg (by decide : ¬ ((some false : Option Bool) = none))] at h
      exact absurd h (f6_ne_mkA (some false))
    · intro hi
      rw [hi, copyD_none_W2 d hd] at h
      simp only [if_neg (by decide : ¬ ((some true : Option Bool) = none))] at h
      exact absurd h (f6_ne_mkA (some true))
  · intro ⟨h1, h2⟩
    rw [copyD_none_sym d i h1 h2]
    simp

/-- **★ 机器级判据**：`copySpan6n` 在状态 `q` 踩到 `mkA` 时，锚存活 ⟺ `q` 非写目标状态。 -/
theorem copySpan6n_anchor_iff (d : ℕ) (hd : 1 ≤ d) (q : Fin (3 * d + 5)) :
    ((copySpan6n d).δ q mkA).2.1 = mkA ↔ (q:ℕ) ≠ 2 + d ∧ (q:ℕ) ≠ 2 + 2 * d :=
  copyD6_mkA_iff d hd (q:ℕ)

/-! ## §4 步数账：重新定基**不改** `K6`

`copySpan6n` 与 `copySpan6` 控制流逐字相同（`copySpan6n_run_image`），
没有为「绕锚」付任何额外步数 ⇒ `K6` 沿用 `UniversalStep6` 的 `K6b ≤ 11d+23`。 -/

/-- 重新定基后的步数账不退化：`K6b ≤ 11d + 23` 原样成立。 -/
theorem K6_rebase_unchanged (k w d : ℕ) (hk : k ≤ d) (hw : w ≤ d) :
    K6b k w d ≤ 11 * d + 23 :=
  PvsNP.UnivStep6.K6b_le k w d hk hw

end UnivRebase
end PvsNP
