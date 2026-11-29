import PvsNP.UniversalFinS8
import PvsNP.Seq

/-!
# L51 · 整步复合机：`copySpan5 ▸ 移位 ▸ 有界改写`（诚实分界版）

L49（`UniversalFinS8.lean`）已交：`Sym5`/`mk5` 锚、偏移鲁棒解码 `decLay5`、
`mk5` 锚下的变长移位 `shiftLeft5_run`/`shiftRight5_run`、布局级全 `dir` 解码 `decLay5_layStep5`。
唯一缺口：**整步复合机没拼**（`copySpan`∘移位∘有界改写这**一台**机器 + 它的 `run` 证明）。

本文件（不改任何已存在 `.lean`）**只交能真证的部分，不写假陈述**：

* §1 `copySpan5`（`copySpan4` 沿 `emb4` 推进到 `Sym5`）+ `copySpan5_run`：
  五趟搬运在 `Sym5` 上逐字成立（把 L49 的 `mk5` 字母表与 S6 的搬运原语接起来）；
* §2 **`back_run_gen` / `shiftLeft_gen` / `shiftLeft5_gen`**：把 S6 的变长左移从
  「块左侧恰为空」推广到**任意左上下文 `p0`**——这是 NOTES_L49 §3 第 1 条的缺口
  （`back_run` 只对 `l₀=[]` 证过，放进整条布局时左带是 `mk5 :: prefix.reverse`）。
* §3 诚实清单：整步机仍缺的两段（段界随长度平移 / 头位对齐）**没有**在本文件拼成，
  这里写清它们为什么不是一行拼接。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivFinS9

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS8
open PvsNP.UniversalSim

/-! ## §1 `copySpan5`：五趟搬运搬到 `Sym5`

`copySpan4 d = mapTM f3 dec4 (copySpanTM d)`（S6，字母表 `Sym4`）。
再沿 `emb4 : Sym4 ↪ Sym5`（`mk4 ↦ mk5`）推进一次，就得到 `Sym5` 上的同一台搬运机。
`f5 = emb4 ∘ f3`、`dec5 = dec4 ∘ dec54`，所以 `copySpan5` 与被模拟机的 `f5` 像完全对齐。 -/

/-- `Sym5` 上的五趟搬运机：`copySpan4` 沿 `emb4` 推进（锚 `mk4 → mk5`）。 -/
def copySpan5 (d : ℕ) : TM (Fin (3 * d + 5)) Sym5 :=
  PvsNP.UnivFinS6.mapTM emb4 dec54 (copySpan4 d)

/-- 状态数 = `3d + 5`（`mapTM` 不动状态数）。 -/
theorem copySpan5_states (d : ℕ) : Fintype.card (Fin (3 * d + 5)) = 3 * d + 5 :=
  Fintype.card_fin _

/-- `f5 = emb4 ∘ f3`，故 `cfgSym f5 c = cfgSym emb4 (cfgSym f3 c)`（两层改符号合并）。 -/
theorem cfgSym_f5_eq {Q : Type} (c : Cfg Q (Option Bool)) :
    cfgSym f5 c = cfgSym emb4 (cfgSym f3 c) := by
  unfold f5
  exact (PvsNP.UnivFinS6.cfgSym_comp PvsNP.UnivFinS6.f3 emb4 c).symm

/-- **`copySpan5` 的 `p` 趟闭式**：S6 的 `copySpan4_run` 沿 `emb4` 逐字搬过来。
起点/落点全用 `f5` 像（`Sym5` 上被模拟带的编码）。 -/
theorem copySpan5_run (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    (copySpan5 d).run (p * roundSteps w d)
        (cfgSym f5 ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate d none ++ after)⟩)
      = cfgSym f5 ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ := by
  have h := copySpan4_run d p w hd hp b bs l after hlen hpw ha
  unfold copySpan5
  rw [cfgSym_f5_eq]
  rw [← PvsNP.UnivFinS6.mapTM_run emb4 dec54 (copySpan4 d) dec54_emb4]
  rw [h]
  rw [cfgSym_f5_eq]

/-! ## §2 变长左移的**任意左上下文**版（`back_run_gen ▸ shiftLeft5_gen`）

S6 的 `shiftLeft_run` 只证了「块左侧恰为空（`l₀ = []`）」的起手格局。
但把整条布局 `[prefix] mk5 (块) mk5 rest` 喂给移位机时，块左侧的 `mk5` 之前还有
`prefix.reverse`，即左上下文 `p0 = prefix.reverse ≠ []`。
本节把 `back_run` 对**任意 `p0`** 重推一遍（`carry_run` 本来就对 `l₀` 一般），
再沿 `emb4` 抬到 `Sym5`，得到 `shiftLeft5_gen`——这是拼整步机的**第一块真正的支撑**。 -/

/-- **左搬 + 停标记（任意左上下文）**：`back_run` 的一般版。
从 `⟨0, bs.reverse ++ (b :: (mk4 :: p0)), mk4, rest⟩` 起，`|bs|+3` 步把块 `b :: bs`
左移一格（丢首格、尾补 `sym0`），两块标记与 `p0` 一字不动。 -/
theorem back_run_gen (b : Sym4) (bs rest p0 : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    PvsNP.UnivFinS4.tapeOf ((shiftTM).run (bs.length + 3)
        ⟨⟨0, by omega⟩, bs.reverse ++ (b :: (mk4 :: p0)), mk4, rest⟩)
      = p0.reverse ++ mk4 :: ((bs ++ [sym0]) ++ (mk4 :: rest)) := by
  obtain rfl | ⟨bs', z, rfl⟩ := List.eq_nil_or_concat bs
  · -- bs = []
    have s1 : shiftTM.step ⟨⟨0, by omega⟩, b :: (mk4 :: p0), mk4, rest⟩
        = ⟨⟨1, by omega⟩, mk4 :: p0, b, mk4 :: rest⟩ := by
      rw [shiftTM_step0_mark]
      simp only [List.tailD_cons, List.headD_cons]
    have s2 : shiftTM.step ⟨⟨1, by omega⟩, mk4 :: p0, b, mk4 :: rest⟩
        = ⟨carry b, p0, mk4, sym0 :: mk4 :: rest⟩ := by
      rw [shiftTM_step1]
      simp only [List.tailD_cons, List.headD_cons]
    have s3 : shiftTM.step ⟨carry b, p0, mk4, sym0 :: mk4 :: rest⟩
        = ⟨⟨6, by omega⟩, mk4 :: p0, sym0, mk4 :: rest⟩ := by
      rw [shiftTM_step_carry_mark]
      simp only [List.tailD_cons, List.headD_cons]
    show PvsNP.UnivFinS4.tapeOf (shiftTM.step (shiftTM.step (shiftTM.step
      ⟨⟨0, by omega⟩, b :: (mk4 :: p0), mk4, rest⟩))) = _
    rw [s1, s2, s3]
    simp only [PvsNP.UnivFinS4.tapeOf, List.reverse_cons, List.nil_append,
      List.cons_append, List.singleton_append, List.append_nil,
      List.reverse_append, List.reverse_singleton]
    rw [List.append_assoc, List.singleton_append]
  · -- bs = bs' ++ [z]
    rw [List.concat_eq_append]
    set u : List Sym4 := bs'.reverse ++ [b] with hu_def
    have hu_ne : u ≠ [] := by simp [hu_def]
    have hbs' : ∀ x ∈ bs', x ≠ mk4 := by
      intro x hx
      exact hbs x (by rw [List.concat_eq_append]; exact List.mem_append_left _ hx)
    have hmem : ∀ x ∈ u, x ≠ mk4 := by
      intro x hx
      rw [hu_def] at hx
      rcases List.mem_append.mp hx with h | h
      · exact hbs' x (List.mem_reverse.mp h)
      · simp only [List.mem_singleton] at h
        subst h; exact hb
    have hc_u : ∀ x ∈ u.tailD [], x ≠ mk4 := by
      intro x hx
      refine hmem x (List.mem_of_mem_tail ?_)
      cases h : u with
      | nil => exact absurd h hu_ne
      | cons y ys => rw [h] at hx; simpa [h] using hx
    have ha_u : u.headD sym0 ≠ mk4 := by
      cases hu' : u with
      | nil => exact absurd hu' hu_ne
      | cons x xs =>
        simp only [List.headD_cons]
        exact hmem x (by rw [hu']; simp)
    have hcfg : (bs' ++ [z]).reverse ++ (b :: (mk4 :: p0)) = z :: (u ++ (mk4 :: p0)) := by
      rw [List.reverse_append, List.reverse_singleton, hu_def]
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
    have htail : (u ++ (mk4 :: p0)).tailD [] = u.tailD [] ++ (mk4 :: p0) := by
      cases hu : u with
      | nil => exact absurd hu hu_ne
      | cons y ys => rfl
    have hhead : (u ++ (mk4 :: p0)).headD sym0 = u.headD sym0 := by
      cases hu : u with
      | nil => exact absurd hu hu_ne
      | cons y ys => rfl
    have s1 : shiftTM.step ⟨⟨0, by omega⟩, z :: (u ++ (mk4 :: p0)), mk4, rest⟩
        = ⟨⟨1, by omega⟩, u ++ (mk4 :: p0), z, mk4 :: rest⟩ := by
      rw [shiftTM_step0_mark]
      simp only [List.tailD_cons, List.headD_cons]
    have s2 : shiftTM.step ⟨⟨1, by omega⟩, u ++ (mk4 :: p0), z, mk4 :: rest⟩
        = ⟨carry z, u.tailD [] ++ (mk4 :: p0), u.headD sym0, sym0 :: mk4 :: rest⟩ := by
      rw [shiftTM_step1, htail, hhead]
    have hcarry := carry_run z (u.headD sym0) (u.tailD []) p0 (sym0 :: mk4 :: rest) ha_u hc_u
    have h2s : shiftTM.step (shiftTM.step ⟨⟨0, by omega⟩, z :: (u ++ (mk4 :: p0)), mk4, rest⟩)
        = ⟨carry z, u.tailD [] ++ (mk4 :: p0), u.headD sym0, sym0 :: mk4 :: rest⟩ := by
      rw [s1, s2]
    rw [hcfg]
    have hlenu : (u.tailD ([] : List Sym4)).length = bs'.length := by
      have htu : (u.tailD ([] : List Sym4)).length = u.length - 1 := by
        obtain ⟨x, xs, hux⟩ : ∃ x xs, u = x :: xs := by
          cases hh : u with
          | nil => exact absurd hh hu_ne
          | cons x xs => exact ⟨x, xs, rfl⟩
        rw [hux]; rfl
      have hu1 : u.length = bs'.length + 1 := by rw [hu_def]; simp
      omega
    rw [show (bs' ++ [z]).length + 3 = (u.tailD ([] : List Sym4)).length + 4 from by
      rw [hlenu]; simp only [List.length_append, List.length_singleton]]
    show PvsNP.UnivFinS4.tapeOf ((shiftTM).run (((u.tailD ([] : List Sym4)).length + 2) + 2)
      ⟨⟨0, by omega⟩, z :: (u ++ (mk4 :: p0)), mk4, rest⟩) = _
    rw [run_two (M := shiftTM), h2s, hcarry, shiftContent b bs']
    simp only [List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append,
      List.singleton_append]

/-- **变长左移（任意左上下文）**：`back_run_gen` 前接 `scan_run`（左上下文 `mk4 :: p0`）。
`2|bs|+4` 步完成；块左移一格、`p0` 与两处标记一字不动。 -/
theorem shiftLeft_gen (b : Sym4) (bs rest p0 : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    PvsNP.UnivFinS4.tapeOf ((shiftTM).run (2 * (bs.length + 1) + 2)
        ⟨⟨0, by omega⟩, mk4 :: p0, b, bs ++ (mk4 :: rest)⟩)
      = p0.reverse ++ mk4 :: ((bs ++ [sym0]) ++ (mk4 :: rest)) := by
  rw [show 2 * (bs.length + 1) + 2 = (bs.length + 1) + (bs.length + 3) from by omega,
    shiftTM.run_add, scan_run bs (mk4 :: p0) b rest hb hbs]
  exact back_run_gen b bs rest p0 hb hbs

/-- **★ `shiftLeft5_gen`：`mk5` 锚下、任意左上下文的变长左移**（`emb4` 像的逐字陈述）。
这是把移位段接进整条 `layOf5` 布局的关键支撑：左带不再是 `[mk5]` 而是 `mk5 :: p0`。 -/
theorem shiftLeft5_gen (b : Sym4) (bs rest p0 : List Sym4) (hb : b ≠ PvsNP.UnivFinS6.mk4)
    (hbs : ∀ x ∈ bs, x ≠ PvsNP.UnivFinS6.mk4) :
    PvsNP.UnivFinS4.tapeOf
        ((shiftTM5).run (2 * (bs.length + 1) + 2)
          (cfgSym emb4 (⟨⟨0, by omega⟩, PvsNP.UnivFinS6.mk4 :: p0, b,
            bs ++ (PvsNP.UnivFinS6.mk4 :: rest)⟩ : Cfg (Fin 8) Sym4)))
      = (p0.reverse ++ PvsNP.UnivFinS6.mk4 ::
          ((bs ++ [PvsNP.UnivFinS6.sym0]) ++ (PvsNP.UnivFinS6.mk4 :: rest))).map emb4 := by
  unfold shiftTM5
  rw [← PvsNP.UnivFinS6.mapTM_run emb4 dec54 PvsNP.UnivFinS6.shiftTM dec54_emb4]
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym, shiftLeft_gen b bs rest p0 hb hbs]

end UnivFinS9
end PvsNP
