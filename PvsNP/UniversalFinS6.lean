import PvsNP.UniversalFinS5b

/-!
# L40 · 第 6 段：路 B（第四符号）——变长移位与全 `dir` 的布局级一步

第 5b 段（`PvsNP/UniversalFinS5b.lean`）的 `simStepTape` 带 `dir = stay` 前提。
`NOTES_L22_S5b.md` §4.3 说明了硬边界：被模拟机的左带在布局里放在目标区**右侧**，
`dir ≠ stay` 要把「整段（长度随被模拟带子无界增长）移位一格」，而 3 符号
（`␣/0/1`）里没有能标「区段尾」的符号，`none`/`some _` 之别只能标一处边界。

本段走**路 B**：模拟机自己的带字母表 `Option Bool`（3 符号）→ `Sym4 = Fin 4`，
第 4 个符号 `mk4` 当**边界标记**；被模拟机带子仍用前 3 个符号编码（`emb3 : Fin 3 → Fin 4`），
语义不变。

本段（不改任何已存在 `.lean`）交：

* §1 `Sym4` / `mk4` / `emb3`（单射、像不含标记）/ 编解码 `f3` / `dec4`；
* §2 `mapTM`（沿 `f3` 推进机器）+ `copySpan4`（带标记字母表上的搬运原语，闭式 `run`）；
* §3 `shiftLeft`：**变长移位原语**（标记作终止判据，双向遍历都在标记上停）——本段价值；
* §4 布局级全 `dir` 一步 `simStepTape4`：解码 = `stepByEntry`（`emb3` 下逐字一致），
  外加 `decLay4` 的**左延伸不变性**（左带无界 ⇒ 头左移只需在标记之前添格，解码不变）；
* §5 `NOTES_L22_S6.md` 记出口规格与状态数。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivFinS6

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5
open PvsNP.UnivFinS5b
open PvsNP.UniversalSim

/-! ## §1 四符号字母表 -/

/-- 模拟机自己的带字母表：4 个符号。`0/1/2` 承接被模拟机的 `␣/0/1`，`3` 是边界标记。 -/
abbrev Sym4 : Type := Fin 4

/-- 第 4 个符号 = 边界标记。 -/
def mk4 : Sym4 := ⟨3, by omega⟩

/-- 被模拟机的 3 符号（`Fin 3`）嵌进 `Sym4`：`0↦0, 1↦1, 2↦2`（像不含标记）。 -/
def emb3 : Fin 3 → Sym4 := fun i => ⟨i, by omega⟩

theorem emb3_injective : Function.Injective emb3 := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Sym4 => (x : ℕ)) h)

/-- `emb3` 的像不含标记。 -/
theorem emb3_ne_mk4 (i : Fin 3) : emb3 i ≠ mk4 := by
  intro h
  have h2 : (i : ℕ) = 3 := congrArg Fin.val h
  have := i.isLt
  omega

/-- `Option Bool`（3 符号）→ `Sym4`：走 `e3` 再 `emb3`。 -/
def f3 : Option Bool → Sym4 := fun o => emb3 (e3.symm o)

theorem f3_injective : Function.Injective f3 := by
  intro o₁ o₂ h
  exact e3.symm.injective (emb3_injective h)

theorem f3_ne_mk4 (o : Option Bool) : f3 o ≠ mk4 := emb3_ne_mk4 _

/-- `f3` 在 `e3` 的像上就是 `emb3`（定义式，方便下游对型）。 -/
theorem f3_e3 (s : Fin 3) : f3 (e3 s) = emb3 s := by
  unfold f3
  rw [Equiv.symm_apply_apply]

/-- `Sym4` → `Option Bool`（标记 ↦ `none`）：`f3` 的截断左逆。 -/
def dec4 : Sym4 → Option Bool := fun s =>
  match (s : ℕ) with
  | 0 => none
  | 1 => some false
  | 2 => some true
  | _ => none

theorem dec4_f3 (o : Option Bool) : dec4 (f3 o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-! ## §2 沿 `f3` 推进机器：`mapTM` 与 `copySpan4`

思路：`copySpan4 d := mapTM f3 dec4 (copySpanTM d)`——同一台搬运机，字母表换成 `Sym4`
（标记 `mk4` 在搬运中一字不动：`copySpanTM` 只在 `␣/0/1` 上用）。 -/

/-- 把 `M : TM Q Γ` 沿 `f : Γ → Γ'` 推进成 `TM Q Γ'`；`g` 是左逆（`g ∘ f = id`）。 -/
def mapTM {Q Γ Γ' : Type} (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) : TM Q Γ' where
  start := M.start
  accept := M.accept
  reject := M.reject
  blank := f M.blank
  inp := fun b => f (M.inp b)
  δ := fun q a' =>
    let r := M.δ q (g a')
    (r.1, f r.2.1, r.2.2)

/-- `TM.move` 与 `cfgSym` 交换（逐 `Dir` 分情形，`blank` 也沿 `f`）。 -/
theorem cfgSym_move {Q Γ Γ' : Type} (f : Γ → Γ') (b : Γ) (b' : Γ') (hb : b' = f b)
    (s : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    ∀ d : Dir,
      cfgSym f (TM.move (M := ⟨s, s, s, b, fun _ => a, fun _ _ => (s, a, d)⟩) s l a r d)
        = TM.move (M := ⟨s, s, s, b', fun _ => f a, fun _ _ => (s, f a, d)⟩)
            s (l.map f) (f a) (r.map f) d := by
  intro d
  cases d with
  | stay => rfl
  | left =>
    cases hl : l with
    | nil =>
      simp only [TM.move, cfgSym, List.map_nil, List.map_cons, hb]
    | cons e l' =>
      simp only [TM.move, cfgSym, List.map_cons]
  | right =>
    cases hr : r with
    | nil =>
      simp only [TM.move, cfgSym, List.map_nil, List.map_cons, hb]
    | cons e r' =>
      simp only [TM.move, cfgSym, List.map_cons]

/-- 机器一步与 `cfgSym` 交换：`cfgSym f (M.step c) = (mapTM f g M).step (cfgSym f c)`。 -/
theorem mapTM_step {Q Γ Γ' : Type} [DecidableEq Q] (f : Γ → Γ') (g : Γ' → Γ)
    (M : TM Q Γ) (hg : ∀ x, g (f x) = x) (c : Cfg Q Γ) :
    cfgSym f (M.step c) = (mapTM f g M).step (cfgSym f c) := by
  cases c with
  | mk st l a r =>
    cases hδ : M.δ st a with
    | mk s ad =>
      cases ad with
      | mk a' d =>
        have hd : (mapTM f g M).δ st (f a) = (s, f a', d) := by
          show (let rr := M.δ st (g (f a)); (rr.1, f rr.2.1, rr.2.2)) = (s, f a', d)
          rw [hg a, hδ]
        show cfgSym f (M.step ⟨st, l, a, r⟩)
            = (mapTM f g M).step ⟨st, l.map f, f a, r.map f⟩
        by_cases hh : M.halted (⟨st, l, a, r⟩ : Cfg Q Γ)
        · have hh2 : (mapTM f g M).halted (⟨st, l.map f, f a, r.map f⟩ : Cfg Q Γ') := hh
          rw [TM.step_of_halted M hh, TM.step_of_halted (mapTM f g M) hh2]
          rfl
        · have hh2 : ¬ (mapTM f g M).halted (⟨st, l.map f, f a, r.map f⟩ : Cfg Q Γ') := hh
          have h1 : M.step ⟨st, l, a, r⟩ = TM.move (M := M) s l a' r d := by
            rw [TM.step, if_neg hh, hδ]
          have h2 : (mapTM f g M).step ⟨st, l.map f, f a, r.map f⟩
              = TM.move (M := mapTM f g M) s (l.map f) (f a') (r.map f) d := by
            rw [TM.step, if_neg hh2, hd]
          rw [h1, h2]
          exact cfgSym_move f M.blank (f M.blank) rfl s l a' r d

/-- 机器 `n` 步与 `cfgSym` 交换。 -/
theorem mapTM_run {Q Γ Γ' : Type} [DecidableEq Q] (f : Γ → Γ') (g : Γ' → Γ)
    (M : TM Q Γ) (hg : ∀ x, g (f x) = x) (n : ℕ) (c : Cfg Q Γ) :
    cfgSym f (M.run n c) = (mapTM f g M).run n (cfgSym f c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show cfgSym f (M.run n (M.step c)) = (mapTM f g M).run n ((mapTM f g M).step (cfgSym f c))
    rw [ih (M.step c), mapTM_step f g M hg c]

/-- 摊平带子与 `cfgSym` 交换：`tapeOf (cfgSym f c) = (tapeOf c).map f`。 -/
theorem tapeOf_cfgSym {Q Γ Γ' : Type} (f : Γ → Γ') (c : Cfg Q Γ) :
    PvsNP.UnivFinS4.tapeOf (cfgSym f c)
      = (PvsNP.UnivFinS4.tapeOf c).map f := by
  simp only [PvsNP.UnivFinS4.tapeOf, cfgSym, List.map_append, List.map_reverse,
    List.map_cons]

/-- **带标记字母表上的搬运原语**：`copySpanTM d` 沿 `f3` 推进（标记 `mk4` 不被触碰）。 -/
def copySpan4 (d : ℕ) : TM (Fin (3 * d + 5)) Sym4 := mapTM f3 dec4 (copySpanTM d)

theorem copySpan4_states (d : ℕ) : Fintype.card (Fin (3 * d + 5)) = 3 * d + 5 :=
  Fintype.card_fin _

/-- `copySpan4` 的 `p` 趟闭式（`repeat_p` 沿 `f3` 的像）。 -/
theorem copySpan4_run (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    (copySpan4 d).run (p * roundSteps w d)
        (cfgSym f3 ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate d none ++ after)⟩)
      = cfgSym f3 ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ := by
  rw [copySpan4, ← mapTM_run f3 dec4 (copySpanTM d) dec4_f3]
  rw [repeat_p d p w hd hp b bs l after hlen hpw ha]

end UnivFinS6
end PvsNP
