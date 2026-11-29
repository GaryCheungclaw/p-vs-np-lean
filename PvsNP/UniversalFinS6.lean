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

/-! ## §3 标记锚定解码（`decLay4`）与左延伸不变性

第 5b 段的解码 `decLay` 用**绝对下标**（`drop d`、`drop (d+5w)`…）：被模拟机头左移越过
绝对下标 `0` 时，摊平带子会在最左边长出一格，所有绝对下标整体 +1 —— 解码全错。
这就是 §4.3 说的「左带无界 ⇒ 变长移位」。

修法（第四符号的用处）：带子最左放一个标记 `mk4`，解码**先跳到标记之后再按绝对下标读**。
标记之前的格（左延伸出来的那些）一律丢弃 ⇒ 解码对左延伸**完全不变**。 -/

/-- `Sym4` 的 ␣（第 0 号符号）。 -/
def sym0 : Sym4 := ⟨0, by omega⟩

/-- 跳到第一个标记（含标记本身）：标记之前的内容全部丢弃。 -/
def seek : List Sym4 → List Sym4
  | [] => []
  | x :: t => if x = mk4 then x :: t else seek t

theorem seek_cons {x : Sym4} (t : List Sym4) (hx : x ≠ mk4) :
    seek (x :: t) = seek t := by
  simp only [seek, if_neg hx]

theorem seek_marker (t : List Sym4) : seek (mk4 :: t) = mk4 :: t := by
  simp [seek]

/-- 标记锚定解码：跳标记 → 丢掉标记 → 按第 5b 段的绝对下标解码。 -/
def decLay4 (k w d : ℕ) (t : List Sym4) : Option (Cfg (Fin k) (Option Bool)) :=
  decLay k w d (((seek t).tail).map dec4)

/-- **桥**：`f3` 像的带子（前面一个标记）解出 = 第 5b 段的 `decLay`。 -/
theorem decLay4_map_f3 (k w d : ℕ) (X : List (Option Bool)) :
    decLay4 k w d (mk4 :: X.map f3) = decLay k w d X := by
  unfold decLay4
  rw [seek_marker, List.tail_cons, List.map_map]
  rw [show (dec4 ∘ f3) = id from funext dec4_f3, List.map_id]

/-- **左延伸不变性**：在标记之前添格（头左移越过下标 `0`）⇒ 解码一字不变。
这就是「左带无界」在解码侧的解法。 -/
theorem decLay4_left_extend (k w d : ℕ) {x : Sym4} (hx : x ≠ mk4) (t : List Sym4) :
    decLay4 k w d (x :: t) = decLay4 k w d t := by
  unfold decLay4
  rw [seek_cons t hx]

/-! ## §4 布局级一步（**全 `dir`**）

布局（与第 5b 段同构）：

    `◀mk4▶ [入口 5w][间隙 d-5w][目标 5w］[|R| 块 w][R]［|L| 块 w][L]`

五趟搬运把入口搬进目标区（`lay_run`）。非 `stay` 的一步只再改三处：

* 目标区的 `sym` 字段 → 新头格符号（**有界**：一个 `w` 格块改写）；
* `|R|`/`|L|` 两个长度块（**有界**）；
* `R`/`L` 两段带子整体移一格（**无界**）：`R` 丢头（左移一格）、`L` 得头（右移一格）
  ——由 §5 的 `shiftLeft`（标记作终止判据）实现。

本节的定理只做**布局级**（纯函数）的事：造出「一步之后」的布局 `layStep`，
证明解码它就是 `stepByEntry`（全 `dir`）；`stay` 时 `layStep` 逐字 = `lay_run` 的输出，
于是 `copySpan4` 真的算出了它。 -/

/-- 「填好的布局」：目标区 = 入口副本，其后 `|R|` 块 + `R` + `|L|` 块 + `L`。 -/
def layOf (w d : ℕ) (e : Ent) (L R : List (Option Bool)) : List (Option Bool) :=
  (ent5 w e).map some
    ++ (List.replicate (d - 5 * w) none
      ++ ((ent5 w e).map some
        ++ (stateBlock w R.length ++ (R ++ (stateBlock w L.length ++ L)))))

/-- `stepByEntry` 的状态号 = 入口的 `dst`（`TM.move` 各支都保留状态）。 -/
theorem stepByEntry_state {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) :
    ((stepByEntry U q a l r).state : ℕ) = (entryOf U q a).dst := by
  unfold stepByEntry
  cases dirOfCode (entryOf U q a).dir with
  | stay => simp [TM.move]
  | right => cases r <;> simp [TM.move] <;> omega
  | left => cases l <;> simp [TM.move] <;> omega

/-- `stepByEntry` 的左带长度 ≤ `|l| + 1`（移头最多添一格）。 -/
theorem stepByEntry_left_len {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) :
    (stepByEntry U q a l r).left.length ≤ l.length + 1 := by
  unfold stepByEntry
  cases dirOfCode (entryOf U q a).dir with
  | stay => simp [TM.move]
  | right => cases r <;> simp [TM.move] <;> omega
  | left => cases l <;> simp [TM.move] <;> omega

/-- `stepByEntry` 的右带长度 ≤ `|r| + 1`。 -/
theorem stepByEntry_right_len {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) :
    (stepByEntry U q a l r).right.length ≤ r.length + 1 := by
  unfold stepByEntry
  cases dirOfCode (entryOf U q a).dir with
  | stay => simp [TM.move]
  | left => cases l <;> simp [TM.move] <;> omega
  | right => cases r <;> simp [TM.move] <;> omega

/-- `layOf` 的解码（`lay_decode` 的 `Ent` 抽象版）。 -/
theorem decLay_layOf (k w d : ℕ) (st sym di : ℕ) (L R : List (Option Bool))
    (hst : st + 1 < w) (hsym : sym + 1 < w) (hdi : di + 1 < w) (hw1 : 1 < w)
    (hd : 5 * w + 1 ≤ d)
    (hL : L.length + 1 < w) (hR : R.length + 1 < w) (hk : st < k) :
    decLay k w d (layOf w d ⟨st, sym, di⟩ L R)
      = some ⟨⟨st, hk⟩, L, decSym sym, R⟩ :=
  lay_decode k w d ⟨st, sym, di⟩ L R ⟨hst, hsym, hdi⟩ (by omega) hd hR hL hk

/-- 被模拟机那一步之后的布局（**全 `dir`**）：状态块 / 符号块取新配置，
`R`/`L` 段带子用 `stepByEntry` 算出的新左右带；`dir` 字段沿用原入口（解码不看它）。 -/
def layStep {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) : List (Option Bool) :=
  layOf w d
    ⟨((stepByEntry U q a l r).state : ℕ), ((stepByEntry U q a l r).head : ℕ), (entryOf U q a).dir⟩
    ((stepByEntry U q a l r).left.map e3) ((stepByEntry U q a l r).right.map e3)

/-- **`stay` 时 `layStep` 逐字 = `lay_run` 的输出**（于是 `copySpan4` 的 `run` 真给出它）。 -/
theorem layStep_stay {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ)
    (hdir : dirOfCode (entryOf U q a).dir = Dir.stay) :
    layStep U q a l r w d = layOf w d (entryOf U q a) (l.map e3) (r.map e3) := by
  unfold layStep stepByEntry
  rw [hdir]
  simp only [TM.move]

/-- **本段核心 ②：布局级一步，全 `dir`**——解码 `layStep` 出来的布局 = `stepByEntry`。 -/
theorem decLay_layStep {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a)) (hw : 4 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : l.length + 2 < w) (hr : r.length + 2 < w) :
    decLay k w d (layStep U q a l r w d)
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r)) := by
  have hdst : (((stepByEntry U q a l r).state : ℕ)) + 1 < w := by
    rw [stepByEntry_state]
    exact hif.1
  have hhead : (((stepByEntry U q a l r).head : ℕ)) + 1 < w := by
    have := (stepByEntry U q a l r).head.isLt
    omega
  have hLlen : (((stepByEntry U q a l r).left.map e3).length) + 1 < w := by
    rw [List.length_map]
    have := stepByEntry_left_len U q a l r
    omega
  have hRlen : (((stepByEntry U q a l r).right.map e3).length) + 1 < w := by
    rw [List.length_map]
    have := stepByEntry_right_len U q a l r
    omega
  rw [layStep, decLay_layOf k w d _ _ _ _ _ hdst hhead hif.2.2 (by omega) hd hLlen hRlen
    (stepByEntry U q a l r).state.isLt]
  refine congrArg some ?_
  rw [Cfg.mk.injEq]
  exact ⟨Fin.ext rfl, rfl, decSym_fin3 _, rfl⟩

/-- **全 `dir` 的布局级一步（本段交付 ④）**：带子 `mk4 :: (layStep …).map f3` 用标记锚定解码，
= `stepByEntry` 沿 `e3` 的像（与 `emb3` 逐字一致，见 `cfgSym_f3_e3`）。 -/
theorem simStepTape4 {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a)) (hw : 4 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : l.length + 2 < w) (hr : r.length + 2 < w) :
    decLay4 k w d (mk4 :: (layStep U q a l r w d).map f3)
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r)) := by
  rw [decLay4_map_f3, decLay_layStep U q a l r w d hif hw hd hl hr]

/-- **同一件事的直接写法**（与第 5b 段 `simStepTape_step` 逐字同型）：非停机时
`stepByEntry = U.step`（S3 `stepByEntry_eq`），于是「跑完五趟、解码出来的配置 = 被模拟机跑了一步」。 -/
theorem simStepTape4_step {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a)) (hw : 4 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : l.length + 2 < w) (hr : r.length + 2 < w)
    (hnh : ¬ U.halted ⟨q, l, a, r⟩) :
    decLay4 k w d (mk4 :: (layStep U q a l r w d).map f3)
      = some (cfgSym (fun s => e3 s) (U.step ⟨q, l, a, r⟩)) := by
  rw [simStepTape4 U q a l r w d hif hw hd hl hr, stepByEntry_eq U q a l r hnh]

/-- `cfgSym` 复合：先 `e3` 再 `f3` = 直接 `emb3`（`emb3` 下逐字一致的写法）。 -/
theorem cfgSym_comp {Q Γ Γ' Γ'' : Type} (f : Γ → Γ') (g : Γ' → Γ'') (c : Cfg Q Γ) :
    cfgSym g (cfgSym f c) = cfgSym (fun x => g (f x)) c := by
  simp only [cfgSym, List.map_map]
  rfl

/-- `emb3` 写法：`e3` 像再 `f3` 一次 = `emb3`（与 S5b 的 `cfgSym (fun x => e3 x)` 对型）。 -/
theorem cfgSym_f3_e3 {Q : Type} (c : Cfg Q (Fin 3)) :
    cfgSym f3 (cfgSym (fun s => e3 s) c) = cfgSym emb3 c := by
  cases c with
  | mk st l a r =>
    simp only [cfgSym, List.map_map]
    rw [show (f3 ∘ (fun s => e3 s)) = emb3 from funext (fun s => f3_e3 s), f3_e3]

/-- **`stay` 时机器级**：`copySpan4` 跑五趟（`5·roundSteps`）后，标记锚定解码
= `stepByEntry`（`dir = stay`）——这条左端是**真的机器 `run`**。 -/
theorem simStepTape4_machine {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a)) (hw : 4 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : l.length + 1 < w) (hr : r.length + 1 < w)
    (hdir : dirOfCode (entryOf U q a).dir = Dir.stay) :
    decLay4 k w d (mk4 :: PvsNP.UnivFinS4.tapeOf
        ((copySpan4 d).run (5 * roundSteps w d)
          (cfgSym f3 (layCfg w d (entryOf U q a) (l.map e3) (r.map e3)))))
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r)) := by
  have hrun : (copySpan4 d).run (5 * roundSteps w d)
      (cfgSym f3 (layCfg w d (entryOf U q a) (l.map e3) (r.map e3)))
      = cfgSym f3 ((copySpanTM d).run (5 * roundSteps w d)
          (layCfg w d (entryOf U q a) (l.map e3) (r.map e3))) := by
    unfold copySpan4
    exact (mapTM_run f3 dec4 (copySpanTM d) dec4_f3 _ _).symm
  rw [hrun, tapeOf_cfgSym, decLay4_map_f3]
  rw [lay_run w d (entryOf U q a) (l.map e3) (r.map e3) hif (by omega) hd
    (by simpa using hr) (by simpa using hl)]
  change decLay k w d (layOf w d (entryOf U q a) (l.map e3) (r.map e3))
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r))
  rw [decLay_layOf k w d (entryOf U q a).dst (entryOf U q a).sym (entryOf U q a).dir
    (l.map e3) (r.map e3) hif.1 (by have := (entryOf_bounds U q a).2.1; omega)
    hif.2.2 (by omega) hd (by simpa using hl) (by simpa using hr)
    (entryOf_bounds U q a).1]
  refine congrArg some ?_
  unfold stepByEntry
  rw [hdir]
  simp only [TM.move, cfgSym]
  rw [Cfg.mk.injEq]
  exact ⟨Fin.ext rfl, rfl,
    decSym_fin3 ⟨(entryOf U q a).sym, by have := (entryOf_bounds U q a).2.1; omega⟩, rfl⟩

/-! ## §5 `shiftLeft`：变长左移（**本段价值**）

`NOTES_L22_S5b.md` §4.3 的硬边界：「把长度无界的区段整体移一格」。

本节的机器 `shiftTM`（8 状态、4 符号）老老实实做这件事：

1. **右扫**：从左端起，一路右走到块尾的标记 `mk4`（`scan_run`）；
2. **回身**：踩上标记的那一步把游标送回块尾格；
3. **左搬**：携带搬一格往左走，**在标记上停**（`carry_run`）。

于是块 `b :: bs` 左移一格 = `bs ++ [␣]`，块的两端标记一字不动。两处终止判据都是标记
（右扫停在右标记、左搬停在左标记）——这正是 3 符号做不到的（`none`/`some` 只能标一处边界，
且不能「边移边认边界」）。 -/


/-- 「携带」状态：`carry v` = 状态号 `2 + v`。 -/
def carry (v : Sym4) : Fin 8 := ⟨2 + (v : ℕ), by have := v.isLt; omega⟩

theorem carry_val (v : Sym4) : ((carry v : Fin 8) : ℕ) = 2 + (v : ℕ) := rfl


/-- 变长左移机：8 状态（0 右扫、1 回身、2..5 携带 4 符号、6 接受、7 拒绝）。 -/
def shiftTM : TM (Fin 8) Sym4 where
  start := ⟨0, by omega⟩
  accept := ⟨6, by omega⟩
  reject := ⟨7, by omega⟩
  blank := sym0
  inp := fun _ => sym0
  δ := fun q a =>
    match (q : ℕ) with
    | 0 => if a = mk4 then (⟨1, by omega⟩, mk4, Dir.left)
           else (⟨0, by omega⟩, a, Dir.right)
    | 1 => (carry a, sym0, Dir.left)
    | 2 => if a = mk4 then (⟨6, by omega⟩, mk4, Dir.right)
           else (carry a, ⟨0, by omega⟩, Dir.left)
    | 3 => if a = mk4 then (⟨6, by omega⟩, mk4, Dir.right)
           else (carry a, ⟨1, by omega⟩, Dir.left)
    | 4 => if a = mk4 then (⟨6, by omega⟩, mk4, Dir.right)
           else (carry a, ⟨2, by omega⟩, Dir.left)
    | 5 => if a = mk4 then (⟨6, by omega⟩, mk4, Dir.right)
           else (carry a, ⟨3, by omega⟩, Dir.left)
    | _ => (⟨7, by omega⟩, a, Dir.stay)

theorem carry_ne_accept (v : Sym4) : carry v ≠ shiftTM.accept := by
  intro h
  have h2 : ((carry v : Fin 8) : ℕ) = 6 := by
    have h3 := congrArg Fin.val h
    simpa [shiftTM] using h3
  rw [carry_val] at h2
  omega

theorem carry_ne_reject (v : Sym4) : carry v ≠ shiftTM.reject := by
  intro h
  have h2 : ((carry v : Fin 8) : ℕ) = 7 := by
    have h3 := congrArg Fin.val h
    simpa [shiftTM] using h3
  rw [carry_val] at h2
  omega

/-- 非停机态（状态号不是 `6`/`7`）。 -/
theorem shiftTM_not_halted {q : Fin 8} (ha : q ≠ shiftTM.accept) (hr : q ≠ shiftTM.reject)
    (l : List Sym4) (a : Sym4) (r : List Sym4) :
    ¬ shiftTM.halted ⟨q, l, a, r⟩ := by
  intro h
  unfold TM.halted at h
  rcases h with h | h
  · exact ha h
  · exact hr h

/-- `shiftTM.δ (carry v) a` 的闭式（`v` 分 4 值）。 -/
theorem shiftTM_delta_carry (v : Sym4) (a : Sym4) :
    shiftTM.δ (carry v) a
      = if a = mk4 then (⟨6, by omega⟩, mk4, Dir.right)
        else (carry a, v, Dir.left) := by
  fin_cases v <;> simp only [carry, shiftTM]

theorem shiftTM_delta_zero (a : Sym4) :
    shiftTM.δ ⟨0, by omega⟩ a
      = if a = mk4 then (⟨1, by omega⟩, mk4, Dir.left)
        else (⟨0, by omega⟩, a, Dir.right) := rfl

theorem shiftTM_delta_one (a : Sym4) :
    shiftTM.δ ⟨1, by omega⟩ a = (carry a, sym0, Dir.left) := rfl

/-- 一步的通用展开。 -/
theorem shiftTM_step_of {q q' : Fin 8} {l : List Sym4} {a a' : Sym4} {r : List Sym4} {d : Dir}
    (hh : ¬ shiftTM.halted ⟨q, l, a, r⟩) (hd : shiftTM.δ q a = (q', a', d)) :
    shiftTM.step ⟨q, l, a, r⟩ = TM.move (M := shiftTM) q' l a' r d := by
  unfold TM.step
  rw [if_neg hh, hd]

/-- 状态 `0` 遇非标记：写下原符号、右移一格。 -/
theorem shiftTM_step0_sym {l r : List Sym4} {a : Sym4} (ha : a ≠ mk4) :
    shiftTM.step ⟨⟨0, by omega⟩, l, a, r⟩
      = ⟨⟨0, by omega⟩, a :: l, r.headD sym0, r.tailD []⟩ := by
  rw [shiftTM_step_of (shiftTM_not_halted (by decide) (by decide) l a r)
    (by rw [shiftTM_delta_zero, if_neg ha])]
  cases r with
  | nil => simp [TM.move, shiftTM, List.headD, List.tailD]
  | cons b r' => simp [TM.move, shiftTM, List.headD, List.tailD]

/-- 状态 `0` 遇标记：进状态 `1`、左移一格（左端无界：`l = []` 时长出一格 ␣）。 -/
theorem shiftTM_step0_mark {l : List Sym4} {r : List Sym4} :
    shiftTM.step ⟨⟨0, by omega⟩, l, mk4, r⟩
      = ⟨⟨1, by omega⟩, l.tailD [], l.headD sym0, mk4 :: r⟩ := by
  rw [shiftTM_step_of (shiftTM_not_halted (by decide) (by decide) l mk4 r)
    (by rw [shiftTM_delta_zero, if_pos rfl])]
  cases l with
  | nil => simp [TM.move, shiftTM, List.headD, List.tailD]
  | cons b l' => simp [TM.move, shiftTM, List.headD, List.tailD]

/-- 状态 `1`：把 ␣ 写到块尾格、携带原符号左移。 -/
theorem shiftTM_step1 {l : List Sym4} {a : Sym4} {r : List Sym4} :
    shiftTM.step ⟨⟨1, by omega⟩, l, a, r⟩
      = ⟨carry a, l.tailD [], l.headD sym0, sym0 :: r⟩ := by
  rw [shiftTM_step_of (shiftTM_not_halted (by decide) (by decide) l a r)
    (shiftTM_delta_one a)]
  cases l with
  | nil => simp [TM.move, shiftTM, List.headD, List.tailD]
  | cons b l' => simp [TM.move, shiftTM, List.headD, List.tailD]

/-- 携带态遇非标记：写下携带值、改携带为新读到者、左移一格。 -/
theorem shiftTM_step_carry_sym {v a : Sym4} {l r : List Sym4} (ha : a ≠ mk4) :
    shiftTM.step ⟨carry v, l, a, r⟩
      = ⟨carry a, l.tailD [], l.headD sym0, v :: r⟩ := by
  rw [shiftTM_step_of
    (shiftTM_not_halted (carry_ne_accept v) (carry_ne_reject v) l a r)
    (by rw [shiftTM_delta_carry, if_neg ha])]
  cases l with
  | nil => simp [TM.move, shiftTM, List.headD, List.tailD]
  | cons b l' => simp [TM.move, shiftTM, List.headD, List.tailD]

/-- 携带态遇标记：**停**（进接受态），写回标记、右移一格。 -/
theorem shiftTM_step_carry_mark {v : Sym4} {l : List Sym4} {r : List Sym4} :
    shiftTM.step ⟨carry v, l, mk4, r⟩
      = ⟨⟨6, by omega⟩, mk4 :: l, r.headD sym0, r.tailD []⟩ := by
  rw [shiftTM_step_of
    (shiftTM_not_halted (carry_ne_accept v) (carry_ne_reject v) l mk4 r)
    (by rw [shiftTM_delta_carry, if_pos rfl])]
  cases r with
  | nil => simp [TM.move, shiftTM, List.headD, List.tailD]
  | cons b r' => simp [TM.move, shiftTM, List.headD, List.tailD]

/-- **右扫**：从某格起一路右走到块尾标记，`|xs|+1` 步（终止判据 = 标记）。 -/
theorem scan_run (xs : List Sym4) (l : List Sym4) (a : Sym4) (rest : List Sym4)
    (ha : a ≠ mk4) (hxs : ∀ x ∈ xs, x ≠ mk4) :
    (shiftTM).run (xs.length + 1) ⟨⟨0, by omega⟩, l, a, xs ++ (mk4 :: rest)⟩
      = ⟨⟨0, by omega⟩, xs.reverse ++ (a :: l), mk4, rest⟩ := by
  induction xs generalizing l a with
  | nil =>
    show shiftTM.step ⟨⟨0, by omega⟩, l, a, mk4 :: rest⟩ = _
    rw [shiftTM_step0_sym ha]
    simp only [List.headD_cons, List.tailD_cons, List.reverse_nil, List.nil_append]
  | cons x xs ih =>
    have hx : x ≠ mk4 := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, y ≠ mk4 := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have hstep : shiftTM.step ⟨⟨0, by omega⟩, l, a, x :: (xs ++ (mk4 :: rest))⟩
        = ⟨⟨0, by omega⟩, a :: l, x, xs ++ (mk4 :: rest)⟩ := by
      rw [shiftTM_step0_sym ha]
      simp only [List.headD_cons, List.tailD_cons]
    show (shiftTM).run (xs.length + 1)
        (shiftTM.step ⟨⟨0, by omega⟩, l, a, x :: (xs ++ (mk4 :: rest))⟩) = _
    rw [hstep, ih (a :: l) x hx hxs']
    rw [List.reverse_cons]
    simp only [List.append_assoc, List.singleton_append]

/-- 一步 `tail`：`(u ++ [a]).tail = u.tail ++ [a]`（`u` 非空）。 -/
theorem tail_append_one {α : Type} {u : List α} {a : α} (hu : u ≠ []) :
    (u ++ [a]).tail = u.tail ++ [a] :=
  List.tail_append_singleton_of_ne_nil hu

/-- **左搬**（携带一格的左向遍历，**在标记上停**）：`cells.reverse ++ [a]` 段左移一格
（最右格填 `v`），标记与 `l₀` 一字不动。 -/
theorem carry_run (v a : Sym4) (cells l₀ X : List Sym4) (ha : a ≠ mk4)
    (hc : ∀ x ∈ cells, x ≠ mk4) :
    PvsNP.UnivFinS4.tapeOf ((shiftTM).run (cells.length + 2)
        ⟨carry v, cells ++ (mk4 :: l₀), a, X⟩)
      = l₀.reverse ++ mk4 :: (((cells.reverse ++ [a]).tail ++ [v]) ++ X) := by
  induction cells generalizing a v X with
  | nil =>
    have hstep1 : shiftTM.step ⟨carry v, mk4 :: l₀, a, X⟩ = ⟨carry a, l₀, mk4, v :: X⟩ := by
      rw [shiftTM_step_carry_sym ha]
      simp only [List.tailD_cons, List.headD_cons]
    have hstep2 : shiftTM.step ⟨carry a, l₀, mk4, v :: X⟩
        = ⟨⟨6, by omega⟩, mk4 :: l₀, v, X⟩ := by
      rw [shiftTM_step_carry_mark]
      simp only [List.headD_cons, List.tailD_cons]
    show PvsNP.UnivFinS4.tapeOf (shiftTM.step (shiftTM.step ⟨carry v, mk4 :: l₀, a, X⟩)) = _
    rw [hstep1, hstep2]
    simp only [PvsNP.UnivFinS4.tapeOf, List.reverse_cons, List.nil_append, List.cons_append,
      List.tail_cons, List.reverse_nil, List.append_assoc, List.singleton_append]
  | cons c cells ih =>
    have hc' : ∀ y ∈ cells, y ≠ mk4 := fun y hy => hc y (List.mem_cons_of_mem c hy)
    have hstep : shiftTM.step ⟨carry v, c :: (cells ++ (mk4 :: l₀)), a, X⟩
        = ⟨carry a, cells ++ (mk4 :: l₀), c, v :: X⟩ := by
      rw [shiftTM_step_carry_sym ha]
      simp only [List.tailD_cons, List.headD_cons]
    have hc_sym : c ≠ mk4 := hc c (by simp)
    have hih := ih (v := a) (a := c) (X := v :: X) hc_sym hc' 
    show PvsNP.UnivFinS4.tapeOf
        ((shiftTM).run (cells.length + 2)
          (shiftTM.step ⟨carry v, c :: (cells ++ (mk4 :: l₀)), a, X⟩)) = _
    rw [hstep, hih, List.reverse_cons,
      tail_append_one (u := cells.reverse ++ [c]) (by simp)]
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]

/-- 左搬的内容账：`u = bs'.reverse ++ [b]` 时，块（左视）= `u`，左移一格后拆掉头即 `bs'`。 -/
theorem shiftContent (b : Sym4) (bs' : List Sym4) :
    (((bs'.reverse ++ [b]).tailD []).reverse ++ [(bs'.reverse ++ [b]).headD sym0]).tail = bs' := by
  have hu : bs'.reverse ++ [b] ≠ [] := by simp
  have h1 : ((bs'.reverse ++ [b]).tailD ([] : List Sym4)).reverse ++ [(bs'.reverse ++ [b]).headD sym0]
      = (bs'.reverse ++ [b]).reverse := by
    cases h : bs'.reverse ++ [b] with
    | nil => exact absurd h hu
    | cons x xs =>
      simp only [List.tailD_cons, List.headD_cons, List.reverse_cons]
  rw [h1, List.reverse_append, List.reverse_singleton, List.reverse_reverse]
  rfl

/-- 两步拆分：`run (n+2) c = run n (step (step c))`（定义式）。 -/
theorem run_two {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 2) c = M.run n (M.step (M.step c)) := rfl

theorem tailD_append_one {α : Type} {u : List α} {a : α} (hu : u ≠ []) :
    (u ++ [a]).tailD [] = u.tailD [] ++ [a] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x xs => rfl

theorem headD_append_one {α : Type} {u : List α} {a d : α} (hu : u ≠ []) :
    (u ++ [a]).headD d = u.headD d := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x xs => rfl

/-- **块尾定位 + 回身 + 左搬**：从 `⟨0, bs.reverse ++ (b :: [mk4]), mk4, rest⟩` 起，
`|bs|+3` 步内把块 `b :: bs` 左移一格（终止判据：两处都是标记）。 -/
theorem back_run (b : Sym4) (bs rest : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    PvsNP.UnivFinS4.tapeOf ((shiftTM).run (bs.length + 3)
        ⟨⟨0, by omega⟩, bs.reverse ++ (b :: [mk4]), mk4, rest⟩)
      = mk4 :: ((bs ++ [sym0]) ++ (mk4 :: rest)) := by
  obtain rfl | ⟨bs', z, rfl⟩ := List.eq_nil_or_concat bs
  · -- bs = []
    have s1 : shiftTM.step ⟨⟨0, by omega⟩, [b, mk4], mk4, rest⟩
        = ⟨⟨1, by omega⟩, [mk4], b, mk4 :: rest⟩ := by
      rw [shiftTM_step0_mark]
      simp only [List.tailD_cons, List.headD_cons]
    have s2 : shiftTM.step ⟨⟨1, by omega⟩, [mk4], b, mk4 :: rest⟩
        = ⟨carry b, [], mk4, sym0 :: mk4 :: rest⟩ := by
      rw [shiftTM_step1]
      simp only [List.tailD_cons, List.headD_cons]
    have s3 : shiftTM.step ⟨carry b, [], mk4, sym0 :: mk4 :: rest⟩
        = ⟨⟨6, by omega⟩, [mk4], sym0, mk4 :: rest⟩ := by
      rw [shiftTM_step_carry_mark]
      simp only [List.tailD_cons, List.headD_cons]
    show PvsNP.UnivFinS4.tapeOf (shiftTM.step (shiftTM.step (shiftTM.step
      ⟨⟨0, by omega⟩, [b, mk4], mk4, rest⟩))) = _
    rw [s1, s2, s3]
    simp only [PvsNP.UnivFinS4.tapeOf, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.tail_cons, List.singleton_append, List.append_nil]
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
      -- `tailD [] = tail`
      cases h : u with
      | nil => exact absurd h hu_ne
      | cons y ys => rw [h] at hx; simpa [h] using hx
    have ha_u : u.headD sym0 ≠ mk4 := by
      cases hu' : u with
      | nil => exact absurd hu' hu_ne
      | cons x xs =>
        simp only [List.headD_cons]
        exact hmem x (by rw [hu']; simp)
    have hcfg : (bs' ++ [z]).reverse ++ (b :: [mk4]) = z :: (u ++ [mk4]) := by
      rw [List.reverse_append, List.reverse_singleton, hu_def]
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
    have s1 : shiftTM.step ⟨⟨0, by omega⟩, z :: (u ++ [mk4]), mk4, rest⟩
        = ⟨⟨1, by omega⟩, u ++ [mk4], z, mk4 :: rest⟩ := by
      rw [shiftTM_step0_mark]
      simp only [List.tailD_cons, List.headD_cons]
    have s2 : shiftTM.step ⟨⟨1, by omega⟩, u ++ [mk4], z, mk4 :: rest⟩
        = ⟨carry z, u.tailD [] ++ [mk4], u.headD sym0, sym0 :: mk4 :: rest⟩ := by
      rw [shiftTM_step1, tailD_append_one hu_ne, headD_append_one hu_ne (a := mk4) (d := sym0)]
    have hcarry := carry_run z (u.headD sym0) (u.tailD []) [] (sym0 :: mk4 :: rest) ha_u hc_u
    have h2s : shiftTM.step (shiftTM.step ⟨⟨0, by omega⟩, z :: (u ++ [mk4]), mk4, rest⟩)
        = ⟨carry z, u.tailD [] ++ [mk4], u.headD sym0, sym0 :: mk4 :: rest⟩ := by
      rw [s1, s2]
    rw [hcfg]
    have hlenu : (u.tailD ([] : List Sym4)).length = bs'.length := by
      have htu : (u.tailD ([] : List Sym4)).length = u.length - 1 := by
        obtain ⟨x, xs, hux⟩ : ∃ x xs, u = x :: xs := by
          cases hh : u with
          | nil => exact absurd hh hu_ne
          | cons x xs => exact ⟨x, xs, rfl⟩
        rw [hux]
        rfl
      have hu1 : u.length = bs'.length + 1 := by rw [hu_def]; simp
      omega
    rw [show (bs' ++ [z]).length + 3 = (u.tailD ([] : List Sym4)).length + 4 from by
      rw [hlenu]; simp only [List.length_append, List.length_singleton]]
    show PvsNP.UnivFinS4.tapeOf ((shiftTM).run (((u.tailD ([] : List Sym4)).length + 2) + 2)
      ⟨⟨0, by omega⟩, z :: (u ++ [mk4]), mk4, rest⟩) = _
    rw [run_two (M := shiftTM), h2s, hcarry, shiftContent b bs']
    try simp only [List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append,
      List.singleton_append]

/-- ★★★ **变长左移（本段价值）**：标记之间的块 `b :: bs` 左移一格 = `bs ++ [␣]`，
`2|bs|+4` 步内完成；块两端标记一字不动。**两处终止判据都是标记**（右扫停在右标记、
左搬停在左标记）——3 符号做不到（没有能同时标两处边界、又能边移边认的符号）。 -/
theorem shiftLeft_run (b : Sym4) (bs rest : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    PvsNP.UnivFinS4.tapeOf ((shiftTM).run (2 * (bs.length + 1) + 2)
        ⟨⟨0, by omega⟩, [mk4], b, bs ++ (mk4 :: rest)⟩)
      = mk4 :: ((bs ++ [sym0]) ++ (mk4 :: rest)) := by
  rw [show 2 * (bs.length + 1) + 2 = (bs.length + 1) + (bs.length + 3) from by omega,
    shiftTM.run_add, scan_run bs [mk4] b rest hb hbs]
  exact back_run b bs rest hb hbs

/-- **第 3 条成品名**：`shiftLeft`（= `shiftLeft_run`，机器级 `run` 陈述）。 -/
theorem shiftLeft (b : Sym4) (bs rest : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    PvsNP.UnivFinS4.tapeOf ((shiftTM).run (2 * (bs.length + 1) + 2)
        ⟨⟨0, by omega⟩, [mk4], b, bs ++ (mk4 :: rest)⟩)
      = mk4 :: ((bs ++ [sym0]) ++ (mk4 :: rest)) :=
  shiftLeft_run b bs rest hb hbs

/-! ## §6 镜像：`flipTM` / `mirCfg` —— 右移 = 左移的镜像

`shiftLeft_run` 只做「块左移一格」。右移（`dir = right` 侧要「`L` 段得头」）**不重推**：
把**带子反向**、`left`/`right` 对调、`Dir.left`/`Dir.right` 对调，机器行为逐字保持。
下面把这个镜像写成一般构造（不依赖 `Sym4`/`shiftTM`），于是 `shiftRight_run`
是 `shiftLeft_run` 的直接翻译（定理本身就是「镜像后的版式」）。 -/

/-- 方向反转（`left ↔ right`，`stay` 不动）。 -/
def dirFlip : Dir → Dir
  | .left => .right
  | .right => .left
  | .stay => .stay

theorem dirFlip_dirFlip (d : Dir) : dirFlip (dirFlip d) = d := by cases d <;> rfl

/-- 格局镜像：左右带对调（头格不动）。等价于把**物理带子反向**（`tapeOf_mirCfg`）。 -/
def mirCfg {Q Γ : Type} (c : Cfg Q Γ) : Cfg Q Γ := ⟨c.state, c.right, c.head, c.left⟩

theorem mirCfg_mirCfg {Q Γ : Type} (c : Cfg Q Γ) : mirCfg (mirCfg c) = c := by
  obtain ⟨st, l, a, r⟩ := c
  rfl

/-- 镜像后物理带子 = 原带子的反向。 -/
theorem tapeOf_mirCfg {Q Γ : Type} (c : Cfg Q Γ) :
    PvsNP.UnivFinS4.tapeOf (mirCfg c) = (PvsNP.UnivFinS4.tapeOf c).reverse := by
  obtain ⟨st, l, a, r⟩ := c
  simp only [mirCfg, PvsNP.UnivFinS4.tapeOf, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.reverse_reverse, List.nil_append, List.singleton_append,
    List.append_assoc]

/-- 移头与镜像交换：`mirCfg (move s l a r d) = move s r a l (dirFlip d)`。 -/
theorem move_mirCfg {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) : mirCfg (M.move s l a r d) = M.move s r a l (dirFlip d) := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- 机器镜像：状态集/停机态/空白/输入映射全不变，只把每次转移的方向反转。 -/
def flipTM {Q Γ : Type} (M : TM Q Γ) : TM Q Γ where
  start := M.start
  accept := M.accept
  reject := M.reject
  blank := M.blank
  inp := M.inp
  δ := fun q a =>
    match M.δ q a with
    | (q', a', d) => (q', a', dirFlip d)

/-- 镜像机的 `move` = 原机的 `move`（`move` 只看 `blank`，而 `flipTM` 不动 `blank`）。 -/
theorem flipTM_move {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) : (flipTM M).move s l a r d = M.move s l a r d := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- **一步交换**：`(flipTM M).step (mirCfg c) = mirCfg (M.step c)`。 -/
theorem flipTM_step {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (flipTM M).step (mirCfg c) = mirCfg (M.step c) := by
  obtain ⟨st, l, a, r⟩ := c
  by_cases hc : M.halted (⟨st, l, a, r⟩ : Cfg Q Γ)
  · have hh : (flipTM M).halted (mirCfg (⟨st, l, a, r⟩ : Cfg Q Γ)) := hc
    rw [TM.step, if_pos hh, TM.step, if_pos hc]
  · have hh : ¬ (flipTM M).halted (mirCfg (⟨st, l, a, r⟩ : Cfg Q Γ)) := hc
    rw [TM.step, if_neg hh, TM.step, if_neg hc]
    cases hδ : M.δ st a with
    | mk q' p =>
      obtain ⟨a', d⟩ := p
      have hδ' : (flipTM M).δ st a = (q', a', dirFlip d) := by simp only [flipTM, hδ]
      have eL : (mirCfg (⟨st, l, a, r⟩ : Cfg Q Γ)).left = r := rfl
      have eR : (mirCfg (⟨st, l, a, r⟩ : Cfg Q Γ)).right = l := rfl
      have eS : (mirCfg (⟨st, l, a, r⟩ : Cfg Q Γ)).state = st := rfl
      have eH : (mirCfg (⟨st, l, a, r⟩ : Cfg Q Γ)).head = a := rfl
      rw [eS, eH, eL, eR, hδ']
      show (flipTM M).move q' r a' l (dirFlip d) = mirCfg (M.move q' l a' r d)
      rw [flipTM_move]
      exact (move_mirCfg M q' l a' r d).symm

/-- **`n` 步交换**：镜像机的 `n` 步 = 原机 `n` 步的镜像。 -/
theorem flipTM_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    (flipTM M).run n (mirCfg c) = mirCfg (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show (flipTM M).run n ((flipTM M).step (mirCfg c)) = mirCfg (M.run n (M.step c))
    rw [flipTM_step, ih]

/-- 右移机 = 左移机的镜像（同一个 8 状态表，方向全反）。 -/
abbrev rshiftTM : TM (Fin 8) Sym4 := flipTM shiftTM

/-- ★ **变长右移（`shiftLeft_run` 的镜像）**：从「头格在块首 `b`、右邻是右标记」的起手格局
出发，`2|bs|+4` 步内把两块标记之间的内容**整体右移一格**（最左填 `␣`、最右格的值被挤出），
块两端标记一字不动。结果写成「左移结果的**反向**」——因为镜像机跑的就是反向带子
（`tapeOf_mirCfg`）：`reverse (mk4 :: (bs ++ [␣]) ++ mk4 :: rest)`，
即 `rest.reverse ++ mk4 :: (␣ :: bs.reverse) ++ [mk4]`。 -/
theorem shiftRight_run (b : Sym4) (bs rest : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    PvsNP.UnivFinS4.tapeOf ((rshiftTM).run (2 * (bs.length + 1) + 2)
        ⟨⟨0, by omega⟩, bs ++ (mk4 :: rest), b, [mk4]⟩)
      = (mk4 :: ((bs ++ [sym0]) ++ (mk4 :: rest))).reverse := by
  have hrun := flipTM_run shiftTM (2 * (bs.length + 1) + 2)
    (⟨⟨0, by omega⟩, [mk4], b, bs ++ (mk4 :: rest)⟩ : Cfg (Fin 8) Sym4)
  rw [show (⟨⟨0, by omega⟩, bs ++ (mk4 :: rest), b, [mk4]⟩ : Cfg (Fin 8) Sym4)
      = mirCfg ⟨⟨0, by omega⟩, [mk4], b, bs ++ (mk4 :: rest)⟩ from rfl]
  rw [hrun, tapeOf_mirCfg, shiftLeft_run b bs rest hb hbs]

end UnivFinS6
end PvsNP
