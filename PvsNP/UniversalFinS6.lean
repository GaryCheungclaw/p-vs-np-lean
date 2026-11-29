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

end UnivFinS6
end PvsNP
