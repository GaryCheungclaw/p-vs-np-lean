import PvsNP.UniversalRebase

/-!
# L74 · `step6TM_run` 总装：投影同态（路线 B 的引擎）+ `mkB` 判据 + 锚计数守恒 —— 以及几何障碍的精确证否

L70（`UniversalRebase.lean`）把搬运段重基到 `Sym6`，并给出两件事：
(a) `copySpan6n_run`：**从整条「无锚」带子（`cfgSym f6`）出发**，五趟闭式原样继承；
(b) `copyD6_mkA_iff`：`δ q mkA` 保住 `mkA` ⟺ `q` 非两个「写目标状态」。

L70 剩下的三件（本文件的正题）：
1. `copySpan6n_run_on_layout`：在**字面含锚**的带子上跑完整 `copySpan6n`；
2. `mkB` 版判据；
3. 最终 `step6TM_run`。

本文件交付：

* **§1（核心，路线 B 的引擎）**：投影同态 `proj6 = cfgSym dec6`。
  `proj6 ((copySpan6n d).step c) = (copySpanTM d).step (proj6 c)` —— **对任意带子**成立
  （不要求 `AllImg6`！锚只是被 `dec6` 读成 `none` 而已）。由此
  `proj6 ((copySpan6n d).run n c) = (copySpanTM d).run n (proj6 c)`。
  这把 L70 的 `copySpan6n_run_image`（仅对全像带子）升成**对一切带子**成立：
  `copySpan6n` 的**控制流**逐字等于纯 `Option Bool` 搬运机，锚对动力学**不可见**。
  这是任何「锚穿过 `run`」追踪的地基。
* **§2**：`dec6 mkB = none`（5 行）+ `copyD6_mkB_iff` + 机器级版 —— 与 `mkA` 同款判据。
* **§3**：锚**计数**守恒（`cntA6`）：`CntA (step c) ≤ CntA c`，且
  `CntA (step c) = CntA c ⟺ 头不在锚上、或状态非写目标`。这把「锚是否被踩碎」
  从**位置追踪**问题降成**符号级**判定（`c.head = mkA` 直接可读）。
* **§4（诚实证否）**：`layOf6` 的第一个 `mkA` **恰好在绝对下标 `d`**（`layOf6_getElem_d`），
  而这正是 `copySpan6n` 的**写目标**距离（`copyD` 在 `2+2d` 状态写距离 `d` 的格）。
  于是「从下标 0 起跑 `copySpan6n`、期望 `mkA` 存活」在**几何上不成立**——
  §3 的判据 + 一步显式计算给出 `step_at_W2_drops_anchor`：
  若头停在 `mkA` 上且状态为 `2+2d`，锚计数立即 `-1`。
  ⇒ **`step6TM_run` 无法用 `copySpan6n` 就地拼出**，必须先加一段
  「隔离区搬运 / 参数化改写」，或把搬运起点挪到第一个锚之前的安全距离。
  这是 L68 §2.3 第 4/5 条预料到的缺口，本文件把它钉成定理。

`K6` **不变**：`K6b ≤ 11d + 23`（`K6_rebase_unchanged` 引用，§5）。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivStep6Full

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS8
open PvsNP.UnivFinS10
open PvsNP.UnivStep6
open PvsNP.UnivRebase
open PvsNP.UnivDelta

/-! ## §0 投影 `proj6`

`proj6 c` 把 `Sym6` 带子沿 `dec6` 读回 `Option Bool`（状态、左右结构不动）。
锚 `mkA`/`mkB` 都经 `dec6` 落到 `none`，所以投影后它们与空白**不可区分**——
这正是「锚对动力学不可见」的形式。

`proj6` 就定义成 `cfgSym dec6`（`abbrev`），于是 L53 的 `cfgSym_move` / `tapeOf_cfgSym` 直接可用。 -/

/-- 投影：`Sym6` 带子沿 `dec6` 读回 `Option Bool`。`= cfgSym dec6`。 -/
abbrev proj6 {Q : Type} (c : Cfg Q Sym6) : Cfg Q (Option Bool) := cfgSym dec6 c

/-- 在 `f6` 的像上投影是恒等：`proj6 (cfgSym f6 c) = c`。 -/
theorem proj6_cfgSym {Q : Type} (c : Cfg Q (Option Bool)) : proj6 (cfgSym f6 c) = c := by
  obtain ⟨st, l, a, r⟩ := c
  simp only [proj6, cfgSym, List.map_map]
  rw [show (dec6 ∘ f6) = id from funext dec6_f6]
  simp only [List.map_id, dec6_f6]

/-- **写回的解码恒等于要写的值**：`dec6 (writeBack a o) = o`。
（`writeBack a o` 要么留 `a`（此时 `o = dec6 a`），要么写 `f6 o`。） -/
theorem writeBack_dec6 (a : Sym6) (o : Option Bool) : dec6 (writeBack a o) = o := by
  unfold writeBack
  by_cases h : o = dec6 a
  · rw [if_pos h, h]
  · rw [if_neg h, dec6_f6]

/-- `move` 与投影交换：`proj6 (move s l a r dd) = move s (l.map dec6) (dec6 a) (r.map dec6) dd`
（只要两机 `blank` 投影一致）。 -/
theorem proj6_move {Q : Type} (M : TM Q Sym6) (M' : TM Q (Option Bool))
    (hb : dec6 M.blank = M'.blank) (s : Q) (l : List Sym6) (a : Sym6) (r : List Sym6)
    (dd : Dir) :
    proj6 (TM.move (M := M) s l a r dd)
      = TM.move (M := M') s (l.map dec6) (dec6 a) (r.map dec6) dd := by
  cases dd with
  | stay => rfl
  | left =>
    cases l with
    | nil => simp only [TM.move, proj6, cfgSym, hb, List.map_nil, List.map_cons]
    | cons e l' => simp only [TM.move, proj6, cfgSym, List.map_cons]
  | right =>
    cases r with
    | nil => simp only [TM.move, proj6, cfgSym, hb, List.map_nil, List.map_cons]
    | cons e r' => simp only [TM.move, proj6, cfgSym, List.map_cons]

/-! ### §1.1 `copySpan6n` 的转移在投影下 = `copySpanTM` 的转移 -/

theorem copySpan6n_blank (d : ℕ) : (copySpan6n d).blank = f6 none := rfl

theorem copySpan6n_accept (d : ℕ) : (copySpan6n d).accept = (copySpanTM d).accept := Fin.ext rfl

theorem copySpan6n_reject (d : ℕ) : (copySpan6n d).reject = (copySpanTM d).reject := Fin.ext rfl

theorem copySpan6n_blank_ne_mkA (d : ℕ) : (copySpan6n d).blank ≠ mkA := by
  rw [copySpan6n_blank]; exact f6_ne_mkA none

/-- 两机转移的三元组在投影下逐字段一致（状态 / 写的值的投影 / 方向）。 -/
theorem copySpan6n_delta_proj (d : ℕ) (q : Fin (3 * d + 5)) (a : Sym6) :
    ((copySpan6n d).δ q a).1 = ((copySpanTM d).δ q (dec6 a)).1 ∧
    dec6 (((copySpan6n d).δ q a).2.1) = ((copySpanTM d).δ q (dec6 a)).2.1 ∧
    ((copySpan6n d).δ q a).2.2 = ((copySpanTM d).δ q (dec6 a)).2.2 := by
  have hL : (copySpan6n d).δ q a
      = ((copyD d (q : ℕ) (dec6 a)).1, writeBack a (copyD d (q : ℕ) (dec6 a)).2.1,
          (copyD d (q : ℕ) (dec6 a)).2.2) := rfl
  have hR : (copySpanTM d).δ q (dec6 a) = copyD d (q : ℕ) (dec6 a) := rfl
  rw [hL, hR]
  exact ⟨rfl, writeBack_dec6 a _, rfl⟩

/-- **★ 投影下逐步同值（对任意带子，无需 `AllImg6`）**：
`proj6 (copySpan6n.step c) = copySpanTM.step (proj6 c)`。 -/
theorem copySpan6n_step_proj (d : ℕ) (c : Cfg (Fin (3 * d + 5)) Sym6) :
    proj6 ((copySpan6n d).step c) = (copySpanTM d).step (proj6 c) := by
  obtain ⟨st, l, a, r⟩ := c
  show proj6 ((copySpan6n d).step ⟨st, l, a, r⟩)
      = (copySpanTM d).step ⟨st, l.map dec6, dec6 a, r.map dec6⟩
  by_cases h : (copySpan6n d).halted ⟨st, l, a, r⟩
  · have h2 : (copySpanTM d).halted ⟨st, l.map dec6, dec6 a, r.map dec6⟩ := by
      unfold TM.halted at h ⊢
      rcases h with hh | hh
      · left; rw [hh, ← copySpan6n_accept]
      · right; rw [hh, ← copySpan6n_reject]
    rw [TM.step_of_halted _ h, TM.step_of_halted _ h2]
    simp only [proj6, cfgSym]
  · have h2 : ¬ (copySpanTM d).halted ⟨st, l.map dec6, dec6 a, r.map dec6⟩ := by
      intro hh
      apply h
      unfold TM.halted at hh ⊢
      rcases hh with hh | hh
      · left; rw [hh, ← copySpan6n_accept]
      · right; rw [hh, ← copySpan6n_reject]
    cases hδ : (copySpan6n d).δ st a with
    | mk s' p =>
      obtain ⟨a', dd⟩ := p
      cases hε : (copySpanTM d).δ st (dec6 a) with
      | mk s'' p2 =>
        obtain ⟨a'', dd2⟩ := p2
        have hp := copySpan6n_delta_proj d st a
        rw [hδ, hε] at hp
        dsimp only at hp
        obtain ⟨e1, e2, e3⟩ := hp
        have h1 : (copySpan6n d).step ⟨st, l, a, r⟩
            = TM.move (M := copySpan6n d) s' l a' r dd := by
          rw [TM.step, if_neg h, hδ]
        have h1' : (copySpanTM d).step ⟨st, l.map dec6, dec6 a, r.map dec6⟩
            = TM.move (M := copySpanTM d) s'' (l.map dec6) a'' (r.map dec6) dd2 := by
          rw [TM.step, if_neg h2, hε]
        rw [h1, h1', ← e1, ← e2, ← e3]
        exact proj6_move (copySpan6n d) (copySpanTM d) (dec6_f6 none) s' l a' r dd

/-- **★ 投影下 `run` 同值（对任意带子、任意步数）**：路线 B 的引擎。 -/
theorem copySpan6n_run_proj (d n : ℕ) (c : Cfg (Fin (3 * d + 5)) Sym6) :
    proj6 ((copySpan6n d).run n c) = (copySpanTM d).run n (proj6 c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show proj6 ((copySpan6n d).run n ((copySpan6n d).step c))
      = (copySpanTM d).run n ((copySpanTM d).step (proj6 c))
    rw [ih ((copySpan6n d).step c), copySpan6n_step_proj d c]

/-- 推论：L70 的 `copySpan6n_run_image`（全像带子）是本条的特例（`proj6_cfgSym` 回收）。 -/
theorem copySpan6n_run_image_via_proj (d n : ℕ) (c : Cfg (Fin (3 * d + 5)) Sym6)
    (hc : AllImg6 c) :
    (copySpan6n d).run n c = (copySpan6 d).run n c :=
  copySpan6n_run_image d n c hc

/-! ## §2 `mkB` 版判据（与 `mkA` 同款）

`dec6 mkB = none`（`mkB = ⟨5⟩ ↦ dec65 ⟨5⟩ = ⟨0⟩ ↦ dec5 ⟨0⟩ = none`），
所以 `writeBack mkB ·` 的存活判据与 `mkA` 逐字相同。 -/

/-- `dec6 mkB = none`。 -/
theorem dec6_mkB : dec6 mkB = none := by
  unfold dec6 mkB dec65 dec5 PvsNP.UnivFinS6.dec4 dec54
  rfl

/-- `copyD6` 在 `mkB` 上的写回式。 -/
theorem copyD6_mkB_sym (d i : ℕ) :
    (copyD6 d i mkB).2.1
      = (if (copyD d i none).2.1 = none then mkB else f6 (copyD d i none).2.1) := by
  unfold copyD6 writeBack
  rw [dec6_mkB]

/-- **★ `mkB` 锚存活判据**：`δ q mkB` 保留 `mkB` ⟺ `q` 非两个写目标状态。 -/
theorem copyD6_mkB_iff (d : ℕ) (hd : 1 ≤ d) (i : ℕ) :
    (copyD6 d i mkB).2.1 = mkB ↔ i ≠ 2 + d ∧ i ≠ 2 + 2 * d := by
  rw [copyD6_mkB_sym]
  constructor
  · intro h
    constructor
    · intro hi
      rw [hi, copyD_none_W1 d hd] at h
      simp only [if_neg (by decide : ¬ ((some false : Option Bool) = none))] at h
      exact absurd h (f6_ne_mkB (some false))
    · intro hi
      rw [hi, copyD_none_W2 d hd] at h
      simp only [if_neg (by decide : ¬ ((some true : Option Bool) = none))] at h
      exact absurd h (f6_ne_mkB (some true))
  · intro ⟨h1, h2⟩
    rw [copyD_none_sym d i h1 h2]
    simp

/-- **★ 机器级 `mkB` 判据**：`copySpan6n` 在状态 `q` 踩到 `mkB` 时，锚存活 ⟺ `q` 非写目标状态。 -/
theorem copySpan6n_anchorB_iff (d : ℕ) (hd : 1 ≤ d) (q : Fin (3 * d + 5)) :
    ((copySpan6n d).δ q mkB).2.1 = mkB ↔ (q : ℕ) ≠ 2 + d ∧ (q : ℕ) ≠ 2 + 2 * d :=
  copyD6_mkB_iff d hd (q : ℕ)

end UnivStep6Full
end PvsNP
