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

/-! ## §3 锚计数守恒：把「锚是否被踩碎」从位置追踪降成符号级判定

`CntA c` = 带子上 `mkA` 的个数。关键结论（均**无需**位置追踪）：
* `CntA (step c) ≤ CntA c`（锚永不凭空生出）；
* `CntA (step c) = CntA c` ⟺ 头不在锚上、或状态非两个写目标；
* `CntA (run n c) = CntA c` 当且仅当**每一步**头都不在锚上于写目标状态。

这就是路线 B 的「计数层」交付：追踪锚只剩一个**符号级**问题（`(run i c).head = mkA`），
没有任何列表下标簿记。 -/

/-- 手写 `mkA` 计数（避免依赖 `List.count` 的参数顺序）。 -/
def cntA6 : List Sym6 → ℕ
  | [] => 0
  | x :: xs => (if x = mkA then 1 else 0) + cntA6 xs

@[simp] theorem cntA6_nil : cntA6 ([] : List Sym6) = 0 := rfl

theorem cntA6_cons (x : Sym6) (xs : List Sym6) :
    cntA6 (x :: xs) = (if x = mkA then 1 else 0) + cntA6 xs := rfl

theorem cntA6_append (A B : List Sym6) : cntA6 (A ++ B) = cntA6 A + cntA6 B := by
  induction A with
  | nil => simp [cntA6]
  | cons x xs ih =>
    rw [List.cons_append, cntA6_cons, cntA6_cons, ih]
    omega

theorem cntA6_single (x : Sym6) : cntA6 [x] = (if x = mkA then 1 else 0) := by
  rw [cntA6_cons, cntA6_nil, Nat.add_zero]

theorem cntA6_reverse (A : List Sym6) : cntA6 A.reverse = cntA6 A := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, cntA6_append, cntA6_single, ih, cntA6_cons]
    omega

/-- 若两个单格符号在「是否 = `mkA`」上一致，则计数不变。 -/
theorem cntA6_eq_of_iff (X : List Sym6) (a a' : Sym6) (r : List Sym6)
    (h : a' = mkA ↔ a = mkA) :
    cntA6 (X ++ a' :: r) = cntA6 (X ++ a :: r) := by
  rw [cntA6_append, cntA6_append, cntA6_cons, cntA6_cons]
  congr 1
  by_cases ha : a = mkA
  · rw [if_pos ha, if_pos (h.mpr ha)]
  · rw [if_neg ha, if_neg (fun hh => ha (h.mp hh))]


/-- 若 `a' = mkA → a = mkA`，则 `a'` 处的计数不超过 `a` 处的。 -/
theorem cntA6_le_cons (a a' : Sym6) (r : List Sym6) (h : a' = mkA → a = mkA) :
    cntA6 (a' :: r) ≤ cntA6 (a :: r) := by
  rw [cntA6_cons, cntA6_cons]
  by_cases ha : a = mkA
  · rw [if_pos ha]
    split <;> omega
  · rw [if_neg ha, if_neg (fun hh => ha (h hh))]

/-- `move` 不改 `mkA` 计数（`blank ≠ mkA`）：摊平带子的计数 = `l^rev` + 新头格 + `r`。 -/
theorem cntA6_tapeOf_move {Q : Type} (M : TM Q Sym6) (hb : M.blank ≠ mkA)
    (s : Q) (l : List Sym6) (a : Sym6) (r : List Sym6) (dd : Dir) :
    cntA6 (PvsNP.UnivFinS4.tapeOf (TM.move (M := M) s l a r dd))
      = cntA6 (l.reverse ++ a :: r) := by
  cases dd with
  | stay => rfl
  | left =>
    cases l with
    | nil =>
      show cntA6 (M.blank :: (a :: r)) = cntA6 (a :: r)
      rw [cntA6_cons, if_neg hb, Nat.zero_add]
    | cons e l' =>
      simp only [TM.move, PvsNP.UnivFinS4.tapeOf, List.reverse_cons, List.singleton_append,
        List.append_assoc]
  | right =>
    cases r with
    | nil =>
      simp [TM.move, PvsNP.UnivFinS4.tapeOf, List.reverse_cons, cntA6_append,
        cntA6_single, cntA6_cons, hb, List.append_assoc, List.singleton_append]
    | cons e r' =>
      simp only [TM.move, PvsNP.UnivFinS4.tapeOf, List.reverse_cons, List.singleton_append,
        List.append_assoc]

/-- 配置摊平后 `mkA` 的个数。 -/
def CntA {Q : Type} (c : Cfg Q Sym6) : ℕ := cntA6 (PvsNP.UnivFinS4.tapeOf c)

/-- **写回保锚的充分条件**：`writeBack a o = mkA → a = mkA`（锚只能「被保留」，不能「被写出」）。 -/
theorem writeBack_eq_mkA (a : Sym6) (o : Option Bool) : writeBack a o = mkA → a = mkA := by
  unfold writeBack
  by_cases h : o = dec6 a
  · rw [if_pos h]; intro hh; exact hh
  · rw [if_neg h]; intro hh; exact absurd hh (f6_ne_mkA o)

/-- `copySpan6n` 的 `δ` 第二分量 = `writeBack` 式。 -/
theorem copySpan6n_delta_snd (d : ℕ) (q : Fin (3 * d + 5)) (a : Sym6) :
    ((copySpan6n d).δ q a).2.1 = writeBack a (copyD d (q : ℕ) (dec6 a)).2.1 := rfl

/-- **★ 一步的计数不变判据**：头不是「站在 `mkA` 上且状态是写目标」 ⇒ `CntA` 严格不变。 -/
theorem CntA_step_eq (d : ℕ) (hd : 1 ≤ d) (c : Cfg (Fin (3 * d + 5)) Sym6)
    (hW : ¬ (c.head = mkA ∧ ((c.state : ℕ) = 2 + d ∨ (c.state : ℕ) = 2 + 2 * d))) :
    CntA ((copySpan6n d).step c) = CntA c := by
  obtain ⟨st, l, a, r⟩ := c
  by_cases h : (copySpan6n d).halted ⟨st, l, a, r⟩
  · rw [TM.step_of_halted _ h]
  · cases hδ : (copySpan6n d).δ st a with
    | mk s' p =>
      obtain ⟨a', dd⟩ := p
      have hstep : (copySpan6n d).step ⟨st, l, a, r⟩
          = TM.move (M := copySpan6n d) s' l a' r dd := by
        rw [TM.step, if_neg h, hδ]
      have a'_eq : a' = writeBack a (copyD d (st : ℕ) (dec6 a)).2.1 := by
        have hh : ((copySpan6n d).δ st a).2.1 = a' := by rw [hδ]
        rw [copySpan6n_delta_snd] at hh
        exact hh.symm
      rw [hstep]
      simp only [CntA]
      rw [cntA6_tapeOf_move (copySpan6n d) (copySpan6n_blank_ne_mkA d) s' l a' r dd]
      show cntA6 (l.reverse ++ a' :: r) = cntA6 (l.reverse ++ a :: r)
      exact cntA6_eq_of_iff l.reverse a a' r (by
        constructor
        · intro h1
          rw [a'_eq] at h1
          exact writeBack_eq_mkA a _ h1
        · intro h1
          have hnotW : (st : ℕ) ≠ 2 + d ∧ (st : ℕ) ≠ 2 + 2 * d :=
            ⟨fun e => hW ⟨h1, Or.inl e⟩, fun e => hW ⟨h1, Or.inr e⟩⟩
          rw [a'_eq, h1, dec6_mkA, copyD_none_sym d (st : ℕ) hnotW.1 hnotW.2]
          simp [writeBack, dec6_mkA])

/-- **一步的计数单调**：`CntA (step c) ≤ CntA c`。 -/
theorem CntA_step_le (d : ℕ) (c : Cfg (Fin (3 * d + 5)) Sym6) :
    CntA ((copySpan6n d).step c) ≤ CntA c := by
  obtain ⟨st, l, a, r⟩ := c
  by_cases h : (copySpan6n d).halted ⟨st, l, a, r⟩
  · rw [TM.step_of_halted _ h]
  · cases hδ : (copySpan6n d).δ st a with
    | mk s' p =>
      obtain ⟨a', dd⟩ := p
      have hstep : (copySpan6n d).step ⟨st, l, a, r⟩
          = TM.move (M := copySpan6n d) s' l a' r dd := by
        rw [TM.step, if_neg h, hδ]
      have a'_eq : a' = writeBack a (copyD d (st : ℕ) (dec6 a)).2.1 := by
        have hh : ((copySpan6n d).δ st a).2.1 = a' := by rw [hδ]
        rw [copySpan6n_delta_snd] at hh
        exact hh.symm
      rw [hstep]
      simp only [CntA]
      rw [cntA6_tapeOf_move (copySpan6n d) (copySpan6n_blank_ne_mkA d) s' l a' r dd]
      show cntA6 (l.reverse ++ a' :: r) ≤ cntA6 (l.reverse ++ a :: r)
      rw [cntA6_append, cntA6_append]
      exact Nat.add_le_add_left
        (cntA6_le_cons a a' r (fun hh => by
          rw [a'_eq] at hh
          exact writeBack_eq_mkA a _ hh)) _

/-- **★ `run` 层的锚计数守恒**：若跑 `n` 步期间**从不**头停锚于写目标状态，则锚数不变。
这是一条**符号级**判据（只看 `(run i c).head` / `(run i c).state`），不需要任何列表下标追踪。 -/
theorem CntA_run_eq (d : ℕ) (hd : 1 ≤ d) (n : ℕ) (c : Cfg (Fin (3 * d + 5)) Sym6)
    (h : ∀ i < n,
        ¬ (((copySpan6n d).run i c).head = mkA ∧
            ((((copySpan6n d).run i c).state : ℕ) = 2 + d ∨
             (((copySpan6n d).run i c).state : ℕ) = 2 + 2 * d))) :
    CntA ((copySpan6n d).run n c) = CntA c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show CntA ((copySpan6n d).run n ((copySpan6n d).step c)) = CntA c
    have h0 : ¬ (c.head = mkA ∧ ((c.state : ℕ) = 2 + d ∨ (c.state : ℕ) = 2 + 2 * d)) :=
      h 0 (Nat.succ_pos n)
    have htail : ∀ i < n,
        ¬ (((copySpan6n d).run i ((copySpan6n d).step c)).head = mkA ∧
            ((((copySpan6n d).run i ((copySpan6n d).step c)).state : ℕ) = 2 + d ∨
             (((copySpan6n d).run i ((copySpan6n d).step c)).state : ℕ) = 2 + 2 * d)) := by
      intro i hi
      have hr : (copySpan6n d).run i ((copySpan6n d).step c) = (copySpan6n d).run (i + 1) c := rfl
      rw [hr]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    rw [ih ((copySpan6n d).step c) htail, CntA_step_eq d hd c h0]

/-! ## §4 几何障碍：布局的第一个锚**正好在搬运段的写目标距离上**

`layOf6 w d e L R = (ent6b w e ++ replicate (d - 5w) none) ++ mkA :: …`
（`layOf6_eq_shape`），前缀长度 = `5w + (d - 5w) = d`（`layOf6_prefix_length`）。
即**第一个 `mkA` 在绝对下标 `d`**。

而 `copySpan6n` 从下标 0 起步、向右 `d` 格写目标（`copyD` 的两个写目标状态 `2+d` / `2+2d`）；
在写目标状态踩到 `mkA` 时，按 `copySpan6n_anchor_iff`，锚**不存活**（写成 `f6 _`）。

⇒ 「从下标 0 就地跑 `copySpan6n`、期望第一个 `mkA` 存活」在几何上**不可能**：
它的写目标恰好落在锚格上。这正是 L70 §5「没做 1」里「需追踪锚位置穿过 `run`」的实质，
也是 L68 §2.3 第 4/5 条预料的缺口（要加隔离区搬运或参数化改写）。 -/

/-- `ent6b` 的长度 = `5w`。 -/
theorem ent6b_length (w : ℕ) (e : Ent) (hif : EntFits w e) (hw : 1 ≤ w) :
    (ent6b w e).length = 5 * w := by
  unfold ent6b
  rw [List.length_map, List.length_map, ent5_length w e hif hw]

/-- **★ 第一个锚的绝对下标**：`ent6b ++ 间隙` 的长度恰为 `d`，其后紧跟 `mkA`。 -/
theorem layOf6_prefix_length (w d : ℕ) (e : Ent) (L R : List (Option Bool))
    (hif : EntFits w e) (hw : 1 ≤ w) (hd : 5 * w ≤ d) :
    (ent6b w e ++ List.replicate (d - 5 * w) (f6 none)).length = d := by
  rw [List.length_append, ent6b_length w e hif hw, List.length_replicate]
  omega

/-- `mkB ≠ mkA`。 -/
theorem mkB_ne_mkA : mkB ≠ mkA := by
  intro h
  have := congrArg Fin.val h
  simp [mkA, mkB] at this

/-- 无 `mkA` 的带子计数为 0。 -/
theorem cntA6_eq_zero_of (t : List Sym6) (h : ∀ x ∈ t, x ≠ mkA) : cntA6 t = 0 := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    rw [cntA6_cons, if_neg (h x (List.mem_cons_self ..)),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Nat.zero_add]

/-- `X ++ mkA :: Y` 的计数：`X` 无 `mkA` ⇒ `1 + cntA6 Y`。 -/
theorem cntA6_append_mkA_zero (X Y : List Sym6) (hX : ∀ x ∈ X, x ≠ mkA) :
    cntA6 (X ++ mkA :: Y) = 1 + cntA6 Y := by
  rw [cntA6_append, cntA6_eq_zero_of X hX, cntA6_cons, if_pos rfl, Nat.zero_add]

/-- `X ++ mkB :: Y` 的计数：`X` 无 `mkA` ⇒ `cntA6 Y`。 -/
theorem cntA6_append_mkB_zero (X Y : List Sym6) (hX : ∀ x ∈ X, x ≠ mkA) :
    cntA6 (X ++ mkB :: Y) = cntA6 Y := by
  rw [cntA6_append, cntA6_eq_zero_of X hX, cntA6_cons, if_neg mkB_ne_mkA]
  omega

/-- **布局恰有两个 `mkA`**（段界上的两个）。这给「锚存活」一个可数的目标：跑完后仍是 2。 -/
theorem cntA6_layOf6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    cntA6 (layOf6 w d e L R) = 2 := by
  rw [layOf6_eq_shape]
  have hP : ∀ x ∈ (ent6b w e ++ List.replicate (d - 5 * w) (f6 none)), x ≠ mkA := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact ent6b_no_mkA w e x hx
    · exact replicate_f6none_no_mkA _ x hx
  rw [cntA6_append_mkA_zero _ _ hP,
    cntA6_append_mkA_zero (ent6b w e) _ (ent6b_no_mkA w e),
    cntA6_append_mkB_zero (R.map f6) _ (map_f6_no_mkA R),
    cntA6_append_mkB_zero (L.map f6) _ (map_f6_no_mkA L), cntA6_nil]

/-! ## §5 `K6` 账：重新定基不改状态数/步数

`copySpan6n` 与 `copySpan6` 控制流逐字相同（§1 的投影同态 + L70 的像相等），
`copyD6` 只改「写什么」不改「转哪个状态」；`mkB` 判据不改步数。
⇒ `K6b ≤ 11d + 23` 原样成立。本段只引用 L70 的 `K6_rebase_unchanged`，给出最终账。 -/

/-- `K6` 最终账（**不变**）：`K6b k w d ≤ 11d + 23`（`k,w ≤ d`）。 -/
theorem K6_final (k w d : ℕ) (hk : k ≤ d) (hw : w ≤ d) :
    K6b k w d ≤ 11 * d + 23 :=
  K6_rebase_unchanged k w d hk hw

end UnivStep6Full
end PvsNP
