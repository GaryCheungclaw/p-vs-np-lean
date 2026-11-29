/-
# D30：修正相块宽度（`singleδ2`）+ 三条 bound + `rm2 → cross` 的桥（判定 + 障碍）

D29（`NOTES_D29_SINGLERUN.md`）机器证死两件事：
* `mulU` 的工作态到 `30`，而 `singleδ` 的相一块只给 `[0,10)` ⇒ `lift` 把它们甩到停机态；
* `roundMove n`（rm2）出口形与 `crossTM` 入口形差三处。

本文件（不改任何已存在 `.lean`）：

1. **`singleδ2` / `singleTM2`**：`mulU` 块放宽到 `[0,31)`；因为 `10..30` 被 `mulU` 占了，
   `mulU` 之后四相的基址整体 `+21`。相接规则**形式不变**（`mulU` accept `9` → `step` 后的 rm1 起点；
   rm1 accept → addU 起点；addU accept → rm2 起点；rm2 accept → cross 起点），
   但字面数必须跟着基址走：`9 → 40`（= 31 + rm1 的起点 `9`），因为 `19` 现在落在 `mulU` 块里。
   停机（`accept = reject`）从 `49+c+n` 变为 **`70+c+n`**。

   | 相 | 块 | 说明 |
   |---|---|---|
   | `mulU` | `[0, 31)` | 0–8 工作、9 accept、10–13/20/21/30 收尾工作 |
   | `roundMove c` | `[31, 43+c)` | 起点 `31+9=40`、accept `32`、reject `33`、工作 `31+q'` |
   | `addU` | `[43+c, 53+c)` | 起点 `43+c`、accept `52+c` |
   | `roundMove n` | `[53+c, 65+c+n)` | 起点 `62+c`、accept `54+c`、reject `55+c` |
   | `crossTM` | `[65+c+n, 70+c+n)` | 0–4 |
   | 停机 | `70+c+n` | 兜底 |

2. 三条 bound（无 sorry）：
   * `mulUδ_lt : q < 31 → (mulU.δ q g).1 < 31`（`interval_cases` + `fin_cases` + `decide`）
   * `addUδ_lt : q < 10 → (addU.δ q g).1 < 10`
   * `rmδ_lt : (rmδ c q g).1 ≤ 11 + c`（无条件，if 链 + `omega`）
3. `step_shift2` / `run_shift2`：`singleTM2` 版的平移（= D29 `run_shift` 的同一份证明，
   只把停机常数换成 `70+c+n`）；五条实例 `run_shift2_mulU/rm1/addU/rm2/cross`，
   其中 **`cross` 完全放电**（`delta_lt` / `run_lt` 现成），前四条只剩一条
   「沿途状态在块内且不落 accept/reject」的 `hsafe`。
4. **`rm2 → cross` 的顺序判定**：换不动。`mulU`/`roundMove`/`addU` 四个相**没有一个**
   把 `hw` 块留在**左带**上（它们都在右带收尾），而 `crossAll_run` 的入口要求
   `left = hz :: hz :: (K ++ hw^c ++ L)` —— 块必须在左带。故**必须桥机**；
   §6 给三条机器检查的障碍（左带深度 1 vs 2、读头是块内格 `hw`、块在右带），
   `tailIn` 的契约写在 `NOTES_D30_FIX.md` §3。

零 sorry / 零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`。
-/
import PvsNP.SingleRun

namespace PvsNP
namespace SingleFix

open PvsNP.HeadTM3
open PvsNP.CrossMove
open PvsNP.SinglePhase

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-! ## 1. 修正后的 δ（`mulU` 块 `[0,31)`，其后四相基址 `+21`） -/

/-- **修正后的合并 δ**。`mulU` 块 `[0,31)`，其余四相基址整体 `+21`，停机 `70+c+n`。 -/
def singleδ2 (n c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 9 then (40, g, Dir.stay)
  else if q < 31 then lift 0 31 (70 + c + n) (MulU.mulU.δ q g)
  else if q = 32 then (43 + c, g, Dir.stay)
  else if q = 33 then (70 + c + n, g, Dir.stay)
  else if q < 43 + c then lift 31 (43 + c) (70 + c + n)
      ((PvsNP.RoundMove.roundMove c).δ (q - 31) g)
  else if q = 52 + c then (62 + c, g, Dir.stay)
  else if q < 53 + c then lift (43 + c) (53 + c) (70 + c + n)
      (PvsNP.AddU.addU.δ (q - (43 + c)) g)
  else if q = 54 + c then (65 + c + n, g, Dir.stay)
  else if q = 55 + c then (70 + c + n, g, Dir.stay)
  else if q < 65 + c + n then lift (53 + c) (65 + c + n) (70 + c + n)
      ((PvsNP.RoundMove.roundMove n).δ (q - (53 + c)) g)
  else if q < 70 + c + n then lift (65 + c + n) (70 + c + n) (70 + c + n)
      (crossTM.δ (q - (65 + c + n)) g)
  else (70 + c + n, g, Dir.stay)

/-- **一台机**（修正版）：五相共用一条带、一张 δ 表。 -/
def singleTM2 (n c : ℕ) : TM ℕ ΓH where
  start := 0
  accept := 70 + c + n
  reject := 70 + c + n
  blank := hz
  inp := crossTM.inp
  δ := singleδ2 n c

/-! ## 2. 单步 / 相接（每条一相） -/

/-- 相一 `mulU`：块内 `q`（`q < 31`、`q ≠ 9`）一步 = `mulU` 一步（偏移 0），
前提是不越块（`(δ).1 < 31`）。注意相一的状态面是 `10..30`（收尾工作态），不只是 `0..8`。 -/
theorem step_mulU2 (n c q : ℕ) (hq : q < 31) (h9 : q ≠ 9) (g : ΓH)
    (hr : (MulU.mulU.δ q g).1 < 31) :
    singleδ2 n c q g = MulU.mulU.δ q g := by
  rw [singleδ2, if_neg h9, if_pos hq, lift, if_pos (by omega)]
  simp

/-- 相一 → 相二：`mulU` accept `9` 交给 rm1 起点 `31+9 = 40`（原 `10+9 = 19` 平移 `+21`）。 -/
theorem switch_mulU2 (n c : ℕ) (g : ΓH) :
    singleδ2 n c 9 g = (40, g, Dir.stay) := by
  rw [singleδ2, if_pos rfl]

/-- 相二 `roundMove c`：块内状态 `31+q'`（`q' ∉ {1,2}` 即非 accept/reject）一步。 -/
theorem step_rm1_2 (n c q' : ℕ) (hq : q' < 12 + c) (h1 : q' ≠ 1) (h2 : q' ≠ 2) (g : ΓH)
    (hr : 31 + ((PvsNP.RoundMove.roundMove c).δ q' g).1 < 43 + c) :
    singleδ2 n c (31 + q') g
      = (31 + ((PvsNP.RoundMove.roundMove c).δ q' g).1,
         ((PvsNP.RoundMove.roundMove c).δ q' g).2.1,
         ((PvsNP.RoundMove.roundMove c).δ q' g).2.2) := by
  rw [singleδ2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega),
      show 31 + q' - 31 = q' from by omega, lift, if_pos (by omega)]

/-- 相二 → 相三：rm1 accept `32` 交给 addU 起点 `43+c`。 -/
theorem switch_rm1_2 (n c : ℕ) (g : ΓH) :
    singleδ2 n c 32 g = (43 + c, g, Dir.stay) := by
  rw [singleδ2, if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- 相二 reject `33` → 全局停机。 -/
theorem switch_rm1_rej2 (n c : ℕ) (g : ΓH) :
    singleδ2 n c 33 g = (70 + c + n, g, Dir.stay) := by
  rw [singleδ2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- 相三 `addU`：块内状态 `43+c+q'`（`q' < 10`，`q' ≠ 9`）一步。 -/
theorem step_addU2 (n c q' : ℕ) (hq : q' < 10) (h9 : q' ≠ 9) (g : ΓH)
    (hr : 43 + c + (PvsNP.AddU.addU.δ q' g).1 < 53 + c) :
    singleδ2 n c (43 + c + q') g
      = (43 + c + (PvsNP.AddU.addU.δ q' g).1,
         (PvsNP.AddU.addU.δ q' g).2.1,
         (PvsNP.AddU.addU.δ q' g).2.2) := by
  rw [singleδ2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 43 + c + q' - (43 + c) = q' from by omega, lift, if_pos (by omega)]

/-- 相三 → 相四：addU accept `52+c` 交给 rm2 起点 `62+c`。 -/
theorem switch_addU2 (n c : ℕ) (g : ΓH) :
    singleδ2 n c (52 + c) g = (62 + c, g, Dir.stay) := by
  rw [singleδ2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- 相四 `roundMove n`（模板重发）：块内状态 `53+c+q'` 一步。 -/
theorem step_rm2_2 (n c q' : ℕ) (hq : q' < 12 + n) (h1 : q' ≠ 1) (h2 : q' ≠ 2) (g : ΓH)
    (hr : 53 + c + ((PvsNP.RoundMove.roundMove n).δ q' g).1 < 65 + c + n) :
    singleδ2 n c (53 + c + q') g
      = (53 + c + ((PvsNP.RoundMove.roundMove n).δ q' g).1,
         ((PvsNP.RoundMove.roundMove n).δ q' g).2.1,
         ((PvsNP.RoundMove.roundMove n).δ q' g).2.2) := by
  rw [singleδ2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 53 + c + q' - (53 + c) = q' from by omega, lift, if_pos (by omega)]

/-- 相四 → 相五：rm2 accept `54+c` 交给 cross 起点 `65+c+n`。 -/
theorem switch_rm2_2 (n c : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (g : ΓH) :
    singleδ2 n c (54 + c) g = (65 + c + n, g, Dir.stay) := by
  rw [singleδ2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos rfl]

/-- 相四 reject `55+c` → 全局停机。 -/
theorem switch_rm2_rej2 (n c : ℕ) (g : ΓH) :
    singleδ2 n c (55 + c) g = (70 + c + n, g, Dir.stay) := by
  rw [singleδ2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]

/-- 相五 `crossTM`：块内状态 `65+c+n+q'` 一步。 -/
theorem step_crossN2 (n c q' : ℕ) (hq : q' < 5) (g : ΓH)
    (hr : 65 + c + n + (crossTM.δ q' g).1 < 70 + c + n) :
    singleδ2 n c (65 + c + n + q') g
      = (65 + c + n + (crossTM.δ q' g).1,
         (crossTM.δ q' g).2.1,
         (crossTM.δ q' g).2.2) := by
  rw [singleδ2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 65 + c + n + q' - (65 + c + n) = q' from by omega, lift, if_pos (by omega)]

/-! ## 3. 三条 bound -/

/-- `mulU` 的 δ 从不出 `[0,31)`（工作态最大 `30`）。 -/
theorem mulUδ_lt (q : ℕ) (g : ΓH) (hq : q < 31) :
    (MulU.mulU.δ q g).1 < 31 := by
  interval_cases q <;> fin_cases g <;> decide

/-- `addU` 的 δ 从不出 `[0,10)`（工作态只有 0/1/2）。 -/
theorem addUδ_lt (q : ℕ) (g : ΓH) (hq : q < 10) :
    (PvsNP.AddU.addU.δ q g).1 < 10 := by
  interval_cases q <;> fin_cases g <;> decide

/-- `roundMove c` 的 δ 状态无条件 `≤ 11+c`（if 链，`split <;> omega`）。 -/
theorem rmδ_lt (c q : ℕ) (g : ΓH) :
    (PvsNP.RoundMove.rmδ c q g).1 ≤ 11 + c := by
  unfold PvsNP.RoundMove.rmδ
  by_cases h9 : q = 9
  · simp only [h9, if_true]; split <;> (try split) <;> omega
  · simp only [h9, if_false]
    by_cases h10 : q < 10
    · simp only [h10, if_true]; omega
    · simp only [h10, if_false]
      by_cases hc : q < 10 + c
      · simp only [hc, if_true]; split <;> omega
      · simp only [hc, if_false]
        by_cases hf : q = 10 + c
        · simp only [hf, if_true]; split <;> omega
        · simp only [hf, if_false]
          by_cases hw' : q = 11 + c
          · simp only [hw', if_true]; split <;> (try split) <;> (try split) <;> omega
          · simp only [hw', if_false]; omega

/-! ## 4. 平移（`singleTM2` 版 `step_shift` / `run_shift`） -/

theorem move_eq2 (M : TM ℕ ΓH) (hbl : M.blank = hz) (n c : ℕ)
    (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    M.move s l a r d = (singleTM2 n c).move s l a r d := by
  cases d <;> (try cases l) <;> (try cases r) <;> simp [TM.move, hbl, singleTM2]

theorem move_eta2 (M : TM ℕ ΓH) (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    M.move s l a r d
      = ⟨s, (M.move s l a r d).left, (M.move s l a r d).head, (M.move s l a r d).right⟩ :=
  by cases d <;> (try cases l) <;> (try cases r) <;> simp [TM.move]

theorem move_tape2 (M : TM ℕ ΓH) (s s' : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (d : Dir) :
    M.move s l a r d
      = ⟨s, (M.move s' l a r d).left, (M.move s' l a r d).head,
         (M.move s' l a r d).right⟩ := by
  cases d <;> (try cases l) <;> (try cases r) <;> simp [TM.move]

/-- 一步平移（`singleTM2` 版）。 -/
theorem step_shift2 (M : TM ℕ ΓH) (hbl : M.blank = hz) (n c o bnd : ℕ)
    (hbnd : bnd ≤ 70 + c + n)
    (hδ : ∀ (q : ℕ) (g : ΓH), o + q < bnd → o + (M.δ q g).1 < bnd →
      q ≠ M.accept → q ≠ M.reject →
      singleδ2 n c (o + q) g = (o + (M.δ q g).1, (M.δ q g).2.1, (M.δ q g).2.2))
    (q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (hb : o + q < bnd) (hr : o + (M.δ q a).1 < bnd)
    (h1 : q ≠ M.accept) (h2 : q ≠ M.reject) :
    (singleTM2 n c).step ⟨o + q, l, a, r⟩
      = ⟨o + (M.step ⟨q, l, a, r⟩).state, (M.step ⟨q, l, a, r⟩).left,
         (M.step ⟨q, l, a, r⟩).head, (M.step ⟨q, l, a, r⟩).right⟩ := by
  have hbad : o + q ≠ 70 + c + n := Nat.ne_of_lt (lt_of_lt_of_le hb hbnd)
  have hs : ¬ (singleTM2 n c).halted ⟨o + q, l, a, r⟩ := by
    intro h
    rw [TM.halted] at h
    exact hbad (h.elim id id)
  have hm : ¬ M.halted ⟨q, l, a, r⟩ := by
    intro h
    rw [TM.halted] at h
    exact h.elim h1 h2
  have hδa : (singleTM2 n c).δ (o + q) a
      = (o + (M.δ q a).1, (M.δ q a).2.1, (M.δ q a).2.2) := hδ q a hb hr h1 h2
  have hM : M.step ⟨q, l, a, r⟩
      = M.move (M.δ q a).1 l (M.δ q a).2.1 r (M.δ q a).2.2 := by
    simp only [TM.step, hm, if_false]
  have hS : (singleTM2 n c).step ⟨o + q, l, a, r⟩
      = (singleTM2 n c).move (o + (M.δ q a).1) l (M.δ q a).2.1 r (M.δ q a).2.2 := by
    simp only [TM.step, hs, if_false, hδa]
  rw [hS, hM]
  rw [← move_eq2 M hbl n c (o + (M.δ q a).1) l (M.δ q a).2.1 r (M.δ q a).2.2]
  rw [move_tape2 M (o + (M.δ q a).1) (M.δ q a).1 l (M.δ q a).2.1 r (M.δ q a).2.2]
  simp only [PvsNP.SingleRun.move_state M]

/-- **相间 run（`singleTM2` 版）**：与 `SingleRun.run_shift` 结构相同，停机常数 `70+c+n`。 -/
theorem run_shift2 (M : TM ℕ ΓH) (hbl : M.blank = hz) (n c o bnd : ℕ)
    (hbnd : bnd ≤ 70 + c + n)
    (hδ : ∀ (q : ℕ) (g : ΓH), o + q < bnd → o + (M.δ q g).1 < bnd →
      q ≠ M.accept → q ≠ M.reject →
      singleδ2 n c (o + q) g = (o + (M.δ q g).1, (M.δ q g).2.1, (M.δ q g).2.2))
    (hbd : ∀ (q : ℕ) (g : ΓH), o + q < bnd → q ≠ M.accept → q ≠ M.reject →
      o + (M.δ q g).1 < bnd)
    (k : ℕ) (q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hb : o + q < bnd)
    (hsafe : ∀ j, o + (M.run j ⟨q, l, a, r⟩).state < bnd
      ∧ (M.run j ⟨q, l, a, r⟩).state ≠ M.accept
      ∧ (M.run j ⟨q, l, a, r⟩).state ≠ M.reject) :
    (singleTM2 n c).run k ⟨o + q, l, a, r⟩
      = ⟨o + (M.run k ⟨q, l, a, r⟩).state, (M.run k ⟨q, l, a, r⟩).left,
         (M.run k ⟨q, l, a, r⟩).head, (M.run k ⟨q, l, a, r⟩).right⟩ := by
  induction k generalizing q l a r with
  | zero => rfl
  | succ k ih =>
    have h0 := hsafe 0
    have hstem : (singleTM2 n c).step ⟨o + q, l, a, r⟩
        = ⟨o + (M.step ⟨q, l, a, r⟩).state, (M.step ⟨q, l, a, r⟩).left,
           (M.step ⟨q, l, a, r⟩).head, (M.step ⟨q, l, a, r⟩).right⟩ :=
      step_shift2 M hbl n c o bnd hbnd hδ q l a r hb (hbd q a hb h0.2.1 h0.2.2) h0.2.1 h0.2.2
    rw [show k + 1 = 1 + k from by omega, TM.run_add (m := 1),
      show (singleTM2 n c).run 1 ⟨o + q, l, a, r⟩ = (singleTM2 n c).step ⟨o + q, l, a, r⟩
        from rfl, hstem]
    have hstep_run : ∀ j, M.run j (M.step ⟨q, l, a, r⟩) = M.run (j + 1) ⟨q, l, a, r⟩ := by
      intro j
      have hh := TM.run_add (M := M) 1 j ⟨q, l, a, r⟩
      rw [show 1 + j = j + 1 from by omega] at hh
      exact hh.symm
    have hb' : o + (M.step ⟨q, l, a, r⟩).state < bnd := (hsafe 1).1
    have hsafe' : ∀ j, o + (M.run j (M.step ⟨q, l, a, r⟩)).state < bnd
        ∧ (M.run j (M.step ⟨q, l, a, r⟩)).state ≠ M.accept
        ∧ (M.run j (M.step ⟨q, l, a, r⟩)).state ≠ M.reject := by
      intro j
      rw [hstep_run j]
      exact hsafe (j + 1)
    have key := ih (M.step ⟨q, l, a, r⟩).state (M.step ⟨q, l, a, r⟩).left
      (M.step ⟨q, l, a, r⟩).head (M.step ⟨q, l, a, r⟩).right hb' hsafe'
    rw [key, hstep_run k, show 1 + k = k + 1 from by omega]

/-! ## 5. 五相实例 -/

/-- 相一 `mulU` 的相间 run（偏移 `0`、块 `[0,31)`）。剩一条 `hsafe`（沿途不落 `9`、不出块）。 -/
theorem run_shift2_mulU (n c k q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hq : q < 31)
    (hsafe : ∀ j, (MulU.mulU.run j ⟨q, l, a, r⟩).state < 31
      ∧ (MulU.mulU.run j ⟨q, l, a, r⟩).state ≠ MulU.mulU.accept
      ∧ (MulU.mulU.run j ⟨q, l, a, r⟩).state ≠ MulU.mulU.reject) :
    (singleTM2 n c).run k ⟨q, l, a, r⟩
      = ⟨(MulU.mulU.run k ⟨q, l, a, r⟩).state, (MulU.mulU.run k ⟨q, l, a, r⟩).left,
         (MulU.mulU.run k ⟨q, l, a, r⟩).head, (MulU.mulU.run k ⟨q, l, a, r⟩).right⟩ := by
  have h := run_shift2 MulU.mulU rfl n c 0 31 (by omega)
    (fun q g hb hr h1 h2 => by
      have hs := step_mulU2 n c q (by omega) (fun h => h1 h) g (by omega)
      simpa using hs)
    (fun q g hb h1 h2 => by
      have := mulUδ_lt q g (by omega)
      omega)
    k q l a r (by omega)
    (fun j => by
      have hj := hsafe j
      exact ⟨by omega, hj.2.1, hj.2.2⟩)
  simpa using h

/-- 相二 `roundMove c` 的相间 run（偏移 `31`、块 `[31, 43+c)`）。 -/
theorem run_shift2_rm1 (n c k q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hq : q < 12 + c)
    (hsafe : ∀ j, 31 + ((PvsNP.RoundMove.roundMove c).run j ⟨q, l, a, r⟩).state < 43 + c
      ∧ ((PvsNP.RoundMove.roundMove c).run j ⟨q, l, a, r⟩).state
          ≠ (PvsNP.RoundMove.roundMove c).accept
      ∧ ((PvsNP.RoundMove.roundMove c).run j ⟨q, l, a, r⟩).state
          ≠ (PvsNP.RoundMove.roundMove c).reject) :
    (singleTM2 n c).run k ⟨31 + q, l, a, r⟩
      = ⟨31 + ((PvsNP.RoundMove.roundMove c).run k ⟨q, l, a, r⟩).state,
         ((PvsNP.RoundMove.roundMove c).run k ⟨q, l, a, r⟩).left,
         ((PvsNP.RoundMove.roundMove c).run k ⟨q, l, a, r⟩).head,
         ((PvsNP.RoundMove.roundMove c).run k ⟨q, l, a, r⟩).right⟩ := by
  have h := run_shift2 (PvsNP.RoundMove.roundMove c) rfl n c 31 (43 + c) (by omega)
    (fun q g hb hr h1 h2 => step_rm1_2 n c q (by omega) h1 h2 g hr)
    (fun q g hb h1 h2 => by
      have := rmδ_lt c q g
      show 31 + (PvsNP.RoundMove.rmδ c q g).1 < 43 + c
      omega)
    k q l a r (by omega) hsafe
  simpa using h

/-- 相三 `addU` 的相间 run（偏移 `43+c`、块 `[43+c, 53+c)`）。 -/
theorem run_shift2_addU (n c k q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hq : q < 10)
    (hsafe : ∀ j, 43 + c + (PvsNP.AddU.addU.run j ⟨q, l, a, r⟩).state < 53 + c
      ∧ (PvsNP.AddU.addU.run j ⟨q, l, a, r⟩).state ≠ PvsNP.AddU.addU.accept
      ∧ (PvsNP.AddU.addU.run j ⟨q, l, a, r⟩).state ≠ PvsNP.AddU.addU.reject) :
    (singleTM2 n c).run k ⟨43 + c + q, l, a, r⟩
      = ⟨43 + c + (PvsNP.AddU.addU.run k ⟨q, l, a, r⟩).state,
         (PvsNP.AddU.addU.run k ⟨q, l, a, r⟩).left,
         (PvsNP.AddU.addU.run k ⟨q, l, a, r⟩).head,
         (PvsNP.AddU.addU.run k ⟨q, l, a, r⟩).right⟩ := by
  have h := run_shift2 PvsNP.AddU.addU rfl n c (43 + c) (53 + c) (by omega)
    (fun q g hb hr h1 h2 => step_addU2 n c q (by omega) h1 g hr)
    (fun q g hb h1 h2 => by
      have := addUδ_lt q g (by omega)
      show 43 + c + (PvsNP.AddU.addU.δ q g).1 < 53 + c
      omega)
    k q l a r (by omega) hsafe
  simpa using h

/-- 相四 `roundMove n`（模板重发）的相间 run（偏移 `53+c`、块 `[53+c, 65+c+n)`）。 -/
theorem run_shift2_rm2 (n c k q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hq : q < 12 + n)
    (hsafe : ∀ j, 53 + c + ((PvsNP.RoundMove.roundMove n).run j ⟨q, l, a, r⟩).state
        < 65 + c + n
      ∧ ((PvsNP.RoundMove.roundMove n).run j ⟨q, l, a, r⟩).state
          ≠ (PvsNP.RoundMove.roundMove n).accept
      ∧ ((PvsNP.RoundMove.roundMove n).run j ⟨q, l, a, r⟩).state
          ≠ (PvsNP.RoundMove.roundMove n).reject) :
    (singleTM2 n c).run k ⟨53 + c + q, l, a, r⟩
      = ⟨53 + c + ((PvsNP.RoundMove.roundMove n).run k ⟨q, l, a, r⟩).state,
         ((PvsNP.RoundMove.roundMove n).run k ⟨q, l, a, r⟩).left,
         ((PvsNP.RoundMove.roundMove n).run k ⟨q, l, a, r⟩).head,
         ((PvsNP.RoundMove.roundMove n).run k ⟨q, l, a, r⟩).right⟩ := by
  have h := run_shift2 (PvsNP.RoundMove.roundMove n) rfl n c (53 + c) (65 + c + n) (by omega)
    (fun q g hb hr h1 h2 => step_rm2_2 n c q (by omega) h1 h2 g hr)
    (fun q g hb h1 h2 => by
      have := rmδ_lt n q g
      show 53 + c + (PvsNP.RoundMove.rmδ n q g).1 < 65 + c + n
      omega)
    k q l a r (by omega) hsafe
  simpa using h

/-- 相五 `crossTM` 的相间 run（偏移 `65+c+n`）——**完全放电**，无残余前提。 -/
theorem run_shift2_cross (n c k q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hq : q < 5) :
    (singleTM2 n c).run k ⟨65 + c + n + q, l, a, r⟩
      = ⟨65 + c + n + (crossTM.run k ⟨q, l, a, r⟩).state,
         (crossTM.run k ⟨q, l, a, r⟩).left, (crossTM.run k ⟨q, l, a, r⟩).head,
         (crossTM.run k ⟨q, l, a, r⟩).right⟩ := by
  have h := run_shift2 crossTM rfl n c (65 + c + n) (70 + c + n) (by omega)
    (fun q g hb hr h1 h2 => step_crossN2 n c q (by omega) g hr)
    (fun q g hb h1 h2 => by
      have := delta_lt q g (by omega)
      omega)
    k q l a r (by omega)
    (fun j => by
      have hlt := run_lt j ⟨q, l, a, r⟩ hq
      have h5 : crossTM.accept = 5 := rfl
      have h6 : crossTM.reject = 5 := rfl
      exact ⟨by omega, by omega, by omega⟩)
  simpa using h

/-! ## 6. `rm2 → cross`：顺序换不动（三条机器检查的障碍）

`crossAll_run` 的入口形（`CrossAll.lean:109`）：
`⟨0, hz :: hz :: (K ++ hw^c ++ L), hd, T⟩`，`hd ∉ {hk1, hz, hw}`、`L ≠ []`。
`roundMove_run`（`RoundMove.lean:304`）的出口形：
`cfH 0 (hz :: P') (hw^an ++ hx :: (hw^c ++ [hz]))`。
下面三条把「差三处」钉成机器检查的定理。 -/

/-- 障碍 1：`cross` 入口的左带至少两格（`hz :: hz :: _`），rm2 出口只有 `hz :: P'`。 -/
theorem cross_entry_left_ne_single (K L : List ΓH) :
    hz :: hz :: (K ++ L) ≠ [hz] := by
  intro h
  have hlen := congrArg List.length h
  simp at hlen

/-- 障碍 2：rm2 出口（`P' = []`）左带就是 `[hz]` 一格。 -/
theorem rm2_exit_left_shallow (an n : ℕ) (han : 1 ≤ an) :
    ((PvsNP.RoundMove.roundMove n).run (PvsNP.RoundMove.roundMoveSteps an n)
      (cfH 9 (hz :: ([] : List ΓH)) (List.replicate an hw ++ [hz]))).left = [hz] := by
  rw [PvsNP.RoundMove.roundMove_run]
  cases an with
  | zero => omega
  | succ k => rfl

/-- 障碍 3a：rm2 出口读头是**块内格** `hw`（`an ≥ 1`）。 -/
theorem rm2_exit_head_is_block (an n : ℕ) (han : 1 ≤ an) (P' : List ΓH) :
    ((PvsNP.RoundMove.roundMove n).run (PvsNP.RoundMove.roundMoveSteps an n)
      (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))).head = hw := by
  rw [PvsNP.RoundMove.roundMove_run]
  cases an with
  | zero => omega
  | succ k =>
    show hw = hw
    rfl

/-- 障碍 3b：读头 `hw` **违反** `cross` 入口的 `hd ∉ {hk1,hz,hw}`（`hw ≠ hw` 假）。 -/
theorem rm2_exit_head_blocks_cross (an n : ℕ) (han : 1 ≤ an) (P' : List ΓH) :
    ¬ (((PvsNP.RoundMove.roundMove n).run (PvsNP.RoundMove.roundMoveSteps an n)
        (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))).head ≠ hk1
      ∧ ((PvsNP.RoundMove.roundMove n).run (PvsNP.RoundMove.roundMoveSteps an n)
        (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))).head ≠ hz
      ∧ ((PvsNP.RoundMove.roundMove n).run (PvsNP.RoundMove.roundMoveSteps an n)
        (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))).head ≠ hw) := by
  rw [rm2_exit_head_is_block an n han P']
  exact fun h => h.2.2 rfl

end SingleFix
end PvsNP
