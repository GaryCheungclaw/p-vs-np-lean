import PvsNP.TuringMachine

/-!
# E1'-3 · 定长追加机 `padTMConst c`：把 `x` 变成 `x ++ 1^c`，并把头送回第一格

本文件只做一件事：造一台**真的单带 TM**，把输入 `x = b :: t` 变成
`x` 后面接 `c` 个 `one`，且**头回到第一格、左文为空**（可以再喂给下一台机）。
步数写成闭式：`2 * |x| + 2 * c`（`c ≥ 2`；`c = 1` 另行给出，同样是 `2 * |x| + 2`）。

## 机器怎么走（五相）

字母表 `PadΓ` 六格：`z`（空白）、`i0`/`i1`（输入位）、`one`（填充）、`m0`/`m1`（最左格标记）。

1. **标相**（状态 `0`）：把脚下的第一格写成 `m0`/`m1`（记住原来的位），右移。
   标记是回程时**唯一**能认出「到头了」的办法——本模型里 `move left` 在左端会
   再造一格空白，不靠标记就会多走一格、多留一格空白。
2. **右扫相**（状态 `1`）：见 `i0`/`i1` 就右移；见 `z` 就写第一个 `one`，右移。
3. **写相**（状态 `2 .. c-1` 写右，状态 `c` 写停）：每步在空白上写一个 `one`；
   最后一个**原地不动**（`Dir.stay`），省掉一次「写完整再右移」的多余步。
4. **回扫相**（状态 `c+2`）：见 `one`/`i0`/`i1` 就左移；见 `m0`/`m1` 就还原并接受。
5. **还原相**（状态 `c+3` = 接受）：`m0 ↦ i0`、`m1 ↦ i1`，头就停在第一格。

出口格局：`⟨accept, [], inp b, t.map inp ++ replicate c one⟩`，
即带内容 = `(x.map inp) ++ replicate c one`，长度 `|x| + c`，头在第一格。

## 关于任务书里的 `|x| + c + 3` 与 `TM (Fin 3) (Fin 3)`

两条都做不到，本文件不假装做到：

* **步数不可能 ≤ `|x| + c + 3`**：要从第一格走到第 `|x|+c-1` 格再走回来，单带
  TM 每步最多挪一格，光来回路程就要 `2 * (|x| + c - 1)` 步；再加至少 `c` 步写、
  2 步打标记/还原。实测 `x = [true, false]`、`c = 3`：`2*2 + 2*3 = 10` 步，
  而 `|x| + c + 3 = 8`，差 2 步（`#eval` 见 §5，9 步时还没回位）。
* **`Fin 3` 状态 / `Fin 3` 符号**：写 `c` 个 `one` 需要 `c` 个「写得下去」的
  相位（本机状态里带 `c`，`Fin (c+5)`）；而且字母表至少要 `blank + i0 + i1 + one`
  四格才能既保住两位输入又写填充。三格三态在这两件事上都不够。

判据：零 sorry / 零 admit / 零新增 axiom；只新建本文件，不改其它文件。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

namespace PvsNP
namespace PadTM

/-! ## §1 字母表、输入嵌入、标记 -/

/-- 带字母表：空白 `z`、两位输入 `i0`/`i1`、填充 `one`、最左格标记 `m0`/`m1`。 -/
inductive PadΓ where
  | z
  | i0
  | i1
  | one
  | m0
  | m1
  deriving DecidableEq, Repr

/-- 输入位嵌入：`true ↦ i1`、`false ↦ i0`（单射，输入位原样保住）。 -/
def inp : Bool → PadΓ
  | true => PadΓ.i1
  | false => PadΓ.i0

@[simp] theorem inp_true : inp true = PadΓ.i1 := rfl
@[simp] theorem inp_false : inp false = PadΓ.i0 := rfl

/-- 给第一格打标记（`m0`/`m1` 记住原来的位）。 -/
def mark : PadΓ → PadΓ
  | PadΓ.i0 => PadΓ.m0
  | PadΓ.i1 => PadΓ.m1
  | _ => PadΓ.z

/-- 位 → 对应的最左格标记。 -/
def mOf : Bool → PadΓ
  | true => PadΓ.m1
  | false => PadΓ.m0

theorem mark_inp (b : Bool) : mark (inp b) = mOf b := by
  cases b <;> rfl

/-- 是不是一个输入位（`i0`/`i1`）。 -/
def isInput : PadΓ → Bool
  | PadΓ.i0 => true
  | PadΓ.i1 => true
  | _ => false

theorem isInput_inp (b : Bool) : isInput (inp b) = true := by cases b <;> rfl

/-- 「都是非标记符号」的谓词版（回扫相只在这些符号上左移）。 -/
def NonMark (a : PadΓ) : Prop := a ≠ PadΓ.m0 ∧ a ≠ PadΓ.m1

theorem nonMark_inp (b : Bool) : NonMark (inp b) := by
  cases b <;> exact ⟨by decide, by decide⟩

theorem nonMark_one : NonMark PadΓ.one := ⟨by decide, by decide⟩

theorem nonMark_replicate (k : ℕ) : ∀ x ∈ List.replicate k PadΓ.one, NonMark x := by
  induction k with
  | zero => intro x hx; simp at hx
  | succ k ih =>
      intro x hx
      rw [List.replicate_succ] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact nonMark_one
      · exact ih x hx

theorem nonMark_reverse_map {t : List Bool} : ∀ x ∈ (t.map inp).reverse, NonMark x := by
  intro x hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  exact nonMark_inp b

theorem nonMark_append {l₁ l₂ : List PadΓ} (h₁ : ∀ x ∈ l₁, NonMark x)
    (h₂ : ∀ x ∈ l₂, NonMark x) : ∀ x ∈ l₁ ++ l₂, NonMark x := by
  intro x hx
  rw [List.mem_append] at hx
  exact hx.elim (h₁ x) (h₂ x)

/-! ## §2 状态与转移表 -/

/-- 「下一个写相状态」`q.val + 1`（溢出取 0，只为定义全；可达分支不会溢出）。 -/
def nxt (c : ℕ) (q : Fin (c + 5)) : Fin (c + 5) :=
  ⟨if q.val + 1 < c + 5 then q.val + 1 else 0, by split <;> omega⟩

/-- 转移表。状态：`0` 标记 / `1` 右扫 / `2..c-1` 写右 / `c` 写停 / `c+2` 回扫 / `c+3` 接受 / `c+4` 拒绝。 -/
def delta (c : ℕ) (q : Fin (c + 5)) (a : PadΓ) : Fin (c + 5) × PadΓ × Dir :=
  if q.val = 0 then (⟨1, by omega⟩, mark a, Dir.right)
  else if q.val = 1 then
    (if isInput a then (⟨1, by omega⟩, a, Dir.right)
     else if c = 1 then (⟨c + 2, by omega⟩, PadΓ.one, Dir.stay)
     else (⟨2, by omega⟩, PadΓ.one, Dir.right))
  else if q.val = c + 2 then
    (if a = PadΓ.m0 then (⟨c + 3, by omega⟩, PadΓ.i0, Dir.stay)
     else if a = PadΓ.m1 then (⟨c + 3, by omega⟩, PadΓ.i1, Dir.stay)
     else (⟨c + 2, by omega⟩, a, Dir.left))
  else if q.val = c then (⟨c + 2, by omega⟩, PadΓ.one, Dir.stay)
  else if q.val = c + 3 then (q, a, Dir.stay)
  else if q.val = c + 4 then (q, a, Dir.stay)
  else (nxt c q, PadΓ.one, Dir.right)

/-- 定长追加机：`x ↦ x ++ 1^c`，头回第一格。 -/
def padTMConst (c : ℕ) : TM (Fin (c + 5)) PadΓ where
  start := ⟨0, by omega⟩
  accept := ⟨c + 3, by omega⟩
  reject := ⟨c + 4, by omega⟩
  blank := PadΓ.z
  inp := inp
  δ := delta c

/-! ## §3 单步引擎 -/

/-- `state` 的指标 `< c+3` 的格局一定没停机（接受是 `c+3`、拒绝是 `c+4`）。 -/
theorem not_halted (c : ℕ) (q : Fin (c + 5)) (h : q.val < c + 3)
    (l : List PadΓ) (a : PadΓ) (r : List PadΓ) :
    ¬ (padTMConst c).halted ⟨q, l, a, r⟩ := by
  simp only [TM.halted, padTMConst]
  rintro (h' | h')
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega

/-- 由 `δ` 的值给出的单步展开。 -/
theorem step_eq (c : ℕ) {q : Fin (c + 5)} {l : List PadΓ} {a : PadΓ} {r : List PadΓ}
    {q' : Fin (c + 5)} {g : PadΓ} {d : Dir} (hq : q.val < c + 3)
    (hδ : (padTMConst c).δ q a = (q', g, d)) :
    (padTMConst c).step ⟨q, l, a, r⟩ = (padTMConst c).move q' l g r d := by
  have hnh : ¬ (padTMConst c).halted ⟨q, l, a, r⟩ := not_halted c q hq l a r
  rw [TM.step, if_neg hnh]
  simp only [hδ]

/-! ### 3.1 `δ` 逐分支的值 -/

theorem δ_zero (c : ℕ) (a : PadΓ) :
    (padTMConst c).δ ⟨0, by omega⟩ a = (⟨1, by omega⟩, mark a, Dir.right) := by
  simp [padTMConst, delta]

theorem δ_scan (c : ℕ) {a : PadΓ} (ha : isInput a = true) :
    (padTMConst c).δ ⟨1, by omega⟩ a = (⟨1, by omega⟩, a, Dir.right) := by
  simp [padTMConst, delta, ha]

theorem δ_blank (c : ℕ) (hc : 2 ≤ c) :
    (padTMConst c).δ ⟨1, by omega⟩ PadΓ.z = (⟨2, by omega⟩, PadΓ.one, Dir.right) := by
  have hc1 : ¬ (c = 1) := by omega
  simp [padTMConst, delta, isInput, hc1]

theorem δ_blank_one :
    (padTMConst 1).δ ⟨1, by omega⟩ PadΓ.z = (⟨3, by omega⟩, PadΓ.one, Dir.stay) := by
  simp [padTMConst, delta, isInput]

theorem δ_write (c j : ℕ) (h2 : 2 ≤ j) (hlt : j < c) :
    (padTMConst c).δ ⟨j, by omega⟩ PadΓ.z = (⟨j + 1, by omega⟩, PadΓ.one, Dir.right) := by
  have h0 : ¬ (j = 0) := by omega
  have h1 : ¬ (j = 1) := by omega
  have hc1 : ¬ (c = 1) := by omega
  have hq2 : ¬ (j = c + 2) := by omega
  have hq : ¬ (j = c) := by omega
  have hq3 : ¬ (j = c + 3) := by omega
  have hq4 : ¬ (j = c + 4) := by omega
  have hn : nxt c ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
    simp [nxt, show j + 1 < c + 5 by omega]
  simp [padTMConst, delta, isInput, h0, h1, hc1, hq2, hq, hq3, hq4, hn]

theorem δ_write_last (c : ℕ) (hc : 2 ≤ c) :
    (padTMConst c).δ ⟨c, by omega⟩ PadΓ.z = (⟨c + 2, by omega⟩, PadΓ.one, Dir.stay) := by
  have h0 : ¬ (c = 0) := by rintro rfl; exact absurd hc (by decide)
  have h1 : ¬ (c = 1) := by rintro rfl; exact absurd hc (by decide)
  have hq2 : ¬ (c = c + 2) := Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : (0 : ℕ) < 2))
  have hq3 : ¬ (c = c + 3) := Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : (0 : ℕ) < 3))
  have hq4 : ¬ (c = c + 4) := Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : (0 : ℕ) < 4))
  simp only [padTMConst, delta, Fin.val_mk]
  rw [if_neg h0, if_neg h1, if_neg hq2, if_pos trivial]

theorem δ_ret (c : ℕ) {a : PadΓ} (h : NonMark a) :
    (padTMConst c).δ ⟨c + 2, by omega⟩ a = (⟨c + 2, by omega⟩, a, Dir.left) := by
  obtain ⟨h0, h1⟩ := h
  have hq0 : ¬ (c + 2 = 0) := by omega
  have hq1 : ¬ (c + 2 = 1) := by omega
  simp [padTMConst, delta, hq0, hq1, h0, h1]

theorem δ_restore_m0 (c : ℕ) :
    (padTMConst c).δ ⟨c + 2, by omega⟩ PadΓ.m0 = (⟨c + 3, by omega⟩, PadΓ.i0, Dir.stay) := by
  have hq0 : ¬ (c + 2 = 0) := by omega
  have hq1 : ¬ (c + 2 = 1) := by omega
  simp [padTMConst, delta, hq0, hq1]

theorem δ_restore_m1 (c : ℕ) :
    (padTMConst c).δ ⟨c + 2, by omega⟩ PadΓ.m1 = (⟨c + 3, by omega⟩, PadΓ.i1, Dir.stay) := by
  have hq0 : ¬ (c + 2 = 0) := by omega
  have hq1 : ¬ (c + 2 = 1) := by omega
  simp [padTMConst, delta, hq0, hq1]

/-! ### 3.2 五个相位的单步引理 -/

/-- `run 1` 就是一步（定义展开即可）。 -/
theorem run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (cf : Cfg Q Γ) :
    M.run 1 cf = M.step cf := rfl

/-- `run (n+1)` 是「先走一步，再走 `n` 步」。 -/
theorem run_succ' {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (cf : Cfg Q Γ) :
    M.run (n + 1) cf = M.run n (M.step cf) := rfl

theorem step_mark (c : ℕ) (l : List PadΓ) (a : PadΓ) (r : List PadΓ) :
    (padTMConst c).step ⟨⟨0, by omega⟩, l, a, r⟩
      = ⟨⟨1, by omega⟩, mark a :: l, r.headD PadΓ.z, r.tail⟩ := by
  have hnh : ¬ (padTMConst c).halted ⟨⟨0, by omega⟩, l, a, r⟩ :=
    not_halted c ⟨0, by omega⟩ (by simp only [Fin.val_mk]; omega) l a r
  rw [TM.step, if_neg hnh]
  simp only [δ_zero c a]
  cases r <;> simp [TM.move, padTMConst]

theorem step_scan (c : ℕ) (l : List PadΓ) {a : PadΓ} (ha : isInput a = true)
    (r : List PadΓ) :
    (padTMConst c).step ⟨⟨1, by omega⟩, l, a, r⟩
      = ⟨⟨1, by omega⟩, a :: l, r.headD PadΓ.z, r.tail⟩ := by
  have hnh : ¬ (padTMConst c).halted ⟨⟨1, by omega⟩, l, a, r⟩ :=
    not_halted c ⟨1, by omega⟩ (by simp only [Fin.val_mk]; omega) l a r
  rw [TM.step, if_neg hnh]
  simp only [δ_scan c ha]
  cases r <;> simp [TM.move, padTMConst]

theorem step_blank (c : ℕ) (hc : 2 ≤ c) (l : List PadΓ) :
    (padTMConst c).step ⟨⟨1, by omega⟩, l, PadΓ.z, []⟩
      = ⟨⟨2, by omega⟩, PadΓ.one :: l, PadΓ.z, []⟩ := by
  have hnh : ¬ (padTMConst c).halted ⟨⟨1, by omega⟩, l, PadΓ.z, []⟩ :=
    not_halted c ⟨1, by omega⟩ (by simp only [Fin.val_mk]; omega) l PadΓ.z []
  rw [TM.step, if_neg hnh]
  simp only [δ_blank c hc]
  simp [TM.move, padTMConst]

theorem step_blank_one (l : List PadΓ) :
    (padTMConst 1).step ⟨⟨1, by omega⟩, l, PadΓ.z, []⟩
      = ⟨⟨3, by omega⟩, l, PadΓ.one, []⟩ := by
  have hnh : ¬ (padTMConst 1).halted ⟨⟨1, by omega⟩, l, PadΓ.z, []⟩ :=
    not_halted 1 ⟨1, by omega⟩ (by simp only [Fin.val_mk]; omega) l PadΓ.z []
  rw [TM.step, if_neg hnh]
  simp only [δ_blank_one]
  simp [TM.move, padTMConst]

theorem step_write (c j : ℕ) (h2 : 2 ≤ j) (hlt : j < c) (l : List PadΓ) :
    (padTMConst c).step ⟨⟨j, by omega⟩, l, PadΓ.z, []⟩
      = ⟨⟨j + 1, by omega⟩, PadΓ.one :: l, PadΓ.z, []⟩ := by
  have hnh : ¬ (padTMConst c).halted ⟨⟨j, by omega⟩, l, PadΓ.z, []⟩ :=
    not_halted c ⟨j, by omega⟩ (by simp only [Fin.val_mk]; omega) l PadΓ.z []
  rw [TM.step, if_neg hnh]
  simp only [δ_write c j h2 hlt]
  simp [TM.move, padTMConst]

theorem step_write_last (c : ℕ) (hc : 2 ≤ c) (l : List PadΓ) :
    (padTMConst c).step ⟨⟨c, by omega⟩, l, PadΓ.z, []⟩
      = ⟨⟨c + 2, by omega⟩, l, PadΓ.one, []⟩ := by
  have hlt : c < c + 3 := Nat.lt_add_of_pos_right (by decide : (0 : ℕ) < 3)
  have hnh : ¬ (padTMConst c).halted ⟨⟨c, by omega⟩, l, PadΓ.z, []⟩ :=
    not_halted c ⟨c, by omega⟩ (by simpa using hlt) l PadΓ.z []
  rw [TM.step, if_neg hnh]
  simp only [δ_write_last c hc]
  simp [TM.move, padTMConst]

theorem step_ret (c : ℕ) (l : List PadΓ) {a : PadΓ} (h : NonMark a) (r : List PadΓ) :
    (padTMConst c).step ⟨⟨c + 2, by omega⟩, l, a, r⟩
      = ⟨⟨c + 2, by omega⟩, l.tail, l.headD PadΓ.z, a :: r⟩ := by
  have hnh : ¬ (padTMConst c).halted ⟨⟨c + 2, by omega⟩, l, a, r⟩ :=
    not_halted c ⟨c + 2, by omega⟩ (by simp only [Fin.val_mk]; omega) l a r
  rw [TM.step, if_neg hnh]
  simp only [δ_ret c (a := a) h]
  cases l <;> simp [TM.move, padTMConst]

theorem step_restore_m0 (c : ℕ) (r : List PadΓ) :
    (padTMConst c).step ⟨⟨c + 2, by omega⟩, [], PadΓ.m0, r⟩
      = ⟨⟨c + 3, by omega⟩, [], PadΓ.i0, r⟩ := by
  have hnh : ¬ (padTMConst c).halted ⟨⟨c + 2, by omega⟩, [], PadΓ.m0, r⟩ :=
    not_halted c ⟨c + 2, by omega⟩ (by simp only [Fin.val_mk]; omega) [] PadΓ.m0 r
  rw [TM.step, if_neg hnh]
  simp only [δ_restore_m0 c]
  simp [TM.move, padTMConst]

theorem step_restore_m1 (c : ℕ) (r : List PadΓ) :
    (padTMConst c).step ⟨⟨c + 2, by omega⟩, [], PadΓ.m1, r⟩
      = ⟨⟨c + 3, by omega⟩, [], PadΓ.i1, r⟩ := by
  have hnh : ¬ (padTMConst c).halted ⟨⟨c + 2, by omega⟩, [], PadΓ.m1, r⟩ :=
    not_halted c ⟨c + 2, by omega⟩ (by simp only [Fin.val_mk]; omega) [] PadΓ.m1 r
  rw [TM.step, if_neg hnh]
  simp only [δ_restore_m1 c]
  simp [TM.move, padTMConst]

/-! ## §4 各相位的闭式 `run` 引理 -/

/-- 右扫辅助：`⟨L, a, w⟩`（`a` 与 `w` 都是输入位）跑 `|w| + 1` 步，头落在空白上。 -/
theorem scan_scan (c : ℕ) (L : List PadΓ) :
    ∀ (w : List PadΓ) (a : PadΓ), isInput a = true →
      (∀ y ∈ w, isInput y = true) →
      (padTMConst c).run (w.length + 1) ⟨⟨1, by omega⟩, L, a, w⟩
        = ⟨⟨1, by omega⟩, w.reverse ++ a :: L, PadΓ.z, []⟩
  | [], a, ha, _ => by
      rw [show ([].length + 1) = 1 from rfl, run_one, step_scan c L ha []]
      simp [TM.move, padTMConst]
  | x :: w', a, ha, hw => by
      have hx : isInput x = true := hw x (by simp)
      have hw' : ∀ y ∈ w', isInput y = true := fun y hy => hw y (by simp [hy])
      rw [show (x :: w').length + 1 = 1 + (w'.length + 1) by
            simp only [List.length_cons]; omega,
          TM.run_add (m := 1) (n := w'.length + 1), run_one,
          step_scan c L ha (x :: w')]
      simp only [List.headD_cons, List.tail_cons]
      rw [scan_scan c (a :: L) w' x hx hw']
      simp [List.reverse_cons, List.append_assoc]

/-- **标相 + 右扫相**：`x = b :: t` 跑 `|t| + 1` 步到「全输入都在左边、头在空白」。 -/
theorem scan_phase (c : ℕ) (b : Bool) (t : List Bool) :
    (padTMConst c).run (t.length + 1) (TM.init (padTMConst c) (b :: t))
      = ⟨⟨1, by omega⟩, (t.map inp).reverse ++ [mOf b], PadΓ.z, []⟩ := by
  rw [show TM.init (padTMConst c) (b :: t)
      = ⟨⟨0, by omega⟩, ([] : List PadΓ), inp b, t.map inp⟩ from rfl]
  cases t with
  | nil =>
      rw [show ([].length + 1) = 1 from rfl, run_one, step_mark]
      simp [mark_inp]
  | cons x t' =>
      rw [show (x :: t').length + 1 = 1 + (t'.length + 1) by
            simp only [List.length_cons]; omega,
          TM.run_add (m := 1) (n := t'.length + 1), run_one, step_mark, mark_inp]
      simp only [List.map_cons, List.headD_cons, List.tail_cons, List.reverse_cons]
      rw [show t'.length + 1 = (t'.map inp).length + 1 by simp]
      rw [scan_scan c (L := [mOf b]) (w := t'.map inp) (a := inp x) (isInput_inp x)
        (fun y hy => by
          simp only [List.mem_map] at hy
          obtain ⟨b', _, rfl⟩ := hy
          exact isInput_inp b')]
      simp [List.append_assoc]

/-- `one :: (replicate (k-1) one ++ L) = replicate k one ++ L`（`1 ≤ k`）。 -/
theorem replicate_cons (k : ℕ) (hk : 1 ≤ k) (L : List PadΓ) :
    PadΓ.one :: (List.replicate (k - 1) PadΓ.one ++ L) = List.replicate k PadΓ.one ++ L := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show k' + 1 - 1 = k' by omega, List.replicate_succ, List.cons_append]

/-- 写相辅助：从状态 `j` 起 `k` 步（`j + k = c`, `2 ≤ j`）把左边刷成 `c-1` 个 `one`。 -/
theorem write_run (L : List PadΓ) (k j c : ℕ) (h2 : 2 ≤ j) (hk : j + k = c) :
    (padTMConst c).run k ⟨⟨j, by omega⟩, List.replicate (j - 1) PadΓ.one ++ L, PadΓ.z, []⟩
      = ⟨⟨c, by omega⟩, List.replicate (c - 1) PadΓ.one ++ L, PadΓ.z, []⟩ := by
  induction k generalizing j with
  | zero =>
      have hjc : j = c := by omega
      subst hjc
      rfl
  | succ k ih =>
      have hlt : j < c := by omega
      rw [run_succ', step_write c j h2 hlt]
      rw [replicate_cons j (by omega) L]
      exact ih (j + 1) (by omega) (by omega)

/-- **回扫相**：`W = U ++ [M]`，`M` 是标记、`U` 里全是非标记，跑 `|U| + 1` 步回到第一格。 -/
theorem walk_run (c : ℕ) (U : List PadΓ) (a : PadΓ) (ha : NonMark a) (R : List PadΓ)
    (M : PadΓ) (hU : ∀ x ∈ U, NonMark x) :
    (padTMConst c).run (U.length + 1) ⟨⟨c + 2, by omega⟩, U ++ [M], a, R⟩
      = ⟨⟨c + 2, by omega⟩, [], M, U.reverse ++ a :: R⟩ := by
  induction U generalizing a R with
  | nil =>
      rw [show ([].length + 1) = 1 from rfl, show ([] : List PadΓ) ++ [M] = [M] from rfl,
        run_one, step_ret c [M] ha R]
      simp
  | cons x U' ih =>
      have hx : NonMark x := hU x (by simp)
      rw [show (x :: U').length + 1 = 1 + (U'.length + 1) by
            simp only [List.length_cons]; omega,
          List.cons_append,
          TM.run_add (m := 1) (n := U'.length + 1), run_one,
          step_ret c (x :: (U' ++ [M])) ha R]
      simp only [List.tail_cons, List.headD_cons]
      rw [ih x hx (a :: R) (fun y hy => hU y (by simp [hy]))]
      simp [List.append_assoc]

/-! ## §5 主定理（`c ≥ 2`）与 `c = 1` -/

/-- 带内容（头部也在内），与 `Materialize.tcont` 同一定义。 -/
def content {Q Γ : Type} (cf : Cfg Q Γ) : List Γ :=
  cf.left.reverse ++ cf.head :: cf.right

/-- `2 ≤ c` ⇒ `c = k + 2`。 -/
theorem exists_eq_add_two (c : ℕ) (hc : 2 ≤ c) : ∃ k, c = k + 2 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc
  exact ⟨k, by omega⟩

/-- 走带步数记账（`c = k+2`）：`2(n+1) + 2(k+2) = (n+1) + (1 + (k + (1 + (((n+(k+1))+1)+1))))`。 -/
theorem arith_run (n k : ℕ) :
    2 * (n + 1) + 2 * (k + 2)
      = (n + 1) + (1 + (k + (1 + (((n + (k + 1)) + 1) + 1)))) := by omega

/-- `c = 1` 的步数记账：`2(n+1) + 2 = (n+1) + (1 + ((n+1)+1))`。 -/
theorem arith_run_one (n : ℕ) : 2 * (n + 1) + 2 = (n + 1) + (1 + ((n + 1) + 1)) := by
  omega

/-- `replicate k a ++ [a] = replicate (k+1) a`（收尾用）。 -/
theorem replicate_append_one (k : ℕ) (a : PadΓ) :
    List.replicate k a ++ [a] = List.replicate (k + 1) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, ih, List.replicate_succ (n := k + 1)]

/-- **主定理**：`x = b :: t`，`c ≥ 2` 时跑 `2 * |x| + 2 * c` 步，
带变为 `x ++ 1^c`，头回第一格、左文为空。 -/
theorem padTMConst_run (c : ℕ) (hc : 2 ≤ c) (b : Bool) (t : List Bool) :
    (padTMConst c).run (2 * (t.length + 1) + 2 * c) (TM.init (padTMConst c) (b :: t))
      = ⟨⟨c + 3, by omega⟩, [], inp b, t.map inp ++ List.replicate c PadΓ.one⟩ := by
  obtain ⟨k, rfl⟩ := exists_eq_add_two c hc
  rw [arith_run t.length k]
  rw [TM.run_add (m := t.length + 1)
      (n := 1 + (k + (1 + (((t.length + (k + 1)) + 1) + 1)))), scan_phase]
  rw [TM.run_add (m := 1) (n := k + (1 + (((t.length + (k + 1)) + 1) + 1))),
    run_one, step_blank (k + 2) (by omega)]
  rw [show PadΓ.one :: ((t.map inp).reverse ++ [mOf b])
      = List.replicate (2 - 1) PadΓ.one ++ ((t.map inp).reverse ++ [mOf b]) from rfl]
  rw [TM.run_add (m := k) (n := 1 + (((t.length + (k + 1)) + 1) + 1))]
  rw [write_run ((t.map inp).reverse ++ [mOf b]) k 2 (k + 2) (by omega) (by omega)]
  rw [TM.run_add (m := 1) (n := ((t.length + (k + 1)) + 1) + 1), run_one,
    step_write_last (k + 2) (by omega)]
  rw [show List.replicate ((k + 2) - 1) PadΓ.one
        ++ ((t.map inp).reverse ++ [mOf b])
      = (List.replicate (k + 1) PadΓ.one ++ (t.map inp).reverse) ++ [mOf b] by
    rw [show (k + 2) - 1 = k + 1 from rfl]
    simp [List.append_assoc]]
  rw [TM.run_add (m := (t.length + (k + 1)) + 1) (n := 1)]
  rw [show (t.length + (k + 1)) + 1
      = (List.replicate (k + 1) PadΓ.one ++ (t.map inp).reverse).length + 1 by
    rw [List.length_append, List.length_reverse, List.length_map, List.length_replicate]
    omega]
  rw [walk_run (k + 2) (List.replicate (k + 1) PadΓ.one ++ (t.map inp).reverse) PadΓ.one
    nonMark_one [] (mOf b)
    (nonMark_append (nonMark_replicate (k + 1)) nonMark_reverse_map)]
  rw [run_one]
  cases b with
  | true =>
      rw [show mOf true = PadΓ.m1 from rfl, step_restore_m1]
      simp [inp, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
        replicate_append_one, List.append_assoc] <;> omega
  | false =>
      rw [show mOf false = PadΓ.m0 from rfl, step_restore_m0]
      simp [inp, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
        replicate_append_one, List.append_assoc] <;> omega

/-- **`c = 1` 版**：同样是 `2 * |x| + 2` 步。 -/
theorem padTMConst_run_one (b : Bool) (t : List Bool) :
    (padTMConst 1).run (2 * (t.length + 1) + 2) (TM.init (padTMConst 1) (b :: t))
      = ⟨⟨4, by omega⟩, [], inp b, t.map inp ++ List.replicate 1 PadΓ.one⟩ := by
  rw [arith_run_one t.length]
  rw [TM.run_add (m := t.length + 1) (n := 1 + ((t.length + 1) + 1)), scan_phase]
  rw [TM.run_add (m := 1) (n := (t.length + 1) + 1), run_one, step_blank_one]
  rw [TM.run_add (m := t.length + 1) (n := 1)]
  rw [show t.length + 1 = (t.map inp).reverse.length + 1 by
    simp [List.length_reverse]]
  rw [walk_run 1 (t.map inp).reverse PadΓ.one nonMark_one [] (mOf b)
    nonMark_reverse_map]
  rw [run_one]
  cases b with
  | true =>
      rw [show mOf true = PadΓ.m1 from rfl, step_restore_m1]
      simp [inp, List.reverse_reverse, List.append_assoc]
  | false =>
      rw [show mOf false = PadΓ.m0 from rfl, step_restore_m0]
      simp [inp, List.reverse_reverse, List.append_assoc]

/-- **出口带长 = `|x| + c`**（`c ≥ 2`）。 -/
theorem padTMConst_run_length (c : ℕ) (hc : 2 ≤ c) (b : Bool) (t : List Bool) :
    (content ((padTMConst c).run (2 * (t.length + 1) + 2 * c)
      (TM.init (padTMConst c) (b :: t)))).length = (b :: t).length + c := by
  rw [padTMConst_run c hc b t]
  simp [content, List.length_append, List.length_replicate]
  omega

/-! ## §6 `#eval` 实测（`x = [true, false]`、`c = 3`，应为 `2*2 + 2*3 = 10` 步） -/

#eval ((padTMConst 3).run 10 (TM.init (padTMConst 3) [true, false])).state
#eval ((padTMConst 3).run 10 (TM.init (padTMConst 3) [true, false])).left
#eval ((padTMConst 3).run 10 (TM.init (padTMConst 3) [true, false])).head
#eval ((padTMConst 3).run 10 (TM.init (padTMConst 3) [true, false])).right
-- 9 步时还没回位（状态是回扫相 `c+2 = 5`）——这就是 `|x|+c+3 = 8` 不够的反证数字。
#eval ((padTMConst 3).run 9 (TM.init (padTMConst 3) [true, false])).state
#eval ((padTMConst 3).run 8 (TM.init (padTMConst 3) [true, false])).state

/-- 同一实例的等式形式（`#eval` 的数字由这条定理钉死）。 -/
theorem padTMConst_example :
    (padTMConst 3).run 10 (TM.init (padTMConst 3) [true, false])
      = ⟨⟨6, by omega⟩, [], PadΓ.i1, [PadΓ.i0, PadΓ.one, PadΓ.one, PadΓ.one]⟩ := by
  decide

end PadTM
end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.PadTM.padTMConst_run
#print axioms PvsNP.PadTM.padTMConst_run_one
#print axioms PvsNP.PadTM.padTMConst_run_length
#print axioms PvsNP.PadTM.padTMConst_example
#print axioms PvsNP.PadTM.scan_phase
#print axioms PvsNP.PadTM.walk_run
