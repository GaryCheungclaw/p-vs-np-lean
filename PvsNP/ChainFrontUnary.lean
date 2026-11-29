import PvsNP.EnumChainFull
import PvsNP.Counter

/-!
# D2 第一段后半：前端机的「一元物化」相（`ChainFrontUnary.lean`）

## 这段是什么

D1 把外层链的缺口收成一个接口 `ChainFront`（`EnumChainFull.lean:190`）：前端机 `P` 要
用 `p x` 步把真实输入 `x` 送到整链入口 `encInput (q.eval |x|) tab (0^{q.eval |x|})`
（只差远端空白），且交接前不停机。**本文件只做它的第一相**：

```
TM.init x  --(2|x|+4 步)-->  ⟨accept, [], some false, 1^{|x|} ++ [none]⟩
```

也就是把 `|x|` 物化成带上一元块 `1^{|x|}`，头停在块前的标记 `0`（`some false`）上，
块右端一格空白。这是下一步 Horner 乘法链（`1^{|x|} → 1^{q.eval |x|}`）的入口形状。

## 机器

`unaryTM : TM (Fin 6) (Option Bool)`，字母表与整链一致（`none` 空白 / `some false` 记号 `0` /
`some true` 记号 `1`），`inp = some`（入口带形就是输入原文）。

| 状态 | 干什么 |
|---|---|
| `0` | 左移一格（到输入前面的空白上） |
| `1` | 在空白上写标记 `0`，右移进输入 |
| `2` | 右扫：每个输入格改写成 `1`，直到空白（= 输入末尾） |
| `3` | 左扫回标记；见到 `0` 接受 |
| `4` / `5` | 接受 / 拒绝 |

## 交付清单

| 名字 | 内容 |
|---|---|
| `unarySteps` | 闭式 `p x = 2|x| + 4` |
| `unaryTM_run` | **主定理**：`run (unarySteps x) (init x) = ⟨4, [], some false, 1^{|x|} ++ [none]⟩` |
| `rewrite_run` / `return_run` | 两个相位的整段真跑（左扫/右扫各一条） |
| `rewrite_state` / `return_state` | 逐相位状态轨迹（不停机的原料） |
| `unaryTM_noHalt` | **交接前不停机**：`j < p x ⇒ 状态 ≠ accept ≠ reject` |
| `UnaryEntry` / `unaryTM_front` | 出口 ↔ 「一元块入口」三元组的 `PaddedTape`（下一站接口） |
| `unaryTM_blank` / `unaryTM_inp` | 接 `TM.seq` 的两个字段 |
| `unaryTM_run_zero/one/two` | `decide` 真跑：`|x| = 0,1,2` |

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace ChainFrontUnary

open PvsNP.EnumChainFull

set_option autoImplicit false

/-! ## 0. 定义 -/

/-- 一元物化机：`TM.init x` → `⟨accept, [], some false, 1^{|x|} ++ [none]⟩`。 -/
def unaryTM : TM (Fin 6) (Option Bool) where
  start := 0
  accept := 4
  reject := 5
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then (1, g, Dir.left)
    else if q = 1 then (2, some false, Dir.right)
    else if q = 2 then
      (match g with
       | none => (3, none, Dir.left)
       | some _ => (2, some true, Dir.right))
    else if q = 3 then
      (match g with
       | some false => (4, some false, Dir.stay)
       | _ => (3, g, Dir.left))
    else (q, g, Dir.stay)

/-- 步数闭式：`2|x| + 4`。 -/
def unarySteps (x : List Bool) : ℕ := 2 * x.length + 4

/-- 一元块的「入口三元组」：头在标记 `0` 上，右边是 `1^k`。 -/
def UnaryEntry (k : ℕ) : Triple := ⟨[], some false, List.replicate k (some true)⟩

/-- 列表辅助：`a^n ++ a :: l = a^(n+1) ++ l`。 -/
theorem rep_succ_cons {α : Type} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ a :: l = List.replicate (n + 1) a ++ l := by
  rw [replicate_append_cons, replicate_succ_append]

/-- 列表辅助（相加次序换过的版本，直接吃 `run_add` 的 `1 + (…)`）。 -/
theorem rep_succ_cons' {α : Type} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ a :: l = List.replicate (1 + n) a ++ l := by
  rw [rep_succ_cons, Nat.add_comm 1 n]

theorem unaryTM_blank : unaryTM.blank = none := rfl

theorem unaryTM_inp : unaryTM.inp = some := rfl

/-! ## 1. 单步计算（六个相位各一条） -/

/-- 状态 0：左移一格（`L = []`），进状态 1。 -/
theorem unaryTM_step0 (g : Option Bool) (R : List (Option Bool)) :
    unaryTM.run 1 ⟨0, [], g, R⟩ = ⟨1, [], none, g :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, unaryTM, TM.move]

/-- 状态 1（右边还有格子）：写标记 `0`，右移，进状态 2。 -/
theorem unaryTM_step1 (L : List (Option Bool)) (b : Option Bool) (R : List (Option Bool)) :
    unaryTM.run 1 ⟨1, L, none, b :: R⟩ = ⟨2, some false :: L, b, R⟩ := by
  simp [TM.run, TM.step, TM.halted, unaryTM, TM.move]

/-- 状态 2（头是 `1`/`0`，右边还有格子）：改写为 `1`，右移。 -/
theorem unaryTM_step2_cons (L : List (Option Bool)) (g : Option Bool) (b : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) :
    unaryTM.run 1 ⟨2, L, g, b :: R⟩ = ⟨2, some true :: L, b, R⟩ := by
  cases g with
  | none => exact absurd rfl hg
  | some c => simp [TM.run, TM.step, TM.halted, unaryTM, TM.move]

/-- 状态 2（头是 `1`/`0`，右边没了）：改写为 `1`，右移出新空白。 -/
theorem unaryTM_step2_nil (L : List (Option Bool)) (g : Option Bool) (hg : g ≠ none) :
    unaryTM.run 1 ⟨2, L, g, []⟩ = ⟨2, some true :: L, none, []⟩ := by
  cases g with
  | none => exact absurd rfl hg
  | some c => simp [TM.run, TM.step, TM.halted, unaryTM, TM.move]

/-- 状态 2（头是空白 = 输入末尾）：左移，进状态 3。 -/
theorem unaryTM_step2_blank (a : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    unaryTM.run 1 ⟨2, a :: L, none, R⟩ = ⟨3, L, a, none :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, unaryTM, TM.move]

/-- 状态 3（头是 `1`）：左移，状态不变。 -/
theorem unaryTM_step3 (a : Option Bool) (L : List (Option Bool)) (R : List (Option Bool)) :
    unaryTM.run 1 ⟨3, a :: L, some true, R⟩ = ⟨3, L, a, some true :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, unaryTM, TM.move]

/-- 状态 3（头是标记 `0`）：接受。 -/
theorem unaryTM_step3_acc (L : List (Option Bool)) (R : List (Option Bool)) :
    unaryTM.run 1 ⟨3, L, some false, R⟩ = ⟨4, L, some false, R⟩ := by
  simp [TM.run, TM.step, TM.halted, unaryTM, TM.move]

/-- `TM.init` 在 `Option Bool` 上的两个展开（`rw` 要句法形状）。 -/
@[simp] theorem unaryTM_init_nil : unaryTM.init ([] : List Bool) = ⟨0, [], none, []⟩ := rfl

@[simp] theorem unaryTM_init_cons (b : Bool) (bs : List Bool) :
    unaryTM.init (b :: bs) = ⟨0, [], some b, bs.map some⟩ := rfl

/-! ## 2. 右扫相位：整段真跑 -/

/-- **右扫主引理**：头下 `g ≠ none`、右边全是非空白时，跑 `|R|+1` 步把 `g::R` 全改写成 `1`，
头停在末尾空白上。 -/
theorem rewrite_run (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool))
    (hg : g ≠ none) (hR : ∀ y ∈ R, y ≠ none) :
    unaryTM.run (R.length + 1) ⟨2, L, g, R⟩
      = ⟨2, List.replicate (R.length + 1) (some true) ++ L, none, []⟩ := by
  induction R generalizing L g with
  | nil =>
    rw [show ([] : List (Option Bool)).length + 1 = 1 by simp]
    exact unaryTM_step2_nil L g hg
  | cons b bs ih =>
    have hb : b ≠ none := hR b (List.mem_cons_self ..)
    have hbs : ∀ y ∈ bs, y ≠ none := fun y hy => hR y (List.mem_cons_of_mem _ hy)
    rw [show (b :: bs).length + 1 = 1 + (bs.length + 1) by simp; omega, TM.run_add,
      unaryTM_step2_cons L g b bs hg, ih (some true :: L) b hb hbs]
    rw [rep_succ_cons']

/-- 右扫相位的**状态轨迹**：`i < |R| + 1` 时状态一直是 `2`。 -/
theorem rewrite_state (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool))
    (hg : g ≠ none) (hR : ∀ y ∈ R, y ≠ none) :
    ∀ i, i < R.length + 1 → (unaryTM.run i ⟨2, L, g, R⟩).state = 2 := by
  induction R generalizing L g with
  | nil =>
    intro i hi
    have h0 : i = 0 := by simp at hi; omega
    subst h0; rfl
  | cons b bs ih =>
    have hb : b ≠ none := hR b (List.mem_cons_self ..)
    have hbs : ∀ y ∈ bs, y ≠ none := fun y hy => hR y (List.mem_cons_of_mem _ hy)
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      rw [show i + 1 = 1 + i by omega, TM.run_add, unaryTM_step2_cons L g b bs hg]
      exact ih (some true :: L) b hb hbs i (by simp at hi ⊢; omega)

/-! ## 3. 左扫相位：整段真跑 -/

/-- **左扫主引理**：头是 `1`、左边是 `1^k 0` 时，跑 `k+2` 步：`k+1` 个 `1` 全部搬进右文，
头落在标记 `0` 上接受，右文 = `1^{k+1} ++ R`。 -/
theorem return_run (k : ℕ) (R : List (Option Bool)) :
    unaryTM.run (k + 2) ⟨3, List.replicate k (some true) ++ [some false], some true, R⟩
      = ⟨4, [], some false, List.replicate (k + 1) (some true) ++ R⟩ := by
  induction k generalizing R with
  | zero =>
    have e1 : unaryTM.run 1 (⟨3, List.replicate 0 (some true) ++ [some false],
        some true, R⟩ : Cfg (Fin 6) (Option Bool)) = ⟨3, [], some false, some true :: R⟩ :=
      unaryTM_step3 (some false) [] R
    have e2 : unaryTM.run 1 (⟨3, [], some false, some true :: R⟩ : Cfg (Fin 6) (Option Bool))
        = ⟨4, [], some false, some true :: R⟩ := unaryTM_step3_acc [] (some true :: R)
    rw [show 0 + 2 = 1 + 1 by rfl, TM.run_add, e1, e2]
    rfl
  | succ k ih =>
    have hstep :
        unaryTM.run 1 ⟨3, List.replicate (k + 1) (some true) ++ [some false], some true, R⟩
          = ⟨3, List.replicate k (some true) ++ [some false], some true, some true :: R⟩ := by
      rw [show List.replicate (k + 1) (some true) ++ [some false]
          = some true :: (List.replicate k (some true) ++ [some false]) from by
        rw [List.replicate_succ, List.cons_append]]
      exact unaryTM_step3 (some true) (List.replicate k (some true) ++ [some false]) R
    rw [show k + 1 + 2 = 1 + (k + 2) by omega, TM.run_add, hstep, ih (some true :: R)]
    rw [rep_succ_cons]

/-- 左扫相位的**状态轨迹**：`i < k+2` 时状态一直是 `3`。 -/
theorem return_state (k : ℕ) (R : List (Option Bool)) :
    ∀ i, i < k + 2 →
      (unaryTM.run i ⟨3, List.replicate k (some true) ++ [some false], some true, R⟩).state = 3 := by
  induction k generalizing R with
  | zero =>
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with h0 | h1
    · subst h0; rfl
    · subst h1
      have e : unaryTM.run 1 (⟨3, List.replicate 0 (some true) ++ [some false],
          some true, R⟩ : Cfg (Fin 6) (Option Bool)) = ⟨3, [], some false, some true :: R⟩ :=
        unaryTM_step3 (some false) [] R
      rw [e]
  | succ k ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have hstep :
          unaryTM.run 1 ⟨3, List.replicate (k + 1) (some true) ++ [some false], some true, R⟩
            = ⟨3, List.replicate k (some true) ++ [some false], some true, some true :: R⟩ := by
        rw [show List.replicate (k + 1) (some true) ++ [some false]
            = some true :: (List.replicate k (some true) ++ [some false]) from by
          rw [List.replicate_succ, List.cons_append]]
        exact unaryTM_step3 (some true) (List.replicate k (some true) ++ [some false]) R
      rw [show i + 1 = 1 + i by omega, TM.run_add, hstep]
      exact ih (some true :: R) i (by simp at hi ⊢; omega)

/-! ## 4. 主定理：`x` → `1^{|x|}` -/

/-- `x = []`：4 步。 -/
theorem unaryTM_run_nil :
    unaryTM.run 4 (unaryTM.init ([] : List Bool)) = ⟨4, [], some false, [none]⟩ := by
  rw [unaryTM_init_nil, show (4 : ℕ) = 1 + 3 by rfl, TM.run_add, unaryTM_step0,
    show (3 : ℕ) = 1 + 2 by rfl, TM.run_add, unaryTM_step1,
    show (2 : ℕ) = 1 + 1 by rfl, TM.run_add, unaryTM_step2_blank, unaryTM_step3_acc]

/-- `x = b :: bs`：`2(|bs|+1)+4` 步。 -/
theorem unaryTM_run_cons (b : Bool) (bs : List Bool) :
    unaryTM.run (2 * (bs.length + 1) + 4) (unaryTM.init (b :: bs))
      = ⟨4, [], some false, List.replicate (bs.length + 1) (some true) ++ [none]⟩ := by
  have h1 : unaryTM.run 1 (unaryTM.init (b :: bs)) = ⟨1, [], none, some b :: bs.map some⟩ :=
    unaryTM_step0 (some b) (bs.map some)
  have h2 : unaryTM.run 1 ⟨1, [], none, some b :: bs.map some⟩
      = ⟨2, [some false], some b, bs.map some⟩ :=
    unaryTM_step1 [] (some b) (bs.map some)
  have h3 : unaryTM.run (bs.length + 1) ⟨2, [some false], some b, bs.map some⟩
      = ⟨2, List.replicate (bs.length + 1) (some true) ++ [some false], none, []⟩ := by
    have h := rewrite_run [some false] (some b) (bs.map some) (by simp)
      (fun y hy => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
        exact Option.some_ne_none c)
    rw [show (bs.map some).length = bs.length from List.length_map ..] at h
    exact h
  have h4 : unaryTM.run 1
        ⟨2, List.replicate (bs.length + 1) (some true) ++ [some false], none, []⟩
      = ⟨3, List.replicate bs.length (some true) ++ [some false], some true, [none]⟩ := by
    rw [show List.replicate (bs.length + 1) (some true) ++ [some false]
        = some true :: (List.replicate bs.length (some true) ++ [some false]) from by
      rw [List.replicate_succ, List.cons_append]]
    exact unaryTM_step2_blank (some true) (List.replicate bs.length (some true) ++ [some false]) []
  have h5 : unaryTM.run (bs.length + 2)
        ⟨3, List.replicate bs.length (some true) ++ [some false], some true, [none]⟩
      = ⟨4, [], some false, List.replicate (bs.length + 1) (some true) ++ [none]⟩ :=
    return_run bs.length [none]
  rw [show 2 * (bs.length + 1) + 4
      = 1 + (1 + (bs.length + 1 + (1 + (bs.length + 2)))) by omega]
  rw [TM.run_add (m := 1), h1]
  rw [TM.run_add (m := 1), h2]
  rw [TM.run_add (m := bs.length + 1), h3]
  rw [TM.run_add (m := 1), h4]
  exact h5

/-- **主定理**：`x` 上跑 `2|x|+4` 步，带子变成「标记 `0` 在头、`1^{|x|}` 在右、远端一格空白」。 -/
theorem unaryTM_run (x : List Bool) :
    unaryTM.run (unarySteps x) (unaryTM.init x)
      = ⟨4, [], some false, List.replicate x.length (some true) ++ [none]⟩ := by
  cases x with
  | nil => simpa [unarySteps] using unaryTM_run_nil
  | cons b bs => simpa [unarySteps] using unaryTM_run_cons b bs

/-! ## 5. 相位中间格局（给不停机用） -/

theorem unaryTM_cons_rewrite (b : Bool) (bs : List Bool) :
    unaryTM.run (bs.length + 3) (unaryTM.init (b :: bs))
      = ⟨2, List.replicate (bs.length + 1) (some true) ++ [some false], none, []⟩ := by
  rw [unaryTM_init_cons b bs, show bs.length + 3 = 1 + (bs.length + 2) by omega]
  rw [TM.run_add (m := 1), unaryTM_step0]
  have h := rewrite_run [some false] (some b) (bs.map some) (by simp)
    (fun y hy => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
      exact Option.some_ne_none c)
  rw [show (bs.map some).length = bs.length from List.length_map ..] at h
  exact h

theorem unaryTM_cons_turn (b : Bool) (bs : List Bool) :
    unaryTM.run (bs.length + 4) (unaryTM.init (b :: bs))
      = ⟨3, List.replicate bs.length (some true) ++ [some false], some true, [none]⟩ := by
  rw [show bs.length + 4 = (bs.length + 3) + 1 by omega]
  rw [TM.run_add (m := bs.length + 3), unaryTM_cons_rewrite,
    show List.replicate (bs.length + 1) (some true) ++ [some false]
        = some true :: (List.replicate bs.length (some true) ++ [some false]) from by
      rw [List.replicate_succ, List.cons_append],
    unaryTM_step2_blank]

/-! ## 6. 交接前不停机 -/

/-- 状态 `q.val ≤ 3` 就既不是接受也不是拒绝。 -/
theorem unaryTM_state_ne (q : Fin 6) (h : q.val ≤ 3) : q ≠ 4 ∧ q ≠ 5 := by
  constructor
  · intro hq; rw [hq] at h; simp at h
  · intro hq; rw [hq] at h; simp at h

/-- **不停机**：`j < 2|x|+4` 时状态既不是接受也不是拒绝（`TM.seq` 的 `hPsafe` 直接吃）。 -/
theorem unaryTM_noHalt (x : List Bool) :
    ∀ j, j < unarySteps x → (unaryTM.run j (unaryTM.init x)).state ≠ 4 ∧
      (unaryTM.run j (unaryTM.init x)).state ≠ 5 := by
  cases x with
  | nil =>
    intro j hj
    simp only [unarySteps, List.length_nil] at hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with h0 | h1 | h2 | h3
    · subst h0; exact unaryTM_state_ne 0 (by decide)
    · subst h1
      have e : unaryTM.run 1 (unaryTM.init ([] : List Bool)) = ⟨1, [], none, [none]⟩ :=
        unaryTM_step0 none []
      rw [e]; exact unaryTM_state_ne 1 (by decide)
    · subst h2
      have e : unaryTM.run 2 (unaryTM.init ([] : List Bool)) = ⟨2, [some false], none, []⟩ := by
        rw [unaryTM_init_nil, show (2 : ℕ) = 1 + 1 by rfl, TM.run_add, unaryTM_step0,
          unaryTM_step1]
      rw [e]; exact unaryTM_state_ne 2 (by decide)
    · subst h3
      have e : unaryTM.run 3 (unaryTM.init ([] : List Bool))
          = ⟨3, [], some false, [none]⟩ := by
        rw [unaryTM_init_nil, show (3 : ℕ) = 1 + 2 by rfl, TM.run_add,
          show (2 : ℕ) = 1 + 1 by rfl, TM.run_add, unaryTM_step0, unaryTM_step1,
          unaryTM_step2_blank]
      rw [e]; exact unaryTM_state_ne 3 (by decide)
  | cons b bs =>
    intro j hj
    simp only [unarySteps, List.length_cons] at hj
    rcases Nat.lt_or_ge j 2 with h | h
    · have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with h0 | h1
      · subst h0; exact unaryTM_state_ne 0 (by decide)
      · subst h1
        have e : unaryTM.run 1 (unaryTM.init (b :: bs)) = ⟨1, [], none, some b :: bs.map some⟩ :=
          unaryTM_step0 (some b) (bs.map some)
        rw [e]; exact unaryTM_state_ne 1 (by decide)
    · rcases Nat.lt_or_ge j (bs.length + 3) with h2 | h2
      · -- 右扫相位：`j = i + 2`，`i < bs.length + 1`
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
        have hi : i < (bs.map some).length + 1 := by simp; omega
        have e2 : unaryTM.run 2 (unaryTM.init (b :: bs))
            = ⟨2, [some false], some b, bs.map some⟩ := by
          rw [unaryTM_init_cons b bs, show (2 : ℕ) = 1 + 1 by rfl]
          rw [TM.run_add (m := 1), unaryTM_step0, unaryTM_step1]
        rw [show i + 2 = 2 + i by omega, TM.run_add (m := 2), e2]
        rw [rewrite_state [some false] (some b) (bs.map some) (by simp)
          (fun y hy => by
            obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
            exact Option.some_ne_none c) i hi]
        exact unaryTM_state_ne 2 (by decide)
      · rcases Nat.lt_or_ge j (bs.length + 4) with h3 | h3
        · -- 右扫刚好跑完（状态 2）
          have hj3 : j = bs.length + 3 := by omega
          subst hj3
          rw [unaryTM_cons_rewrite]
          exact unaryTM_state_ne 2 (by decide)
        · -- 左扫相位：`j = (bs.length+4) + i`，`i < bs.length + 2`
          obtain ⟨i, rfl⟩ : ∃ i, j = bs.length + 4 + i := ⟨j - (bs.length + 4), by omega⟩
          have hi : i < bs.length + 2 := by omega
          rw [TM.run_add (m := bs.length + 4), unaryTM_cons_turn,
            return_state bs.length [none] i hi]
          exact unaryTM_state_ne 3 (by decide)

/-! ## 7. 下一站的接口：出口 ↔ 一元块入口 -/

/-- 出口与「一元块入口」三元组只差远端一格空白。 -/
theorem unaryTM_front (x : List Bool) :
    PaddedTape (UnaryEntry x.length) (tap (unaryTM.run (unarySteps x) (unaryTM.init x))) := by
  rw [unaryTM_run x]
  exact ⟨rfl, 0, 1, rfl, by simp [tap, UnaryEntry]⟩

/-! ## 8. `FrontHalf`：把 `ChainFront` 前一半固定成接口 -/

/-- 「`ChainFront` 的前一半」（`EnumChainFull.ChainFront` 的 `blank` / 出口带形 / 交接前不停机 三字段）。
出口带形是对**一元块入口** `UnaryEntry (|x|)` 的 `PaddedTape`，不是对整链入口 `entryTape`。
后一半（`mOf = q.eval |x|` 的 Horner 求值、计数器 `0^m`、表段）由下一站补。 -/
structure FrontHalf {QP : Type} [DecidableEq QP] (P : TM QP (Option Bool))
    (p : List Bool → ℕ) : Prop where
  blank_none : P.blank = none
  exit : ∀ x : List Bool, ∃ L : List (Option Bool), ∃ a : Option Bool,
    ∃ R : List (Option Bool), P.run (p x) (P.init x) = ⟨P.accept, L, a, R⟩ ∧
      PaddedTape (UnaryEntry x.length) ⟨L, a, R⟩
  safe : ∀ x : List Bool, ∀ j, j < p x →
    (P.run j (P.init x)).state ≠ P.accept ∧ (P.run j (P.init x)).state ≠ P.reject

/-- `unaryTM` 满足前一半。 -/
theorem unaryTM_frontHalf : FrontHalf unaryTM unarySteps where
  blank_none := unaryTM_blank
  exit := by
    intro x
    refine ⟨[], some false, List.replicate x.length (some true) ++ [none], unaryTM_run x, ?_⟩
    exact ⟨rfl, 0, 1, rfl, by simp [UnaryEntry]⟩
  safe := fun x j hj => unaryTM_noHalt x j hj

/-! ## 9. `decide` 真跑：`|x| = 0, 1, 2` -/

theorem unaryTM_run_zero :
    unaryTM.run (unarySteps []) (unaryTM.init ([] : List Bool))
      = ⟨4, [], some false, [none]⟩ := by decide

theorem unaryTM_run_one :
    unaryTM.run (unarySteps [false]) (unaryTM.init [false])
      = ⟨4, [], some false, [some true, none]⟩ := by decide

theorem unaryTM_run_two :
    unaryTM.run (unarySteps [false, true]) (unaryTM.init [false, true])
      = ⟨4, [], some false, [some true, some true, none]⟩ := by decide

/-! ## 10. 公理审计 -/

#print axioms unaryTM_run
#print axioms unaryTM_noHalt
#print axioms unaryTM_front
#print axioms unaryTM_frontHalf
#print axioms rewrite_run
#print axioms return_run
#print axioms unaryTM_run_two

end ChainFrontUnary
end PvsNP
