import PvsNP.TuringMachine

/-!
# T8 · 一元块 materialize：把 `1^m` 写成 `1^(m+c)`（追加机 `padTM c`）

`hsem` 的缺件 1 是「把一元块 materialize 成 k 份」的机器。本文件交付其中
**真正可证的那半边**，并把另一半「为什么不能靠 `TM.init` 免费得到」写死。

## 机器形状：追加机 `padTM c`

输入 `1^m = some true ^ m`（`m ≥ 1`），输出同一个块**加 c 个** `some true`。
手法不用计数器，用**标记**（字母表 `Option Bool` 只有三格，正好够）：

1. **标记相**：`start` 就站在最左格上（`TM.init` 保证 `left = []`），
   把该格写成 `some false`（标记），右移；
2. **扫右相**：右移跨过所有 `some true`；
3. **写相**：在第一个空白处写 `some true`，然后连写 `c-1` 个（每次右移一格）；
   最后一个**不动**（避免尾巴上多留一个空白）；
4. **回扫相**：左移跨过所有 `some true`，撞到标记 `some false`；
5. **还原相**：把标记写回 `some true` 接受 —— 此时格局又回到 `init` 形
   （`left = []`、头在最左格），可以再喂给下一台机。

显式步数：`2 * (m + c)`（`padTM_run`）。

## 关于「k 份」与 `no_free_init`

* `padTM c` 是**常数偏移**：`1^m ↦ 1^(m+c)`。要 `k` 份（`c = (k-1)*m`）需要
  **以 m 为循环次数的循环**，它本身是一次乘法；`EvalPolyTM.lean` 记的卡点就是它。
  本文件不假装做到（那需要 marker 外循环机，见 §5 的剩余清单）。
* **`no_free_init` 的正解**：`TM.init` 的 `left` 恒为 `[]`、`content` 恒为
  `x.map inp`（§4 的 `init_left_nil` / `init_content`），所以「枚举初值」既不能
  免费得到，也不在「左边」——它只能**从右带长出来**（`padTM` 就是长出来的样板），
  或者**编进输入**（§4 的 `materialize_via_encoding`：把 `1^(k*m)` 直接当输入，
  一台 1 步机就能「materialize」它，这是替代路线，且是真定理、零假设）。

判据：零 sorry；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace Materialize

open TM

/-- 带子内容（从左到右，含读写头格）；与 `SpaceAccount.Cfg.content` 同一定义，
此处本地重写以免拖入重依赖。 -/
def tcont {Q Γ : Type} (c : Cfg Q Γ) : List Γ :=
  c.left.reverse ++ c.head :: c.right

/-! ## 1. 机器 -/

/-- 「写右」的下一状态：`q.val + 1`（溢出时取 0，只为让定义全；可达分支不会溢出）。 -/
def nxt (c : ℕ) (q : Fin (c + 4)) : Fin (c + 4) :=
  ⟨if q.val + 1 < c + 4 then q.val + 1 else 0, by split <;> omega⟩

theorem nxt_val (c : ℕ) (q : Fin (c + 4)) (h : q.val + 1 < c + 4) :
    (nxt c q).val = q.val + 1 := by
  simp [nxt, h]

/-- 追加机：`1^m ↦ 1^(m+c)`（`m ≥ 1`）。状态 `0` 标记 / `1` 扫右 / `2..c` 写右 /
`c+1` 写停 / `c+2` 回扫 / `c+3` 接受（= 拒绝，本机从不拒绝）。 -/
def padTM (c : ℕ) : TM (Fin (c + 4)) (Option Bool) where
  start := ⟨0, by omega⟩
  accept := ⟨c + 3, by omega⟩
  reject := ⟨c + 3, by omega⟩
  blank := none
  inp := some
  δ := fun q g =>
    if q.val = 0 then (⟨1, by omega⟩, some false, Dir.right)
    else if q.val = 1 then
      (if g = none then
        (if c = 0 then (⟨c + 2, by omega⟩, g, Dir.left)
         else (⟨2, by omega⟩, g, Dir.stay))
       else (⟨1, by omega⟩, g, Dir.right))
    else if q.val = c + 2 then
      (if g = some false then (⟨c + 3, by omega⟩, some true, Dir.stay)
       else (⟨c + 2, by omega⟩, g, Dir.left))
    else if q.val = c + 1 then (⟨c + 2, by omega⟩, some true, Dir.stay)
    else if q.val = c + 3 then (q, g, Dir.stay)
    else (nxt c q, some true, Dir.right)

@[simp] theorem padTM_start (c : ℕ) : (padTM c).start = ⟨0, by omega⟩ := rfl
@[simp] theorem padTM_accept (c : ℕ) : (padTM c).accept = ⟨c + 3, by omega⟩ := rfl
@[simp] theorem padTM_blank (c : ℕ) : (padTM c).blank = none := rfl
@[simp] theorem padTM_inp (c : ℕ) (b : Bool) : (padTM c).inp b = some b := rfl

/-- 任何 `state ≠ accept` 的格局都**没停机**（本机 `accept = reject`）。 -/
theorem not_halted (c : ℕ) (q : Fin (c + 4)) (h : q.val ≠ c + 3)
    (l : List (Option Bool)) (g : Option Bool) (r : List (Option Bool)) :
    ¬ (padTM c).halted ⟨q, l, g, r⟩ := by
  simp only [TM.halted, padTM_accept]
  rintro (h' | h')
  · exact h (congrArg Fin.val h')
  · exact h (congrArg Fin.val h')

/-! ## 2. 单步引理 -/

/-- 标记相：在最左格写 `some false`，右移。 -/
theorem step_mark (c : ℕ) (l r : List (Option Bool)) :
    (padTM c).step ⟨⟨0, by omega⟩, l, some true, r⟩
      = ⟨⟨1, by omega⟩, some false :: l, r.headD none, r.tail⟩ := by
  have hnh : ¬ (padTM c).halted ⟨⟨0, by omega⟩, l, some true, r⟩ :=
    not_halted c ⟨0, by omega⟩ (by show (0 : ℕ) ≠ c + 3; omega) l (some true) r
  rw [TM.step, if_neg hnh]
  cases r with
  | nil => simp [padTM, TM.move]
  | cons b t => simp [padTM, TM.move]

/-- 扫右相：头压 `some true`，右移。 -/
theorem step_scan (c : ℕ) (l r : List (Option Bool)) :
    (padTM c).step ⟨⟨1, by omega⟩, l, some true, r⟩
      = ⟨⟨1, by omega⟩, some true :: l, r.headD none, r.tail⟩ := by
  have hnh : ¬ (padTM c).halted ⟨⟨1, by omega⟩, l, some true, r⟩ :=
    not_halted c ⟨1, by omega⟩ (by show (1 : ℕ) ≠ c + 3; omega) l (some true) r
  rw [TM.step, if_neg hnh]
  cases r with
  | nil => simp [padTM, TM.move]
  | cons b t => simp [padTM, TM.move]

/-- 写相（右移版）：`2 ≤ j ≤ c` 时在空白处写 `some true` 并右移一格。 -/
theorem step_write_right (c : ℕ) (j : ℕ) (h2 : 2 ≤ j) (hc : j ≤ c)
    (l : List (Option Bool)) (r : List (Option Bool)) :
    (padTM c).step ⟨⟨j, by omega⟩, l, none, r⟩
      = ⟨(nxt c ⟨j, by omega⟩), some true :: l, r.headD none, r.tail⟩ := by
  have hnh : ¬ (padTM c).halted ⟨⟨j, by omega⟩, l, none, r⟩ :=
    not_halted c ⟨j, by omega⟩ (by show j ≠ c + 3; omega) l none r
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  have hc2 : j ≠ c + 2 := by omega
  have hc3 : j ≠ c + 3 := by omega
  have hc1 : j ≠ c + 1 := by omega
  rw [TM.step, if_neg hnh]
  cases r with
  | nil => simp [padTM, TM.move, h0, h1, hc2, hc3, hc1]
  | cons b t => simp [padTM, TM.move, h0, h1, hc2, hc3, hc1]

/-- 写相（收尾版）：状态 `c+1` 写下最后一个 `some true`，**不动**。 -/
theorem step_write_stay (c : ℕ) (hc : 1 ≤ c) (l : List (Option Bool)) :
    (padTM c).step ⟨⟨c + 1, by omega⟩, l, none, []⟩
      = ⟨⟨c + 2, by omega⟩, l, some true, []⟩ := by
  have hnh : ¬ (padTM c).halted ⟨⟨c + 1, by omega⟩, l, none, []⟩ :=
    not_halted c ⟨c + 1, by omega⟩ (by show (c + 1 : ℕ) ≠ c + 3; omega) l none []
  have h0 : (c + 1 : ℕ) ≠ 0 := by omega
  have h1 : (c + 1 : ℕ) ≠ 1 := by omega
  have hc2 : (c + 1 : ℕ) ≠ c + 2 := by omega
  have hc3 : (c + 1 : ℕ) ≠ c + 3 := by omega
  have hc0 : c ≠ 0 := by omega
  rw [TM.step, if_neg hnh]
  simp [padTM, TM.move, h0, h1, hc2, hc3, hc0]

/-- 回扫相：头压 `some true`，左移。 -/
theorem step_back (c : ℕ) (l r : List (Option Bool)) :
    (padTM c).step ⟨⟨c + 2, by omega⟩, l, some true, r⟩
      = ⟨⟨c + 2, by omega⟩, l.tail, l.headD none, some true :: r⟩ := by
  have hnh : ¬ (padTM c).halted ⟨⟨c + 2, by omega⟩, l, some true, r⟩ :=
    not_halted c ⟨c + 2, by omega⟩ (by show (c + 2 : ℕ) ≠ c + 3; omega) l
      (some true) r
  have h0 : (c + 2 : ℕ) ≠ 0 := by omega
  have h1 : (c + 2 : ℕ) ≠ 1 := by omega
  rw [TM.step, if_neg hnh]
  cases l with
  | nil => simp [padTM, TM.move, h0, h1]
  | cons a l' => simp [padTM, TM.move, h0, h1]

/-- 还原相：撞到标记 `some false`，写回 `some true`，接受。 -/
theorem step_restore (c : ℕ) (l r : List (Option Bool)) :
    (padTM c).step ⟨⟨c + 2, by omega⟩, l, some false, r⟩
      = ⟨⟨c + 3, by omega⟩, l, some true, r⟩ := by
  have hnh : ¬ (padTM c).halted ⟨⟨c + 2, by omega⟩, l, some false, r⟩ :=
    not_halted c ⟨c + 2, by omega⟩ (by show (c + 2 : ℕ) ≠ c + 3; omega) l
      (some false) r
  have h0 : (c + 2 : ℕ) ≠ 0 := by omega
  have h1 : (c + 2 : ℕ) ≠ 1 := by omega
  rw [TM.step, if_neg hnh]
  simp [padTM, TM.move, h0, h1]

/-! ## 3. 一元块的列表小工具 -/

/-- `1^k ++ (1 :: l) = 1^(k+1) ++ l`。 -/
theorem rep_cons (k : ℕ) (l : List (Option Bool)) :
    List.replicate k (some true) ++ some true :: l
      = List.replicate (k + 1) (some true) ++ l := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- `1 :: (1^k ++ l) = 1^(k+1) ++ l`。 -/
theorem rep_cons' (k : ℕ) (l : List (Option Bool)) :
    some true :: (List.replicate k (some true) ++ l)
      = List.replicate (k + 1) (some true) ++ l := by
  rw [List.replicate_succ, List.cons_append]

/-- 一元块的 reverse 不变。 -/
theorem reverse_replicate (n : ℕ) :
    (List.replicate n (some true) : List (Option Bool)).reverse
      = List.replicate n (some true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.reverse_cons, ih]
    rw [show ([some true] : List (Option Bool)) = List.replicate 1 (some true) from rfl]
    rw [← List.replicate_add]
    rfl

/-! ## 4. 相位引理（每相都是「对任意步数」的公式，装配时直接套） -/

/-- 扫右相：`xs` 全是 `some true` 时，`|xs|+1` 步后头停在空白上，
左文 = `xs.reverse ++ [some true] ++ pre`。 -/
theorem scan_phase (c : ℕ) (pre : List (Option Bool)) (xs : List (Option Bool))
    (hxs : ∀ x ∈ xs, x = some true) :
    (padTM c).run (xs.length + 1) ⟨⟨1, by omega⟩, pre, some true, xs⟩
      = ⟨⟨1, by omega⟩, xs.reverse ++ some true :: pre, none, []⟩ := by
  induction xs generalizing pre with
  | nil =>
    show (padTM c).step ⟨⟨1, by omega⟩, pre, some true, []⟩
      = ⟨⟨1, by omega⟩, [] ++ some true :: pre, none, []⟩
    rw [step_scan]
    rfl
  | cons x xs ih =>
    have hx : x = some true := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, y = some true := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    rw [show (x :: xs).length + 1 = (xs.length + 1) + 1 from by simp [List.length_cons]]
    rw [TM.run]
    rw [show (padTM c).step ⟨⟨1, by omega⟩, pre, some true, x :: xs⟩
        = ⟨⟨1, by omega⟩, some true :: pre, x, xs⟩ from step_scan c pre (x :: xs)]
    rw [hx, ih (some true :: pre) hxs']
    simp [List.reverse_cons, List.append_assoc]

/-- 扫右相（本机用到的具体形）：从标记后的 `1^(m-2)` 出发走 `m-1` 步，
得到左文 `1^(m-1) ++ [标记]`、头在空白上。 -/
theorem scan_phase_m (c m : ℕ) (hm : 2 ≤ m) :
    (padTM c).run (m - 1)
        ⟨⟨1, by omega⟩, [some false], some true, List.replicate (m - 2) (some true)⟩
      = ⟨⟨1, by omega⟩, List.replicate (m - 1) (some true) ++ [some false], none, []⟩ := by
  have h := scan_phase c [some false] (List.replicate (m - 2) (some true)) (by
    intro x hx
    exact List.eq_of_mem_replicate hx)
  rw [reverse_replicate] at h
  rw [show (List.replicate (m - 2) (some true)).length + 1 = m - 1 from by
    rw [List.length_replicate]; omega] at h
  rw [show List.replicate (m - 2) (some true) ++ some true :: [some false]
      = List.replicate (m - 2 + 1) (some true) ++ [some false] from
    rep_cons (m - 2) [some false]] at h
  rw [show m - 2 + 1 = m - 1 from by omega] at h
  exact h

/-- 状态 1 撞到空白：进入写相（状态 `2`），**不写不动**（`c ≥ 1`）。 -/
theorem step_scan_blank (c : ℕ) (hc : 1 ≤ c) (l : List (Option Bool)) :
    (padTM c).step ⟨⟨1, by omega⟩, l, none, []⟩
      = ⟨⟨2, by omega⟩, l, none, []⟩ := by
  have hnh : ¬ (padTM c).halted ⟨⟨1, by omega⟩, l, none, []⟩ :=
    not_halted c ⟨1, by omega⟩ (by show (1 : ℕ) ≠ c + 3; omega) l none []
  have hc0 : c ≠ 0 := by omega
  rw [TM.step, if_neg hnh]
  simp [padTM, TM.move, hc0]

/-- 写相（右移部分）：从任意状态 `j ≥ 2`、空白头出发，`k` 步（`j+k ≤ c+1`）
连写 `k` 个 `some true`，每步右移一格。 -/
theorem write_phase_right (c : ℕ) (l : List (Option Bool)) (j k : ℕ)
    (h2 : 2 ≤ j) (hk : j + k ≤ c + 1) :
    (padTM c).run k ⟨⟨j, by omega⟩, l, none, []⟩
      = ⟨⟨j + k, by omega⟩, List.replicate k (some true) ++ l, none, []⟩ := by
  induction k generalizing j l with
  | zero => rfl
  | succ k ih =>
    have hj : j ≤ c := by omega
    have hn : nxt c (⟨j, by omega⟩ : Fin (c + 4)) = ⟨j + 1, by omega⟩ := by
      apply Fin.ext
      rw [nxt_val c _ (by omega : (j : ℕ) + 1 < c + 4)]
    have hstep : (padTM c).step ⟨⟨j, by omega⟩, l, none, []⟩
        = ⟨⟨j + 1, by omega⟩, some true :: l, none, []⟩ := by
      rw [step_write_right c j h2 hj l [], hn]
      rfl
    rw [TM.run, hstep]
    rw [ih (some true :: l) (j + 1) (by omega) (by omega)]
    rw [rep_cons]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk]
    omega

/-- 写相：`c` 步把 `c` 个 `some true` 写进空白区（最后一个「不动」），
左文从 `1^a ++ [标记]` 变成 `1^(a+(c-1)) ++ [标记]`。 -/
theorem write_phase (c : ℕ) (hc : 1 ≤ c) (a : ℕ) :
    (padTM c).run c ⟨⟨2, by omega⟩, List.replicate a (some true) ++ [some false], none, []⟩
      = ⟨⟨c + 2, by omega⟩,
          List.replicate (a + (c - 1)) (some true) ++ [some false], some true, []⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  rw [TM.run_add (padTM (n + 1)) n 1]
  rw [write_phase_right (n + 1) (List.replicate a (some true) ++ [some false]) 2 n
    (by omega) (by omega)]
  rw [show (⟨2 + n, by omega⟩ : Fin (n + 1 + 4)) = ⟨n + 1 + 1, by omega⟩ from by
    apply Fin.ext; simp only [Fin.val_mk]; omega]
  rw [show (padTM (n + 1)).run 1 ⟨⟨n + 1 + 1, by omega⟩,
        List.replicate n (some true) ++ (List.replicate a (some true) ++ [some false]), none, []⟩
      = (padTM (n + 1)).step ⟨⟨n + 1 + 1, by omega⟩,
        List.replicate n (some true) ++ (List.replicate a (some true) ++ [some false]), none, []⟩
      from rfl]
  rw [step_write_stay (n + 1) (by omega)
    (List.replicate n (some true) ++ (List.replicate a (some true) ++ [some false]))]
  rw [show a + ((n + 1) - 1) = a + n from by rw [Nat.add_sub_cancel]]
  rw [show List.replicate n (some true) ++ (List.replicate a (some true) ++ [some false])
      = List.replicate (a + n) (some true) ++ [some false] from by
    rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]]

/-- 回扫相：左边 `1^k ++ [标记]`，`k` 步左移把 `k` 个 `some true` 全搬到右边，
头落在标记上。 -/
theorem back_phase (c : ℕ) (k : ℕ) (r : List (Option Bool)) :
    (padTM c).run k ⟨⟨c + 2, by omega⟩,
        List.replicate k (some true) ++ [some false], some true, r⟩
      = ⟨⟨c + 2, by omega⟩, [some false], some true,
          List.replicate k (some true) ++ r⟩ := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have hstep : (padTM c).step ⟨⟨c + 2, by omega⟩,
          some true :: (List.replicate k (some true) ++ [some false]), some true, r⟩
        = ⟨⟨c + 2, by omega⟩, List.replicate k (some true) ++ [some false],
            some true, some true :: r⟩ := by
      rw [step_back]
      rfl
    rw [show List.replicate (k + 1) (some true) ++ [some false]
        = some true :: (List.replicate k (some true) ++ [some false]) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [TM.run, hstep]
    rw [ih (some true :: r)]
    rw [rep_cons]

/-! ## 5. 主定理：`padTM` 把 `1^m` 写成 `1^(m+c)`，步数 `2*(m+c)` -/

/-- `init` 的形状（`m ≥ 1`）：左文空，头在最左的 `some true` 上。 -/
theorem init_replicate (c m : ℕ) (hm : 1 ≤ m) :
    (padTM c).init (List.replicate m true)
      = ⟨⟨0, by omega⟩, [], some true, List.replicate (m - 1) (some true)⟩ := by
  have hx : List.replicate m true = true :: List.replicate (m - 1) true := by
    cases m with
    | zero => omega
    | succ k =>
      rw [show k + 1 - 1 = k from by omega]
      rw [List.replicate_succ]
  rw [hx]
  simp [TM.init, List.map_replicate]

/-- **主定理（逐字）**：`padTM c` 在 `2*(m+c)` 步内把 `1^m` 变成 `1^(m+c)`，
且落点又是 `init` 形（`left = []`、头在最左格）——可以继续接下一台机。 -/
theorem padTM_run (c m : ℕ) (hc : 1 ≤ c) (hm : 2 ≤ m) :
    (padTM c).run (2 * (m + c) + 1) ((padTM c).init (List.replicate m true))
      = ⟨(padTM c).accept, [], some true, List.replicate (m + c - 1) (some true)⟩ := by
  set k : ℕ := (m - 1) + (c - 1) with hk
  have e0 : (padTM c).init (List.replicate m true)
      = ⟨⟨0, by omega⟩, [], some true, List.replicate (m - 1) (some true)⟩ :=
    init_replicate c m (by omega)
  have e1 : (padTM c).run 1 ⟨⟨0, by omega⟩, [], some true, List.replicate (m - 1) (some true)⟩
      = ⟨⟨1, by omega⟩, [some false], some true, List.replicate (m - 2) (some true)⟩ := by
    rw [show List.replicate (m - 1) (some true)
        = some true :: List.replicate (m - 2) (some true) from by
      rw [show m - 1 = (m - 2) + 1 from by omega, List.replicate_succ]]
    rw [show (padTM c).run 1 ⟨⟨0, by omega⟩, [], some true,
          some true :: List.replicate (m - 2) (some true)⟩
        = (padTM c).step ⟨⟨0, by omega⟩, [], some true,
          some true :: List.replicate (m - 2) (some true)⟩ from rfl]
    rw [step_mark]
    rfl
  have e2 : (padTM c).run (m - 1)
        ⟨⟨1, by omega⟩, [some false], some true, List.replicate (m - 2) (some true)⟩
      = ⟨⟨1, by omega⟩, List.replicate (m - 1) (some true) ++ [some false], none, []⟩ :=
    scan_phase_m c m hm
  have e3 : (padTM c).run 1
        ⟨⟨1, by omega⟩, List.replicate (m - 1) (some true) ++ [some false], none, []⟩
      = ⟨⟨2, by omega⟩, List.replicate (m - 1) (some true) ++ [some false], none, []⟩ := by
    rw [show (padTM c).run 1 ⟨⟨1, by omega⟩,
          List.replicate (m - 1) (some true) ++ [some false], none, []⟩
        = (padTM c).step ⟨⟨1, by omega⟩,
          List.replicate (m - 1) (some true) ++ [some false], none, []⟩ from rfl]
    rw [step_scan_blank c hc]
  have e4 : (padTM c).run c
        ⟨⟨2, by omega⟩, List.replicate (m - 1) (some true) ++ [some false], none, []⟩
      = ⟨⟨c + 2, by omega⟩,
          List.replicate ((m - 1) + (c - 1)) (some true) ++ [some false], some true, []⟩ :=
    write_phase c hc (m - 1)
  have e5 : (padTM c).run k
        ⟨⟨c + 2, by omega⟩, List.replicate k (some true) ++ [some false],
          some true, []⟩
      = ⟨⟨c + 2, by omega⟩, [some false], some true,
          List.replicate k (some true)⟩ := by
    rw [back_phase c k []]
    rw [List.append_nil]
  have e6 : (padTM c).run 1
        ⟨⟨c + 2, by omega⟩, [some false], some true,
          List.replicate k (some true)⟩
      = ⟨⟨c + 2, by omega⟩, [], some false,
          List.replicate (k + 1) (some true)⟩ := by
    rw [show (padTM c).run 1 ⟨⟨c + 2, by omega⟩, [some false], some true,
          List.replicate k (some true)⟩
        = (padTM c).step ⟨⟨c + 2, by omega⟩, [some false], some true,
          List.replicate k (some true)⟩ from rfl]
    rw [step_back]
    simp only [List.tail_cons, List.headD_cons, List.nil_append]
    rw [List.replicate_succ]
  have e7 : (padTM c).run 1
        ⟨⟨c + 2, by omega⟩, [], some false,
          List.replicate (k + 1) (some true)⟩
      = ⟨(padTM c).accept, [], some true,
          List.replicate (k + 1) (some true)⟩ := by
    rw [show (padTM c).run 1 ⟨⟨c + 2, by omega⟩, [], some false,
          List.replicate (k + 1) (some true)⟩
        = (padTM c).step ⟨⟨c + 2, by omega⟩, [], some false,
          List.replicate (k + 1) (some true)⟩ from rfl]
    rw [step_restore]
    rfl
  have hseq : 2 * (m + c) + 1 = 1 + (m - 1) + 1 + c + k + 1 + 1 := by
    rw [hk]; omega
  rw [e0, hseq]
  simp only [TM.run_add]
  rw [e1, e2, e3, e4, e5, e6, e7]
  rw [show List.replicate (k + 1) (some true)
      = List.replicate (m + c - 1) (some true) from by
    rw [hk]; rw [show (m - 1) + (c - 1) + 1 = m + c - 1 from by omega]]

/-- **没有早停（状态级）**：任何 `q.val < c+3` 的状态都不是停机态
（本机 `accept = reject = c+3`）⇒ 三个相位中途都不会停。 -/
theorem padTM_noHalt (c : ℕ) (q : Fin (c + 4)) (h : q.val < c + 3)
    (l : List (Option Bool)) (g : Option Bool) (r : List (Option Bool)) :
    ¬ (padTM c).halted ⟨q, l, g, r⟩ :=
  not_halted c q (by omega) l g r

/-- **内容形式**：`padTM c` 跑完后带子内容正是 `1^(m+c)`。 -/
theorem padTM_run_content (c m : ℕ) (hc : 1 ≤ c) (hm : 2 ≤ m) :
    tcont ((padTM c).run (2 * (m + c) + 1) ((padTM c).init (List.replicate m true)))
      = List.replicate (m + c) (some true) := by
  rw [padTM_run c m hc hm]
  simp only [tcont, List.reverse_nil, List.nil_append]
  rw [show m + c = (m + c - 1) + 1 from by omega]
  rw [List.replicate_succ]
  rw [show m + c - 1 + 1 - 1 = m + c - 1 from by omega]

/-- **小例（真跑）**：`c = 2`、`m = 3` ⇒ 带上 `1^5`。 -/
theorem padTM_example :
    tcont ((padTM 2).run (2 * (3 + 2) + 1) ((padTM 2).init (List.replicate 3 true)))
      = List.replicate 5 (some true) := by
  rw [padTM_run_content 2 3 (by decide) (by decide)]

/-- 停机性：主定理的落点确实在 `accept`（`halted` 成立）。 -/
theorem padTM_halted (c m : ℕ) (hc : 1 ≤ c) (hm : 2 ≤ m) :
    (padTM c).halted ((padTM c).run (2 * (m + c) + 1) ((padTM c).init (List.replicate m true))) := by
  rw [padTM_run c m hc hm]
  exact Or.inl rfl

/-! ## 6. `no_free_init` 的正解：`TM.init` 里没有免费初值

`SelfRefSem.no_free_init` 说 `TM.init` 的左文恒空，枚举初值拿不到。这里把
**它到底能拿到什么**写成定理（这就是「该往哪儿要初值」的完整答案）：

* 左文恒空 ⇒ 初值不可能出现在「左边」；
* 内容恒为 `x.map inp` ⇒ 初值只能来自**输入**，或在带上**长出来**（`padTM` 是样板）；
* 任何「标记在左边」的形状第一步之前都到不了（要至少一步）。

再给**替代路线**（真定理）：把 `1^(k*m)` 直接编进输入，则一台 1 步机就能
把它「materialize」出来 —— 这就是 §1 缺口在本框架下唯一诚实可行的替代。 -/

section NoFreeInit

variable {Qb Γb : Type} (B : TM Qb Γb)

/-- `TM.init` 的左文恒为 `[]`。 -/
theorem init_left_nil (x : List Bool) : (B.init x).left = [] := by
  cases x <;> rfl

/-- 非空输入的 `init` 内容就是输入（逐字读回）。 -/
theorem init_content_cons (b : Bool) (bs : List Bool) :
    tcont (B.init (b :: bs)) = (b :: bs).map B.inp := by
  simp [tcont, TM.init]

/-- 空输入的 `init` 内容恰为 `[blank]`（不是空表！）。 -/
theorem init_content_nil : tcont (B.init ([] : List Bool)) = [B.blank] := by
  simp [tcont, TM.init]

/-- 一般形：非空输入的 `init` 内容就是输入。 -/
theorem init_content (x : List Bool) (hx : x ≠ [])
    : tcont (B.init x) = x.map B.inp := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b bs => exact init_content_cons B b bs

/-- **第 0 步左文恒空**：任何「标记在左边」的初值形状（如 `left = [a]`）
在 `t = 0` 时都拿不到 ⇒ 必须靠机器自己走至少一步长出来。 -/
theorem init_left_ne_of_marker (x : List Bool) (a : Γb) :
    (B.init x).left ≠ [a] := by
  rw [init_left_nil]
  simp

/-- `init` 的状态就是 `start`。 -/
theorem init_state (x : List Bool) : (B.init x).state = B.start := by
  cases x <;> rfl

end NoFreeInit

/-! ### 6b. 替代路线：把枚举初值编进输入（`materialize_via_encoding`）

一台「单状态、`start = accept`」的机器 `idTM`：它一步不动就停，内容原样保留。
于是若输入**本身**就是 `1^(k*m)`，那么「materialize 成 k 份」是零成本的 ——
这证明：缺口不是「机器造不出来」，而是「`init` 不给」，所以正确做法是把
初值**编码进输入**（或像 `padTM` 那样从右带长出来）。 -/

/-- 一步不动就停的恒等机（单状态，`start = accept = reject`）。 -/
def idTM : TM (Fin 1) (Option Bool) where
  start := 0
  accept := 0
  reject := 0
  blank := none
  inp := some
  δ := fun _ _ => (0, none, Dir.stay)

@[simp] theorem idTM_halted (cf : Cfg (Fin 1) (Option Bool)) : idTM.halted cf := by
  unfold TM.halted idTM
  exact Or.inl (Subsingleton.elim _ _)

/-- `idTM` 跑完后内容原样（`init` 形输入 `1^m`）。 -/
theorem idTM_run_content (m : ℕ) (hm : 1 ≤ m) :
    tcont (idTM.run 1 (idTM.init (List.replicate m true)))
      = List.replicate m (some true) := by
  have hstep : idTM.step (idTM.init (List.replicate m true))
      = idTM.init (List.replicate m true) :=
    TM.step_of_halted idTM (idTM_halted _)
  have hrun : idTM.run 1 (idTM.init (List.replicate m true))
      = idTM.init (List.replicate m true) := hstep
  rw [hrun]
  cases m with
  | zero => omega
  | succ m =>
    simp [tcont, TM.init, idTM, List.map_replicate, List.replicate_succ]

/-- **替代路线（真定理）**：对任意 `k`、`m`，存在一台 1 步机把
`1^(k*m)`（已编进输入）原样「materialize」出来 —— 显式步数 `T = 1`。 -/
theorem materialize_via_encoding (k m : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ (T : ℕ) (M : TM (Fin 1) (Option Bool)),
      T = 1 ∧
      tcont (M.run T (M.init (List.replicate (k * m) true)))
        = List.replicate (k * m) (some true) := by
  refine ⟨1, idTM, rfl, ?_⟩
  exact idTM_run_content (k * m) (Nat.one_le_of_lt (Nat.mul_pos (by omega) (by omega)))

end Materialize
end PvsNP

#print axioms PvsNP.Materialize.not_halted
#print axioms PvsNP.Materialize.step_mark
#print axioms PvsNP.Materialize.step_scan
#print axioms PvsNP.Materialize.step_write_right
#print axioms PvsNP.Materialize.step_write_stay
#print axioms PvsNP.Materialize.step_back
#print axioms PvsNP.Materialize.step_restore
#print axioms PvsNP.Materialize.scan_phase
#print axioms PvsNP.Materialize.scan_phase_m
#print axioms PvsNP.Materialize.step_scan_blank
#print axioms PvsNP.Materialize.write_phase_right
#print axioms PvsNP.Materialize.write_phase
#print axioms PvsNP.Materialize.back_phase
#print axioms PvsNP.Materialize.init_replicate
#print axioms PvsNP.Materialize.padTM_run
#print axioms PvsNP.Materialize.padTM_run_content
#print axioms PvsNP.Materialize.padTM_example
#print axioms PvsNP.Materialize.padTM_noHalt
#print axioms PvsNP.Materialize.padTM_halted
#print axioms PvsNP.Materialize.init_left_nil
#print axioms PvsNP.Materialize.init_content
#print axioms PvsNP.Materialize.init_left_ne_of_marker
#print axioms PvsNP.Materialize.materialize_via_encoding
