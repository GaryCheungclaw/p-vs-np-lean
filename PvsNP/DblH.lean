import PvsNP.TranscodeU

/-!
# D5：`ΓH` 上的一元加倍机 `dblH`（`hw^n ↦ hw^{2n}`）

`HornerUnary.horner_chain` 的 `A` 槽位要一台「`hw^n ↦ hw^m`、左带原样、读头回块首」的
算术机。本文件交付 `m = 2n` 的那台：`dblH`。

## 算法（不用计数器，用标记）

块 `hw^n` 后面跟着一个空白终结格（`hz`）。手法（与 `DupTM2` 同宗）：

* 先把块首的 `hw` 改写成哨兵 `hs`（算作「已计一个」），跑到块尾空白；
* 每轮：在块的右端空白处写一个拷贝 `ho`，再从右往左找回最右一个**未标记** `hw`，
  把它标成 `hm`、跑回块尾写下一个 `ho`（拷贝数 +1）；
* 左边只剩哨兵 `hs`（所有 `hw` 都成了 `hm`）时停：此时块形 `hs hm^{n-1} ho^n`；
* 归一相：`hm → hw`、`ho → hw`（留 `hs`），再反向走到 `hs`，把 `hs → hw` 收尾。

出口：`hw^{2n}` 连续块、读头回到块首、左带 `L` 原样。因为块在长大，块后面的**空白**
会被吃掉（单带机无法在无哨兵的情况下右移任意后缀，见 `NOTES_E2_SHIFT`），所以本机规格
写成「块尾只跟一个空白格」：`cfH 0 L (hw^n ++ [hz]) ↦ cfH 9 L (hw^{2n} ++ [hz])`。
这正是 Horner 链入口 `encU` 出口的形状（`rest = []`），足够端到端接 `polyEval [0,2]`。

## 步数（如实，二次）

`dblSteps n = 2n² + 7n + 3`（`n ≥ 1`；`n = 0` 时 1 步）。每轮代价 `4k+2`（`k` = 当前拷贝数），
`n-1` 轮求和即 `Σ_{k=1}^{n-1}(4k+2) = 2n² - 2`，加起始 `n+3`、收尾 `6n+2`。是 `O(n²)`，不是线性。

判据：零 sorry、零 admit；公理只有 `propext` / `Quot.sound`。
-/

namespace PvsNP
namespace DblH

open PvsNP.HeadTM3

set_option maxHeartbeats 800000

/-! ## 0. 符号不等式（`ΓH = Fin 10`，逐个 `decide`） -/

theorem ho_ne_hw : ho ≠ hw := by decide
theorem ho_ne_hs : ho ≠ hs := by decide
theorem ho_ne_hz : ho ≠ hz := by decide
theorem hm_ne_hw : hm ≠ hw := by decide
theorem hm_ne_ho : hm ≠ ho := by decide
theorem hm_ne_hs : hm ≠ hs := by decide
theorem hm_ne_hz : hm ≠ hz := by decide
theorem hw_ne_hs : hw ≠ hs := by decide
theorem hs_ne_ho : hs ≠ ho := ho_ne_hs.symm

/-! ## 1. 机器（状态 `0..6` 干活，`9` 接受、`10` 拒绝）

* `0` 起始：块首 `hw → hs`、右移；非 `hw`（块空）直接接受；
* `1` 右行到块尾空白；撞 `hz` 转 `2`；
* `2` 在块尾空白写一个拷贝 `ho`（`stay`），转 `3`；
* `3` 左行（`ho`/`hm` 都跨过）：遇 `hw` → 标 `hm`、转 `1`；遇 `hs` → 转 `4`（收尾）；
* `4` 右行归一：`ho`/`hm`/`hw → hw`，`hs` 留着，撞 `hz` 转 `5`；
* `5` 左行（跨过 `hw`），撞 `hs` 转 `6`；
* `6` 收尾：`hs → hw`，接受。 -/

def dblH : TM ℕ ΓH where
  start := 0
  accept := 9
  reject := 10
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := fun q g =>
    match q with
    | 0 => if g = hw then (1, hs, Dir.stay) else (9, g, Dir.stay)
    | 1 => if g = hz then (2, hz, Dir.stay) else (1, g, Dir.right)
    | 2 => (3, ho, Dir.stay)
    | 3 => if g = hw then (1, hm, Dir.stay)
           else if g = hs then (4, hs, Dir.stay) else (3, g, Dir.left)
    | 4 => if g = hz then (5, hz, Dir.left)
           else if g = hs then (4, hs, Dir.right) else (4, hw, Dir.right)
    | 5 => if g = hs then (6, hs, Dir.stay) else (5, g, Dir.left)
    | _ => (9, hw, Dir.stay)

/-! ## 2. 单步骨架 -/

/-- 非停机态下 `step` 就是 `δ` 后 `move`（`ΓH` 版，针对 `cfH`）。 -/
theorem step_cfH (q : ℕ) (hq : q ≠ dblH.accept) (hq' : q ≠ dblH.reject)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    dblH.step (cfH q L (g :: R)) =
      (let r := dblH.δ q g; dblH.move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ dblH.halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem run_one (c : Cfg ℕ ΓH) : dblH.run 1 c = dblH.step c := rfl

/-- 左移一格（左带非空）。 -/
theorem step_left (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 10)
    (hd : dblH.δ q a = (q', a', Dir.left)) (b : ΓH) (L R : List ΓH) :
    dblH.step (cfH q (b :: L) (a :: R)) = cfH q' L (b :: a' :: R) := by
  have h : dblH.step (cfH q (b :: L) (a :: R))
      = (let r := dblH.δ q a; dblH.move r.1 (b :: L) r.2.1 R r.2.2) :=
    step_cfH q hq hq' (b :: L) a R
  rw [h, hd]; simp [TM.move, cfH]

/-- 右移一格（右带有下一格）。 -/
theorem step_right (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 10)
    (hd : dblH.δ q a = (q', a', Dir.right)) (b : ΓH) (L R : List ΓH) :
    dblH.step (cfH q L (a :: b :: R)) = cfH q' (a' :: L) (b :: R) := by
  have h : dblH.step (cfH q L (a :: b :: R))
      = (let r := dblH.δ q a; dblH.move r.1 L r.2.1 (b :: R) r.2.2) :=
    step_cfH q hq hq' L a (b :: R)
  rw [h, hd]; simp [TM.move, cfH]

/-- 右移一格（右带空，撞新空白）。 -/
theorem step_right_blank (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 10)
    (hd : dblH.δ q a = (q', a', Dir.right)) (L : List ΓH) :
    dblH.step (cfH q L [a]) = cfH q' (a' :: L) [] := by
  show dblH.step (cfH q L (a :: [])) = cfH q' (a' :: L) []
  have h : dblH.step (cfH q L (a :: []))
      = (let r := dblH.δ q a; dblH.move r.1 L r.2.1 [] r.2.2) :=
    step_cfH q hq hq' L a []
  rw [h, hd]; simp [TM.move, cfH, dblH]

/-- 原地写（`stay`）。 -/
theorem step_stay (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 10)
    (hd : dblH.δ q a = (q', a', Dir.stay)) (L R : List ΓH) :
    dblH.step (cfH q L (a :: R)) = cfH q' L (a' :: R) := by
  have h : dblH.step (cfH q L (a :: R))
      = (let r := dblH.δ q a; dblH.move r.1 L r.2.1 R r.2.2) :=
    step_cfH q hq hq' L a R
  rw [h, hd]; simp [TM.move, cfH]

/-! ## 3. 转移表（逐条） -/

theorem d0_hw : dblH.δ 0 hw = (1, hs, Dir.stay) := by decide
theorem d0_other (g : ΓH) (h : g ≠ hw) : dblH.δ 0 g = (9, g, Dir.stay) := by
  simp only [dblH]; split <;> simp_all
theorem d1_hz : dblH.δ 1 hz = (2, hz, Dir.stay) := by decide
theorem d1_other (g : ΓH) (h : g ≠ hz) : dblH.δ 1 g = (1, g, Dir.right) := by
  simp only [dblH]; split <;> simp_all
theorem d2 (g : ΓH) : dblH.δ 2 g = (3, ho, Dir.stay) := by simp only [dblH]
theorem d3_hw : dblH.δ 3 hw = (1, hm, Dir.stay) := by decide
theorem d3_hs : dblH.δ 3 hs = (4, hs, Dir.stay) := by decide
theorem d3_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hs) :
    dblH.δ 3 g = (3, g, Dir.left) := by
  simp only [dblH]; split <;> simp_all
theorem d4_hz : dblH.δ 4 hz = (5, hz, Dir.left) := by decide
theorem d4_hs : dblH.δ 4 hs = (4, hs, Dir.right) := by decide
theorem d4_other (g : ΓH) (h1 : g ≠ hz) (h2 : g ≠ hs) :
    dblH.δ 4 g = (4, hw, Dir.right) := by
  simp only [dblH]; split <;> simp_all
theorem d5_hs : dblH.δ 5 hs = (6, hs, Dir.stay) := by decide
theorem d5_other (g : ΓH) (h : g ≠ hs) : dblH.δ 5 g = (5, g, Dir.left) := by
  simp only [dblH]; split <;> simp_all
theorem d6 (g : ΓH) : dblH.δ 6 g = (9, hw, Dir.stay) := by
  simp only [dblH]

/-! ## 4. 三条通用「走路」引理 -/

/-- 右行，走过 `l`、停在 `b` 上（`l` 里每格都「写回自己、右移」）。 -/
theorem walkR_to (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 10) :
    ∀ (l : List ΓH) (b : ΓH) (L R : List ΓH),
      (∀ g ∈ l, dblH.δ q g = (q, g, Dir.right)) →
      dblH.run l.length (cfH q L (l ++ b :: R)) = cfH q (l.reverse ++ L) (b :: R)
  | [], b, L, R, _ => by simp [TM.run]
  | x :: xs, b, L, R, hp => by
    show dblH.run xs.length (dblH.step (cfH q L ((x :: xs) ++ b :: R)))
        = cfH q ((x :: xs).reverse ++ L) (b :: R)
    have hstep : dblH.step (cfH q L ((x :: xs) ++ b :: R)) = cfH q (x :: L) (xs ++ b :: R) := by
      cases xs with
      | nil => simpa using step_right q q x x hq hq' (hp x (by simp)) b L R
      | cons y ys => simpa using step_right q q x x hq hq' (hp x (by simp)) y L (ys ++ b :: R)
    rw [hstep, walkR_to q hq hq' xs b (x :: L) R (fun g hg => hp g (by simp [hg]))]
    simp [List.reverse_cons, List.append_assoc]

/-- 右行，走过 `l`、停在右端空白（`cfH` 右带空了）。 -/
theorem walkR_blank (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 10) :
    ∀ (l : List ΓH) (L : List ΓH),
      (∀ g ∈ l, dblH.δ q g = (q, g, Dir.right)) →
      dblH.run l.length (cfH q L l) = cfH q (l.reverse ++ L) []
  | [], L, _ => by simp [TM.run]
  | x :: xs, L, hp => by
    cases xs with
    | nil =>
      show dblH.run 1 (cfH q L [x]) = cfH q ([x].reverse ++ L) []
      rw [run_one]
      exact step_right_blank q q x x hq hq' (hp x (by simp)) L
    | cons y ys =>
      have hstep : dblH.step (cfH q L (x :: y :: ys)) = cfH q (x :: L) (y :: ys) := by
        simpa using step_right q q x x hq hq' (hp x (by simp)) y L ys
      show dblH.run (y :: ys).length (dblH.step (cfH q L (x :: y :: ys)))
        = cfH q ((x :: y :: ys).reverse ++ L) []
      rw [hstep, walkR_blank q hq hq' (y :: ys) (x :: L) (fun g hg => hp g (by simp [hg]))]
      simp [List.reverse_cons, List.append_assoc]

/-- 左行，走过 `l`、停在 `b` 上（`l` 与读头格 `x` 都「写回自己、左移」）。 -/
theorem walkL_gen (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 10) :
    ∀ (x : ΓH) (l : List ΓH) (b : ΓH) (L R : List ΓH),
      (∀ g ∈ (x :: l), dblH.δ q g = (q, g, Dir.left)) →
      dblH.run (l.length + 1) (cfH q (l ++ b :: L) (x :: R))
        = cfH q L (b :: (x :: l).reverse ++ R)
  | x, [], b, L, R, hp => by
    show dblH.run 1 (cfH q (b :: L) (x :: R)) = cfH q L (b :: [x].reverse ++ R)
    rw [run_one]
    rw [step_left q q x x hq hq' (hp x (by simp)) b L R]
    simp
  | x, y :: l', b, L, R, hp => by
    show dblH.run (l'.length + 1) (dblH.step (cfH q ((y :: l') ++ b :: L) (x :: R)))
        = cfH q L (b :: (x :: y :: l').reverse ++ R)
    have hstep : dblH.step (cfH q ((y :: l') ++ b :: L) (x :: R))
        = cfH q (l' ++ b :: L) (y :: x :: R) := by
      simpa using step_left q q x x hq hq' (hp x (by simp)) y (l' ++ b :: L) R
    rw [hstep, walkL_gen q hq hq' y l' b L (x :: R) (fun g hg => hp g (by simp [hg]))]
    simp [List.reverse_cons, List.append_assoc]

/-- 右行「写常数」：`l` 里每格都写成 `c`、右移。 -/
theorem rwR_const (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 10) (c : ΓH) :
    ∀ (l : List ΓH) (L R : List ΓH),
      (∀ g ∈ l, dblH.δ q g = (q, c, Dir.right)) →
      dblH.run l.length (cfH q L (l ++ R)) = cfH q (List.replicate l.length c ++ L) R
  | [], L, R, _ => by simp [TM.run]
  | x :: xs, L, R, hp => by
    show dblH.run xs.length (dblH.step (cfH q L ((x :: xs) ++ R)))
        = cfH q (List.replicate (x :: xs).length c ++ L) R
    have hstep : dblH.step (cfH q L ((x :: xs) ++ R)) = cfH q (c :: L) (xs ++ R) := by
      cases xs with
      | nil =>
        cases R with
        | nil => simpa using step_right_blank q q x c hq hq' (hp x (by simp)) L
        | cons b R' => simpa using step_right q q x c hq hq' (hp x (by simp)) b L R'
      | cons y ys => simpa using step_right q q x c hq hq' (hp x (by simp)) y L (ys ++ R)
    rw [hstep, rwR_const q hq hq' c xs (c :: L) R (fun g hg => hp g (by simp [hg]))]
    rw [show (x :: xs).length = xs.length + 1 from by simp, rep_cons_append, List.replicate_succ]

/-! ## 5. 组合工具与小件 -/

/-- 三段 `run` 拆分。 -/
theorem run_three (a b c : ℕ) (c₀ : Cfg ℕ ΓH) :
    dblH.run (a + b + c) c₀ = dblH.run c (dblH.run b (dblH.run a c₀)) := by
  rw [TM.run_add, TM.run_add]

/-- `replicate m x = x :: replicate (m-1) x`（`m ≥ 1`）。 -/
theorem rep_succ' {m : ℕ} (hm : 1 ≤ m) (x : ΓH) :
    List.replicate m x = x :: List.replicate (m-1) x := by
  cases m with
  | zero => omega
  | succ j => rfl

theorem rep_ne_nil' {m : ℕ} (hm : 1 ≤ m) (x : ΓH) : List.replicate m x ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [List.length_replicate, List.length_nil] at this
  omega

/-- `(hs :: hw^{n-1})` 反转 = `hw^{n-1} ++ [hs]`。 -/
theorem rev_phase0 (n : ℕ) :
    (hs :: List.replicate (n-1) hw).reverse = List.replicate (n-1) hw ++ [hs] := by
  rw [List.reverse_cons, rev_rep]

/-- `(ho :: ho^{k-1} ++ hm^{k-1})` 反转 = `hm^{k-1} ++ ho^k`（`k ≥ 1`）。 -/
theorem rev_pass (k : ℕ) (hk : 1 ≤ k) :
    (ho :: (List.replicate (k-1) ho ++ List.replicate (k-1) hm)).reverse
      = List.replicate (k-1) hm ++ List.replicate k ho := by
  rw [List.reverse_cons, List.reverse_append, rev_rep, rev_rep, List.append_assoc]
  rw [rep_append_one (k-1) ho, show k - 1 + 1 = k from by omega]

/-- `(hw :: hw^m)` 反转 = `hw^{m+1}`。 -/
theorem rev_hw (m : ℕ) :
    (hw :: List.replicate m hw).reverse = List.replicate (m+1) hw := by
  rw [List.reverse_cons, rev_rep, rep_append_one]

/-! ## 6. 第 `k` 轮入口配置 -/

/-- 第 `k` 轮入口：`k` 个拷贝、`k-1` 个标记、`n-k` 个未标记 `hw`；读头在最右的拷贝 `ho` 上，右带空。 -/
def C (n : ℕ) (L : List ΓH) (k : ℕ) : Cfg ℕ ΓH :=
  cfH 3 ((List.replicate (k-1) ho ++ List.replicate (k-1) hm)
          ++ List.replicate (n-k) hw ++ hs :: L) [ho]

/-! ## 7. 起始相：`hw^n ++ [hz]` → `C 1`（`n` 步扫描 + 3 步收口） -/

theorem phase0 (n : ℕ) (L : List ΓH) (hn : 1 ≤ n) :
    dblH.run (n + 3) (cfH 0 L (List.replicate n hw ++ [hz])) = C n L 1 := by
  rw [rep_succ' hn hw]
  rw [List.cons_append]
  rw [show n + 3 = 1 + (n + 1 + 1) from by omega, TM.run_add, run_one]
  rw [step_stay 0 1 hw hs (by decide) (by decide) d0_hw L (List.replicate (n-1) hw ++ [hz])]
  rw [show n + 1 + 1 = (hs :: List.replicate (n-1) hw).length + (1 + 1) from by simp only [List.length_cons, List.length_replicate]; omega, TM.run_add]
  rw [show hs :: (List.replicate (n-1) hw ++ [hz])
        = (hs :: List.replicate (n-1) hw) ++ hz :: [] from rfl]
  rw [walkR_to 1 (by decide) (by decide) (hs :: List.replicate (n-1) hw) hz L []
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact d1_other hs hs_ne_hz
          · rw [List.eq_of_mem_replicate hg']; exact d1_other hw hw_ne_hz)]
  rw [List.reverse_cons, rev_rep]
  have hnorm : List.replicate (n-1) hw ++ [hs] ++ L
      = List.replicate (n-1) hw ++ hs :: L := by
    rw [List.append_assoc, List.cons_append, List.nil_append]
  rw [hnorm]
  rw [show (1:ℕ) + 1 = 2 from rfl]
  show dblH.step (dblH.step (cfH 1 (List.replicate (n-1) hw ++ hs :: L) [hz])) = C n L 1
  rw [step_stay 1 2 hz hz (by decide) (by decide) d1_hz (List.replicate (n-1) hw ++ hs :: L) []]
  rw [step_stay 2 3 hz ho (by decide) (by decide) (d2 hz) (List.replicate (n-1) hw ++ hs :: L) []]
  simp only [C, List.replicate, List.nil_append, List.append_assoc]
  rfl


/-- 原地写（右带已空，头在空白）：`cfH q L [] ↦ cfH q' L [a']`。 -/
theorem step_stay_blank (q q' : ℕ) (a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 10)
    (hd : dblH.δ q hz = (q', a', Dir.stay)) (L : List ΓH) :
    dblH.step (cfH q L []) = cfH q' L [a'] := by
  show dblH.step (cfH q L (hz :: [])) = cfH q' L (a' :: [])
  exact step_stay q q' hz a' hq hq' hd L []

/-! ## 8. 一轮：`C k → C (k+1)`（`4k+2` 步） -/

/-- `C k`（`k < n`）化成「左扫 + 停在最右未标记 `hw`」的显式形状。 -/
theorem C_form (n : ℕ) (L : List ΓH) (k : ℕ) (hkn : k < n) :
    C n L k = cfH 3 ((List.replicate (k-1) ho ++ List.replicate (k-1) hm)
      ++ hw :: (List.replicate (n-k-1) hw ++ hs :: L)) [ho] := by
  unfold C
  rw [rep_succ' (by omega : 1 ≤ n - k) hw]
  rw [List.append_assoc, List.cons_append]

/-- `hm :: (hm^{k-1} ++ Y) = hm^k ++ Y`（`k ≥ 1`）。 -/
theorem mark_shape (k : ℕ) (hk : 1 ≤ k) (Y : List ΓH) :
    hm :: (List.replicate (k-1) hm ++ Y) = List.replicate k hm ++ Y := by
  simp only [rep_succ' hk hm, List.cons_append]

theorem cyc (n : ℕ) (L : List ΓH) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    dblH.run (4*k + 2) (C n L k) = C n L (k+1) := by
  rw [C_form n L k hkn]
  rw [show 4*k + 2
        = ((List.replicate (k-1) ho ++ List.replicate (k-1) hm).length + 1)
          + (1 + ((List.replicate k hm ++ List.replicate k ho).length + (1 + 1))) from by
        simp only [List.length_append, List.length_replicate]; omega]
  rw [TM.run_add]
  -- 相位1：左扫过 ho^{k-1} ++ hm^{k-1}，停在最右未标记 hw
  rw [walkL_gen 3 (by decide) (by decide) ho
        (List.replicate (k-1) ho ++ List.replicate (k-1) hm) hw
        (List.replicate (n-k-1) hw ++ hs :: L) []
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact d3_other ho ho_ne_hw ho_ne_hs
          · rcases List.mem_append.mp hg' with h | h
            · rw [List.eq_of_mem_replicate h]; exact d3_other ho ho_ne_hw ho_ne_hs
            · rw [List.eq_of_mem_replicate h]; exact d3_other hm hm_ne_hw hm_ne_hs)]
  rw [rev_pass k hk1, List.append_nil]
  rw [TM.run_add, run_one]
  -- 相位2：标记（stay）
  rw [step_stay 3 1 hw hm (by decide) (by decide) d3_hw
        (List.replicate (n-k-1) hw ++ hs :: L)
        (List.replicate (k-1) hm ++ List.replicate k ho)]
  rw [mark_shape k hk1 (List.replicate k ho)]
  rw [TM.run_add]
  -- 相位3：右扫过 hm^k ++ ho^k 到空白
  rw [walkR_blank 1 (by decide) (by decide)
        (List.replicate k hm ++ List.replicate k ho) (List.replicate (n-k-1) hw ++ hs :: L)
        (by
          intro g hg
          rcases List.mem_append.mp hg with h | h
          · rw [List.eq_of_mem_replicate h]; exact d1_other hm hm_ne_hz
          · rw [List.eq_of_mem_replicate h]; exact d1_other ho ho_ne_hz)]
  rw [List.reverse_append, rev_rep, rev_rep]
  -- 相位4、5：撞空白 → 写拷贝 → 回 `C (k+1)`
  rw [show (1:ℕ) + 1 = 2 from rfl]
  show dblH.step (dblH.step (cfH 1
      ((List.replicate k ho ++ List.replicate k hm) ++ (List.replicate (n-k-1) hw ++ hs :: L)) [])) = C n L (k+1)
  rw [step_stay_blank 1 2 hz (by decide) (by decide) d1_hz
        ((List.replicate k ho ++ List.replicate k hm) ++ (List.replicate (n-k-1) hw ++ hs :: L))]
  rw [step_stay 2 3 hz ho (by decide) (by decide) (d2 hz)
        ((List.replicate k ho ++ List.replicate k hm) ++ (List.replicate (n-k-1) hw ++ hs :: L)) []]
  simp only [C]
  rw [show k + 1 - 1 = k from by omega, show n - (k + 1) = n - k - 1 from by omega,
      ← List.append_assoc]


/-- 右行「写常数」到右端空白：`cfH q L l ↦ cfH q (c^{|l|} ++ L) []`。 -/
theorem rwR_self (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 10) (c : ΓH) :
    ∀ (l : List ΓH) (L : List ΓH),
      (∀ g ∈ l, dblH.δ q g = (q, c, Dir.right)) →
      dblH.run l.length (cfH q L l) = cfH q (List.replicate l.length c ++ L) []
  | [], L, _ => by simp [TM.run]
  | x :: xs, L, hp => by
    cases xs with
    | nil =>
      show dblH.run 1 (cfH q L [x]) = cfH q (List.replicate 1 c ++ L) []
      rw [run_one]
      rw [step_right_blank q q x c hq hq' (hp x (by simp)) L]
      simp
    | cons y ys =>
      have hstep : dblH.step (cfH q L (x :: y :: ys)) = cfH q (c :: L) (y :: ys) := by
        simpa using step_right q q x c hq hq' (hp x (by simp)) y L ys
      show dblH.run (y :: ys).length (dblH.step (cfH q L (x :: y :: ys)))
        = cfH q (List.replicate (x :: y :: ys).length c ++ L) []
      rw [hstep, rwR_self q hq hq' c (y :: ys) (c :: L) (fun g hg => hp g (by simp [hg]))]
      simp only [show (x :: y :: ys).length = (y :: ys).length + 1 from by simp,
        List.replicate_succ, rep_cons_append, List.cons_append]

/-- `C n L n` 化成「左扫到哨兵」的显式形状。 -/
theorem C_full (n : ℕ) (L : List ΓH) :
    C n L n = cfH 3 ((List.replicate (n-1) ho ++ List.replicate (n-1) hm) ++ hs :: L) [ho] := by
  unfold C
  simp

/-! ## 9. 收尾相：`C n → hw^{2n} ++ [hz]`（`6n+2` 步） -/

theorem fin1 (n : ℕ) (L : List ΓH) (hn : 1 ≤ n) :
    dblH.run (2*n) (C n L n)
      = cfH 4 L (hs :: (List.replicate (n-1) hm ++ List.replicate n ho)) := by
  rw [C_full n L]
  rw [show 2*n = ((List.replicate (n-1) ho ++ List.replicate (n-1) hm).length + 1) + 1 from by
        simp only [List.length_append, List.length_replicate]; omega]
  rw [TM.run_add]
  rw [walkL_gen 3 (by decide) (by decide) ho
        (List.replicate (n-1) ho ++ List.replicate (n-1) hm) hs L []
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact d3_other ho ho_ne_hw ho_ne_hs
          · rcases List.mem_append.mp hg' with h | h
            · rw [List.eq_of_mem_replicate h]; exact d3_other ho ho_ne_hw ho_ne_hs
            · rw [List.eq_of_mem_replicate h]; exact d3_other hm hm_ne_hw hm_ne_hs)]
  rw [List.append_nil, rev_pass n hn, run_one]
  rw [step_stay 3 4 hs hs (by decide) (by decide) d3_hs L
        (List.replicate (n-1) hm ++ List.replicate n ho)]

theorem fin2 (n : ℕ) (L : List ΓH) (hn : 1 ≤ n) :
    dblH.run (2*n+1)
        (cfH 4 L (hs :: (List.replicate (n-1) hm ++ List.replicate n ho)))
      = cfH 5 (List.replicate (2*n-1-1) hw ++ hs :: L) (hw :: hz :: []) := by
  rw [show 2*n + 1 = 1 + ((List.replicate (n-1) hm ++ List.replicate n ho).length + 1) from by
        simp only [List.length_append, List.length_replicate]; omega]
  rw [TM.run_add, run_one]
  obtain ⟨b, R', hrest⟩ := List.exists_cons_of_ne_nil
    (by
      intro h
      have hl := congrArg List.length h
      rw [List.length_append, List.length_replicate, List.length_replicate, List.length_nil] at hl
      omega :
      (List.replicate (n-1) hm ++ List.replicate n ho) ≠ [])
  rw [hrest]
  rw [step_right 4 4 hs hs (by decide) (by decide) d4_hs b L R']
  rw [← hrest]
  rw [TM.run_add]
  rw [rwR_self 4 (by decide) (by decide) hw (List.replicate (n-1) hm ++ List.replicate n ho) (hs :: L)
        (by
          intro g hg
          rcases List.mem_append.mp hg with h | h
          · rw [List.eq_of_mem_replicate h]; exact d4_other hm hm_ne_hz hm_ne_hs
          · rw [List.eq_of_mem_replicate h]; exact d4_other ho ho_ne_hz ho_ne_hs)]
  rw [run_one]
  rw [show List.replicate (List.replicate (n-1) hm ++ List.replicate n ho).length hw ++ hs :: L
        = List.replicate (2*n-1) hw ++ hs :: L from by
        rw [show (List.replicate (n-1) hm ++ List.replicate n ho).length = 2*n-1 from by
              simp only [List.length_append, List.length_replicate]; omega]]
  rw [rep_succ' (by omega : 1 ≤ 2*n-1) hw, List.cons_append]
  show dblH.step (cfH 4 (hw :: (List.replicate (2*n-1-1) hw ++ hs :: L)) (hz :: [])) = _
  rw [step_left 4 5 hz hz (by decide) (by decide) d4_hz hw
        (List.replicate (2*n-1-1) hw ++ hs :: L) []]

theorem fin3 (n : ℕ) (L : List ΓH) (hn : 1 ≤ n) :
    dblH.run (2*n+1)
        (cfH 5 (List.replicate (2*n-1-1) hw ++ hs :: L) (hw :: hz :: []))
      = cfH 9 L (List.replicate (2*n) hw ++ [hz]) := by
  rw [show 2*n + 1 = ((List.replicate (2*n-1-1) hw).length + 1) + (1 + 1) from by
        simp only [List.length_replicate]; omega]
  rw [TM.run_add]
  rw [walkL_gen 5 (by decide) (by decide) hw (List.replicate (2*n-1-1) hw) hs L [hz]
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact d5_other hw hw_ne_hs
          · rw [List.eq_of_mem_replicate hg']; exact d5_other hw hw_ne_hs)]
  rw [rev_hw (2*n-1-1), show 2*n-1-1+1 = 2*n-1 from by omega]
  rw [show (1:ℕ) + 1 = 2 from rfl]
  show dblH.step (dblH.step (cfH 5 L (hs :: (List.replicate (2*n-1) hw ++ [hz])))) = _
  rw [step_stay 5 6 hs hs (by decide) (by decide) d5_hs L (List.replicate (2*n-1) hw ++ [hz])]
  rw [step_stay 6 9 hs hw (by decide) (by decide) (d6 hs) L (List.replicate (2*n-1) hw ++ [hz])]
  rw [rep_succ' (by omega : 1 ≤ 2*n) hw, List.cons_append]

theorem finalphase (n : ℕ) (L : List ΓH) (hn : 1 ≤ n) :
    dblH.run (6*n + 2) (C n L n) = cfH 9 L (List.replicate (2*n) hw ++ [hz]) := by
  have h12 : dblH.run (2*n + (2*n+1)) (C n L n)
      = cfH 5 (List.replicate (2*n-1-1) hw ++ hs :: L) (hw :: hz :: []) := by
    rw [TM.run_add (m := 2*n) (n := 2*n+1), fin1 n L hn, fin2 n L hn]
  rw [show 6*n + 2 = (2*n + (2*n+1)) + (2*n+1) from by omega,
      TM.run_add (m := 2*n + (2*n+1)) (n := 2*n+1), h12, fin3 n L hn]


/-! ## 10. 主循环与主定理 -/

/-- 循环步数：从 `C k` 起，`j` 轮（每轮 `k` 递增），每轮 `4k+2` 步。 -/
def loopSteps (n k : ℕ) : ℕ → ℕ
  | 0 => 0
  | (j+1) => (4*k + 2) + loopSteps n (k+1) j

theorem loop_aux (n : ℕ) (L : List ΓH) :
    ∀ (k j : ℕ), k + j = n → 1 ≤ k →
      dblH.run (loopSteps n k j) (C n L k) = C n L n
  | k, 0, hkn, _ => by
    have hk : k = n := by omega
    subst hk
    simp [loopSteps, TM.run]
  | k, (j+1), hkn, hk1 => by
    have hklt : k < n := by omega
    rw [show loopSteps n k (j+1) = (4*k+2) + loopSteps n (k+1) j from rfl,
        TM.run_add (m := 4*k+2) (n := loopSteps n (k+1) j), cyc n L k hk1 hklt]
    exact loop_aux n L (k+1) j (by omega) (by omega)

/-- 总步数（如实，二次）：`n ≥ 1` 时 `n² + ...` 不成立，实际是 `2n² + 7n + 3` 量级，
这里写成「段和」形式，`n = 0` 时 1 步。 -/
def dblSteps (n : ℕ) : ℕ :=
  if n = 0 then 1 else (n + 3) + loopSteps n 1 (n-1) + (6*n + 2)

/-- **主定理**：`hw^n`（块尾一个空白）→ `hw^{2n}`，左带 `L` 原样、读头回块首、接受态。 -/
theorem dblH_run (n : ℕ) (L : List ΓH) :
    dblH.run (dblSteps n) (cfH 0 L (List.replicate n hw ++ [hz]))
      = cfH 9 L (List.replicate (2*n) hw ++ [hz]) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [show dblSteps 0 = 1 from by simp [dblSteps]]
    show dblH.step (cfH 0 L (List.replicate 0 hw ++ [hz]))
      = cfH 9 L (List.replicate 0 hw ++ [hz])
    rw [show List.replicate 0 hw ++ [hz] = [hz] from rfl]
    rw [step_stay 0 9 hz hz (by decide) (by decide) (d0_other hz (by decide)) L []]
  · have hn : 1 ≤ n := hpos
    rw [show dblSteps n = (n + 3) + loopSteps n 1 (n-1) + (6*n + 2) from by
          simp only [dblSteps]; rw [if_neg (by omega)]]
    rw [TM.run_add (m := (n+3) + loopSteps n 1 (n-1)) (n := 6*n + 2),
        TM.run_add (m := n + 3) (n := loopSteps n 1 (n-1)),
        phase0 n L hn, loop_aux n L 1 (n-1) (by omega) (le_refl 1), finalphase n L hn]

/-! ## 11. `decide` 真跑：`n = 0, 1, 2` -/

theorem dblH_run_zero :
    dblH.run (dblSteps 0) (cfH 0 [] ([hz])) = cfH 9 [] ([hz]) := by decide

theorem dblH_run_one :
    dblH.run (dblSteps 1) (cfH 0 [] ([hw, hz])) = cfH 9 [] ([hw, hw, hz]) := by decide

theorem dblH_run_two :
    dblH.run (dblSteps 2) (cfH 0 [] ([hw, hw, hz]))
      = cfH 9 [] ([hw, hw, hw, hw, hz]) := by decide

end DblH
end PvsNP

#print axioms PvsNP.DblH.step_stay
#print axioms PvsNP.DblH.walkR_to
#print axioms PvsNP.DblH.walkL_gen
#print axioms PvsNP.DblH.rwR_const
#print axioms PvsNP.DblH.phase0
#print axioms PvsNP.DblH.cyc
#print axioms PvsNP.DblH.finalphase
#print axioms PvsNP.DblH.dblH_run
#print axioms PvsNP.DblH.dblH_run_two
