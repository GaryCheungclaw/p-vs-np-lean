import PvsNP.ChkStateH

/-!
# 值驱动的符号改写机（`UniformPatch`）

## 为什么需要这个文件

`ApplyTM.applyTM (W g' : ℕ) (d : Dir)` 把 `W`（被仿真机的符号数）、`g'`（头位置）、
`d`（方向）**烧进转移表**：`aδ W g' d` 是编译期函数，`applyTM` 只能跑写死参数的机器。
`CodeOracle2.codeOracle2` 的机器是从**查询串**解出来的，这三个量随输入变化 ⇒
必须做成「运行期从带上读」的机器。

## 本文件交付（零 sorry / 零 admit）

两个**零编译期参数**的机器，参数全部从带上的一元块读：

1. `posIn`（值驱动定位）：入口 `hw^W ho hw^v ho hz^W T`（头在最左 `hw`），
   出口读头落在 `hz^W` 区的**第 `v` 个**符号上（`0` 基），`W` 块、`v` 块原样保留；
   `posIn_run`（`1 ≤ v`）/ `posIn_zero`（`v = 0`）/ `posIn_space` / `posIn_decide`。
   步数 `W + 2v + 4`。
2. `patchAt`（就地改写）：入口 `hw^c ho y :: rest`（`c ≥ 1`），
   出口把 `y` 改写成「符号块」`hw^c` 给出的符号 `symOf c`，块原样保留；
   `patchAt_run` / `patchAt_space` / `patchAt_decide`。步数 `c + 2`。

关键点：`W`、`v`（即 `g'` 的位置）、`c`（符号编码）都**不在状态里**——
状态只有固定相位 `scanW / scanV k / walkR k` 与计数器 `k`，
`k` 是运行期从块里数出来的（与 `applyTM` 的 `St.wr c` 同性质）。

## 还没做（阶段 3）

`patchSymFrom`：把定位 + 改写接到 `applyTM` 的**逐字出口**（写满 `W−1` 位格体 +
按 `d` 摆 `hhd`）。格体写模式 `wsym W g' c` 要比较运行期的 `c` 与 `W−(g'+2)`
（两个运行期值相减再比较）⇒ 需要一台值比较机，不在本文件内。
-/

set_option autoImplicit false

namespace PvsNP
namespace UniformPatch

open PvsNP.HeadTM3

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-! ## 0. 通用单步包装（任意机器，`run 1`） -/

theorem runOneR {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (s s' : Q) (a a' : ΓH)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject) (hδ : M.δ s a = (s', a', Dir.right))
    (L : List ΓH) (b : ΓH) (r : List ΓH) :
    M.run 1 (⟨s, L, a, b :: r⟩ : Cfg Q ΓH) = ⟨s', a' :: L, b, r⟩ := by
  rw [PvsNP.ApplyTM.stepOf M s s' a a' Dir.right hne hne' hδ L (b :: r)]
  rfl

theorem runOneS {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (s s' : Q) (a a' : ΓH)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject) (hδ : M.δ s a = (s', a', Dir.stay))
    (L r : List ΓH) :
    M.run 1 (⟨s, L, a, r⟩ : Cfg Q ΓH) = ⟨s', L, a', r⟩ := by
  rw [PvsNP.ApplyTM.stepOf M s s' a a' Dir.stay hne hne' hδ L r]
  rfl

/-! ## 0b. 列表算术 -/

theorem repc (m : ℕ) (a : ΓH) (t : List ΓH) :
    List.replicate m a ++ a :: t = List.replicate (m + 1) a ++ t := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append]
    rw [ih]

theorem revrep (m : ℕ) (a : ΓH) :
    (List.replicate m a).reverse = List.replicate m a := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.reverse_cons, ih, ← List.replicate_succ']
    simp [List.replicate_succ]

/-- `a^n = a^k ++ a :: a^(n−k−1)`（`k+1 ≤ n`）。 -/
theorem rep_split {n k : ℕ} (h : k + 1 ≤ n) (a : ΓH) :
    List.replicate n a = List.replicate k a ++ a :: List.replicate (n - (k + 1)) a := by
  have hn : n = (k + 1) + (n - (k + 1)) := by omega
  rw [hn, List.replicate_add, List.replicate_succ', List.append_assoc,
    List.singleton_append, Nat.add_sub_cancel_left]

/-! ## 1. `posIn`：值驱动定位 -/

/-- 相位。`scanW` 跳 `W` 块；`scanV k` 数 `v` 块（已数 `k` 个）；
`walkR k` 在 `hz` 区里右移（计数到 1 停）；`done` 停机（`accept = reject`）。 -/
inductive PS
  | scanW
  | scanV (k : ℕ)
  | walkR (k : ℕ)
  | done
  deriving DecidableEq, Repr

/-- 转移表：没有任何 `W`、`v` 常量。 -/
def pδ : PS → ΓH → PS × ΓH × Dir
  | .scanW, g => if g = ho then (.scanV 0, ho, Dir.right) else (.scanW, g, Dir.right)
  | .scanV k, g =>
      if g = hw then (.scanV (k + 1), g, Dir.right)
      else if g = ho then (.walkR (k + 2), ho, Dir.stay)
      else (.done, g, Dir.stay)
  | .walkR k, g => if k ≤ 1 then (.done, g, Dir.stay) else (.walkR (k - 1), g, Dir.right)
  | .done, g => (.done, g, Dir.stay)

/-- 定位机。 -/
def posIn : TM PS ΓH where
  start := .scanW
  accept := .done
  reject := .done
  blank := hz
  inp := inpB
  δ := pδ

theorem posIn_blank : posIn.blank = hz := rfl

/-! ### 1.1 转移表的值 -/

theorem dScanW_ho : pδ PS.scanW ho = (PS.scanV 0, ho, Dir.right) := by simp [pδ]

theorem dScanW_hw : pδ PS.scanW hw = (PS.scanW, hw, Dir.right) := by
  simp [pδ, show ¬ (hw = ho) from by decide]

theorem dScanV_hw (k : ℕ) : pδ (PS.scanV k) hw = (PS.scanV (k + 1), hw, Dir.right) := by
  simp [pδ]

theorem dScanV_ho (k : ℕ) : pδ (PS.scanV k) ho = (PS.walkR (k + 2), ho, Dir.stay) := by
  show (if ho = hw then (PS.scanV (k + 1), ho, Dir.right)
      else if ho = ho then (PS.walkR (k + 2), ho, Dir.stay)
      else (PS.done, ho, Dir.stay)) = (PS.walkR (k + 2), ho, Dir.stay)
  rw [if_neg (show ¬ (ho = hw) from by decide), if_pos rfl]

theorem dWalkR_stop (k : ℕ) (h : k ≤ 1) (g : ΓH) :
    pδ (PS.walkR k) g = (PS.done, g, Dir.stay) := by simp [pδ, h]

theorem dWalkR_go (k : ℕ) (h : ¬ k ≤ 1) (g : ΓH) :
    pδ (PS.walkR k) g = (PS.walkR (k - 1), g, Dir.right) := by simp [pδ, h]

/-! ### 1.2 跳 `W` 块（块 = 头 `hw` + `j` 格，`j+1` 步） -/

theorem skipW (j : ℕ) (L t : List ΓH) :
    posIn.run (j + 1) ⟨PS.scanW, L, hw, List.replicate j hw ++ (ho :: t)⟩
      = ⟨PS.scanW, List.replicate (j + 1) hw ++ L, ho, t⟩ := by
  induction j generalizing L with
  | zero =>
    show posIn.run 1 ⟨PS.scanW, L, hw, ho :: t⟩
      = ⟨PS.scanW, List.replicate 1 hw ++ L, ho, t⟩
    rw [runOneR posIn PS.scanW PS.scanW hw hw (by intro h; cases h) (by intro h; cases h)
      dScanW_hw L ho t]
    rfl
  | succ i ih =>
    have h1 : posIn.run 1 ⟨PS.scanW, L, hw, List.replicate (i + 1) hw ++ (ho :: t)⟩
        = ⟨PS.scanW, hw :: L, hw, List.replicate i hw ++ (ho :: t)⟩ := by
      rw [List.replicate_succ]
      exact runOneR posIn PS.scanW PS.scanW hw hw (by intro h; cases h) (by intro h; cases h)
        dScanW_hw L hw (List.replicate i hw ++ (ho :: t))
    rw [show i + 1 + 1 = 1 + (i + 1) from by omega, TM.run_add, h1, ih (hw :: L), repc,
      show 1 + (i + 1) = i + 1 + 1 from by omega]

/-! ### 1.3 数 `v` 块（块 = 头 `hw` + `j` 格，`j+1` 步） -/

/-- 从 `scanV k`（头在 `hw`）数 `j+1` 格 `hw`，落到 `ho`，计数变 `k+j+1`。 -/
theorem scanVstep (k j : ℕ) (L t : List ΓH) :
    posIn.run (j + 1) ⟨PS.scanV k, L, hw, List.replicate j hw ++ (ho :: t)⟩
      = ⟨PS.scanV (k + j + 1), List.replicate (j + 1) hw ++ L, ho, t⟩ := by
  induction j generalizing k L with
  | zero =>
    show posIn.run 1 ⟨PS.scanV k, L, hw, ho :: t⟩
      = ⟨PS.scanV (k + 0 + 1), List.replicate 1 hw ++ L, ho, t⟩
    rw [show k + 0 + 1 = k + 1 from by omega,
      runOneR posIn (PS.scanV k) (PS.scanV (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dScanV_hw k) L ho t]
    rfl
  | succ i ih =>
    have h1 : posIn.run 1
        ⟨PS.scanV k, L, hw, List.replicate (i + 1) hw ++ (ho :: t)⟩
        = ⟨PS.scanV (k + 1), hw :: L, hw, List.replicate i hw ++ (ho :: t)⟩ := by
      rw [List.replicate_succ]
      exact runOneR posIn (PS.scanV k) (PS.scanV (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dScanV_hw k) L hw (List.replicate i hw ++ (ho :: t))
    rw [show i + 1 + 1 = 1 + (i + 1) from by omega, TM.run_add, h1,
      ih (k + 1) (hw :: L), repc,
      show k + 1 + i + 1 = k + (i + 1) + 1 from by omega,
      show 1 + (i + 1) = i + 1 + 1 from by omega]

/-- `ho` 上停一步进入 `walkR (k+2)`（不写、不挪头）。 -/
theorem hoEntry (k : ℕ) (L t : List ΓH) :
    posIn.run 1 ⟨PS.scanV k, L, ho, t⟩ = ⟨PS.walkR (k + 2), L, ho, t⟩ :=
  runOneS posIn (PS.scanV k) (PS.walkR (k + 2)) ho ho (by intro h; cases h)
    (by intro h; cases h) (dScanV_ho k) L t

/-! ### 1.4 `hz` 区内的值驱动右移 -/

/-- 从 `walkR (k+2)`（头在区起点左边的符号 `x` 上）右移 `k+1` 格，最后停在 `y` 上。
步数 `k+2`。 -/
theorem walkR_run (k : ℕ) (A : List ΓH) (hA : A.length = k) (L : List ΓH) (x y : ΓH)
    (rest : List ΓH) :
    posIn.run (k + 2) ⟨PS.walkR (k + 2), L, x, A ++ (y :: rest)⟩
      = ⟨PS.done, A.reverse ++ (x :: L), y, rest⟩ := by
  induction k generalizing A L x with
  | zero =>
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by simpa using hA)
    subst hA0
    have h1 : posIn.run 1 ⟨PS.walkR 2, L, x, y :: rest⟩
        = ⟨PS.walkR 1, x :: L, y, rest⟩ :=
      runOneR posIn (PS.walkR 2) (PS.walkR (2 - 1)) x x (by intro h; cases h)
        (by intro h; cases h) (dWalkR_go 2 (by omega) x) L y rest
    have h2 : posIn.run 1 ⟨PS.walkR 1, x :: L, y, rest⟩ = ⟨PS.done, x :: L, y, rest⟩ :=
      runOneS posIn (PS.walkR 1) PS.done y y (by intro h; cases h) (by intro h; cases h)
        (dWalkR_stop 1 (by omega) y) (x :: L) rest
    rw [show 0 + 2 = 1 + 1 from rfl, TM.run_add, List.nil_append,
      show 1 + 1 = 2 from by omega, h1, h2]
    rfl
  | succ i ih =>
    obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
      cases A with
      | nil => simp at hA
      | cons a t => exact ⟨a, t, rfl⟩
    have hA' : A'.length = i := by simp at hA; omega
    have h1 : posIn.run 1 ⟨PS.walkR (1 + (i + 2)), L, x, a :: (A' ++ (y :: rest))⟩
        = ⟨PS.walkR (1 + (i + 2) - 1), x :: L, a, A' ++ (y :: rest)⟩ :=
      runOneR posIn (PS.walkR (1 + (i + 2))) (PS.walkR (1 + (i + 2) - 1)) x x
        (by intro h; cases h) (by intro h; cases h)
        (dWalkR_go (1 + (i + 2)) (by omega) x) L a (A' ++ (y :: rest))
    rw [show i + 1 + 2 = 1 + (i + 2) from by omega, TM.run_add, List.cons_append, h1,
      show 1 + (i + 2) - 1 = i + 2 from by omega, ih A' hA' (x :: L) a,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ### 1.5 主定理 -/

/-- 入口形（头在最左 `hw`；`W` 块长 `W`、`v` 块长 `v`）。 -/
def posInIn (W v : ℕ) (T : List ΓH) : Cfg PS ΓH :=
  ⟨PS.scanW, [],
    hw,
    List.replicate (W - 1) hw
      ++ (ho :: (List.replicate v hw ++ (ho :: (List.replicate W hz ++ T))))⟩

/-- **`posIn_run`**（`1 ≤ v`）：`W`、`v` 全从带上读；出口读头落在 `hz^W` 区第 `v` 个
符号上，两块 `hw` 原样保留。步数 `W + 2v + 4`。 -/
theorem posIn_run (W v : ℕ) (hW : 1 ≤ W) (hv : v + 1 ≤ W) (hv1 : 1 ≤ v) (T : List ΓH) :
    posIn.run (W + 2 * v + 4) (posInIn W v T)
      = ⟨PS.done,
          List.replicate v hz
            ++ (ho :: (List.replicate v hw ++ (ho :: List.replicate W hw))),
          hz, List.replicate (W - (v + 1)) hz ++ T⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  change posIn.run (W + 2 * (k + 1) + 4)
      ⟨PS.scanW, [], hw,
        List.replicate (W - 1) hw
          ++ (ho :: (List.replicate (k + 1) hw ++ (ho :: (List.replicate W hz ++ T))))⟩
    = ⟨PS.done,
        List.replicate (k + 1) hz
          ++ (ho :: (List.replicate (k + 1) hw ++ (ho :: List.replicate W hw))),
        hz, List.replicate (W - ((k + 1) + 1)) hz ++ T⟩
  have h1 : posIn.run W
      ⟨PS.scanW, [], hw,
        List.replicate (W - 1) hw
          ++ (ho :: (List.replicate (k + 1) hw ++ (ho :: (List.replicate W hz ++ T))))⟩
      = ⟨PS.scanW, List.replicate W hw ++ [],
          ho, List.replicate (k + 1) hw ++ (ho :: (List.replicate W hz ++ T))⟩ := by
    have h := skipW (W - 1) [] (List.replicate (k + 1) hw ++ (ho :: (List.replicate W hz ++ T)))
    rwa [show W - 1 + 1 = W from by omega] at h
  have h2 : posIn.run 1
      ⟨PS.scanW, List.replicate W hw ++ [], ho,
        hw :: (List.replicate k hw ++ (ho :: (List.replicate W hz ++ T)))⟩
      = ⟨PS.scanV 0, ho :: (List.replicate W hw ++ []),
          hw, List.replicate k hw ++ (ho :: (List.replicate W hz ++ T))⟩ :=
    runOneR posIn PS.scanW (PS.scanV 0) ho ho (by intro h; cases h) (by intro h; cases h)
      dScanW_ho _ hw (List.replicate k hw ++ (ho :: (List.replicate W hz ++ T)))
  have h3 := scanVstep 0 k (ho :: (List.replicate W hw ++ []))
    (List.replicate W hz ++ T)
  have h4 := hoEntry (0 + k + 1)
    (List.replicate (k + 1) hw ++ (ho :: (List.replicate W hw ++ [])))
    (List.replicate W hz ++ T)
  have h5 := walkR_run (k + 1) (List.replicate (k + 1) hz) (by simp)
    (List.replicate (k + 1) hw ++ (ho :: (List.replicate W hw ++ []))) ho hz
    (List.replicate (W - ((k + 1) + 1)) hz ++ T)
  rw [show W + 2 * (k + 1) + 4 = W + (1 + ((k + 1) + (1 + ((k + 1) + 2))))
      from by omega,
    TM.run_add, TM.run_add, TM.run_add, TM.run_add, h1,
    show List.replicate (k + 1) hw = hw :: List.replicate k hw from rfl, List.cons_append,
    h2, h3, h4,
    rep_split (n := W) (k := k + 1) hv hz, List.append_assoc,
    List.cons_append, show 0 + k + 1 + 2 = k + 1 + 2 from by omega, h5, revrep,
    List.append_nil,
    show (hw :: List.replicate k hw) = List.replicate (k + 1) hw from rfl]

/-- **`posIn_zero`**：`v = 0`（空 `v` 块，两个 `ho` 相邻）。步数 `W + 4`。 -/
theorem posIn_zero (W : ℕ) (hW : 1 ≤ W) (T : List ΓH) :
    posIn.run (W + 4) (posInIn W 0 T)
      = ⟨PS.done, ho :: (ho :: List.replicate W hw), hz,
          List.replicate (W - 1) hz ++ T⟩ := by
  rw [show posInIn W 0 T
    = ⟨PS.scanW, [], hw,
        List.replicate (W - 1) hw
          ++ (ho :: ([] ++ (ho :: (List.replicate W hz ++ T))))⟩ from rfl]
  rw [List.nil_append]
  have h1 : posIn.run W
      ⟨PS.scanW, [], hw,
        List.replicate (W - 1) hw ++ (ho :: (ho :: (List.replicate W hz ++ T)))⟩
      = ⟨PS.scanW, List.replicate W hw ++ [], ho,
          ho :: (List.replicate W hz ++ T)⟩ := by
    have h := skipW (W - 1) [] (ho :: (List.replicate W hz ++ T))
    rwa [show W - 1 + 1 = W from by omega] at h
  have h2 : posIn.run 1
      ⟨PS.scanW, List.replicate W hw ++ [], ho,
        ho :: (List.replicate W hz ++ T)⟩
      = ⟨PS.scanV 0, ho :: (List.replicate W hw ++ []), ho,
          List.replicate W hz ++ T⟩ :=
    runOneR posIn PS.scanW (PS.scanV 0) ho ho (by intro h; cases h) (by intro h; cases h)
      dScanW_ho _ ho (List.replicate W hz ++ T)
  have h3 := hoEntry 0 (ho :: (List.replicate W hw ++ []))
    (List.replicate W hz ++ T)
  have h4 : posIn.run 2
      ⟨PS.walkR (0 + 2), ho :: (List.replicate W hw ++ []), ho,
        hz :: (List.replicate (W - 1) hz ++ T)⟩
      = ⟨PS.done, ([] : List ΓH).reverse ++ (ho :: (ho :: (List.replicate W hw ++ []))),
          hz, List.replicate (W - 1) hz ++ T⟩ :=
    walkR_run 0 [] (by simp) (ho :: (List.replicate W hw ++ [])) ho hz
      (List.replicate (W - 1) hz ++ T)
  rw [show W + 4 = W + (1 + (1 + 2)) from by omega, TM.run_add, TM.run_add,
    TM.run_add, h1, h2, h3, rep_split (n := W) (k := 0) (by omega) hz, List.append_assoc,
    List.cons_append, show List.replicate 0 hz = ([] : List ΓH) from rfl, List.nil_append,
    show W - (0 + 1) = W - 1 from by omega, h4]
  simp

/-- **空间**（`1 ≤ v`）：带子长度不变。 -/
theorem posIn_space (W v : ℕ) (hW : 1 ≤ W) (hv : v + 1 ≤ W) (hv1 : 1 ≤ v)
    (T : List ΓH) :
    PvsNP.ChkStateH.cellCount (posIn.run (W + 2 * v + 4) (posInIn W v T))
      = PvsNP.ChkStateH.cellCount (posInIn W v T) := by
  rw [posIn_run W v hW hv hv1 T]
  show (List.replicate v hz
        ++ (ho :: (List.replicate v hw ++ (ho :: List.replicate W hw)))).length + 1
        + (List.replicate (W - (v + 1)) hz ++ T).length
      = ([] : List ΓH).length + 1
        + (List.replicate (W - 1) hw
            ++ (ho :: (List.replicate v hw ++ (ho :: (List.replicate W hz ++ T))))).length
  simp [List.length_append, List.length_replicate]
  omega

/-- **空间**（`v = 0`）：带子长度不变。 -/
theorem posIn_zero_space (W : ℕ) (hW : 1 ≤ W) (T : List ΓH) :
    PvsNP.ChkStateH.cellCount (posIn.run (W + 4) (posInIn W 0 T))
      = PvsNP.ChkStateH.cellCount (posInIn W 0 T) := by
  rw [posIn_zero W hW T]
  show (ho :: (ho :: List.replicate W hw)).length + 1
        + (List.replicate (W - 1) hz ++ T).length
      = ([] : List ΓH).length + 1
        + (List.replicate (W - 1) hw
            ++ (ho :: ([] ++ (ho :: (List.replicate W hz ++ T))))).length
  simp [List.length_append, List.length_replicate]
  omega

/-- `decide` 实例：`W = 3`、`v = 1`。步数 `3 + 2 + 4 = 9`。 -/
theorem posIn_decide :
    posIn.run 9 ⟨PS.scanW, [], hw, [hw, hw, ho, hw, ho, hz, hz, hz]⟩
      = ⟨PS.done, [hz, ho, hw, ho, hw, hw, hw], hz, [hz]⟩ := by
  decide

/-! ## 2. `patchAt`：就地改写 -/

/-- 相位。`scanM k` 数符号块（已数 `k` 格）；`wr k` 读到目标格、写 `symOf k`。 -/
inductive BS
  | scanM (k : ℕ)
  | wr (k : ℕ)
  | done
  deriving DecidableEq, Repr

/-- 「符号块」`hw^c` 给出的符号。程序常量表（`c` 是运行期值）。 -/
def symOf : ℕ → ΓH
  | 0 => hz
  | 1 => ho
  | 2 => hx
  | 3 => hy
  | 4 => hm
  | 5 => hw
  | 6 => hs
  | 7 => 6
  | _ => hz

def bδ : BS → ΓH → BS × ΓH × Dir
  | .scanM k, g =>
      if g = hw then (.scanM (k + 1), g, Dir.right)
      else if g = ho then (.wr k, ho, Dir.right) else (.done, g, Dir.stay)
  | .wr k, g => (.done, symOf k, Dir.stay)
  | .done, g => (.done, g, Dir.stay)

/-- 就地改写的机器（入口头在最左 `hw`）。 -/
def patchAt : TM BS ΓH where
  start := .scanM 0
  accept := .done
  reject := .done
  blank := hz
  inp := inpB
  δ := bδ

theorem patchAt_blank : patchAt.blank = hz := rfl

/-! ### 2.1 转移表的值 -/

theorem dScanM_hw (k : ℕ) : bδ (BS.scanM k) hw = (BS.scanM (k + 1), hw, Dir.right) := by
  simp [bδ]

theorem dScanM_ho (k : ℕ) : bδ (BS.scanM k) ho = (BS.wr k, ho, Dir.right) := by
  show (if ho = hw then (BS.scanM (k + 1), ho, Dir.right)
      else if ho = ho then (BS.wr k, ho, Dir.right)
      else (BS.done, ho, Dir.stay)) = (BS.wr k, ho, Dir.right)
  rw [if_neg (show ¬ (ho = hw) from by decide), if_pos rfl]

theorem dWr (k : ℕ) (g : ΓH) : bδ (BS.wr k) g = (BS.done, symOf k, Dir.stay) := by
  simp [bδ]

/-! ### 2.2 数符号块（块 = 头 `hw` + `j` 格，`j+1` 步） -/

theorem scanMstep (k j : ℕ) (L t : List ΓH) :
    patchAt.run (j + 1) ⟨BS.scanM k, L, hw, List.replicate j hw ++ (ho :: t)⟩
      = ⟨BS.scanM (k + j + 1), List.replicate (j + 1) hw ++ L, ho, t⟩ := by
  induction j generalizing k L with
  | zero =>
    show patchAt.run 1 ⟨BS.scanM k, L, hw, ho :: t⟩
      = ⟨BS.scanM (k + 0 + 1), List.replicate 1 hw ++ L, ho, t⟩
    rw [show k + 0 + 1 = k + 1 from by omega,
      runOneR patchAt (BS.scanM k) (BS.scanM (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dScanM_hw k) L ho t]
    rfl
  | succ i ih =>
    have h1 : patchAt.run 1
        ⟨BS.scanM k, L, hw, List.replicate (i + 1) hw ++ (ho :: t)⟩
        = ⟨BS.scanM (k + 1), hw :: L, hw, List.replicate i hw ++ (ho :: t)⟩ := by
      rw [List.replicate_succ]
      exact runOneR patchAt (BS.scanM k) (BS.scanM (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dScanM_hw k) L hw (List.replicate i hw ++ (ho :: t))
    rw [show i + 1 + 1 = 1 + (i + 1) from by omega, TM.run_add, h1,
      ih (k + 1) (hw :: L), repc,
      show k + 1 + i + 1 = k + (i + 1) + 1 from by omega,
      show 1 + (i + 1) = i + 1 + 1 from by omega]

/-- 入口形（`c ≥ 1`：符号块长 `c`）。 -/
def patchIn (c : ℕ) (L : List ΓH) (y : ΓH) (rest : List ΓH) : Cfg BS ΓH :=
  ⟨BS.scanM 0, L, hw,
    List.replicate (c - 1) hw ++ (ho :: (y :: rest))⟩

/-- **`patchAt_run`**：块长 `c` 从带上读；把目标格 `y` 改写成 `symOf c`，块原样保留。
步数 `c + 2`。 -/
theorem patchAt_run (c : ℕ) (hc : 1 ≤ c) (L : List ΓH) (y : ΓH) (rest : List ΓH) :
    patchAt.run (c + 2) (patchIn c L y rest)
      = ⟨BS.done, ho :: (List.replicate c hw ++ L), symOf c, rest⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  change patchAt.run (m + 1 + 2)
      ⟨BS.scanM 0, L, hw, List.replicate m hw ++ (ho :: (y :: rest))⟩
    = ⟨BS.done, ho :: (List.replicate (m + 1) hw ++ L), symOf (m + 1), rest⟩
  have h1 := scanMstep 0 m L (y :: rest)
  rw [show m + 1 + 2 = (m + 1) + (1 + 1) from by omega, TM.run_add, TM.run_add, h1,
    show 0 + m + 1 = m + 1 from by omega]
  rw [runOneR patchAt (BS.scanM (m + 1)) (BS.wr (m + 1)) ho ho (by intro h; cases h)
    (by intro h; cases h) (dScanM_ho (m + 1)) (List.replicate (m + 1) hw ++ L) y rest]
  rw [runOneS patchAt (BS.wr (m + 1)) BS.done y (symOf (m + 1)) (by intro h; cases h)
    (by intro h; cases h) (dWr (m + 1) y) (ho :: (List.replicate (m + 1) hw ++ L)) rest]

/-- **空间**：带长不变。 -/
theorem patchAt_space (c : ℕ) (hc : 1 ≤ c) (L : List ΓH) (y : ΓH) (rest : List ΓH) :
    PvsNP.ChkStateH.cellCount (patchAt.run (c + 2) (patchIn c L y rest))
      = PvsNP.ChkStateH.cellCount (patchIn c L y rest) := by
  rw [patchAt_run c hc L y rest]
  show (ho :: (List.replicate c hw ++ L)).length + 1 + rest.length
      = L.length + 1 + (List.replicate (c - 1) hw ++ (ho :: (y :: rest))).length
  simp [List.length_append, List.length_replicate]
  omega

/-- `decide` 实例：块长 `3` ⇒ 写 `symOf 3 = hy`。步数 `3 + 2 = 5`。 -/
theorem patchAt_decide :
    patchAt.run 5 ⟨BS.scanM 0, [], hw, [hw, hw, ho, ho]⟩
      = ⟨BS.done, [ho, hw, hw, hw], hy, []⟩ := by
  decide

theorem symOf_three : symOf 3 = hy := rfl

end UniformPatch
end PvsNP

#print axioms PvsNP.UniformPatch.posIn_run
#print axioms PvsNP.UniformPatch.posIn_zero
#print axioms PvsNP.UniformPatch.posIn_space
#print axioms PvsNP.UniformPatch.patchAt_run
#print axioms PvsNP.UniformPatch.patchAt_space
