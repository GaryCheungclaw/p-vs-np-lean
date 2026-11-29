import PvsNP.EvalPolyTM

/-!
# L34 · `evalPolyTM` 有限状态化：重写 `phReemit` 相

`L31b`（`PvsNP/FiniteState.lean`）的机检判定：

* 硬伤 1：`evalPolyTM (coeffs) (n)` 机器自带 `n` 参数；
* 硬伤 2：`phasesOf n` 的第 3 相 `phReemit n = phMove n = ⟨roundMove n, _⟩`，
  而 `roundMove n` 把「还差几格」编码进状态号 `10 … 10+n`（`roundMove_needs_c_states`），
  且不同 `n` 是不同的机器（`roundMove_machine_dep`）。

本文件**只改一相**：把 `phReemit n` 换成 `reemitTM`——一台**固定 8 态**的
「带内模板块拷贝机」。模板块（`hy :: hm^n`）放在带子的**左带远端**里，
拷贝机单状态走位：把块尾 `hz` 改成 `hx`，再从模板块**逐格搬运** `n` 个 `hw`。
状态数不再依赖 `n`；步数 `≤ 40·(n+1)·(m+n+d+4) + 40`，即 `O(n·(m+n+d))`。

## 为什么"模板块在带上"就够

`mulU` / `addU` / `roundMove` 对**左带尾部 `L`** 只做「前置空白」（见
`mulOut` / `addIn` / `roundOut` 的定义：`L` 原样后移），从不改写它。
所以把模板块放进 `L`，它能在整条 Horner 流水线里活下来，只是每轮被埋深一点。
`phasesOfFin` 因此**不再需要 `n`**：模板块是数据，不是控制。

判据：零 sorry / 零 admit。
-/

namespace PvsNP
namespace EvalPolyFin

open PvsNP.HeadTM3
open PvsNP.EvalPolyChain
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.HornerPoly
open PvsNP.HornerIter

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 1. 机器：`reemitTM`（8 态，无 `n` 参数）

形状（左带**最近格在前**）：

* 入口 `cfH 9 (hz^d ++ (hm^n ++ hy :: L₀)) (hw^m ++ [hz])`；
* 出口 `cfH 0 (hz^d ++ (hm^n ++ hy :: L₀)) (hw^m ++ hx :: hw^n ++ [hz])`。

| 状态 | 作用 |
|---|---|
| `9` | 右行过乘积块 `hw^m`；撞 `hz` → 写 `hx`、右移、转 `10` |
| `10` | 左行（跳过 `hw`/`hx`/`hz`/`ho`）；`hm` → 写 `ho`（已搬走一格）、右移转 `11`；`hy` → 右移转 `14`（搬完） |
| `11` | 右行（跳过 `ho`/`hm`/`hz`/`hw`）；`hx`（块尾）→ 右移转 `12` |
| `12` | 右行（跳过已搬的 `hw`）；`hz` → 写 `hw`、右移、转 `10` |
| `14` | 右行（`ho` 改写回 `hm`，跳过 `hm`/`hz`）；`hw`/`hx` → 停（状态 `0`，块首） |

`accept = 1`、`reject = 2`（与工作态 `0/9/10/11/12/14` 不撞号）；`0` 上自旋。 -/

/-- 转移函数（无 `n` 参数）。 -/
def reδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 9 then
    (if g = hw then (9, hw, Dir.right)
     else if g = hz then (10, hx, Dir.right) else (0, g, Dir.stay))
  else if q = 10 then
    (if g = hw then (10, hw, Dir.left)
     else if g = hx then (10, hx, Dir.left)
     else if g = hz then (10, hz, Dir.left)
     else if g = hm then (11, ho, Dir.right)
     else if g = ho then (10, ho, Dir.left)
     else if g = hy then (14, hy, Dir.right) else (0, g, Dir.stay))
  else if q = 11 then
    (if g = hx then (12, hx, Dir.right)
     else if g = hm then (11, hm, Dir.right)
     else if g = ho then (11, ho, Dir.right)
     else if g = hz then (11, hz, Dir.right)
     else if g = hw then (11, hw, Dir.right) else (0, g, Dir.stay))
  else if q = 12 then
    (if g = hw then (12, hw, Dir.right)
     else if g = hz then (10, hw, Dir.right) else (0, g, Dir.stay))
  else if q = 14 then
    (if g = hm then (14, hm, Dir.right)
     else if g = ho then (14, hm, Dir.right)
     else if g = hz then (14, hz, Dir.right)
     else if g = hw then (0, hw, Dir.stay)
     else if g = hx then (0, hx, Dir.stay) else (0, g, Dir.stay))
  else (0, g, Dir.stay)

/-- 带内模板块拷贝机：固定 8 态（`0,1,2,9,10,11,12,14`）。 -/
def reemitTM : TM ℕ ΓH where
  start := 9
  accept := 1
  reject := 2
  blank := hz
  inp := PvsNP.HeadTM3.inpB
  δ := reδ

/-- **状态数上界（与 `n` 无关）**：`q < 15` 时转移仍落在 `q' < 15`。 -/
theorem reemitTM_bound (q : ℕ) (hq : q < 15) (g : ΓH) : (reemitTM.δ q g).1 < 15 := by
  fin_cases g <;> (interval_cases q <;> decide)

theorem rep_cons_eq (k : ℕ) (x : ΓH) (l : List ΓH) :
    List.replicate k x ++ (x :: l) = List.replicate (k+1) x ++ l := by
  induction k with
  | zero => rfl
  | succ j ih =>
      show x :: (List.replicate j x ++ (x :: l)) = List.replicate (j + 1 + 1) x ++ l
      rw [ih, show j + 1 + 1 = (j + 1) + 1 from rfl,
        List.replicate_succ (n := j + 1) (a := x), List.cons_append]

theorem rep_cons_shift (k : ℕ) (x : ΓH) (l : List ΓH) :
    List.replicate k x ++ (x :: l) = x :: (List.replicate k x ++ l) := by
  rw [rep_cons_eq, List.replicate_succ, List.cons_append]

theorem hm_ne_ho : hm ≠ ho := by decide
theorem hm_ne_hz : hm ≠ hz := by decide
theorem hy_ne_hz : hy ≠ hz := by decide
theorem hy_ne_hm : hy ≠ hm := by decide
theorem hy_ne_ho : hy ≠ ho := by decide
theorem hy_ne_hw : hy ≠ hw := by decide
theorem hy_ne_hx : hy ≠ hx := by decide
theorem hm_ne_hw : hm ≠ hw := by decide
theorem ho_ne_hw : ho ≠ hw := by decide
theorem ho_ne_hz : ho ≠ hz := by decide

/-! ## 2. 转移表 -/

theorem d9_hw : reemitTM.δ 9 hw = (9, hw, Dir.right) := by decide
theorem d9_hz : reemitTM.δ 9 hz = (10, hx, Dir.right) := by decide
theorem d10_hw : reemitTM.δ 10 hw = (10, hw, Dir.left) := by decide
theorem d10_hx : reemitTM.δ 10 hx = (10, hx, Dir.left) := by decide
theorem d10_hz : reemitTM.δ 10 hz = (10, hz, Dir.left) := by decide
theorem d10_hm : reemitTM.δ 10 hm = (11, ho, Dir.right) := by decide
theorem d10_ho : reemitTM.δ 10 ho = (10, ho, Dir.left) := by decide
theorem d10_hy : reemitTM.δ 10 hy = (14, hy, Dir.right) := by decide
theorem d11_hx : reemitTM.δ 11 hx = (12, hx, Dir.right) := by decide
theorem d11_hm : reemitTM.δ 11 hm = (11, hm, Dir.right) := by decide
theorem d11_ho : reemitTM.δ 11 ho = (11, ho, Dir.right) := by decide
theorem d11_hz : reemitTM.δ 11 hz = (11, hz, Dir.right) := by decide
theorem d11_hw : reemitTM.δ 11 hw = (11, hw, Dir.right) := by decide
theorem d12_hw : reemitTM.δ 12 hw = (12, hw, Dir.right) := by decide
theorem d12_hz : reemitTM.δ 12 hz = (10, hw, Dir.right) := by decide
theorem d14_hm : reemitTM.δ 14 hm = (14, hm, Dir.right) := by decide
theorem d14_ho : reemitTM.δ 14 ho = (14, hm, Dir.right) := by decide
theorem d14_hz : reemitTM.δ 14 hz = (14, hz, Dir.right) := by decide
theorem d14_hw : reemitTM.δ 14 hw = (0, hw, Dir.stay) := by decide
theorem d14_hx : reemitTM.δ 14 hx = (0, hx, Dir.stay) := by decide

/-- 状态 `0` 上自旋。 -/
theorem d0 (g : ΓH) : reemitTM.δ 0 g = (0, g, Dir.stay) := by
  fin_cases g <;> decide

/-! ## 3. 单步引理 -/

theorem step_cfH (q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 2)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    reemitTM.step (cfH q L (g :: R)) =
      (let r := reemitTM.δ q g; reemitTM.move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ reemitTM.halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem step_right (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 1) (hq' : q ≠ 2)
    (hd : reemitTM.δ q a = (q', a', Dir.right)) (L R : List ΓH) :
    reemitTM.step (cfH q L (a :: R)) = cfH q' (a' :: L) R := by
  cases R with
  | nil =>
    have h := step_cfH q hq hq' L a []
    rw [h, hd]; simp [TM.move, cfH, reemitTM]
  | cons b R' =>
    have h := step_cfH q hq hq' L a (b :: R')
    rw [h, hd]; simp [TM.move, cfH]

theorem step_left (q q' : ℕ) (a a' b : ΓH) (hq : q ≠ 1) (hq' : q ≠ 2)
    (hd : reemitTM.δ q a = (q', a', Dir.left)) (L R : List ΓH) :
    reemitTM.step (cfH q (b :: L) (a :: R)) = cfH q' L (b :: a' :: R) := by
  have h := step_cfH q hq hq' (b :: L) a R
  rw [h, hd]; simp [TM.move, cfH]

theorem run_one (x : Cfg ℕ ΓH) : reemitTM.run 1 x = reemitTM.step x := rfl

/-! ## 4. 三个走位引理 -/

/-- 右行扫过一串「右移不动」的格子。 -/
theorem walkR_gen (q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 2) (xs : List ΓH)
    (h : ∀ y ∈ xs, reemitTM.δ q y = (q, y, Dir.right)) :
    ∀ (L R : List ΓH),
      reemitTM.run xs.length (cfH q L (xs ++ R)) = cfH q (xs.reverse ++ L) R := by
  induction xs with
  | nil => intro L R; simp [TM.run]
  | cons x xs ih =>
    intro L R
    have hx : reemitTM.δ q x = (q, x, Dir.right) := h x (by simp)
    rw [List.length_cons]
    show reemitTM.run xs.length (reemitTM.step (cfH q L (x :: (xs ++ R))))
      = cfH q ((x :: xs).reverse ++ L) R
    rw [step_right q q x x hq hq' hx L (xs ++ R)]
    rw [ih (fun y hy => h y (by simp [hy])) (x :: L) R,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- 同上，步数换成显式参数。 -/
theorem walkR_gen_len (q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 2) (xs : List ΓH)
    (h : ∀ y ∈ xs, reemitTM.δ q y = (q, y, Dir.right)) (N : ℕ) (hN : xs.length = N) :
    ∀ (L R : List ΓH),
      reemitTM.run N (cfH q L (xs ++ R)) = cfH q (xs.reverse ++ L) R := by
  intro L R
  rw [← hN]
  exact walkR_gen q hq hq' xs h L R

/-- 左行扫过一串「左移不动」的格子，最后停在 `x` 上。 -/
theorem walkL_land (q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 2) :
    ∀ (xs : List ΓH) (h : ∀ y ∈ xs, reemitTM.δ q y = (q, y, Dir.left))
      (z : ΓH) (hz' : reemitTM.δ q z = (q, z, Dir.left))
      (x : ΓH) (L : List ΓH) (R : List ΓH),
    reemitTM.run (xs.length + 1) ⟨q, xs ++ (x :: L), z, R⟩
      = ⟨q, L, x, xs.reverse ++ (z :: R)⟩
  | [], _, z, hz', x, L, R => by
      show reemitTM.step ⟨q, x :: L, z, R⟩ = ⟨q, L, x, z :: R⟩
      rw [show reemitTM.step ⟨q, x :: L, z, R⟩
          = reemitTM.step (cfH q (x :: L) (z :: R)) from rfl]
      rw [step_left q q z z x hq hq' hz' L R]
      rfl
  | y :: xs, h, z, hz', x, L, R => by
      have hy : reemitTM.δ q y = (q, y, Dir.left) := h y (by simp)
      show reemitTM.run (xs.length + 1)
          (reemitTM.step ⟨q, y :: (xs ++ (x :: L)), z, R⟩)
        = ⟨q, L, x, (y :: xs).reverse ++ (z :: R)⟩
      rw [show reemitTM.step ⟨q, y :: (xs ++ (x :: L)), z, R⟩
          = reemitTM.step (cfH q (y :: (xs ++ (x :: L))) (z :: R)) from rfl]
      rw [step_left q q z z y hq hq' hz' (xs ++ (x :: L)) R]
      rw [show cfH q (xs ++ (x :: L)) (y :: z :: R)
            = (⟨q, xs ++ (x :: L), y, z :: R⟩ : Cfg ℕ ΓH) from rfl]
      rw [walkL_land q hq hq' xs (fun w hw => h w (by simp [hw])) y hy x L (z :: R)]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- 右行把 `ho^k` 改写回 `hm^k`（读头前移，左带累积 `hm`）。 -/
theorem walkR_unmark (k : ℕ) :
    ∀ (L R : List ΓH),
      reemitTM.run k (cfH 14 L (List.replicate k ho ++ R))
        = cfH 14 (List.replicate k hm ++ L) R := by
  induction k with
  | zero => intro L R; simp [TM.run]
  | succ k ih =>
    intro L R
    rw [List.replicate_succ]
    show reemitTM.run k (reemitTM.step (cfH 14 L (ho :: (List.replicate k ho ++ R))))
      = cfH 14 (List.replicate (k+1) hm ++ L) R
    rw [step_right 14 14 ho hm (by omega) (by omega) d14_ho L (List.replicate k ho ++ R)]
    rw [ih (hm :: L) R]
    exact congrArg (fun t => cfH 14 t R) (rep_cons_eq k hm L)


theorem step_stay (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 1) (hq' : q ≠ 2)
    (hd : reemitTM.δ q a = (q', a', Dir.stay)) (L R : List ΓH) :
    reemitTM.step (cfH q L (a :: R)) = cfH q' L (a' :: R) := by
  have h := step_cfH q hq hq' L a R
  rw [h, hd]; simp [TM.move, cfH]

/-! ## 5. 前缀与逆转引理 -/

/-- 循环/收尾时左行要扫过的前缀（最近格在前）。 -/
def pf (m d j : ℕ) : List ΓH :=
  List.replicate j hw ++ (hx :: (List.replicate m hw ++
    (List.replicate d hz ++ List.replicate j ho)))

theorem pf_len (m d j : ℕ) : (pf m d j).length = 2 * j + m + d + 1 := by
  simp [pf]; omega

/-- `pf` 的前缀 `hw`/`hx`/`hz`/`ho` 在状态 `10` 上都左移不动。 -/
theorem d10_pf (m d j : ℕ) (y : ΓH) (hy : y ∈ pf m d j) :
    reemitTM.δ 10 y = (10, y, Dir.left) := by
  simp only [pf, List.mem_append, List.mem_cons, List.mem_replicate] at hy
  rcases hy with ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact d10_hw
  · exact d10_hx
  · exact d10_hw
  · exact d10_hz
  · exact d10_ho

/-- `pf.reverse ++ [hz]` 在状态 `11` 下的右行分解。 -/
theorem pf_rev (m d j : ℕ) :
    (pf m d j).reverse ++ [hz] =
      (List.replicate j ho ++ (List.replicate d hz ++ List.replicate m hw)) ++
        (hx :: (List.replicate j hw ++ [hz])) := by
  simp [pf, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc]

theorem qs_rev (m d j : ℕ) :
    (List.replicate j ho ++ (List.replicate d hz ++ List.replicate m hw)).reverse
      = List.replicate m hw ++ (List.replicate d hz ++ List.replicate j ho) := by
  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]

/-- 状态 `11` 右行扫过 `qs`。 -/
theorem d11_qs (m d j : ℕ) (y : ΓH)
    (hy : y ∈ List.replicate j ho ++ (List.replicate d hz ++ List.replicate m hw)) :
    reemitTM.δ 11 y = (11, y, Dir.right) := by
  simp only [List.mem_append, List.mem_replicate] at hy
  rcases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact d11_ho
  · exact d11_hz
  · exact d11_hw

/-! ## 6. 三个相 -/

/-- 相 A：右行过乘积块并把块尾空白改写成 `hx`（`m + 1` 步）。 -/
theorem phaseA (m : ℕ) (L : List ΓH) :
    reemitTM.run (m + 1) (cfH 9 L (List.replicate m hw ++ [hz]))
      = cfH 10 (hx :: (List.replicate m hw ++ L)) [] := by
  rw [TM.run_add (m := m)]
  have hwalk : reemitTM.run m (cfH 9 L (List.replicate m hw ++ [hz]))
      = cfH 9 (List.replicate m hw ++ L) [hz] := by
    simpa using walkR_gen 9 (by omega) (by omega) (List.replicate m hw)
      (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact d9_hw) L [hz]
  rw [hwalk, run_one]
  simpa using step_right 9 10 hz hx (by omega) (by omega) d9_hz
    (List.replicate m hw ++ L) []

/-- 循环体格局：`j` 格已搬，模板块剩 `T`（`hm` 打头）。 -/
def Braw (m d j : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  cfH 10 (pf m d j ++ T) []

theorem Braw_len (m d j : ℕ) (T : List ΓH) :
    (pf m d j ++ T).length = 2 * j + m + d + 1 + T.length := by
  rw [List.length_append, pf_len]

/-- 整条流水线的格局（`T` 完整 = `hm^(n-j)`）。 -/
def Bcfg (m n d j : ℕ) (L₀ : List ΓH) : Cfg ℕ ΓH :=
  Braw m d j (List.replicate (n - j) hm ++ (hy :: L₀))

/-- **循环体**：从 `Braw j (hm :: T')` 走一步，搬一格 `hw`，到 `Braw (j+1) T'`。 -/
theorem trip (m d j : ℕ) (T' : List ΓH) :
    ∃ t ≤ 4 * j + 2 * m + 2 * d + 6,
      reemitTM.run t (Braw m d j (hm :: T')) = Braw m d (j + 1) T' := by
  have h1 : reemitTM.run ((pf m d j).length + 1) (Braw m d j (hm :: T'))
      = cfH 10 T' (hm :: ((pf m d j).reverse ++ [hz])) := by
    rw [Braw]
    exact walkL_land 10 (by omega) (by omega) (pf m d j) (d10_pf m d j)
      hz d10_hz hm T' []
  have h2 : reemitTM.run 1 (cfH 10 T' (hm :: ((pf m d j).reverse ++ [hz])))
      = cfH 11 (ho :: T') ((pf m d j).reverse ++ [hz]) := by
    simpa [run_one] using step_right 10 11 hm ho (by omega) (by omega) d10_hm
      T' ((pf m d j).reverse ++ [hz])
  have h3 : reemitTM.run (j + d + m) (cfH 11 (ho :: T') ((pf m d j).reverse ++ [hz]))
      = cfH 11 (List.replicate m hw ++ (List.replicate d hz ++ (List.replicate j ho ++
            (ho :: T')))) (hx :: (List.replicate j hw ++ [hz])) := by
    rw [pf_rev]
    rw [walkR_gen_len 11 (by omega) (by omega)
      (List.replicate j ho ++ (List.replicate d hz ++ List.replicate m hw))
      (d11_qs m d j) (j + d + m)
      (by simp only [List.length_append, List.length_replicate]; omega)
      (ho :: T') (hx :: (List.replicate j hw ++ [hz])),
      qs_rev]
    simp only [List.append_assoc]
  have h4 : reemitTM.run 1
      (cfH 11 (List.replicate m hw ++ (List.replicate d hz ++ (List.replicate j ho ++
            (ho :: T')))) (hx :: (List.replicate j hw ++ [hz])))
      = cfH 12 (hx :: (List.replicate m hw ++ (List.replicate d hz ++ (List.replicate j ho ++
            (ho :: T'))))) (List.replicate j hw ++ [hz]) := by
    simpa [run_one] using step_right 11 12 hx hx (by omega) (by omega) d11_hx
      _ (List.replicate j hw ++ [hz])
  have h5 : reemitTM.run j
      (cfH 12 (hx :: (List.replicate m hw ++ (List.replicate d hz ++ (List.replicate j ho ++
            (ho :: T'))))) (List.replicate j hw ++ [hz]))
      = cfH 12 (List.replicate j hw ++ (hx :: (List.replicate m hw ++ (List.replicate d hz ++
            (List.replicate j ho ++ (ho :: T')))))) [hz] := by
    have hw5 := walkR_gen 12 (by omega) (by omega) (List.replicate j hw)
      (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact d12_hw)
      (hx :: (List.replicate m hw ++ (List.replicate d hz ++ (List.replicate j ho ++
        (ho :: T'))))) [hz]
    simpa using hw5
  have h6 : reemitTM.run 1
      (cfH 12 (List.replicate j hw ++ (hx :: (List.replicate m hw ++ (List.replicate d hz ++
            (List.replicate j ho ++ (ho :: T')))))) [hz])
      = Braw m d (j + 1) T' := by
    rw [run_one]
    have hs := step_right 12 10 hz hw (by omega) (by omega) d12_hz
      (List.replicate j hw ++ (hx :: (List.replicate m hw ++ (List.replicate d hz ++
        (List.replicate j ho ++ (ho :: T')))))) []
    rw [hs]
    simp only [Braw, pf, List.replicate_succ, List.cons_append, List.append_assoc,
      rep_cons_shift]
  refine ⟨((pf m d j).length + 1) + (1 + ((j + d + m) + (1 + (j + 1)))), by
    rw [pf_len]; omega, ?_⟩
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4,
    TM.run_add, h5, h6]

/-- **循环**：`k` 次搬运，从 `Bcfg j` 到 `Braw n (hy :: L₀)`。 -/
theorem loop (m d n : ℕ) (L₀ : List ΓH) (k : ℕ) :
    ∀ (j : ℕ), j + k = n →
      ∃ t ≤ (4 * n + 2 * m + 2 * d + 6) * k,
        reemitTM.run t (Bcfg m n d j L₀) = Braw m d n (hy :: L₀) := by
  induction k with
  | zero =>
      intro j h
      rw [show n = j from by omega]
      refine ⟨0, by simp, ?_⟩
      simp only [Bcfg, Braw, pf, Nat.sub_self, List.replicate_zero, List.nil_append]
      exact rfl
  | succ k ih =>
      intro j h
      obtain ⟨t1, ht1, hrun1⟩ := trip m d j (List.replicate (n - j - 1) hm ++ (hy :: L₀))
      obtain ⟨t2, ht2, hrun2⟩ := ih (j + 1) (by omega)
      have hrep : List.replicate (n - j) hm
          = hm :: List.replicate (n - j - 1) hm := by
        conv_lhs => rw [show n - j = (n - j - 1) + 1 from by omega]
        rw [List.replicate_succ]
      refine ⟨t1 + t2, by
        have hb : 4 * j + 2 * m + 2 * d + 6 ≤ 4 * n + 2 * m + 2 * d + 6 := by omega
        nlinarith [ht1, ht2, hb], ?_⟩
      have hb2 : Bcfg m n d j L₀
          = Braw m d j (hm :: (List.replicate (n - j - 1) hm ++ (hy :: L₀))) := by
        rw [Bcfg, hrep, List.cons_append]
      rw [hb2, TM.run_add, hrun1]
      rw [show Braw m d (j + 1) (List.replicate (n - j - 1) hm ++ (hy :: L₀))
          = Bcfg m n d (j + 1) L₀ from by
        rw [Bcfg, show n - (j + 1) = n - j - 1 from by omega]]
      exact hrun2

/-- **收尾**：模板块搬空后回到块首、状态 `0`。 -/
theorem finish (m n d : ℕ) (L₀ : List ΓH) :
    ∃ t ≤ 3 * n + m + 2 * d + 4,
      reemitTM.run t (Braw m d n (hy :: L₀))
        = cfH 0 (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀)))
            (List.replicate m hw ++ (hx :: (List.replicate n hw ++ [hz]))) := by
  have h1 : reemitTM.run ((pf m d n).length + 1) (Braw m d n (hy :: L₀))
      = cfH 10 L₀ (hy :: ((pf m d n).reverse ++ [hz])) := by
    rw [Braw]
    exact walkL_land 10 (by omega) (by omega) (pf m d n) (d10_pf m d n)
      hz d10_hz hy L₀ []
  have h2 : reemitTM.run 1 (cfH 10 L₀ (hy :: ((pf m d n).reverse ++ [hz])))
      = cfH 14 (hy :: L₀) ((pf m d n).reverse ++ [hz]) := by
    simpa [run_one] using step_right 10 14 hy hy (by omega) (by omega) d10_hy
      L₀ ((pf m d n).reverse ++ [hz])
  have h3 : reemitTM.run n (cfH 14 (hy :: L₀) ((pf m d n).reverse ++ [hz]))
      = cfH 14 (List.replicate n hm ++ (hy :: L₀))
          ((List.replicate d hz ++ (List.replicate m hw ++ (hx :: List.replicate n hw))) ++ [hz]) := by
    rw [pf_rev]
    have hw := walkR_unmark n (hy :: L₀)
      ((List.replicate d hz ++ (List.replicate m hw ++ (hx :: List.replicate n hw))) ++ [hz])
    simpa using hw
  have h4 : reemitTM.run d
      (cfH 14 (List.replicate n hm ++ (hy :: L₀))
        ((List.replicate d hz ++ (List.replicate m hw ++ (hx :: List.replicate n hw))) ++ [hz]))
      = cfH 14 (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀)))
          ((List.replicate m hw ++ (hx :: List.replicate n hw)) ++ [hz]) := by
    have hw := walkR_gen_len 14 (by omega) (by omega) (List.replicate d hz)
      (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact d14_hz) d (by simp)
      (List.replicate n hm ++ (hy :: L₀))
      ((List.replicate m hw ++ (hx :: List.replicate n hw)) ++ [hz])
    simpa using hw
  refine ⟨((pf m d n).length + 1) + (1 + (n + (d + 1))), by rw [pf_len]; omega, ?_⟩
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    rw [List.replicate_zero, List.nil_append, List.cons_append]
    exact step_stay 14 0 hx hx (by omega) (by omega) d14_hx
      (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀)))
      (List.replicate n hw ++ [hz])
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [List.replicate_succ, List.cons_append]
    exact (step_stay 14 0 hw hw (by omega) (by omega) d14_hw
      (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀)))
      ((List.replicate m' hw ++ (hx :: List.replicate n hw)) ++ [hz])).trans
        (by simp only [List.append_assoc, List.cons_append])

/-! ## 7. 主定理：`reemitTM_run` -/

/-- 步数闭式（宽松；对 `n`、`m`、`d` 都是多项式）。 -/
def reemitSteps (m n d : ℕ) : ℕ := 40 * ((n + 1) * (m + n + d + 4)) + 40

theorem reemit_bound_arith (m n d : ℕ) :
    (m + 1) + ((4 * n + 2 * m + 2 * d + 6) * n + (3 * n + m + 2 * d + 4))
      ≤ reemitSteps m n d := by
  unfold reemitSteps
  nlinarith [Nat.zero_le n, Nat.zero_le m, Nat.zero_le d]

/-- **主定理**：`roundOut` 形 + 带内模板块 → `roundIn` 形。
（`d` = 模板块左邻的空白带宽度；模板块是 `hm^n ++ hy :: L₀`，最近格在前。） -/
theorem reemitTM_run (m n d : ℕ) (L₀ : List ΓH) :
    ∃ t ≤ reemitSteps m n d,
      reemitTM.run t
        (cfH 9 (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀)))
          (List.replicate m hw ++ [hz]))
      = cfH 0 (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀)))
          (List.replicate m hw ++ (hx :: (List.replicate n hw ++ [hz]))) := by
  have hA := phaseA m (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀)))
  obtain ⟨t1, ht1, hrun1⟩ := loop m d n L₀ n 0 (by omega)
  obtain ⟨t2, ht2, hrun2⟩ := finish m n d L₀
  refine ⟨(m + 1) + (t1 + t2), ?_, ?_⟩
  · have := reemit_bound_arith m n d
    have hb1 : t1 ≤ (4 * n + 2 * m + 2 * d + 6) * n := ht1
    omega
  · rw [TM.run_add, hA]
    rw [show cfH 10 (hx :: (List.replicate m hw ++
            (List.replicate d hz ++ (List.replicate n hm ++ (hy :: L₀))))) []
        = Bcfg m n d 0 L₀ from by
      simp [Bcfg, Braw, pf, List.append_assoc, List.cons_append, List.nil_append]]
    rw [TM.run_add, hrun1, hrun2]


/-! ## 8. 相位表（`n` 无关） -/

/-- `reδ` 的值域避 `1`（`accept`）。 -/
theorem reδ_fst_ne_one (q : ℕ) (g : ΓH) : (reδ q g).1 ≠ 1 := by
  unfold reδ
  split_ifs <;> simp

/-- `reδ` 的值域避 `2`（`reject`）。 -/
theorem reδ_fst_ne_two (q : ℕ) (g : ΓH) : (reδ q g).1 ≠ 2 := by
  unfold reδ
  split_ifs <;> simp

/-- 重发相：`reemitTM`（8 态，无 `n` 参数），交接态 `0`。 -/
def phReemitFin : Phase where
  M := reemitTM
  out := 0
  hblank := rfl
  idle := fun L g R => by
    have hnh : ¬ reemitTM.halted ⟨0, L, g, R⟩ := by
      simp only [TM.halted, reemitTM]
      decide
    rw [TM.step, if_neg hnh, d0]
    show reemitTM.move 0 L g R Dir.stay = ⟨0, L, g, R⟩
    simp [TM.move]

/-- **相位表（第 2 条）**：与 `phasesOf n` 同序，但把 `phReemit n` 换成 `phReemitFin`。
**没有 `n` 参数**：模板块是带上的数据。 -/
def phasesOfFin : List ℕ → List Phase
  | [] => []
  | [c] => [phMul, phMove c, phAdd, phRehead, phDec]
  | c :: c' :: rest => phMul :: phMove c :: phAdd :: phReemitFin :: phasesOfFin (c' :: rest)

theorem phasesOfFin_ne_nil (cs : List ℕ) (h : cs ≠ []) : phasesOfFin cs ≠ [] := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs' => cases cs' <;> simp [phasesOfFin]

/-! ## 9. 空白块的记账 -/

/-- `hz :: (hz^k ++ (hz^D ++ T)) = hz^(k+1+D) ++ T`。 -/
theorem hz_cons_hz (k D : ℕ) (T : List ΓH) :
    hz :: (List.replicate k hz ++ (List.replicate D hz ++ T))
      = List.replicate (k + 1 + D) hz ++ T := by
  rw [show (hz :: (List.replicate k hz ++ (List.replicate D hz ++ T)))
      = List.replicate (k + 1) hz ++ (List.replicate D hz ++ T) from by
    rw [List.replicate_succ, List.cons_append]]
  rw [← List.append_assoc, ← List.replicate_add]

/-- 重发相在 `roundOut` 上是**真实**的 `reemitTM.run`：`n` 只在步数里，不在机器里。 -/
theorem phaseRun_reemitFin (a n c D : ℕ) (L₀ : List ΓH) :
    ∃ t ≤ reemitSteps (a * n + c) n (a + n + 2 + D),
      PhaseRun phReemitFin
        (roundOut a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀))))
        (roundIn (a * n + c) n
          (List.replicate (a + n + 2 + D) hz ++ (List.replicate n hm ++ (hy :: L₀)))) t := by
  obtain ⟨t, ht, hrun⟩ := reemitTM_run (a * n + c) n (a + n + 2 + D) L₀
  -- `roundOut` 的左带 = `hz :: (hz^(a+n+1) ++ TL)`，合并成 `hz^(a+n+2+D) ++ T0`
  have hL := hz_cons_hz (a + n + 1) D (List.replicate n hm ++ (hy :: L₀))
  rw [show a + n + 2 + D = (a + n + 1) + 1 + D from by omega] at hL
  have hX : roundOut a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))
      = cfH 9 (List.replicate (a + n + 2 + D) hz ++ (List.replicate n hm ++ (hy :: L₀)))
          (List.replicate (a * n + c) hw ++ [hz]) := by
    unfold roundOut
    rw [hL]
  have hY : roundIn (a * n + c) n
        (List.replicate (a + n + 2 + D) hz ++ (List.replicate n hm ++ (hy :: L₀)))
      = cfH 0 (List.replicate (a + n + 2 + D) hz ++ (List.replicate n hm ++ (hy :: L₀)))
          (List.replicate (a * n + c) hw ++ (hx :: (List.replicate n hw ++ [hz]))) := rfl
  rw [hX, hY]
  obtain ⟨t', ht', hp'⟩ := phaseRun_of phReemitFin _ _ t hrun
    (by rw [cfH_state]; rfl) (fun j hj _ => by
      intro hh
      rcases hh with hh | hh
      · exact run_state_ne (M := reemitTM) (bad := 1)
          (fun q g _ => reδ_fst_ne_one q g) j _ (by rw [cfH_state]; decide) hh
      · exact run_state_ne (M := reemitTM) (bad := 2)
          (fun q g _ => reδ_fst_ne_two q g) j _ (by rw [cfH_state]; decide) hh)
  exact ⟨t', by omega, hp'⟩

/-! ## 10. 相位链（`reemitTM` 版）与出口定理 -/

/-- 步数预算（递归定义；每项都是多项式：`roundSteps`、`reemitSteps`、`decUSteps`）。 -/
def chainFinBudget (n : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | [c], a, _ => lastRoundSteps a n c + TranscodeU.decUSteps (hornerVal [c] n a) + 1
  | c :: c' :: rest, a, D =>
      roundSteps a n c + reemitSteps (a * n + c) n (a + n + 2 + D)
        + chainFinBudget n (c' :: rest) (a * n + c) (a + n + 2 + D)

/-- **相位链（`reemitTM` 版）**：与 `phases_chain` 同构，但 `L` 里带着模板块 `T0`，
空白带宽度 `D` 逐轮累加。 -/
theorem phases_chainFin (n D : ℕ) (L₀ : List ΓH) :
    ∀ (cs : List ℕ) (a : ℕ), cs ≠ [] →
      ∃ T ≤ chainFinBudget n cs a D + (phasesOfFin cs).length,
        Chain (phasesOfFin cs)
          (roundIn a n (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀))))
          (finalCfg n cs a (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))) T
  | [], a, h => absurd rfl h
  | [c], a, _ => by
      obtain ⟨t1, ht1, hp1⟩ := phaseRun_mul a n (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))
      obtain ⟨t2, ht2, hp2⟩ := phaseRun_move a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))
      obtain ⟨t3, ht3, hp3⟩ := phaseRun_add a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))
      obtain ⟨t4, ht4, hp4⟩ := phaseRun_rehead a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))
      obtain ⟨t5, ht5, hp5⟩ := phaseRun_dec (a * n + c)
        (hz :: (List.replicate (a + n + 1) hz ++
          (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))))
      refine ⟨t1 + (t2 + (t3 + (t4 + t5))), ?_, ?_⟩
      · simp only [chainFinBudget, lastRoundSteps, phasesOfFin, hornerVal,
          List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil] at *
        omega
      · refine ⟨mulOut a n _, t1, t2 + (t3 + (t4 + t5)), hp1, ?_, by omega⟩
        refine ⟨addIn a n c _, t2, t3 + (t4 + t5), hp2, ?_, by omega⟩
        refine ⟨roundOut a n c _, t3, t4 + t5, hp3, ?_, by omega⟩
        have hZeq : (⟨0, (roundOut a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))).left,
            (roundOut a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))).head,
            (roundOut a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))).right⟩ : Cfg ℕ ΓH)
            = ⟨0, hz :: (List.replicate (a + n + 1) hz ++
                (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))),
              hdH (List.replicate (a * n + c) hw ++ [hz]),
              (List.replicate (a * n + c) hw ++ [hz]).tail⟩ := by
          rw [roundOut, cfH_left, cfH_head, cfH_tail]
        rw [← hZeq] at hp5
        exact ⟨_, t4, t5, hp4,
          ⟨decOut (a * n + c) (hz :: (List.replicate (a + n + 1) hz ++
              (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀))))),
            t5, 0, hp5, ⟨rfl, rfl⟩, by omega⟩, by omega⟩
  | c :: c' :: rest, a, h => by
      obtain ⟨t1, ht1, hp1⟩ := phaseRun_mul a n (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))
      obtain ⟨t2, ht2, hp2⟩ := phaseRun_move a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))
      obtain ⟨t3, ht3, hp3⟩ := phaseRun_add a n c (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))
      obtain ⟨t4, ht4, hp4⟩ := phaseRun_reemitFin a n c D L₀
      obtain ⟨T5, hT5, hC5⟩ := phases_chainFin n (a + n + 2 + D) L₀ (c' :: rest) (a * n + c) (by simp)
      have hcfg : List.replicate (a + n + 2 + D) hz ++ (List.replicate n hm ++ (hy :: L₀))
          = hz :: (List.replicate (a + n + 1) hz ++
              (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))) :=
        (hz_cons_hz (a + n + 1) D (List.replicate n hm ++ (hy :: L₀))).symm
      refine ⟨t1 + (t2 + (t3 + (t4 + T5))), ?_, ?_⟩
      · simp only [chainFinBudget, roundSteps, iterStepSteps, phasesOfFin,
          List.length_cons] at *
        omega
      · refine ⟨mulOut a n _, t1, t2 + (t3 + (t4 + T5)), hp1, ?_, by omega⟩
        refine ⟨addIn a n c _, t2, t3 + (t4 + T5), hp2, ?_, by omega⟩
        refine ⟨roundOut a n c _, t3, t4 + T5, hp3, ?_, by omega⟩
        rw [show finalCfg n (c :: c' :: rest) a
              (List.replicate D hz ++ (List.replicate n hm ++ (hy :: L₀)))
            = finalCfg n (c' :: rest) (a * n + c)
              (List.replicate (a + n + 2 + D) hz ++ (List.replicate n hm ++ (hy :: L₀))) from by
          rw [finalCfg, ← hcfg]]
        exact ⟨roundIn (a * n + c) n (List.replicate (a + n + 2 + D) hz ++
          (List.replicate n hm ++ (hy :: L₀))), t4, T5, hp4, hC5, by omega⟩

/-- **`evalPolyFinTM` 的名义机**：相位表无 `n`。 -/
def evalPolyFinM (coeffs : List ℕ) : TM (ℕ × ℕ) ΓH :=
  serialTM (phasesOfFin coeffs.reverse)

/-- **`evalPolyFin_run`（第 4 条）**：出口带形与 `evalPolyTM_run` **同一条**
（唯一差别是左带里那段模板块 `hm^n ++ hy :: []`，它是死存储）。 -/
theorem evalPolyFin_run (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ []) :
    ∃ T ≤ chainFinBudget n coeffs.reverse 0 0 + 2 * (phasesOfFin coeffs.reverse).length,
      (evalPolyFinM coeffs).run T
          (emb 0 (roundIn 0 n (List.replicate n hm ++ (hy :: L))))
        = emb (phasesOfFin coeffs.reverse).length
            ⟨0, exitLeft n coeffs.reverse 0 (List.replicate n hm ++ (hy :: L)),
             hdH (List.replicate (polyEval coeffs n) ho ++ [hz]),
             (List.replicate (polyEval coeffs n) ho ++ [hz]).tail⟩ := by
  have hne' : coeffs.reverse ≠ [] := by simpa using hne
  obtain ⟨T, hT, hCh⟩ := phases_chainFin n 0 (hy :: L).tail coeffs.reverse 0 hne'
  -- `hy :: L` 的 tail 就是 `L`
  rw [show (hy :: L).tail = L from rfl] at hCh
  rw [finalCfg_eq n coeffs.reverse 0 _ hne', hornerVal_polyEval] at hCh
  obtain ⟨T', hT', hrun⟩ :=
    serialTM_run (phasesOfFin coeffs.reverse) (phasesOfFin coeffs.reverse)
      (phasesOfFin_ne_nil _ hne') 0 rfl (Nat.zero_le _)
      (roundIn 0 n (List.replicate n hm ++ (hy :: L)))
      (cfH 4 (exitLeft n coeffs.reverse 0 (List.replicate n hm ++ (hy :: L)))
        (List.replicate (polyEval coeffs n) ho ++ [hz])) T hCh
  rw [cfH_left, cfH_head, cfH_tail] at hrun
  exact ⟨T', by omega, hrun⟩

/-- **`evalPolyFin_steps`（第 5 条）**：步数 = `chainFinBudget`（每项 `O(n·(a+n))` 的多项式）+
相数。`a` 沿 Horner 增长到 `polyEval coeffs n`，故整体是 `n` 与系数个数的多项式。 -/
theorem evalPolyFin_steps (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ []) :
    ∃ T ≤ chainFinBudget n coeffs.reverse 0 0 + 2 * (phasesOfFin coeffs.reverse).length,
      (evalPolyFinM coeffs).run T
          (emb 0 (roundIn 0 n (List.replicate n hm ++ (hy :: L))))
        = emb (phasesOfFin coeffs.reverse).length
            ⟨0, exitLeft n coeffs.reverse 0 (List.replicate n hm ++ (hy :: L)),
             hdH (List.replicate (polyEval coeffs n) ho ++ [hz]),
             (List.replicate (polyEval coeffs n) ho ++ [hz]).tail⟩ :=
  evalPolyFin_run coeffs n L hne

/-- `reemitSteps` 是显式闭式（对 `n`、`m`、`d` 都是低次多项式）。 -/
theorem reemitSteps_eq (m n d : ℕ) :
    reemitSteps m n d = 40 * (n + 1) * (m + n + d + 4) + 40 := by
  unfold reemitSteps; ring

/-- **`evalPolyFin_space`（第 5 条的空间面）**：`≤ 入口 space + 步数`。 -/
theorem evalPolyFin_space (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (T : ℕ) :
    ((evalPolyFinM coeffs).run T
        (emb 0 (roundIn 0 n (List.replicate n hm ++ (hy :: L))))).space
      ≤ (roundIn 0 n (List.replicate n hm ++ (hy :: L))).space + T := by
  have h := serialTM_space (phasesOfFin coeffs.reverse) T
    (emb 0 (roundIn 0 n (List.replicate n hm ++ (hy :: L))))
  rw [emb_space] at h
  exact h


/-! ## 11. 相内态上界：`B = 128 + Cmax`

状态号只在 `phReemitFin`（8 态）、`roundMove c`（`c` 个）等处出现；取
`B = 128 + max(系数)` 就够：所有固定小常量 `< 128`，`roundMove` 的 `< 10 + c ≤ 128 + Cmax`。 -/

/-- 系数上界（`foldr max 0`）。 -/
def lCmax (cs : List ℕ) : ℕ := cs.foldr max 0

/-- 内态宽度。 -/
def lB (cs : List ℕ) : ℕ := 128 + lCmax cs

theorem le_lCmax {cs : List ℕ} {c : ℕ} (h : c ∈ cs) : c ≤ lCmax cs := by
  induction cs with
  | nil => exact absurd h (by simp)
  | cons a as ih =>
    rw [lCmax, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left _ _
    · exact le_trans (ih h') (Nat.le_max_right _ _)

theorem mulU_state_lt (Cmax q : ℕ) (hq : q < 128 + Cmax) (g : ΓH) :
    (PvsNP.MulU.mulU.δ q g).1 < 128 + Cmax := by
  unfold PvsNP.MulU.mulU
  dsimp only
  split <;> (try split_ifs) <;> simp_all <;> omega

theorem addU_state_lt (Cmax q : ℕ) (hq : q < 128 + Cmax) (g : ΓH) :
    (PvsNP.AddU.addU.δ q g).1 < 128 + Cmax := by
  unfold PvsNP.AddU.addU
  dsimp only
  split <;> (try split_ifs) <;> simp_all <;> omega

theorem decU_state_lt (Cmax q : ℕ) (hq : q < 128 + Cmax) (g : ΓH) :
    (PvsNP.TranscodeU.decU.δ q g).1 < 128 + Cmax := by
  unfold PvsNP.TranscodeU.decU PvsNP.TranscodeU.trTM
  dsimp only
  split <;> (try split_ifs) <;> simp_all <;> omega

theorem reheadM_state_lt (Cmax q : ℕ) (g : ΓH) :
    (reheadM.δ q g).1 < 128 + Cmax := by
  rw [reheadM_δ]; omega

theorem rm_state_lt (Cmax c q : ℕ) (hc : c ≤ Cmax) (hq : q < 128 + Cmax) (g : ΓH) :
    ((PvsNP.RoundMove.roundMove c).δ q g).1 < 128 + Cmax := by
  unfold PvsNP.RoundMove.roundMove PvsNP.RoundMove.rmδ
  dsimp only
  split <;> (try split_ifs) <;> simp_all <;> omega

/-- 一个相「盒内封闭」。 -/
def Good (cs : List ℕ) (P : Phase) : Prop :=
  P.M.start < lB cs ∧ P.out < lB cs ∧ ∀ q < lB cs, ∀ g : ΓH, (P.M.δ q g).1 < lB cs

theorem good_phMul (cs : List ℕ) : Good cs phMul := by
  unfold Good lB
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℕ) < 128 + lCmax cs; omega
  · show (9 : ℕ) < 128 + lCmax cs; omega
  · intro q hq g
    exact mulU_state_lt (lCmax cs) q hq g

theorem good_phAdd (cs : List ℕ) : Good cs phAdd := by
  unfold Good lB
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℕ) < 128 + lCmax cs; omega
  · show (9 : ℕ) < 128 + lCmax cs; omega
  · intro q hq g
    exact addU_state_lt (lCmax cs) q hq g

theorem good_phDec (cs : List ℕ) : Good cs phDec := by
  unfold Good lB
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℕ) < 128 + lCmax cs; omega
  · show (4 : ℕ) < 128 + lCmax cs; omega
  · intro q hq g
    exact decU_state_lt (lCmax cs) q hq g

theorem good_phRehead (cs : List ℕ) : Good cs phRehead := by
  unfold Good lB
  refine ⟨?_, ?_, ?_⟩
  · show (9 : ℕ) < 128 + lCmax cs; omega
  · show (0 : ℕ) < 128 + lCmax cs; omega
  · intro q hq g
    exact reheadM_state_lt (lCmax cs) q g

theorem reδ_ge (q : ℕ) (hq : 15 ≤ q) (g : ΓH) : reδ q g = (0, g, Dir.stay) := by
  unfold reδ
  rw [if_neg (by omega : ¬ q = 9), if_neg (by omega : ¬ q = 10),
    if_neg (by omega : ¬ q = 11), if_neg (by omega : ¬ q = 12),
    if_neg (by omega : ¬ q = 14)]

theorem reemitTM_δ_lt (Cmax q : ℕ) (hq : q < 128 + Cmax) (g : ΓH) :
    (reemitTM.δ q g).1 < 128 + Cmax := by
  by_cases h15 : q < 15
  · exact lt_trans (reemitTM_bound q h15 g) (by omega)
  · rw [show reemitTM.δ q g = reδ q g from rfl, reδ_ge q (by omega) g]
    simp

theorem good_phReemit (cs : List ℕ) : Good cs phReemitFin := by
  unfold Good lB
  refine ⟨?_, ?_, ?_⟩
  · show (9 : ℕ) < 128 + lCmax cs; omega
  · show (0 : ℕ) < 128 + lCmax cs; omega
  · intro q hq g
    exact reemitTM_δ_lt (lCmax cs) q hq g

theorem good_phMove (cs : List ℕ) (c : ℕ) (hc : c ≤ lCmax cs) : Good cs (phMove c) := by
  unfold Good lB
  refine ⟨?_, ?_, ?_⟩
  · show (9 : ℕ) < 128 + lCmax cs; omega
  · show (0 : ℕ) < 128 + lCmax cs; omega
  · intro q hq g
    show ((PvsNP.RoundMove.roundMove c).δ q g).1 < 128 + lCmax cs
    exact rm_state_lt (lCmax cs) c q hc hq g

theorem good_dflt (cs : List ℕ) : Good cs Phase.dflt := good_phMul cs

/-- `phasesOfFin cs` 的每一项都在 `lB cs0` 里封闭（`cs` 的系数都来自 `cs0`）。 -/
theorem phasesOfFin_good_aux (cs0 : List ℕ) (cs : List ℕ) (hsub : ∀ c ∈ cs, c ∈ cs0) :
    ∀ P ∈ phasesOfFin cs, Good cs0 P := by
  induction cs with
  | nil => intro P h; simp [phasesOfFin] at h
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro P h
      simp only [phasesOfFin, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact good_phMul _
      · exact good_phMove _ c (le_lCmax (hsub c (by simp)))
      · exact good_phAdd _
      · exact good_phRehead _
      · exact good_phDec _
    | cons c' rest =>
      intro P h
      simp only [phasesOfFin, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | hrest
      · exact good_phMul _
      · exact good_phMove _ c (le_lCmax (hsub c (by simp)))
      · exact good_phAdd _
      · exact good_phReemit _
      · exact ih (fun d hd => hsub d (by simp [hd])) P hrest

theorem phasesOfFin_good (cs : List ℕ) : ∀ P ∈ phasesOfFin cs, Good cs P :=
  phasesOfFin_good_aux cs cs (fun c h => h)

theorem phasesOfFin_good' (cs : List ℕ) :
    ∀ P ∈ phasesOfFin cs ++ [Phase.dflt], Good cs P := by
  intro P hP
  rcases List.mem_append.mp hP with h | h
  · exact phasesOfFin_good cs P h
  · simp only [List.mem_singleton] at h
    subst h
    exact good_dflt cs

/-! ## 12. 有限状态机：把 `serialTM` 的状态压进 `Qbox` -/

/-- 盒内状态：相号 `≤ |ph|`，相内态 `< B`。 -/
def Qbox (ph : List Phase) (B : ℕ) := {s : ℕ × ℕ // s.1 ≤ ph.length ∧ s.2 < B}

theorem phaseAt_mem (ph : List Phase) (i : ℕ) :
    phaseAt ph i ∈ ph ++ [Phase.dflt] := by
  induction ph generalizing i with
  | nil => simp [phaseAt]
  | cons p ps ih =>
    cases i with
    | zero => simp [phaseAt]
    | succ j =>
      have h := ih j
      simp only [phaseAt]
      exact List.mem_cons_of_mem p h

instance (ph : List Phase) (B : ℕ) : DecidableEq (Qbox ph B) := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩

theorem next_fst_le (ph : List Phase) (i q : ℕ) (hi : i ≤ ph.length) (g : ΓH) :
    ((serialTM ph).δ (i, q) g).1.1 ≤ ph.length := by
  unfold serialTM
  dsimp only
  split_ifs <;> simp_all <;> omega

theorem next_snd_lt (ph : List Phase) (B : ℕ) (hB : 1 < B)
    (hout : ∀ P ∈ ph ++ [Phase.dflt], P.out < B)
    (hδ : ∀ P ∈ ph ++ [Phase.dflt], ∀ q < B, ∀ g : ΓH, (P.M.δ q g).1 < B)
    (i q : ℕ) (hq : q < B) (g : ΓH) :
    ((serialTM ph).δ (i, q) g).1.2 < B := by
  have hP : phaseAt ph i ∈ ph ++ [Phase.dflt] := phaseAt_mem ph i
  have houtP := hout _ hP
  have hδP := hδ _ hP
  unfold serialTM
  dsimp only
  split_ifs <;> simp_all <;> omega

/-- 盒限制的串联机（状态是子类型元素，δ 与 `serialTM` 逐项一致）。 -/
def serialTMsub (ph : List Phase) (B : ℕ) (hB : 1 < B)
    (hst : ∀ P ∈ ph ++ [Phase.dflt], P.M.start < B)
    (hout : ∀ P ∈ ph ++ [Phase.dflt], P.out < B)
    (hδ : ∀ P ∈ ph ++ [Phase.dflt], ∀ q < B, ∀ g : ΓH, (P.M.δ q g).1 < B) :
    TM (Qbox ph B) ΓH where
  start := ⟨(0, (phaseAt ph 0).M.start),
    ⟨Nat.zero_le _, hst _ (phaseAt_mem ph 0)⟩⟩
  accept := ⟨(ph.length, 0), ⟨le_refl _, by omega⟩⟩
  reject := ⟨(ph.length, 1), ⟨le_refl _, by omega⟩⟩
  blank := hz
  inp := (serialTM ph).inp
  δ := fun s g =>
    let r := (serialTM ph).δ s.val g
    (⟨(r.1.1, r.1.2),
      ⟨next_fst_le ph s.val.1 s.val.2 s.2.1 g,
       next_snd_lt ph B hB hout hδ s.val.1 s.val.2 s.2.2 g⟩⟩, r.2.1, r.2.2)

/-- 解码（丢掉子类型证明）。 -/
def decCfg (ph : List Phase) (B : ℕ) (c : Cfg (Qbox ph B) ΓH) : Cfg (ℕ × ℕ) ΓH :=
  ⟨c.state.val, c.left, c.head, c.right⟩

theorem serialTMsub_halted_iff (ph : List Phase) (B : ℕ) (hB : 1 < B)
    (hst : ∀ P ∈ ph ++ [Phase.dflt], P.M.start < B)
    (hout : ∀ P ∈ ph ++ [Phase.dflt], P.out < B)
    (hδ : ∀ P ∈ ph ++ [Phase.dflt], ∀ q < B, ∀ g : ΓH, (P.M.δ q g).1 < B)
    (s : Qbox ph B) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (serialTMsub ph B hB hst hout hδ).halted ⟨s, L, g, R⟩
      ↔ (serialTM ph).halted ⟨s.val, L, g, R⟩ := by
  simp only [TM.halted, serialTMsub, serialTM]
  constructor
  · rintro (h | h)
    · left; exact Subtype.ext_iff.mp h
    · right; exact Subtype.ext_iff.mp h
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

/-- 通用单步展开（`match` 用积的 η 消掉）。 -/
theorem TM.step_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (h : ¬ M.halted c) :
    M.step c = M.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
      (M.δ c.state c.head).2.2 := by
  rw [TM.step, if_neg h]

theorem decCfg_move (ph : List Phase) (B : ℕ) (hB : 1 < B)
    (hst : ∀ P ∈ ph ++ [Phase.dflt], P.M.start < B)
    (hout : ∀ P ∈ ph ++ [Phase.dflt], P.out < B)
    (hδ : ∀ P ∈ ph ++ [Phase.dflt], ∀ q < B, ∀ g : ΓH, (P.M.δ q g).1 < B)
    (st : Qbox ph B) (L : List ΓH) (a : ΓH) (R : List ΓH) (d : Dir) :
    decCfg ph B ((serialTMsub ph B hB hst hout hδ).move st L a R d)
      = (serialTM ph).move st.val L a R d := by
  cases d <;> cases L <;> cases R <;> rfl

theorem decCfg_δ (ph : List Phase) (B : ℕ) (hB : 1 < B)
    (hst : ∀ P ∈ ph ++ [Phase.dflt], P.M.start < B)
    (hout : ∀ P ∈ ph ++ [Phase.dflt], P.out < B)
    (hδ : ∀ P ∈ ph ++ [Phase.dflt], ∀ q < B, ∀ g : ΓH, (P.M.δ q g).1 < B)
    (st : Qbox ph B) (g : ΓH) :
    ((serialTMsub ph B hB hst hout hδ).δ st g).1.val
      = ((serialTM ph).δ st.val g).1 := rfl

theorem decCfg_δ2 (ph : List Phase) (B : ℕ) (hB : 1 < B)
    (hst : ∀ P ∈ ph ++ [Phase.dflt], P.M.start < B)
    (hout : ∀ P ∈ ph ++ [Phase.dflt], P.out < B)
    (hδ : ∀ P ∈ ph ++ [Phase.dflt], ∀ q < B, ∀ g : ΓH, (P.M.δ q g).1 < B)
    (st : Qbox ph B) (g : ΓH) :
    ((serialTMsub ph B hB hst hout hδ).δ st g).2 = ((serialTM ph).δ st.val g).2 := rfl

/-- **单步解码对应**：盒内单步 = 原机单步。 -/
theorem serialTMsub_step_dec (ph : List Phase) (B : ℕ) (hB : 1 < B)
    (hst : ∀ P ∈ ph ++ [Phase.dflt], P.M.start < B)
    (hout : ∀ P ∈ ph ++ [Phase.dflt], P.out < B)
    (hδ : ∀ P ∈ ph ++ [Phase.dflt], ∀ q < B, ∀ g : ΓH, (P.M.δ q g).1 < B)
    (s : Qbox ph B) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    decCfg ph B ((serialTMsub ph B hB hst hout hδ).step ⟨s, L, g, R⟩)
      = (serialTM ph).step ⟨s.val, L, g, R⟩ := by
  by_cases hh : (serialTM ph).halted ⟨s.val, L, g, R⟩
  · have hh' : (serialTMsub ph B hB hst hout hδ).halted ⟨s, L, g, R⟩ :=
      (serialTMsub_halted_iff ph B hB hst hout hδ s L g R).mpr hh
    rw [TM.step_of_halted _ hh', TM.step_of_halted _ hh]
    rfl
  · have hh' : ¬ (serialTMsub ph B hB hst hout hδ).halted ⟨s, L, g, R⟩ :=
      fun hx => hh ((serialTMsub_halted_iff ph B hB hst hout hδ s L g R).mp hx)
    rw [TM.step_eq (serialTMsub ph B hB hst hout hδ) _ hh',
      TM.step_eq (serialTM ph) _ hh]
    dsimp only
    rw [decCfg_move ph B hB hst hout hδ, decCfg_δ ph B hB hst hout hδ s g,
      decCfg_δ2 ph B hB hst hout hδ s g]

theorem serialTMsub_step_dec' (ph : List Phase) (B : ℕ) (hB : 1 < B)
    (hst : ∀ P ∈ ph ++ [Phase.dflt], P.M.start < B)
    (hout : ∀ P ∈ ph ++ [Phase.dflt], P.out < B)
    (hδ : ∀ P ∈ ph ++ [Phase.dflt], ∀ q < B, ∀ g : ΓH, (P.M.δ q g).1 < B)
    (c : Cfg (Qbox ph B) ΓH) :
    decCfg ph B ((serialTMsub ph B hB hst hout hδ).step c)
      = (serialTM ph).step (decCfg ph B c) := by
  obtain ⟨s, L, g, R⟩ := c
  exact serialTMsub_step_dec ph B hB hst hout hδ s L g R

/-- **跑动解码对应**：`t` 步后，盒内轨迹解码 = 原机轨迹。 -/
theorem serialTMsub_run_dec (ph : List Phase) (B : ℕ) (hB : 1 < B)
    (hst : ∀ P ∈ ph ++ [Phase.dflt], P.M.start < B)
    (hout : ∀ P ∈ ph ++ [Phase.dflt], P.out < B)
    (hδ : ∀ P ∈ ph ++ [Phase.dflt], ∀ q < B, ∀ g : ΓH, (P.M.δ q g).1 < B) :
    ∀ (t : ℕ) (c : Cfg (Qbox ph B) ΓH),
      decCfg ph B ((serialTMsub ph B hB hst hout hδ).run t c)
        = (serialTM ph).run t (decCfg ph B c)
  | 0, c => rfl
  | t + 1, c => by
      rw [TM.run_succ, TM.run_succ, serialTMsub_step_dec' ph B hB hst hout hδ,
        serialTMsub_run_dec ph B hB hst hout hδ t c]

/-! ## 13. 换名到 `Fin K` -/

/-- 双射：盒内状态 ↔ `Fin ((|ph|+1) * B)` 的底（走乘积编码）。 -/
def qboxProd (ph : List Phase) (B : ℕ) : Qbox ph B ≃ Fin (ph.length + 1) × Fin B where
  toFun s := (⟨s.val.1, Nat.lt_succ_of_le s.2.1⟩, ⟨s.val.2, s.2.2⟩)
  invFun t := ⟨(t.1.val, t.2.val),
    ⟨Nat.le_of_lt_succ t.1.isLt, t.2.isLt⟩⟩
  left_inv s := by
    obtain ⟨⟨i, q⟩, hi, hq⟩ := s
    rfl
  right_inv t := by
    obtain ⟨⟨i, hi⟩, ⟨q, hq⟩⟩ := t
    rfl

/-- 盒内状态 ↔ `Fin ((|ph|+1) * B)`。 -/
noncomputable def qboxFin (ph : List Phase) (B : ℕ) :
    Qbox ph B ≃ Fin ((ph.length + 1) * B) :=
  (qboxProd ph B).trans finProdFinEquiv

/-- 解码桥：`decCfg` 相同 ⇒ 换名后相同。 -/
theorem reindex_eq_of_dec (ph : List Phase) (B K : ℕ) (e : Qbox ph B ≃ Fin K)
    (c' : Cfg (Qbox ph B) ΓH) (y : Cfg (ℕ × ℕ) ΓH)
    (hi : y.state.1 ≤ ph.length) (hq : y.state.2 < B) (h : decCfg ph B c' = y) :
    c'.reindex e = ⟨e ⟨y.state, hi, hq⟩, y.left, y.head, y.right⟩ := by
  have h1 : Subtype.val c'.state = y.state := by
    have hh := congrArg (fun c : Cfg (ℕ × ℕ) ΓH => c.state) h
    simpa [decCfg] using hh
  have h2 : c'.left = y.left := congrArg (fun c => c.left) h
  have h3 : c'.head = y.head := congrArg (fun c => c.head) h
  have h4 : c'.right = y.right := congrArg (fun c => c.right) h
  have hs : c'.state = ⟨y.state, hi, hq⟩ := Subtype.ext h1
  simp [Cfg.reindex, hs, h2, h3, h4]

/-- **有限状态机**：`evalPolyFinTM : TM (Fin K)`，`K = (|phases|+1) * B`。 -/
noncomputable def evalPolyFinTM (cs : List ℕ) :
    TM (Fin (((phasesOfFin cs).length + 1) * lB cs)) ΓH :=
  (serialTMsub (phasesOfFin cs) (lB cs) (by unfold lB; omega)
    (fun P hP => (phasesOfFin_good' cs P hP).1)
    (fun P hP => (phasesOfFin_good' cs P hP).2.1)
    (fun P hP => (phasesOfFin_good' cs P hP).2.2)).reindex (qboxFin (phasesOfFin cs) (lB cs))


/-! ## 14. 出口定理：`evalPolyFinTM_run`（`Fin K` 机器，带形与 `evalPolyTM_run` 相同） -/

/-- **第 3/4 条**：有限状态机 `evalPolyFinTM` 的出口带形与 `evalPolyTM_run` 完全一致。

状态数 `K = (|phasesOfFin cs| + 1) * B`，`B = 128 + max 系数`；**与 `n` 无关**。 -/
theorem evalPolyFinTM_run (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ []) :
    ∃ T ≤ chainFinBudget n coeffs.reverse 0 0 + 2 * (phasesOfFin coeffs.reverse).length,
      (evalPolyFinTM coeffs.reverse).run T
          ((⟨⟨(0, 0), ⟨Nat.zero_le _, by unfold lB; omega⟩⟩,
             (roundIn 0 n (List.replicate n hm ++ (hy :: L))).left,
             (roundIn 0 n (List.replicate n hm ++ (hy :: L))).head,
             (roundIn 0 n (List.replicate n hm ++ (hy :: L))).right⟩ :
              Cfg (Qbox (phasesOfFin coeffs.reverse) (lB coeffs.reverse)) ΓH).reindex
            (qboxFin (phasesOfFin coeffs.reverse) (lB coeffs.reverse)))
        = ⟨qboxFin (phasesOfFin coeffs.reverse) (lB coeffs.reverse)
             ⟨((phasesOfFin coeffs.reverse).length, 0),
              ⟨le_refl _, by unfold lB; omega⟩⟩,
           exitLeft n coeffs.reverse 0 (List.replicate n hm ++ (hy :: L)),
           hdH (List.replicate (polyEval coeffs n) ho ++ [hz]),
           (List.replicate (polyEval coeffs n) ho ++ [hz]).tail⟩ := by
  obtain ⟨T, hT, hrun⟩ := evalPolyFin_run coeffs n L hne
  refine ⟨T, hT, ?_⟩
  have hB1 : 1 < lB coeffs.reverse := by unfold lB; omega
  have hst : ∀ P ∈ phasesOfFin coeffs.reverse ++ [Phase.dflt], P.M.start < lB coeffs.reverse :=
    fun P hP => (phasesOfFin_good' coeffs.reverse P hP).1
  have hout : ∀ P ∈ phasesOfFin coeffs.reverse ++ [Phase.dflt], P.out < lB coeffs.reverse :=
    fun P hP => (phasesOfFin_good' coeffs.reverse P hP).2.1
  have hδ : ∀ P ∈ phasesOfFin coeffs.reverse ++ [Phase.dflt],
      ∀ q < lB coeffs.reverse, ∀ g : ΓH, (P.M.δ q g).1 < lB coeffs.reverse :=
    fun P hP => (phasesOfFin_good' coeffs.reverse P hP).2.2
  rw [evalPolyFinTM, TM.reindex_run]
  have hdec : decCfg (phasesOfFin coeffs.reverse) (lB coeffs.reverse)
      ((serialTMsub (phasesOfFin coeffs.reverse) (lB coeffs.reverse) hB1 hst hout hδ).run T
        ⟨⟨(0, 0), ⟨Nat.zero_le _, by unfold lB; omega⟩⟩,
         (roundIn 0 n (List.replicate n hm ++ (hy :: L))).left,
         (roundIn 0 n (List.replicate n hm ++ (hy :: L))).head,
         (roundIn 0 n (List.replicate n hm ++ (hy :: L))).right⟩)
      = emb (phasesOfFin coeffs.reverse).length
          ⟨0, exitLeft n coeffs.reverse 0 (List.replicate n hm ++ (hy :: L)),
           hdH (List.replicate (polyEval coeffs n) ho ++ [hz]),
           (List.replicate (polyEval coeffs n) ho ++ [hz]).tail⟩ := by
    rw [serialTMsub_run_dec (phasesOfFin coeffs.reverse) (lB coeffs.reverse) hB1 hst hout hδ]
    show (serialTM (phasesOfFin coeffs.reverse)).run T
        (emb 0 (roundIn 0 n (List.replicate n hm ++ (hy :: L)))) = _
    exact hrun
  rw [reindex_eq_of_dec (phasesOfFin coeffs.reverse) (lB coeffs.reverse) _
    (qboxFin (phasesOfFin coeffs.reverse) (lB coeffs.reverse)) _ _
    (le_refl _) (by show (0 : ℕ) < lB coeffs.reverse; unfold lB; omega) hdec]
  simp [emb]

/-- **空间账**：`Fin K` 机器与原机同带，故空间 ≤ 入口空间 + `T`。 -/
theorem evalPolyFinTM_space (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ [])
    (T : ℕ) :
    ((evalPolyFinTM coeffs.reverse).run T
        ((⟨⟨(0, 0), ⟨Nat.zero_le _, by unfold lB; omega⟩⟩,
           (roundIn 0 n (List.replicate n hm ++ (hy :: L))).left,
           (roundIn 0 n (List.replicate n hm ++ (hy :: L))).head,
           (roundIn 0 n (List.replicate n hm ++ (hy :: L))).right⟩ :
            Cfg (Qbox (phasesOfFin coeffs.reverse) (lB coeffs.reverse)) ΓH).reindex
          (qboxFin (phasesOfFin coeffs.reverse) (lB coeffs.reverse)))).space
      ≤ (roundIn 0 n (List.replicate n hm ++ (hy :: L))).space + T := by
  have hB1 : 1 < lB coeffs.reverse := by unfold lB; omega
  have hst : ∀ P ∈ phasesOfFin coeffs.reverse ++ [Phase.dflt], P.M.start < lB coeffs.reverse :=
    fun P hP => (phasesOfFin_good' coeffs.reverse P hP).1
  have hout : ∀ P ∈ phasesOfFin coeffs.reverse ++ [Phase.dflt], P.out < lB coeffs.reverse :=
    fun P hP => (phasesOfFin_good' coeffs.reverse P hP).2.1
  have hδ : ∀ P ∈ phasesOfFin coeffs.reverse ++ [Phase.dflt],
      ∀ q < lB coeffs.reverse, ∀ g : ΓH, (P.M.δ q g).1 < lB coeffs.reverse :=
    fun P hP => (phasesOfFin_good' coeffs.reverse P hP).2.2
  rw [evalPolyFinTM, TM.reindex_run]
  exact space_run_le (serialTMsub (phasesOfFin coeffs.reverse) (lB coeffs.reverse) hB1 hst hout hδ)
    T ⟨⟨(0, 0), ⟨Nat.zero_le _, by unfold lB; omega⟩⟩,
        (roundIn 0 n (List.replicate n hm ++ (hy :: L))).left,
        (roundIn 0 n (List.replicate n hm ++ (hy :: L))).head,
        (roundIn 0 n (List.replicate n hm ++ (hy :: L))).right⟩

end EvalPolyFin
end PvsNP
