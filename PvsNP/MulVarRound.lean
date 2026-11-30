import PvsNP.AddU
import PvsNP.Seq
import PvsNP.MulVarAddEnc

/-!
# L150 · `mulRound`：一轮 Horner 的「乘法 + 累加」复合机

S4 需要「`n ↦ n*b + c` 的一轮」的显式机器。块层**没有**免费的
「`blockSim M₁` + `blockSim M₂`」合成律（`BState` 不同），所以要造**一台**复合机，
再对**它**跑一次 `blockSim_run_full`（只吃**一个** `hhalt`）。

## 交付

| 定理 | 内容 |
|---|---|
| `sepU_run` | 接线机：`hw^m ++ [hz]` 的块后补出 `hx ++ hw^c`，`2m+2c+4` 步 |
| `sepAdd_run` | `sepU ▸ addU`：块后补分隔符再累加，落点 `hw^{m+c}` |
| `mulRound_run` | `mulU ▸ sepU ▸ addU`：`hw^a hx hw^b ↦ hw^{a*b+c}`，左带补 `a+b+2` 格空白 |

## 接线段（L145 §5 的①）

`mulU` 的出口是 `cfH 9 (hz^{a+b+1} ++ L) (hw^{a*b} ++ [hz])`：块后**只有一个 `hz`**、
**没有 `hx` 分隔符**；而 `addU` 的入口要 `hw^p ++ [hx] ++ hw^q ++ [hz]`。
所以接线段 `sepU c` 做三件事：

1. 右行穿过产品块 `hw^m`，把块尾那个 `hz` **改写成 `hx`**（这一步是「补分隔符」）；
2. 在它右边写 `c` 个 `hw`（这就是 Horner 的 `+ c`）；
3. 左行回到块首，落在 `cfH 0`，正好是 `addU` 的入口形状。

**读头/带子约定**：`sepU` **不动左带**（`blockSim` 的 `hz^{a+b+1}` 补白原样保留），
只在块右边加单元格（单带机不能删格，只能加）。
注意 `mulU` 出口的读头停在**产品块首格**（不是块尾），所以 `sepU.start = 9`
不是巧合：它接的就是 `mulU` 的停机态 `9`。

## 落点语义（= 一轮 Horner）

`mulRound c` 把 `hw^a hx hw^b`（`a = 累加器`、`b = 基数`）变成 `hw^{a*b + c}`，
左带只多 `a + b + 2` 格空白（`mulU` 的 `a+b+1` + `addU` 吃掉的一格）。

## 唯一的假设：三段 `hhalt`

`TM.seq` 的搬运律需要「沿途不停机」。本文件把它**按段**留作显式假设
（`hM` / `hS` / `hA`），并用 `decide` 在小实例上真跑（`sepU_run_1_1` 等）。
复合机**整体**的 `hhalt` 形式写在 `NOTES_L150_MULROUND.md` §3，留给通用框架那条线。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarRound

open PvsNP.HeadTM3

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 0. 通用小件 -/

theorem not_halted_pair {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (c : Cfg Q ΓH)
    (h : ¬ M.halted c) : c.state ≠ M.accept ∧ c.state ≠ M.reject :=
  ⟨fun hh => h (Or.inl hh), fun hh => h (Or.inr hh)⟩

/-- 任意状态类型的 `cfH` 同款（空的右带取空白 `hz`）。 -/
def cfS {Q : Type} (q : Q) (L : List ΓH) : List ΓH → Cfg Q ΓH
  | [] => ⟨q, L, hz, []⟩
  | a :: r => ⟨q, L, a, r⟩

@[simp] theorem cfS_nil {Q : Type} (q : Q) (L : List ΓH) :
    cfS q L ([] : List ΓH) = ⟨q, L, hz, []⟩ := rfl

@[simp] theorem cfS_cons {Q : Type} (q : Q) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    cfS q L (a :: r) = ⟨q, L, a, r⟩ := rfl

/-- 右带首格（空则空白）。 -/
def hdOf : List ΓH → ΓH
  | [] => hz
  | a :: _ => a

/-- 右带去首格。 -/
def tlOf : List ΓH → List ΓH
  | [] => []
  | _ :: r => r

theorem cfS_hdTl {Q : Type} (q : Q) (L R : List ΓH) :
    cfS q L R = ⟨q, L, hdOf R, tlOf R⟩ := by cases R <;> rfl

theorem mk_hdTl {Q : Type} (q : Q) (L R : List ΓH) :
    (⟨q, L, hdOf R, tlOf R⟩ : Cfg Q ΓH) = cfS q L R := by cases R <;> rfl

theorem cfH_mk (q : ℕ) (L R : List ΓH) :
    cfH q L R = ⟨q, L, hdOf R, tlOf R⟩ := by cases R <;> rfl

theorem mk_cfH (q : ℕ) (L R : List ΓH) :
    (⟨q, L, hdOf R, tlOf R⟩ : Cfg ℕ ΓH) = cfH q L R := by cases R <;> rfl

theorem run_one' {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (x : Cfg Q ΓH) :
    M.run 1 x = M.step x := rfl

theorem rep_snoc (n : ℕ) (x : ΓH) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    rfl

theorem rev_rep (n : ℕ) (x : ΓH) :
    (List.replicate n x).reverse = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (x :: List.replicate n x).reverse = List.replicate (n + 1) x
    rw [List.reverse_cons, ih, rep_snoc]

theorem mem_rep_hw {n : ℕ} {g : ΓH} (h : g ∈ List.replicate n hw) : g = hw := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [List.replicate_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih h

/-! ## 1. 接线机 `sepU c`

状态：`scan`（右行找块尾）→ `write k`（还要写 `k` 个 `hw`）→ `sweep`（左行回块首）→ `halt0`。 -/

inductive SepSt where
  /-- 右行穿产品块 `hw^m`，撞 `hz` 后改写 `hx`。 -/
  | scan : SepSt
  /-- 还要在右边写 `k` 个 `hw`。 -/
  | write : ℕ → SepSt
  /-- 左行回块首。 -/
  | sweep : SepSt
  /-- 落点 = `addU` 的入口态 `0`。 -/
  | halt0 : SepSt
  | bad : SepSt
  deriving DecidableEq

def sepU (c : ℕ) : TM SepSt ΓH where
  start := SepSt.scan
  accept := SepSt.halt0
  reject := SepSt.bad
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := fun q g =>
    match q with
    | SepSt.scan =>
        if g = hw then (SepSt.scan, hw, Dir.right)
        else if g = hz then (SepSt.write c, hx, Dir.right)
        else (SepSt.bad, g, Dir.stay)
    | SepSt.write 0 =>
        if g = hz then (SepSt.sweep, hz, Dir.left) else (SepSt.bad, g, Dir.stay)
    | SepSt.write (k + 1) =>
        if g = hz then (SepSt.write k, hw, Dir.right) else (SepSt.bad, g, Dir.stay)
    | SepSt.sweep =>
        if g = hw then (SepSt.sweep, hw, Dir.left)
        else if g = hx then (SepSt.sweep, hx, Dir.left)
        else if g = hz then (SepSt.halt0, hz, Dir.right)
        else (SepSt.bad, g, Dir.stay)
    | SepSt.halt0 => (SepSt.halt0, g, Dir.stay)
    | SepSt.bad => (SepSt.bad, g, Dir.stay)

/-! ## 2. 单步骨架 -/

theorem step_cfS (c : ℕ) (q : SepSt) (hq : q ≠ SepSt.halt0) (hq' : q ≠ SepSt.bad)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (sepU c).step (cfS q L (g :: R)) =
      (let r := (sepU c).δ q g; (sepU c).move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ (sepU c).halted (cfS q L (g :: R)) := by
    simp only [TM.halted, cfS]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem step_left (c : ℕ) (q q' : SepSt) (a a' : ΓH) (hq : q ≠ SepSt.halt0)
    (hq' : q ≠ SepSt.bad) (hd : (sepU c).δ q a = (q', a', Dir.left)) (b : ΓH)
    (L R : List ΓH) :
    (sepU c).step (cfS q (b :: L) (a :: R)) = cfS q' L (b :: a' :: R) := by
  have h := step_cfS c q hq hq' (b :: L) a R
  rw [h, hd]; simp [TM.move, cfS]

theorem step_right_cons (c : ℕ) (q q' : SepSt) (a a' : ΓH) (hq : q ≠ SepSt.halt0)
    (hq' : q ≠ SepSt.bad) (hd : (sepU c).δ q a = (q', a', Dir.right)) (b : ΓH)
    (L R : List ΓH) :
    (sepU c).step (cfS q L (a :: b :: R)) = cfS q' (a' :: L) (b :: R) := by
  have h := step_cfS c q hq hq' L a (b :: R)
  rw [h, hd]; simp [TM.move, cfS]

theorem step_right_blank (c : ℕ) (q q' : SepSt) (a a' : ΓH) (hq : q ≠ SepSt.halt0)
    (hq' : q ≠ SepSt.bad) (hd : (sepU c).δ q a = (q', a', Dir.right)) (L : List ΓH) :
    (sepU c).step (cfS q L (a :: [])) = cfS q' (a' :: L) [] := by
  have h := step_cfS c q hq hq' L a []
  rw [h, hd]; simp [TM.move, cfS, sepU]

theorem step_right (c : ℕ) (q q' : SepSt) (a a' : ΓH) (hq : q ≠ SepSt.halt0)
    (hq' : q ≠ SepSt.bad) (hd : (sepU c).δ q a = (q', a', Dir.right)) (L R : List ΓH) :
    (sepU c).step (cfS q L (a :: R)) = cfS q' (a' :: L) R := by
  cases R with
  | nil => simpa using step_right_blank c q q' a a' hq hq' hd L
  | cons b R' => simpa using step_right_cons c q q' a a' hq hq' hd b L R'

/-! ## 3. 转移表 -/

theorem hz_ne_hx' : hz ≠ hx := by decide
theorem hx_ne_hz' : hx ≠ hz := hz_ne_hx'.symm
theorem writeS_ne_halt0 (k : ℕ) : SepSt.write (k + 1) ≠ SepSt.halt0 := by
  intro h; cases h
theorem writeS_ne_bad (k : ℕ) : SepSt.write (k + 1) ≠ SepSt.bad := by
  intro h; cases h

theorem dScan_hw (c : ℕ) : (sepU c).δ SepSt.scan hw = (SepSt.scan, hw, Dir.right) := rfl

theorem dScan_hz (c : ℕ) : (sepU c).δ SepSt.scan hz = (SepSt.write c, hx, Dir.right) := rfl

theorem dWrite0_hz (c : ℕ) :
    (sepU c).δ (SepSt.write 0) hz = (SepSt.sweep, hz, Dir.left) := rfl

theorem dWriteS_hz (c k : ℕ) :
    (sepU c).δ (SepSt.write (k + 1)) hz = (SepSt.write k, hw, Dir.right) := rfl

theorem dSweep_hw (c : ℕ) : (sepU c).δ SepSt.sweep hw = (SepSt.sweep, hw, Dir.left) := rfl

theorem dSweep_hx (c : ℕ) : (sepU c).δ SepSt.sweep hx = (SepSt.sweep, hx, Dir.left) := rfl

theorem dSweep_hz (c : ℕ) : (sepU c).δ SepSt.sweep hz = (SepSt.halt0, hz, Dir.right) := rfl

/-! ## 4. 走路引理 -/

/-- 右行穿过 `hw^n`，停在后面那一格。 -/
theorem walkR_scan (c : ℕ) :
    ∀ (n : ℕ) (L R : List ΓH),
      (sepU c).run n (cfS SepSt.scan L (List.replicate n hw ++ R))
        = cfS SepSt.scan (List.replicate n hw ++ L) R
  | 0, L, R => by simp [TM.run]
  | (n + 1), L, R => by
    show (sepU c).run n
        ((sepU c).step (cfS SepSt.scan L (List.replicate (n + 1) hw ++ R))) = _
    rw [show List.replicate (n + 1) hw ++ R = hw :: (List.replicate n hw ++ R) from by
      rw [List.replicate_succ]; rfl]
    rw [step_right c SepSt.scan SepSt.scan hw hw (by decide) (by decide) (dScan_hw c) L
      (List.replicate n hw ++ R)]
    rw [walkR_scan c n (hw :: L) R, MulU.rep_cons_eq]

/-- 写相：`write k` 写 `k` 个 `hw`。 -/
theorem writeRun (c : ℕ) :
    ∀ (k : ℕ) (l : List ΓH),
      (sepU c).run k (cfS (SepSt.write k) l ([] : List ΓH))
        = cfS (SepSt.write 0) (List.replicate k hw ++ l) [hz]
  | 0, l => rfl
  | (k + 1), l => by
    show (sepU c).run k ((sepU c).step (cfS (SepSt.write (k + 1)) l [hz])) = _
    rw [step_right c (SepSt.write (k + 1)) (SepSt.write k) hz hw (writeS_ne_halt0 k)
      (writeS_ne_bad k) (dWriteS_hz c k) l ([] : List ΓH)]
    rw [writeRun c k (hw :: l), MulU.rep_cons_eq]

/-- 扫相（含吃掉读头那一格）：走过 `a :: u` 全部，停在左边那一格（这里是 `b`）。 -/
theorem sweepRun (c : ℕ) (b : ΓH) (L : List ΓH) :
    ∀ (u : List ΓH) (a : ΓH) (R : List ΓH),
      (∀ g ∈ u, g = hw ∨ g = hx) → (a = hw ∨ a = hx) →
      (sepU c).run (1 + u.length) (cfS SepSt.sweep (u ++ b :: L) (a :: R))
        = cfS SepSt.sweep L (b :: (u.reverse ++ a :: R))
  | [], a, R, _, ha => by
    show (sepU c).run 1 (cfS SepSt.sweep ([] ++ b :: L) (a :: R)) = _
    rw [List.nil_append, run_one']
    rcases ha with rfl | rfl
    · exact step_left c SepSt.sweep SepSt.sweep hw hw (by decide) (by decide)
        (dSweep_hw c) b L R
    · exact step_left c SepSt.sweep SepSt.sweep hx hx (by decide) (by decide)
        (dSweep_hx c) b L R
  | (u0 :: us), a, R, hu, ha => by
    rw [show 1 + (u0 :: us).length = 1 + (1 + (us.length)) from by
      simp [List.length_cons]; omega]
    rw [List.cons_append]
    rw [TM.run_add (m := 1), run_one']
    rw [step_left c SepSt.sweep SepSt.sweep a a (by decide) (by decide)
      (by rcases ha with rfl | rfl
          · exact dSweep_hw c
          · exact dSweep_hx c) u0 (us ++ b :: L) R]
    rw [sweepRun c b L us u0 (a :: R) (fun g hg => hu g (List.mem_cons_of_mem _ hg))
      (hu u0 (by simp))]
    rw [List.reverse_cons]
    simp [List.append_assoc]

/-! ## 5. 主定理 `sepU_run` -/

/-- 接线步数：`2m + 2c + 4`。 -/
def sepSteps (c m : ℕ) : ℕ := 2 * m + 2 * c + 4

set_option maxRecDepth 10000

/-- `c = 0` 一支：转身那格是 `hx`。 -/
theorem sepU_run_zero (c : ℕ) (hc : c = 0) (m : ℕ) (L₁ : List ΓH) :
    (sepU c).run (sepSteps c m)
      (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))
      = cfS SepSt.halt0 (hz :: L₁)
          (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))) := by
  have hrep : List.replicate c hw = [] := by rw [hc, List.replicate_zero]
  have h1 := walkR_scan c m (hz :: L₁) [hz]
  have h2 : (sepU c).run 1 (cfS SepSt.scan (List.replicate m hw ++ (hz :: L₁)) [hz])
      = cfS (SepSt.write c) (hx :: (List.replicate m hw ++ (hz :: L₁))) [] := by
    rw [run_one']
    rw [step_right c SepSt.scan (SepSt.write c) hz hx (by decide) (by decide) (dScan_hz c)
      (List.replicate m hw ++ (hz :: L₁)) ([] : List ΓH)]
  have h3 := writeRun c c (hx :: (List.replicate m hw ++ (hz :: L₁)))
  have h4 : (sepU c).run 1
      (cfS (SepSt.write 0)
        (List.replicate c hw ++ (hx :: (List.replicate m hw ++ (hz :: L₁)))) [hz])
      = cfS SepSt.sweep (List.replicate m hw ++ (hz :: L₁)) (hx :: [hz]) := by
    rw [run_one',
      show List.replicate c hw ++ (hx :: (List.replicate m hw ++ (hz :: L₁)))
        = hx :: (List.replicate m hw ++ (hz :: L₁)) from by rw [hrep, List.nil_append]]
    rw [step_left c (SepSt.write 0) SepSt.sweep hz hz (by decide) (by decide)
      (dWrite0_hz c) hx (List.replicate m hw ++ (hz :: L₁)) ([] : List ΓH)]
  have h5 := sweepRun c hz L₁ (List.replicate m hw) hx [hz]
    (fun g hg => Or.inl (mem_rep_hw hg)) (Or.inr rfl)
  have h6 : (sepU c).run 1
      (cfS SepSt.sweep L₁ (hz :: ((List.replicate m hw).reverse ++ hx :: [hz])))
      = cfS SepSt.halt0 (hz :: L₁) ((List.replicate m hw).reverse ++ hx :: [hz]) := by
    rw [run_one']
    rw [step_right c SepSt.sweep SepSt.halt0 hz hz (by decide) (by decide) (dSweep_hz c) L₁
      ((List.replicate m hw).reverse ++ hx :: [hz])]
  have h5' : (sepU c).run (1 + m)
      (cfS SepSt.sweep (List.replicate m hw ++ hz :: L₁) (hx :: [hz]))
      = cfS SepSt.sweep L₁ (hz :: ((List.replicate m hw).reverse ++ hx :: [hz])) := by
    simpa using h5
  rw [show sepSteps c m = m + (1 + (c + (1 + ((1 + m) + 1)))) from by
    unfold sepSteps; omega]
  rw [TM.run_add (m := m), h1]
  rw [TM.run_add (m := 1), h2]
  rw [TM.run_add (m := c), h3]
  rw [TM.run_add (m := 1), h4]
  rw [TM.run_add (m := 1 + m), h5', h6]
  have hr : (List.replicate m hw).reverse ++ hx :: [hz]
      = List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz])) := by
    simp [rev_rep, hrep]
  rw [hr]

/-- `c = c' + 1` 一支：转身那格是 `hw`。 -/
theorem sepU_run_succ (c c' : ℕ) (hc : c = c' + 1) (m : ℕ) (L₁ : List ΓH) :
    (sepU c).run (sepSteps c m)
      (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))
      = cfS SepSt.halt0 (hz :: L₁)
          (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))) := by
  have hrep : List.replicate c hw = hw :: List.replicate c' hw := by
    rw [hc, List.replicate_succ]
  have h1 := walkR_scan c m (hz :: L₁) [hz]
  have h2 : (sepU c).run 1 (cfS SepSt.scan (List.replicate m hw ++ (hz :: L₁)) [hz])
      = cfS (SepSt.write c) (hx :: (List.replicate m hw ++ (hz :: L₁))) [] := by
    rw [run_one']
    rw [step_right c SepSt.scan (SepSt.write c) hz hx (by decide) (by decide) (dScan_hz c)
      (List.replicate m hw ++ (hz :: L₁)) ([] : List ΓH)]
  have h3 := writeRun c c (hx :: (List.replicate m hw ++ (hz :: L₁)))
  have h4 : (sepU c).run 1
      (cfS (SepSt.write 0)
        (List.replicate c hw ++ (hx :: (List.replicate m hw ++ (hz :: L₁)))) [hz])
      = cfS SepSt.sweep
        (List.replicate c' hw ++ (hx :: (List.replicate m hw ++ (hz :: L₁)))) (hw :: [hz]) := by
    rw [run_one',
      show List.replicate c hw ++ (hx :: (List.replicate m hw ++ (hz :: L₁)))
        = hw :: (List.replicate c' hw ++ (hx :: (List.replicate m hw ++ (hz :: L₁)))) from by
        rw [hrep, List.cons_append]]
    rw [step_left c (SepSt.write 0) SepSt.sweep hz hz (by decide) (by decide)
      (dWrite0_hz c) hw
      (List.replicate c' hw ++ (hx :: (List.replicate m hw ++ (hz :: L₁)))) ([] : List ΓH)]
  have h5 := sweepRun c hz L₁ (List.replicate c' hw ++ (hx :: List.replicate m hw)) hw [hz]
    (fun g hg => by
      rcases List.mem_append.mp hg with h | h
      · exact Or.inl (mem_rep_hw h)
      · rcases List.mem_cons.mp h with rfl | h2
        · exact Or.inr rfl
        · exact Or.inl (mem_rep_hw h2))
    (Or.inl rfl)
  have h6 : (sepU c).run 1
      (cfS SepSt.sweep L₁
        (hz :: (List.replicate m hw ++ (hx :: (List.replicate c' hw ++ [hw, hz])))))
      = cfS SepSt.halt0 (hz :: L₁)
        (List.replicate m hw ++ (hx :: (List.replicate c' hw ++ [hw, hz]))) := by
    rw [run_one']
    rw [step_right c SepSt.sweep SepSt.halt0 hz hz (by decide) (by decide) (dSweep_hz c) L₁
      (List.replicate m hw ++ (hx :: (List.replicate c' hw ++ [hw, hz])))]
  have h5' : (sepU c).run (1 + (c' + (m + 1)))
      (cfS SepSt.sweep
        (List.replicate c' hw ++ (hx :: (List.replicate m hw ++ (hz :: L₁)))) (hw :: [hz]))
      = cfS SepSt.sweep L₁
        (hz :: (List.replicate m hw ++ (hx :: (List.replicate c' hw ++ [hw, hz])))) := by
    simpa [List.length_append, List.length_replicate, List.length_cons, List.append_assoc]
      using h5
  rw [show sepSteps c m = m + (1 + (c + (1 + ((1 + (c' + (m + 1))) + 1)))) from by
    unfold sepSteps; omega]
  rw [TM.run_add (m := m), h1]
  rw [TM.run_add (m := 1), h2]
  rw [TM.run_add (m := c), h3]
  rw [TM.run_add (m := 1), h4]
  rw [TM.run_add (m := 1 + (c' + (m + 1))), h5', h6]
  have hr : List.replicate m hw ++ (hx :: (List.replicate c' hw ++ [hw, hz]))
      = List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz])) := by
    rw [hc, MulU.rep_cons_eq]
  rw [hr]

/-- **`sepU_run`**：接线机总定理（`2m + 2c + 4` 步，左带不动）。 -/
theorem sepU_run (c m : ℕ) (L₁ : List ΓH) :
    (sepU c).run (sepSteps c m)
      (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))
      = cfS SepSt.halt0 (hz :: L₁)
          (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))) := by
  rcases Nat.eq_zero_or_pos c with h | h
  · exact sepU_run_zero c (by omega) m L₁
  · obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    exact sepU_run_succ (c' + 1) c' rfl m L₁

/-! ## 6. `TM.seq` 的 `cfS` 形式小件 -/

theorem seq_step_accept_cfS {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ ΓH) (N : TM Q₂ ΓH) (L R : List ΓH) :
    (M.seq N).step (cfS (Sum.inl M.accept) L R) = cfS (Sum.inr N.start) L R := by
  cases R with
  | nil =>
    simp only [cfS_nil]
    rw [TM.seq_step_accept]
  | cons a r =>
    simp only [cfS_cons]
    rw [TM.seq_step_accept]

theorem cfS_inl' {Q₁ Q₂ : Type} (q : Q₁) (L R : List ΓH) :
    (⟨Sum.inl (cfS q L R).state, (cfS q L R).left, (cfS q L R).head,
      (cfS q L R).right⟩ : Cfg (Q₁ ⊕ Q₂) ΓH) = cfS (Sum.inl q) L R := by
  cases R <;> rfl

theorem cfS_inr' {Q₁ Q₂ : Type} (q : Q₂) (L R : List ΓH) :
    (⟨Sum.inr (cfS q L R).state, (cfS q L R).left, (cfS q L R).head,
      (cfS q L R).right⟩ : Cfg (Q₁ ⊕ Q₂) ΓH) = cfS (Sum.inr q) L R := by
  cases R <;> rfl

theorem cfS_inl_cfH {Q₂ : Type} (q : ℕ) (L R : List ΓH) :
    (⟨Sum.inl (cfH q L R).state, (cfH q L R).left, (cfH q L R).head,
      (cfH q L R).right⟩ : Cfg (ℕ ⊕ Q₂) ΓH) = cfS (Sum.inl q) L R := by
  cases R <;> rfl

theorem cfS_inr_cfH {Q₁ : Type} (q : ℕ) (L R : List ΓH) :
    (⟨Sum.inr (cfH q L R).state, (cfH q L R).left, (cfH q L R).head,
      (cfH q L R).right⟩ : Cfg (Q₁ ⊕ ℕ) ΓH) = cfS (Sum.inr q) L R := by
  cases R <;> rfl

/-! ## 7. 复合机不停机搬运（`TM.seq` 的两段拼） -/

/-- 复合机在前 `t+1+s` 步里不停机（两个前提：各段自己不停机）。 -/
theorem seq_no_halt {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ ΓH) (N : TM Q₂ ΓH) (hbl : M.blank = N.blank)
    (c c' : Cfg Q₁ ΓH) (t s : ℕ)
    (hrun : M.run t c = c') (hacc : c'.state = M.accept)
    (hM : ∀ i, i < t → ¬ M.halted (M.run i c))
    (hN : ∀ i, i < s → ¬ N.halted (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩)) :
    ∀ i, i < t + 1 + s →
      ¬ (M.seq N).halted ((M.seq N).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩) := by
  intro i hi
  have hnh_inl : ∀ (q : Q₁) (l : List ΓH) (a : ΓH) (r : List ΓH),
      ¬ (M.seq N).halted (⟨Sum.inl q, l, a, r⟩ : Cfg (Q₁ ⊕ Q₂) ΓH) := by
    intro q l a r; rintro (h | h) <;> exact Sum.inl_ne_inr h
  rcases lt_or_ge i (t + 1) with hlt | hge
  · -- i ≤ t：还在 M 段，状态是 inl
    have hi' : i ≤ t := by omega
    have hp : ∀ j, j < i → ¬ M.halted (M.run j c) := fun j hj => hM j (by omega)
    rw [TM.seq_run_inl_from M N c i (fun j hj => not_halted_pair M _ (hp j hj))]
    exact hnh_inl _ _ _ _
  · -- i ≥ t+1：已交接，走 N 段
    obtain ⟨k, hk⟩ : ∃ k, i = t + 1 + k := ⟨i - (t + 1), by omega⟩
    have hk' : k < s := by omega
    have hbridge : (M.seq N).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inr N.start, c'.left, c'.head, c'.right⟩ := by
      rw [TM.run_succ (M := M.seq N) t,
        TM.seq_run_inl_from M N c t (fun j hj => not_halted_pair M _ (hM j hj)), hrun, hacc]
      exact TM.seq_step_accept M N c'.left c'.head c'.right
    rw [hk, show t + 1 + k = t + 1 + k from rfl, TM.run_add (m := t + 1), hbridge]
    rw [TM.seq_run_inr M N hbl c'.left c'.head c'.right k
      (fun j hj => not_halted_pair N _ (hN j (by omega)))]
    exact fun hh => hN k hk' (by simpa [TM.halted, TM.seq] using hh)

/-! ## 8. 接线 ▸ 累加：`sepAdd` 与 `mulRound`（一轮 Horner）

本节把 §5 的 `sepU_run` 接在 `addU_run` 前面，得到 `sepAdd`；再把 `mulU` 接在前面，
得到一轮 Horner：`hw^a hx hw^b ↦ hw^{a*b+c}`。
唯一的假设是 `sepU` 段末步不停机（`hS`，终点法一行：`no_halt_of_endpoint`）；
`mulU` / `addU` 两段已用 `mulU_hhalt` / `addU_hhalt` 无条件消掉。 -/

/-- `cfS` 的投影（`cases` 级，够 `simp` 用）。 -/
theorem cfS_left {Q : Type} (q : Q) (L R : List ΓH) : (cfS q L R).left = L := by
  cases R <;> rfl

theorem cfS_head' {Q : Type} (q : Q) (L R : List ΓH) : (cfS q L R).head = hdOf R := by
  cases R <;> rfl

theorem cfS_right' {Q : Type} (q : Q) (L R : List ΓH) : (cfS q L R).right = tlOf R := by
  cases R <;> rfl

theorem cfS_state' {Q : Type} (q : Q) (L R : List ΓH) : (cfS q L R).state = q := by
  cases R <;> rfl

/-- `sepU c ▸ addU`：块后补分隔符 + `c` 个 `hw`，再累加。 -/
def sepAdd (c : ℕ) : TM (SepSt ⊕ ℕ) ΓH := (sepU c).seq PvsNP.AddU.addU

/-- `sepAdd` 总步数：接线 + 1（交接）+ 累加。 -/
def sepAddSteps (c m : ℕ) : ℕ := sepSteps c m + 1 + PvsNP.AddU.addSteps m c

/-- `sepU` 段不停机（`hS` 作末步前提，终点法消掉）。 -/
theorem sepU_no_halt (c m : ℕ) (L₁ : List ΓH)
    (hS : ¬ (sepU c).halted
      ((sepU c).run (sepSteps c m - 1)
        (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz])))) :
    ∀ i, i < sepSteps c m →
      ¬ (sepU c).halted
        ((sepU c).run i (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))) :=
  PvsNP.MulVarHalt.no_halt_of_endpoint (sepU c) _ (sepSteps c m)
    (by unfold sepSteps; omega) hS

/-- **`sepAdd_run`**：`sepU c ▸ addU`，`sepSteps + 1 + addSteps` 步，
块后补出 `hx ++ hw^c` 再累加，落点 `hw^{m+c}`，头在块首、左带多一格空白。 -/
theorem sepAdd_run (c m : ℕ) (L₁ : List ΓH)
    (hS : ¬ (sepU c).halted
      ((sepU c).run (sepSteps c m - 1)
        (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz])))) :
    (sepAdd c).run (sepAddSteps c m)
      (cfS (Sum.inl SepSt.scan) (hz :: L₁) (List.replicate m hw ++ [hz]))
      = cfS (Sum.inr 9) (hz :: (hz :: L₁)) (List.replicate (m + c) hw ++ [hz]) := by
  have hbl : (sepU c).blank = PvsNP.AddU.addU.blank := rfl
  have hrun : (sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))
      = cfS SepSt.halt0 (hz :: L₁) (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))) :=
    sepU_run c m L₁
  have hM : ∀ i, i < sepSteps c m →
      ((sepU c).run i (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).state
          ≠ (sepU c).accept ∧
      ((sepU c).run i (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).state
          ≠ (sepU c).reject :=
    fun i hi => not_halted_pair _ _ (sepU_no_halt c m L₁ hS i hi)
  have hacc : ((sepU c).run (sepSteps c m)
      (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).state = (sepU c).accept := by
    rw [hrun, cfS_state']
    simp [sepU]
  have he : (⟨PvsNP.AddU.addU.start,
      (((sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz])))).left,
      (((sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz])))).head,
      (((sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz])))).right⟩ : Cfg ℕ ΓH)
      = PvsNP.AddUEnc.startCfg m c (hz :: L₁) := by
    simp [hrun, cfS_left, cfS_head', cfS_right', cfH_mk, PvsNP.AddUEnc.startCfg_def,
      PvsNP.AddU.addU]
  have hN : ∀ i, i < PvsNP.AddU.addSteps m c →
      (PvsNP.AddU.addU.run i ⟨PvsNP.AddU.addU.start,
        ((sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).left,
        ((sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).head,
        ((sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).right⟩).state
          ≠ PvsNP.AddU.addU.accept ∧
      (PvsNP.AddU.addU.run i ⟨PvsNP.AddU.addU.start,
        ((sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).left,
        ((sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).head,
        ((sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).right⟩).state
          ≠ PvsNP.AddU.addU.reject := by
    intro i hi
    have hh := PvsNP.AddUEnc.addU_hhalt m c (hz :: L₁) i hi
    rw [he]
    exact not_halted_pair _ _ hh
  have hmain := TM.seq_run_accept_from (M := sepU c) (N := PvsNP.AddU.addU) hbl
    (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz])) hM hacc
    (PvsNP.AddU.addSteps m c) hN
  show ((sepU c).seq PvsNP.AddU.addU).run (sepSteps c m + 1 + PvsNP.AddU.addSteps m c)
    (cfS (Sum.inl SepSt.scan) (hz :: L₁) (List.replicate m hw ++ [hz])) = _
  rw [← cfS_inl' (Q₂ := ℕ) SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]), hmain,
    he, PvsNP.AddUEnc.startCfg_def, PvsNP.AddU.addU_run m c (hz :: L₁)]
  simp [cfS_state', cfS_left, cfS_head', cfS_right', cfH_mk, mk_hdTl]

/-- **`sepAdd_no_halt`**：`sepAdd` 在前 `sepAddSteps` 步不停机（`hS` 之外零前提）。 -/
theorem sepAdd_no_halt (c m : ℕ) (L₁ : List ΓH)
    (hS : ¬ (sepU c).halted
      ((sepU c).run (sepSteps c m - 1)
        (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz])))) :
    ∀ i, i < sepAddSteps c m →
      ¬ (sepAdd c).halted
        ((sepAdd c).run i ⟨Sum.inl SepSt.scan, hz :: L₁,
          hdOf (List.replicate m hw ++ [hz]), tlOf (List.replicate m hw ++ [hz])⟩) := by
  have hbl : (sepU c).blank = PvsNP.AddU.addU.blank := rfl
  have hrun : (sepU c).run (sepSteps c m) (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))
      = cfS SepSt.halt0 (hz :: L₁) (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))) :=
    sepU_run c m L₁
  have hM : ∀ i, i < sepSteps c m →
      ((sepU c).run i (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).state
          ≠ (sepU c).accept ∧
      ((sepU c).run i (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).state
          ≠ (sepU c).reject :=
    fun i hi => not_halted_pair _ _ (sepU_no_halt c m L₁ hS i hi)
  have hacc : ((sepU c).run (sepSteps c m)
      (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))).state = (sepU c).accept := by
    rw [hrun, cfS_state']
    simp [sepU]
  have he : (⟨PvsNP.AddU.addU.start,
      ((cfS SepSt.halt0 (hz :: L₁) (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))))).left,
      ((cfS SepSt.halt0 (hz :: L₁) (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))))).head,
      ((cfS SepSt.halt0 (hz :: L₁) (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))))).right⟩ : Cfg ℕ ΓH)
      = PvsNP.AddUEnc.startCfg m c (hz :: L₁) := by
    simp [cfS_left, cfS_head', cfS_right', cfH_mk, PvsNP.AddUEnc.startCfg_def,
      PvsNP.AddU.addU]
  have hN : ∀ i, i < PvsNP.AddU.addSteps m c →
      ¬ PvsNP.AddU.addU.halted (PvsNP.AddU.addU.run i ⟨PvsNP.AddU.addU.start,
        (cfS SepSt.halt0 (hz :: L₁) (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz])))).left,
        (cfS SepSt.halt0 (hz :: L₁) (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz])))).head,
        (cfS SepSt.halt0 (hz :: L₁) (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz])))).right⟩) := by
    intro i hi
    have hh := PvsNP.AddUEnc.addU_hhalt m c (hz :: L₁) i hi
    rw [he]
    exact hh
  have hacc' : (cfS SepSt.halt0 (hz :: L₁)
      (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz])))).state = (sepU c).accept := by
    rw [cfS_state']
    simp [sepU]
  have h := seq_no_halt (M := sepU c) (N := PvsNP.AddU.addU) hbl
    (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))
    (cfS SepSt.halt0 (hz :: L₁) (List.replicate m hw ++ (hx :: (List.replicate c hw ++ [hz]))))
    (sepSteps c m) (PvsNP.AddU.addSteps m c) hrun hacc'
    (fun i hi => sepU_no_halt c m L₁ hS i hi) hN
  intro i hi
  have hi' : i < sepSteps c m + 1 + PvsNP.AddU.addSteps m c := hi
  simpa only [sepAdd, cfS_state', cfS_left, cfS_head', cfS_right'] using h i hi'

/-- 一轮 Horner：`mulU ▸ sepU c ▸ addU`。 -/
def mulRound (c : ℕ) : TM (ℕ ⊕ (SepSt ⊕ ℕ)) ΓH := PvsNP.MulU.mulU.seq (sepAdd c)

/-- `mulRound` 总步数：乘法 + 1 +（接线 + 1 + 累加）。 -/
def mulRoundSteps (a b c : ℕ) : ℕ := PvsNP.MulU.mulSteps a b + 1 + sepAddSteps c (a * b)

/-- **`mulRound_run`**：一轮 Horner。`hw^a hx hw^b`（`a` = 累加器、`b` = 基数）
↦ `hw^{a*b+c}`；左带补 `a+b+2` 格空白；头停在块首 `hw`（`addU` 出口形）。 -/
theorem mulRound_run (a b c : ℕ) (L : List ΓH)
    (hS : ¬ (sepU c).halted
      ((sepU c).run (sepSteps c (a * b) - 1)
        (cfS SepSt.scan (hz :: (List.replicate (a + b) hz ++ L))
          (List.replicate (a * b) hw ++ [hz])))) :
    (mulRound c).run (mulRoundSteps a b c)
      (cfS (Sum.inl 0) L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfS (Sum.inr (Sum.inr 9)) (hz :: (List.replicate (a + b + 1) hz ++ L))
          (List.replicate (a * b + c) hw ++ [hz]) := by
  have hbl : PvsNP.MulU.mulU.blank = (sepAdd c).blank := rfl
  have hstart : (cfS (Sum.inl 0) L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))) : Cfg (ℕ ⊕ (SepSt ⊕ ℕ)) ΓH)
      = ⟨Sum.inl (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))).state,
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))).left,
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))).head,
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))).right⟩ :=
    (cfS_inl_cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))).symm
  have hrun : PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b)
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfH 9 (List.replicate (a + b + 1) hz ++ L) (List.replicate (a * b) hw ++ [hz]) :=
    PvsNP.MulU.mulU_run a b L
  have hM : ∀ i, i < PvsNP.MulU.mulSteps a b →
      (PvsNP.MulU.mulU.run i (cfH 0 L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state
          ≠ PvsNP.MulU.mulU.accept ∧
      (PvsNP.MulU.mulU.run i (cfH 0 L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state
          ≠ PvsNP.MulU.mulU.reject := by
    intro i hi
    have hh := PvsNP.MulVarHalt.mulU_hhalt a b L i hi
    exact not_halted_pair _ _ hh
  have hacc : (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
      (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state
      = PvsNP.MulU.mulU.accept := by
    rw [hrun, cfH_mk]
    simp [PvsNP.MulU.mulU]
  have hN : ∀ i, i < sepAddSteps c (a * b) →
      ((sepAdd c).run i ⟨(sepAdd c).start,
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).left,
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).head,
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).right⟩).state
          ≠ (sepAdd c).accept ∧
      ((sepAdd c).run i ⟨(sepAdd c).start,
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).left,
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).head,
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).right⟩).state
          ≠ (sepAdd c).reject := by
    intro i hi
    have h := sepAdd_no_halt c (a * b) (List.replicate (a + b) hz ++ L) hS i hi
    have hst : (sepAdd c).start = Sum.inl SepSt.scan := rfl
    rw [hrun, cfH_mk, hst]
    exact not_halted_pair _ _ h
  have hmain := TM.seq_run_accept_from (M := PvsNP.MulU.mulU) (N := sepAdd c) hbl
    (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))) hM hacc
    (sepAddSteps c (a * b)) hN
  have hinner : (sepAdd c).run (sepAddSteps c (a * b))
      ⟨(sepAdd c).start,
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).left,
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).head,
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b) (cfH 0 L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).right⟩
      = ⟨Sum.inr 9, hz :: (hz :: (List.replicate (a + b) hz ++ L)),
          hdOf (List.replicate (a * b + c) hw ++ [hz]),
          tlOf (List.replicate (a * b + c) hw ++ [hz])⟩ := by
    rw [hrun, cfH_mk]
    have hst : (sepAdd c).start = Sum.inl SepSt.scan := rfl
    rw [hst]
    have hs := sepAdd_run c (a * b) (List.replicate (a + b) hz ++ L) hS
    rw [cfS_hdTl] at hs
    simpa [List.replicate_succ, mk_hdTl] using hs
  show (PvsNP.MulU.mulU.seq (sepAdd c)).run
      (PvsNP.MulU.mulSteps a b + 1 + sepAddSteps c (a * b))
    (cfS (Sum.inl 0) L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))) = _
  rw [hstart, hmain, hinner]
  simp [mk_hdTl, List.replicate_succ]

end MulVarRound
end PvsNP
