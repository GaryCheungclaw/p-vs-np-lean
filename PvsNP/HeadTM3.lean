import PvsNP.TapeTable
import PvsNP.ParseSeg

/-!
# G5d：头部解析机 `headTM3`（读完整 12 段头部）

`headTM3 = headTM`（前三段：`o^(S+1) z o^(n+1) z Z`，`|Z| = n+1`）**加长**：
老机器停机状态 `9` 不再终止，而是继续扫 `k` 段、`m` 段，最后在 `18` 停。

* `9`：扫 `k` 段（`o ↦ hk1`），撞 `z` 右移转 `10`；
* `10`：扫 `m` 段（`o ↦ hk2`），撞 `z` 右移转 `11`；
* `18`：终止（`accept = reject = 18`）。

## 通用件（本轮的主要抽象）

`stepGen` / `stepGen_o` / `stepGen_stop` / **`scanGen`**：
对**任意**机器 `M : TM ℕ ΓH`、任意状态 `q, q'`、任意标记 `μ`、哨兵 `σ`，
只要 `δ q ho = (q, μ, right)`、`∀ g ≠ ho, δ q g = (q', σ, right)`，就有
`M.run (j+1+1) ⟨q, L, ho, o^j ++ z :: t⟩ = cfH q' (σ :: (μ^j ++ μ :: L)) t`。
这就是「读一段一元 + 记成计数块」本身。本文件里它一次证明、三处套用：
`scan1_gen`（状态 0，`S` 段）、`scanK`（状态 9，`k` 段）、`scanM`（状态 10，`m` 段）。

停机布局（左→右）：

```
y^(S+1)  hs  hw^(n+1)  z  hm^(n+1)  hk1^(k+1)  z  hk2^(m+1)  z | R
```

读头停在 `R` 首格（`R` 空时为空白）。解码器 `decHead2` 读回 `(S, n+1, k, m)`。
-/

namespace PvsNP
namespace HeadTM3

/-! ## 1. 字母表：`ΓL` 的前 7 个符号 + 三个标记 -/

abbrev ΓH : Type := Fin 10

abbrev hz : ΓH := 0
abbrev ho : ΓH := 1
abbrev hx : ΓH := 3
abbrev hy : ΓH := 5
/-- 跳过的 `z` 块格子。 -/
abbrev hm : ΓH := 7
/-- 已数过的计数器格子。 -/
abbrev hw : ΓH := 8
/-- 第一段的哨兵（第一段的 `z` 被改写）。 -/
abbrev hs : ΓH := 9
/-- `k` 段的计数器标记（扫 `o` 时写）。 -/
abbrev hk1 : ΓH := 2
/-- `m` 段的计数器标记。 -/
abbrev hk2 : ΓH := 4

theorem hz_ne_ho : hz ≠ ho := by decide
theorem hz_ne_hy : hz ≠ hy := by decide
theorem ho_ne_hy : ho ≠ hy := by decide
theorem hx_ne_ho : hx ≠ ho := by decide
theorem hw_ne_hz : hw ≠ hz := by decide
theorem hz_ne_hw : hz ≠ hw := hw_ne_hz.symm
theorem hw_ne_hm : hw ≠ hm := by decide
theorem hw_ne_hx : hw ≠ hx := by decide
theorem hm_ne_hz : hm ≠ hz := by decide
theorem hz_ne_hm : hz ≠ hm := hm_ne_hz.symm
theorem hm_ne_hx : hm ≠ hx := by decide
theorem hs_ne_hz : hs ≠ hz := by decide
theorem hs_ne_hx : hs ≠ hx := by decide
theorem hs_ne_hw : hs ≠ hw := by decide
theorem hs_ne_hm : hs ≠ hm := by decide
theorem hy_ne_hm : hy ≠ hm := by decide
theorem ho_ne_hm : ho ≠ hm := by decide
theorem hk1_ne_hz : hk1 ≠ hz := by decide
theorem hk2_ne_hz : hk2 ≠ hz := by decide
theorem hk1_ne_hm : hk1 ≠ hm := by decide
theorem hk2_ne_hm : hk2 ≠ hm := by decide

/-! ## 2. 机器 -/

/-- 输入位映射：`true ↦ o`、`false ↦ z`。 -/
def inpB (b : Bool) : ΓH := if b then ho else hz

theorem inpB_ne_hm (b : Bool) : inpB b ≠ hm := by cases b <;> decide

/-- 状态：`0` 读第一段、`1` 读第二段、`2` 查位置、`3` 左行过标记、
`4` 数计数器格、`5` 右行回块、`6` 右行过标记、`7` 收尾右行、`8` 收尾过标记、
`9` 停机。 -/
abbrev hj : ΓH := 6

theorem hj_ne_hz : hj ≠ hz := by decide
theorem hz_ne_hj : hz ≠ hj := hj_ne_hz.symm
theorem hj_ne_ho : hj ≠ ho := by decide
theorem ho_ne_hj : ho ≠ hj := hj_ne_ho.symm
theorem hj_ne_hm : hj ≠ hm := by decide
theorem hj_ne_hk1 : hj ≠ hk1 := by decide
theorem hj_ne_hk2 : hj ≠ hk2 := by decide
theorem hj_ne_hy : hj ≠ hy := by decide
theorem hj_ne_hs : hj ≠ hs := by decide
theorem hj_ne_hw : hj ≠ hw := by decide
theorem hj_ne_hx : hj ≠ hx := by decide

/-- `headTM3`：12 段头部解析机（`headTM3_read5` 的转移原样 + 状态 11..17）。 -/
def headTM3 : TM ℕ ΓH where
  start := 0
  accept := 18
  reject := 18
  blank := hz
  inp := inpB
  δ := fun q g =>
    match q with
    | 0 => if g = ho then (0, hy, Dir.right) else (1, hs, Dir.right)
    | 1 => if g = ho then (1, hx, Dir.right) else (2, g, Dir.right)
    | 2 => (3, g, Dir.left)
    | 3 => if g = hm then (3, g, Dir.left) else (4, g, Dir.left)
    | 4 => if g = hx then (5, hw, Dir.right)
           else if g = hw then (4, g, Dir.left) else (7, g, Dir.stay)
    | 5 => if g = hz then (6, g, Dir.right) else (5, g, Dir.right)
    | 6 => if g = hm then (6, g, Dir.right) else (2, hm, Dir.right)
    | 7 => if g = hz then (8, g, Dir.right) else (7, g, Dir.right)
    | 8 => if g = hm then (8, g, Dir.right) else (9, g, Dir.stay)
    | 9 => if g = ho then (9, hk1, Dir.right) else (10, g, Dir.right)
    | 10 => if g = ho then (10, hk2, Dir.right) else (11, g, Dir.right)
    | 11 => if g = ho then (11, hj, Dir.right) else (12, g, Dir.right)
    | 12 => if g = ho then (12, hj, Dir.right) else (13, g, Dir.right)
    | 13 => if g = ho then (13, hj, Dir.right) else (14, g, Dir.right)
    | 14 => if g = ho then (14, hj, Dir.right) else (15, g, Dir.right)
    | 15 => if g = ho then (15, hj, Dir.right) else (16, g, Dir.right)
    | 16 => if g = ho then (16, hj, Dir.right) else (17, g, Dir.right)
    | 17 => if g = ho then (17, hj, Dir.right) else (18, g, Dir.right)
    | _ => (18, g, Dir.stay)

/-! ## 3. 配置构造器：右带为空时读空白 -/

def cfH (q : ℕ) (L : List ΓH) : List ΓH → Cfg ℕ ΓH
  | [] => ⟨q, L, hz, []⟩
  | a :: r => ⟨q, L, a, r⟩

theorem cfH_nil (q : ℕ) (L : List ΓH) : cfH q L [] = ⟨q, L, hz, []⟩ := rfl

theorem cfH_cons (q : ℕ) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    cfH q L (a :: r) = ⟨q, L, a, r⟩ := rfl

/-! ## 4. 转移表（逐状态） -/

theorem d0_o : headTM3.δ 0 ho = (0, hy, Dir.right) := by simp [headTM3]

theorem d0_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 0 g = (1, hs, Dir.right) := by
  simp [headTM3, h]

theorem d1_o : headTM3.δ 1 ho = (1, hx, Dir.right) := by simp [headTM3]

theorem d1_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 1 g = (2, g, Dir.right) := by
  simp [headTM3, h]

theorem d2 (g : ΓH) : headTM3.δ 2 g = (3, g, Dir.left) := by simp [headTM3]

theorem d3_hm : headTM3.δ 3 hm = (3, hm, Dir.left) := by simp [headTM3]

theorem d3_other (g : ΓH) (h : g ≠ hm) : headTM3.δ 3 g = (4, g, Dir.left) := by
  simp [headTM3, h]

theorem d4_hx : headTM3.δ 4 hx = (5, hw, Dir.right) := by simp [headTM3]

theorem d4_hw : headTM3.δ 4 hw = (4, hw, Dir.left) := by simp [headTM3, hw_ne_hx]

theorem d4_other (g : ΓH) (h1 : g ≠ hx) (h2 : g ≠ hw) :
    headTM3.δ 4 g = (7, g, Dir.stay) := by simp [headTM3, h1, h2]

theorem d5_z : headTM3.δ 5 hz = (6, hz, Dir.right) := by simp [headTM3]

theorem d5_other (g : ΓH) (h : g ≠ hz) : headTM3.δ 5 g = (5, g, Dir.right) := by
  simp [headTM3, h]

theorem d6_hm : headTM3.δ 6 hm = (6, hm, Dir.right) := by simp [headTM3]

theorem d6_other (g : ΓH) (h : g ≠ hm) : headTM3.δ 6 g = (2, hm, Dir.right) := by
  simp [headTM3, h]

theorem d7_z : headTM3.δ 7 hz = (8, hz, Dir.right) := by simp [headTM3]

theorem d7_other (g : ΓH) (h : g ≠ hz) : headTM3.δ 7 g = (7, g, Dir.right) := by
  simp [headTM3, h]

theorem d8_hm : headTM3.δ 8 hm = (8, hm, Dir.right) := by simp [headTM3]

theorem d8_other (g : ΓH) (h : g ≠ hm) : headTM3.δ 8 g = (9, g, Dir.stay) := by
  simp [headTM3, h]

/-! ## 5. 单步引理 -/

theorem step_run (st : ℕ) (hst : st ≠ 18) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (q' : ℕ) (a' : ΓH) (dd : Dir) (h : headTM3.δ st a = (q', a', dd)) :
    headTM3.run 1 ⟨st, l, a, r⟩ = headTM3.move q' l a' r dd := by
  have hh : ¬ headTM3.halted ⟨st, l, a, r⟩ := by
    show ¬(st = 18 ∨ st = 18)
    simp [hst]
  have hstep : headTM3.step ⟨st, l, a, r⟩ = headTM3.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show headTM3.run 1 ⟨st, l, a, r⟩ = headTM3.step ⟨st, l, a, r⟩ from rfl, hstep]

theorem st_chk (c : ΓH) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    headTM3.run 1 ⟨2, c :: L, a, t⟩ = ⟨3, L, c, a :: t⟩ := by
  rw [step_run 2 (by decide) (c :: L) a t 3 a Dir.left (d2 a)]
  simp [TM.move]

theorem st_lk_hm (c : ΓH) (L : List ΓH) (t : List ΓH) :
    headTM3.run 1 ⟨3, c :: L, hm, t⟩ = ⟨3, L, c, hm :: t⟩ := by
  rw [step_run 3 (by decide) (c :: L) hm t 3 hm Dir.left d3_hm]
  simp [TM.move]

theorem st_lk_other (c : ΓH) (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM3.run 1 ⟨3, c :: L, a, t⟩ = ⟨4, L, c, a :: t⟩ := by
  rw [step_run 3 (by decide) (c :: L) a t 4 a Dir.left (d3_other a h)]
  simp [TM.move]

theorem st_eat_x (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM3.run 1 ⟨4, L, hx, b :: t⟩ = ⟨5, hw :: L, b, t⟩ := by
  rw [step_run 4 (by decide) L hx (b :: t) 5 hw Dir.right d4_hx]
  simp [TM.move]

theorem st_eat_hw (c : ΓH) (L : List ΓH) (t : List ΓH) :
    headTM3.run 1 ⟨4, c :: L, hw, t⟩ = ⟨4, L, c, hw :: t⟩ := by
  rw [step_run 4 (by decide) (c :: L) hw t 4 hw Dir.left d4_hw]
  simp [TM.move]

theorem st_eat_stop (L : List ΓH) (a : ΓH) (t : List ΓH) (h1 : a ≠ hx) (h2 : a ≠ hw) :
    headTM3.run 1 ⟨4, L, a, t⟩ = ⟨7, L, a, t⟩ := by
  rw [step_run 4 (by decide) L a t 7 a Dir.stay (d4_other a h1 h2)]
  simp [TM.move]

theorem st_bk_hw (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM3.run 1 ⟨5, L, hw, b :: t⟩ = ⟨5, hw :: L, b, t⟩ := by
  rw [step_run 5 (by decide) L hw (b :: t) 5 hw Dir.right (d5_other hw hw_ne_hz)]
  simp [TM.move]

theorem st_bk_z (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM3.run 1 ⟨5, L, hz, b :: t⟩ = ⟨6, hz :: L, b, t⟩ := by
  rw [step_run 5 (by decide) L hz (b :: t) 6 hz Dir.right d5_z]
  simp [TM.move]

theorem st_bk2_hm (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM3.run 1 ⟨6, L, hm, b :: t⟩ = ⟨6, hm :: L, b, t⟩ := by
  rw [step_run 6 (by decide) L hm (b :: t) 6 hm Dir.right d6_hm]
  simp [TM.move]

theorem st_bk2_mark (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM3.run 1 ⟨6, L, a, t⟩ = cfH 2 (hm :: L) t := by
  rw [step_run 6 (by decide) L a t 2 hm Dir.right (d6_other a h)]
  cases t with
  | nil => simp [TM.move, cfH, headTM3]
  | cons b t' => simp [TM.move, cfH]

theorem st_ret_pass (L : List ΓH) (a : ΓH) (b : ΓH) (t : List ΓH) (h : a ≠ hz) :
    headTM3.run 1 ⟨7, L, a, b :: t⟩ = ⟨7, a :: L, b, t⟩ := by
  rw [step_run 7 (by decide) L a (b :: t) 7 a Dir.right (d7_other a h)]
  simp [TM.move]

theorem st_ret_z (L : List ΓH) (t : List ΓH) :
    headTM3.run 1 ⟨7, L, hz, t⟩ = cfH 8 (hz :: L) t := by
  rw [step_run 7 (by decide) L hz t 8 hz Dir.right d7_z]
  cases t with
  | nil => simp [TM.move, cfH, headTM3]
  | cons b t' => simp [TM.move, cfH]

theorem st_re2_hm (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM3.run 1 ⟨8, L, hm, b :: t⟩ = ⟨8, hm :: L, b, t⟩ := by
  rw [step_run 8 (by decide) L hm (b :: t) 8 hm Dir.right d8_hm]
  simp [TM.move]

theorem st_re2_stop (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM3.run 1 ⟨8, L, a, t⟩ = cfH 9 L (a :: t) := by
  rw [step_run 8 (by decide) L a t 9 a Dir.stay (d8_other a h)]
  simp [TM.move, cfH]

/-! ## 6. 计数格运算（已证） -/

theorem rep_cons_append (m : ℕ) (a : ΓH) (t : List ΓH) :
    List.replicate m a ++ a :: t = List.replicate (m + 1) a ++ t := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show a :: (List.replicate k a ++ a :: t) = a :: (List.replicate (k + 1) a ++ t)
    rw [ih]

theorem rep_succ_append (m : ℕ) (a : ΓH) (t : List ΓH) :
    List.replicate (m + 1) a ++ t = a :: (List.replicate m a ++ t) := by
  rw [List.replicate_succ]; rfl

theorem rep_one (a : ΓH) (L : List ΓH) : List.replicate 1 a ++ L = a :: L := rfl

theorem rep_zero (a : ΓH) (L : List ΓH) : List.replicate 0 a ++ L = L := rfl

/-- **下标记账的核心引理**：把 `replicate` 的拼接化成 `Nat.add`（对第一参数归纳）。 -/
theorem rep_add (m n : ℕ) (a : ΓH) (L : List ΓH) :
    List.replicate m a ++ List.replicate n a ++ L = List.replicate (m + n) a ++ L := by
  induction m with
  | zero => rw [Nat.zero_add, List.replicate_zero, List.nil_append]
  | succ k ih =>
    rw [Nat.succ_add]
    show a :: (List.replicate k a ++ List.replicate n a ++ L)
      = a :: (List.replicate (k + n) a ++ L)
    rw [ih]

/-! ## 6b. 行走引理：整块 `replicate` 的批量推进 -/

/-- 状态 3 左行跳过 `hm` 标记块（`j` 个在左侧 + 头上一个）。 -/
theorem walk_lk (j : ℕ) (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM3.run (j + 1) ⟨3, List.replicate j hm ++ b :: L, hm, t⟩
      = ⟨3, L, b, List.replicate j hm ++ hm :: t⟩ := by
  induction j generalizing L t with
  | zero => exact st_lk_hm b L t
  | succ k ih =>
    have hstep : headTM3.run 1 ⟨3, List.replicate (k + 1) hm ++ b :: L, hm, t⟩
        = ⟨3, List.replicate k hm ++ b :: L, hm, hm :: t⟩ :=
      st_lk_hm hm (List.replicate k hm ++ b :: L) t
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih L (hm :: t),
      rep_cons_append k hm (hm :: t)]

/-- 状态 4 左行数计数器格：走过 `j` 个 `hw`，停在 `b`（≠ `hw`）上。 -/
theorem walk_eat (j : ℕ) (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM3.run (j + 1) ⟨4, List.replicate j hw ++ b :: L, hw, t⟩
      = ⟨4, L, b, List.replicate j hw ++ hw :: t⟩ := by
  induction j generalizing L t with
  | zero => exact st_eat_hw b L t
  | succ k ih =>
    have hstep : headTM3.run 1 ⟨4, List.replicate (k + 1) hw ++ b :: L, hw, t⟩
        = ⟨4, List.replicate k hw ++ b :: L, hw, hw :: t⟩ :=
      st_eat_hw hw (List.replicate k hw ++ b :: L) t
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih L (hw :: t),
      rep_cons_append k hw (hw :: t)]

/-- 状态 5 右行回块：走过 `j` 个 `hw`，停在 `hz` 上。 -/
theorem walk_bk (j : ℕ) (L t : List ΓH) :
    headTM3.run (j + 1) ⟨5, L, hw, List.replicate j hw ++ hz :: t⟩
      = ⟨5, List.replicate j hw ++ hw :: L, hz, t⟩ := by
  induction j generalizing L with
  | zero => exact st_bk_hw L hz t
  | succ k ih =>
    have hstep : headTM3.run 1 ⟨5, L, hw, List.replicate (k + 1) hw ++ hz :: t⟩
        = ⟨5, hw :: L, hw, List.replicate k hw ++ hz :: t⟩ :=
      st_bk_hw L hw (List.replicate k hw ++ hz :: t)
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih (hw :: L),
      rep_cons_append k hw (hw :: L)]

/-- 状态 6 右行过标记：走过 `j` 个 `hm`，停在 `a` 上。 -/
theorem walk_bk2 (j : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    headTM3.run (j + 1) ⟨6, L, hm, List.replicate j hm ++ a :: t⟩
      = ⟨6, List.replicate j hm ++ hm :: L, a, t⟩ := by
  induction j generalizing L with
  | zero => exact st_bk2_hm L a t
  | succ k ih =>
    have hstep : headTM3.run 1 ⟨6, L, hm, List.replicate (k + 1) hm ++ a :: t⟩
        = ⟨6, hm :: L, hm, List.replicate k hm ++ a :: t⟩ :=
      st_bk2_hm L hm (List.replicate k hm ++ a :: t)
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih (hm :: L),
      rep_cons_append k hm (hm :: L)]

/-- 状态 7 收尾右行：走过 `j` 个 `hw`，停在 `hz` 上。 -/
theorem walk_ret (j : ℕ) (L t : List ΓH) :
    headTM3.run (j + 1) ⟨7, L, hw, List.replicate j hw ++ hz :: t⟩
      = ⟨7, List.replicate j hw ++ hw :: L, hz, t⟩ := by
  induction j generalizing L with
  | zero => exact st_ret_pass L hw hz t hw_ne_hz
  | succ k ih =>
    have hstep : headTM3.run 1 ⟨7, L, hw, List.replicate (k + 1) hw ++ hz :: t⟩
        = ⟨7, hw :: L, hw, List.replicate k hw ++ hz :: t⟩ :=
      st_ret_pass L hw hw (List.replicate k hw ++ hz :: t) hw_ne_hz
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih (hw :: L),
      rep_cons_append k hw (hw :: L)]

/-- 状态 8 收尾过标记：走过 `j` 个 `hm`，停在 `a` 上。 -/
theorem walk_re2 (j : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    headTM3.run (j + 1) ⟨8, L, hm, List.replicate j hm ++ a :: t⟩
      = ⟨8, List.replicate j hm ++ hm :: L, a, t⟩ := by
  induction j generalizing L with
  | zero => exact st_re2_hm L a t
  | succ k ih =>
    have hstep : headTM3.run 1 ⟨8, L, hm, List.replicate (k + 1) hm ++ a :: t⟩
        = ⟨8, hm :: L, hm, List.replicate k hm ++ a :: t⟩ :=
      st_re2_hm L hm (List.replicate k hm ++ a :: t)
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih (hm :: L),
      rep_cons_append k hm (hm :: L)]

/-- **收尾第一段**：状态 7 从 `hw` 起右行 `j+1` 步撞 `hz`，再一步转状态 8。 -/
theorem ret_run (j : ℕ) (L t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨7, L, hw, List.replicate j hw ++ hz :: t⟩
      = cfH 8 (hz :: (List.replicate j hw ++ hw :: L)) t := by
  rw [TM.run_add (M := headTM3) (j + 1) 1, walk_ret j L t]
  exact st_ret_z (List.replicate j hw ++ hw :: L) t

/-- **收尾第二段**：状态 8 走过 `j+1` 个 `hm` 后停在 `a`（≠ `hm`）并转状态 9。 -/
theorem re2_run (j : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM3.run (j + 1 + 1) ⟨8, L, hm, List.replicate j hm ++ a :: t⟩
      = cfH 9 (List.replicate j hm ++ hm :: L) (a :: t) := by
  rw [TM.run_add (M := headTM3) (j + 1) 1, walk_re2 j L a t]
  exact st_re2_stop (List.replicate j hm ++ hm :: L) a t h

/-! ## 7. 扫描引理（状态 0 / 1） -/

theorem st_s0_o (L : List ΓH) (b : ΓH) (r : List ΓH) :
    headTM3.run 1 ⟨0, L, ho, b :: r⟩ = ⟨0, hy :: L, b, r⟩ := by
  rw [step_run 0 (by decide) L ho (b :: r) 0 hy Dir.right d0_o]
  simp [TM.move]

theorem st_s0_z (L : List ΓH) (g : ΓH) (r : List ΓH) (h : g ≠ ho) :
    headTM3.run 1 ⟨0, L, g, r⟩ = cfH 1 (hs :: L) r := by
  rw [step_run 0 (by decide) L g r 1 hs Dir.right (d0_other g h)]
  cases r with
  | nil => simp [TM.move, cfH, headTM3]
  | cons b r' => simp [TM.move, cfH]

theorem st_s1_o (L : List ΓH) (b : ΓH) (r : List ΓH) :
    headTM3.run 1 ⟨1, L, ho, b :: r⟩ = ⟨1, hx :: L, b, r⟩ := by
  rw [step_run 1 (by decide) L ho (b :: r) 1 hx Dir.right d1_o]
  simp [TM.move]

theorem st_s1_z (L : List ΓH) (g : ΓH) (r : List ΓH) (h : g ≠ ho) :
    headTM3.run 1 ⟨1, L, g, r⟩ = cfH 2 (g :: L) r := by
  rw [step_run 1 (by decide) L g r 2 g Dir.right (d1_other g h)]
  cases r with
  | nil => simp [TM.move, cfH, headTM3]
  | cons b r' => simp [TM.move, cfH]

/-- 状态 0 扫第一段：`j` 个 `o` 在头后，涂成 `y`，撞 `hz` 转状态 1（写 `hs`）。 -/
theorem scan1 (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨0, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 1 (hs :: (List.replicate j hy ++ hy :: L)) t := by
  induction j generalizing L with
  | zero =>
    show headTM3.run (1 + 1) ⟨0, L, ho, hz :: t⟩ = cfH 1 (hs :: hy :: L) t
    rw [TM.run_add (M := headTM3) 1 1, st_s0_o L hz t]
    exact st_s0_z (hy :: L) hz t hz_ne_ho
  | succ k ih =>
    have hstep : headTM3.run 1 ⟨0, L, ho, List.replicate (k + 1) ho ++ hz :: t⟩
        = ⟨0, hy :: L, ho, List.replicate k ho ++ hz :: t⟩ :=
      st_s0_o L ho (List.replicate k ho ++ hz :: t)
    rw [show k + 1 + 1 + 1 = 1 + (k + 1 + 1) from by omega, TM.run_add, hstep, ih (hy :: L),
      rep_cons_append k hy (hy :: L)]

/-- 状态 1 扫第二段：`j` 个 `o` 在头后，涂成 `x`，撞 `g`（≠`o`）转状态 2。 -/
theorem scan2 (j : ℕ) (L : List ΓH) (g : ΓH) (t : List ΓH) (h : g ≠ ho) :
    headTM3.run (j + 1 + 1) ⟨1, L, ho, List.replicate j ho ++ g :: t⟩
      = cfH 2 (g :: (List.replicate j hx ++ hx :: L)) t := by
  induction j generalizing L with
  | zero =>
    show headTM3.run (1 + 1) ⟨1, L, ho, g :: t⟩ = cfH 2 (g :: hx :: L) t
    rw [TM.run_add (M := headTM3) 1 1, st_s1_o L g t]
    exact st_s1_z (hx :: L) g t h
  | succ k ih =>
    have hstep : headTM3.run 1 ⟨1, L, ho, List.replicate (k + 1) ho ++ g :: t⟩
        = ⟨1, hx :: L, ho, List.replicate k ho ++ g :: t⟩ :=
      st_s1_o L ho (List.replicate k ho ++ g :: t)
    rw [show k + 1 + 1 + 1 = 1 + (k + 1 + 1) from by omega, TM.run_add, hstep, ih (hx :: L),
      rep_cons_append k hx (hx :: L)]

/-- **第一二段扫描合成**：`o^(S+1) z o^(n+1) z ...` 扫成 `hs` 哨兵 + `x^(n+1)` 计数格。 -/
theorem phase1 (S n : ℕ) (L0 : List ΓH) (t : List ΓH) :
    headTM3.run ((S + 1 + 1) + (n + 1 + 1))
      ⟨0, L0, ho, List.replicate S ho ++ hz :: ho :: (List.replicate n ho ++ hz :: t)⟩
      = cfH 2 (hz :: (List.replicate n hx ++ hx :: (hs :: (List.replicate S hy ++ hy :: L0)))) t := by
  rw [TM.run_add (M := headTM3) (S + 1 + 1) (n + 1 + 1)]
  rw [scan1 S L0 (ho :: (List.replicate n ho ++ hz :: t))]
  rw [cfH_cons]
  exact scan2 n (hs :: (List.replicate S hy ++ hy :: L0)) hz t hz_ne_ho

/-! ## 8. 循环主体（状态 4/5/6 → 2） -/

/-- `rep` 的一个移位形态：`a^j ++ a :: X = a :: (a^j ++ X)`。 -/
theorem rep_shift (j : ℕ) (a : ΓH) (X : List ΓH) :
    List.replicate j a ++ a :: X = a :: (List.replicate j a ++ X) := by
  rw [rep_cons_append j a X, rep_succ_append j a X]

/-- **吃一格计数格**：状态 4 从计数器块最右格 `hw` 左行 `j` 格到 `hx`，涂成 `hw` 转状态 5。 -/
theorem eat_run (j : ℕ) (L : List ΓH) (R0 : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨4, List.replicate j hw ++ hx :: L, hw, R0⟩
      = ⟨5, hw :: L, hw, List.replicate j hw ++ R0⟩ := by
  rw [TM.run_add (M := headTM3) (j + 1) 1, walk_eat j L hx R0, rep_cons_append j hw R0,
    rep_succ_append j hw R0]
  exact st_eat_x L hw (List.replicate j hw ++ R0)

/-- **回程过计数器块**：状态 5 右行 `j` 格 `hw` 撞 `z2`，右移转状态 6。 -/
theorem bk_run (j : ℕ) (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1)
      ⟨5, hw :: L, hw, List.replicate j hw ++ hz :: b :: t⟩
      = ⟨6, hz :: (List.replicate (j + 1) hw ++ hw :: L), b, t⟩ := by
  rw [TM.run_add (M := headTM3) (j + 1) 1, walk_bk j (hw :: L) (b :: t),
    rep_cons_append j hw (hw :: L)]
  exact st_bk_z (List.replicate (j + 1) hw ++ hw :: L) b t

/-- **标记一格**：状态 6 右行 `j` 格 `hm` 停在 `a`（≠`hm`），写 `hm` 回状态 2。 -/
theorem mark_run (j : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM3.run (j + 1 + 1) ⟨6, L, hm, List.replicate j hm ++ a :: t⟩
      = cfH 2 (hm :: (List.replicate j hm ++ hm :: L)) t := by
  rw [TM.run_add (M := headTM3) (j + 1) 1, walk_bk2 j L a t]
  exact st_bk2_mark (List.replicate j hm ++ hm :: L) a t h

/-- **一整圈**：状态 2 起，吃一格计数格 + 标记一格 `z` 块，回状态 2（`4k+5` 步）。 -/
theorem loop_iter (k : ℕ) (X' : List ΓH) (B : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM3.run (4 * k + 5)
      (cfH 2 (List.replicate k hm ++ (hz :: (List.replicate k hw ++ (hx :: (X' ++ (hs :: B)))))) (a :: t))
      = cfH 2 (List.replicate (k + 1) hm ++ (hz :: (List.replicate (k + 1) hw ++ (X' ++ (hs :: B))))) t := by
  cases k with
  | zero =>
    show headTM3.run (4 * 0 + 5) (cfH 2 (hz :: (hx :: (X' ++ (hs :: B)))) (a :: t))
      = cfH 2 (hm :: (hz :: (hw :: (X' ++ (hs :: B))))) t
    have h1 : headTM3.run 1 (cfH 2 (hz :: (hx :: (X' ++ (hs :: B)))) (a :: t))
        = ⟨3, hx :: (X' ++ (hs :: B)), hz, a :: t⟩ := by
      rw [cfH_cons]; exact st_chk hz (hx :: (X' ++ (hs :: B))) a t
    have h2 : headTM3.run 1 ⟨3, hx :: (X' ++ (hs :: B)), hz, a :: t⟩
        = ⟨4, X' ++ (hs :: B), hx, hz :: a :: t⟩ :=
      st_lk_other hx (X' ++ (hs :: B)) hz (a :: t) hz_ne_hm
    have h3 : headTM3.run 1 ⟨4, X' ++ (hs :: B), hx, hz :: a :: t⟩
        = ⟨5, hw :: (X' ++ (hs :: B)), hz, a :: t⟩ :=
      st_eat_x (X' ++ (hs :: B)) hz (a :: t)
    have h4 : headTM3.run 1 ⟨5, hw :: (X' ++ (hs :: B)), hz, a :: t⟩
        = ⟨6, hz :: (hw :: (X' ++ (hs :: B))), a, t⟩ :=
      st_bk_z (hw :: (X' ++ (hs :: B))) a t
    have h5 : headTM3.run 1 ⟨6, hz :: (hw :: (X' ++ (hs :: B))), a, t⟩
        = cfH 2 (hm :: (hz :: (hw :: (X' ++ (hs :: B))))) t :=
      st_bk2_mark (hz :: (hw :: (X' ++ (hs :: B)))) a t h
    rw [show (4:ℕ) * 0 + 5 = 1 + (1 + (1 + (1 + 1))) from by omega,
      TM.run_add (M := headTM3) 1 (1 + (1 + (1 + 1))), h1,
      TM.run_add (M := headTM3) 1 (1 + (1 + 1)), h2,
      TM.run_add (M := headTM3) 1 (1 + 1), h3,
      TM.run_add (M := headTM3) 1 1, h4, h5]
  | succ k' =>
    show headTM3.run (4 * (k' + 1) + 5)
        (cfH 2 (List.replicate (k' + 1) hm ++ (hz :: (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B)))))) (a :: t))
      = cfH 2 (List.replicate ((k' + 1) + 1) hm ++ (hz :: (List.replicate ((k' + 1) + 1) hw ++ (X' ++ (hs :: B))))) t
    have h1 : headTM3.run 1
        (cfH 2 (List.replicate (k' + 1) hm ++ (hz :: (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B)))))) (a :: t))
        = ⟨3, List.replicate k' hm ++ (hz :: (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B))))), hm, a :: t⟩ := by
      rw [cfH_cons]; exact st_chk hm _ a t
    have h2 : headTM3.run (k' + 1)
        ⟨3, List.replicate k' hm ++ (hz :: (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B))))), hm, a :: t⟩
        = ⟨3, List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B))), hz,
            List.replicate (k' + 1) hm ++ a :: t⟩ := by
      rw [walk_lk k' (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B)))) hz (a :: t),
        rep_cons_append k' hm (a :: t)]
    have h3 : headTM3.run 1
        ⟨3, List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B))), hz, List.replicate (k' + 1) hm ++ a :: t⟩
        = ⟨4, List.replicate k' hw ++ (hx :: (X' ++ (hs :: B))), hw,
            hz :: (List.replicate (k' + 1) hm ++ a :: t)⟩ :=
      st_lk_other hw (List.replicate k' hw ++ (hx :: (X' ++ (hs :: B)))) hz _ hz_ne_hm
    have h4 : headTM3.run ((k' + 1) + 1)
        ⟨4, List.replicate k' hw ++ (hx :: (X' ++ (hs :: B))), hw,
          hz :: (List.replicate (k' + 1) hm ++ a :: t)⟩
        = ⟨5, hw :: (X' ++ (hs :: B)), hw,
            List.replicate k' hw ++ (hz :: (List.replicate (k' + 1) hm ++ a :: t))⟩ :=
      eat_run k' (X' ++ (hs :: B)) (hz :: (List.replicate (k' + 1) hm ++ a :: t))
    have h5 : headTM3.run ((k' + 1) + 1)
        ⟨5, hw :: (X' ++ (hs :: B)), hw,
          List.replicate k' hw ++ (hz :: (List.replicate (k' + 1) hm ++ a :: t))⟩
        = ⟨6, hz :: (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B)))), hm,
            List.replicate k' hm ++ a :: t⟩ := by
      rw [rep_succ_append k' hm (a :: t)]
      exact bk_run k' (X' ++ (hs :: B)) hm (List.replicate k' hm ++ a :: t)
    have h6 : headTM3.run ((k' + 1) + 1)
        ⟨6, hz :: (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B)))), hm,
          List.replicate k' hm ++ a :: t⟩
        = cfH 2 (hm :: (List.replicate k' hm ++ (hm :: hz ::
            (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B))))))) t :=
      mark_run k' (hz :: (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B))))) a t h
    rw [show (4:ℕ) * (k' + 1) + 5
          = 1 + ((k' + 1) + (1 + (((k' + 1) + 1) + (((k' + 1) + 1) + ((k' + 1) + 1))))) from by omega,
      TM.run_add (M := headTM3) 1 ((k' + 1) + (1 + (((k' + 1) + 1) + (((k' + 1) + 1) + ((k' + 1) + 1))))), h1,
      TM.run_add (M := headTM3) (k' + 1) (1 + (((k' + 1) + 1) + (((k' + 1) + 1) + ((k' + 1) + 1)))), h2,
      TM.run_add (M := headTM3) 1 (((k' + 1) + 1) + (((k' + 1) + 1) + ((k' + 1) + 1))), h3,
      TM.run_add (M := headTM3) ((k' + 1) + 1) (((k' + 1) + 1) + ((k' + 1) + 1)), h4,
      TM.run_add (M := headTM3) ((k' + 1) + 1) ((k' + 1) + 1), h5, h6,
      rep_cons_append k' hm (hz :: (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B))))),
      rep_cons_append (k' + 1) hw (X' ++ (hs :: B)),
      ← rep_succ_append (k' + 1) hm (hz :: (List.replicate ((k' + 1) + 1) hw ++ (X' ++ (hs :: B))))]

/-- `cfH` 形态的循环一圈（右带可为空）。 -/
theorem loop_iter_cf (k : ℕ) (X' : List ΓH) (B : List ΓH) (R0 : List ΓH)
    (h : ∀ b ∈ R0, b ≠ hm) :
    headTM3.run (4 * k + 5)
      (cfH 2 (List.replicate k hm ++ (hz :: (List.replicate k hw ++ (hx :: (X' ++ (hs :: B)))))) R0)
      = cfH 2 (List.replicate (k + 1) hm ++ (hz :: (List.replicate (k + 1) hw ++ (X' ++ (hs :: B))))) (R0.drop 1) := by
  cases R0 with
  | nil => exact loop_iter k X' B hz [] hz_ne_hm
  | cons a t => exact loop_iter k X' B a t (h a (by simp))

/-! ## 9. 收尾两态（状态 2 → 9） -/

/-- **收尾·零格**：计数器块已空（`z` 块为空），6 步停机。 -/
theorem final_zero (B : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM3.run 6 (cfH 2 (hz :: (hs :: B)) (a :: t)) = cfH 9 (hz :: (hs :: B)) (a :: t) := by
  have h1 : headTM3.run 1 (cfH 2 (hz :: (hs :: B)) (a :: t)) = ⟨3, hs :: B, hz, a :: t⟩ := by
    rw [cfH_cons]; exact st_chk hz (hs :: B) a t
  have h2 : headTM3.run 1 ⟨3, hs :: B, hz, a :: t⟩ = ⟨4, B, hs, hz :: a :: t⟩ :=
    st_lk_other hs B hz (a :: t) hz_ne_hm
  have h3 : headTM3.run 1 ⟨4, B, hs, hz :: a :: t⟩ = ⟨7, B, hs, hz :: a :: t⟩ :=
    st_eat_stop B hs (hz :: a :: t) hs_ne_hx hs_ne_hw
  have h4 : headTM3.run 1 ⟨7, B, hs, hz :: a :: t⟩ = ⟨7, hs :: B, hz, a :: t⟩ :=
    st_ret_pass B hs hz (a :: t) hs_ne_hz
  have h5 : headTM3.run 1 ⟨7, hs :: B, hz, a :: t⟩ = cfH 8 (hz :: (hs :: B)) (a :: t) :=
    st_ret_z (hs :: B) (a :: t)
  have h6 : headTM3.run 1 (cfH 8 (hz :: (hs :: B)) (a :: t))
      = cfH 9 (hz :: (hs :: B)) (a :: t) := by
    rw [cfH_cons]; exact st_re2_stop (hz :: (hs :: B)) a t h
  rw [show (6:ℕ) = 1 + (1 + (1 + (1 + (1 + 1)))) from by omega,
    TM.run_add (M := headTM3) 1 (1 + (1 + (1 + (1 + 1)))), h1,
    TM.run_add (M := headTM3) 1 (1 + (1 + (1 + 1))), h2,
    TM.run_add (M := headTM3) 1 (1 + (1 + 1)), h3,
    TM.run_add (M := headTM3) 1 (1 + 1), h4,
    TM.run_add (M := headTM3) 1 1, h5, h6]

/-- **收尾·非零**：`z` 块有 `j+1` 格，`4(j+1)+6` 步停机、读头停在 `rest` 首符号。 -/
theorem final_succ (j : ℕ) (B : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM3.run (4 * (j + 1) + 6)
      (cfH 2 (List.replicate (j + 1) hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B)))) (a :: t))
      = cfH 9 (List.replicate (j + 1) hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B)))) (a :: t) := by
  have h1 : headTM3.run 1
      (cfH 2 (List.replicate (j + 1) hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B)))) (a :: t))
      = ⟨3, List.replicate j hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B))), hm, a :: t⟩ := by
    rw [cfH_cons]; exact st_chk hm _ a t
  have h2 : headTM3.run (j + 1)
      ⟨3, List.replicate j hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B))), hm, a :: t⟩
      = ⟨3, List.replicate (j + 1) hw ++ (hs :: B), hz, List.replicate (j + 1) hm ++ a :: t⟩ := by
    rw [walk_lk j (List.replicate (j + 1) hw ++ (hs :: B)) hz (a :: t), rep_cons_append j hm (a :: t)]
  have h3 : headTM3.run 1
      ⟨3, List.replicate (j + 1) hw ++ (hs :: B), hz, List.replicate (j + 1) hm ++ a :: t⟩
      = ⟨4, List.replicate j hw ++ (hs :: B), hw, hz :: (List.replicate (j + 1) hm ++ a :: t)⟩ :=
    st_lk_other hw (List.replicate j hw ++ (hs :: B)) hz _ hz_ne_hm
  have h4 : headTM3.run (j + 1)
      ⟨4, List.replicate j hw ++ (hs :: B), hw, hz :: (List.replicate (j + 1) hm ++ a :: t)⟩
      = ⟨4, B, hs, List.replicate j hw ++ hw :: (hz :: (List.replicate (j + 1) hm ++ a :: t))⟩ :=
    walk_eat j B hs (hz :: (List.replicate (j + 1) hm ++ a :: t))
  have h5 : headTM3.run 1
      ⟨4, B, hs, List.replicate j hw ++ hw :: (hz :: (List.replicate (j + 1) hm ++ a :: t))⟩
      = ⟨7, B, hs, List.replicate j hw ++ hw :: (hz :: (List.replicate (j + 1) hm ++ a :: t))⟩ :=
    st_eat_stop B hs _ hs_ne_hx hs_ne_hw
  have h6 : headTM3.run 1
      ⟨7, B, hs, List.replicate j hw ++ hw :: (hz :: (List.replicate (j + 1) hm ++ a :: t))⟩
      = ⟨7, hs :: B, hw, List.replicate j hw ++ hz :: (List.replicate (j + 1) hm ++ a :: t)⟩ := by
    rw [rep_shift j hw (hz :: (List.replicate (j + 1) hm ++ a :: t))]
    exact st_ret_pass B hs hw (List.replicate j hw ++ hz :: (List.replicate (j + 1) hm ++ a :: t)) hs_ne_hz
  have h7 : headTM3.run ((j + 1) + 1)
      ⟨7, hs :: B, hw, List.replicate j hw ++ hz :: (List.replicate (j + 1) hm ++ a :: t)⟩
      = cfH 8 (hz :: (List.replicate j hw ++ hw :: (hs :: B))) (List.replicate (j + 1) hm ++ a :: t) :=
    ret_run j (hs :: B) (List.replicate (j + 1) hm ++ a :: t)
  have h8 : headTM3.run ((j + 1) + 1)
      (cfH 8 (hz :: (List.replicate j hw ++ hw :: (hs :: B))) (List.replicate (j + 1) hm ++ a :: t))
      = cfH 9 (List.replicate j hm ++ hm :: (hz :: (List.replicate j hw ++ hw :: (hs :: B)))) (a :: t) := by
    rw [rep_succ_append j hm (a :: t), cfH_cons]
    exact re2_run j _ a t h
  rw [show (4:ℕ) * (j + 1) + 6
        = 1 + ((j + 1) + (1 + ((j + 1) + (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1))))))) from by omega,
    TM.run_add (M := headTM3) 1 ((j + 1) + (1 + ((j + 1) + (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1))))))), h1,
    TM.run_add (M := headTM3) (j + 1) (1 + ((j + 1) + (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1)))))), h2,
    TM.run_add (M := headTM3) 1 ((j + 1) + (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1))))), h3,
    TM.run_add (M := headTM3) (j + 1) (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1)))), h4,
    TM.run_add (M := headTM3) 1 (1 + (((j + 1) + 1) + ((j + 1) + 1))), h5,
    TM.run_add (M := headTM3) 1 (((j + 1) + 1) + ((j + 1) + 1)), h6,
    TM.run_add (M := headTM3) ((j + 1) + 1) ((j + 1) + 1), h7, h8,
    rep_cons_append j hm (hz :: (List.replicate j hw ++ hw :: (hs :: B))),
    rep_cons_append j hw (hs :: B)]

/-- `cfH` 形态的收尾（右带可为空）。 -/
theorem final_all (k : ℕ) (B : List ΓH) (R0 : List ΓH) (h : ∀ b ∈ R0, b ≠ hm) :
    headTM3.run (4 * k + 6)
      (cfH 2 (List.replicate k hm ++ (hz :: (List.replicate k hw ++ (hs :: B)))) R0)
      = cfH 9 (List.replicate k hm ++ (hz :: (List.replicate k hw ++ (hs :: B)))) R0 := by
  cases R0 with
  | nil =>
    cases k with
    | zero => exact final_zero B hz [] hz_ne_hm
    | succ j => exact final_succ j B hz [] hz_ne_hm
  | cons a t =>
    cases k with
    | zero => exact final_zero B a t (h a (by simp))
    | succ j => exact final_succ j B a t (h a (by simp))

/-! ## 10. 主循环（对剩余 `z` 块长度归纳） -/

/-- 往下取一块的成员仍不是 `hm`。 -/
theorem mem_drop {l : List ΓH} {n : ℕ} {b : ΓH} (hb : b ∈ l.drop n) : b ∈ l := by
  induction l generalizing n with
  | nil => simp at hb
  | cons a t ih =>
    cases n with
    | zero => exact hb
    | succ n => exact List.mem_cons_of_mem a (ih (by simpa using hb))

/-- **主循环**：已做 `k` 圈、还剩 `p` 个计数器格时，整段 `2p² + 7p + 4kp + 4k + 6` 步停机。 -/
theorem loop_main_aux (p : ℕ) :
    ∀ (k : ℕ) (B R0 : List ΓH), (∀ b ∈ R0, b ≠ hm) →
      headTM3.run (2 * p * p + 7 * p + 4 * k * p + 4 * k + 6)
        (cfH 2 (List.replicate k hm ++ (hz :: (List.replicate k hw ++ (List.replicate p hx ++ (hs :: B))))) R0)
        = cfH 9 (List.replicate (k + p) hm ++ (hz :: (List.replicate (k + p) hw ++ (hs :: B)))) (R0.drop p) := by
  induction p with
  | zero =>
    intro k B R0 h
    simpa using final_all k B R0 h
  | succ p' ih =>
    intro k B R0 h
    rw [show List.replicate (Nat.succ p') hx ++ (hs :: B)
          = List.replicate (p' + 1) hx ++ (hs :: B) from rfl,
      rep_succ_append p' hx (hs :: B)]
    rw [show (2:ℕ) * (p' + 1) * (p' + 1) + 7 * (p' + 1) + 4 * k * (p' + 1) + 4 * k + 6
          = (4 * k + 5) + (2 * p' * p' + 7 * p' + 4 * (k + 1) * p' + 4 * (k + 1) + 6) from by ring]
    rw [TM.run_add (M := headTM3) (4 * k + 5)
        (2 * p' * p' + 7 * p' + 4 * (k + 1) * p' + 4 * (k + 1) + 6),
      loop_iter_cf k (List.replicate p' hx) B R0 h,
      show k + (p' + 1) = (k + 1) + p' from by omega,
      show R0.drop (p' + 1) = (R0.drop 1).drop p' from by
        rw [List.drop_drop, Nat.add_comm]]
    exact ih (k + 1) B (R0.drop 1) (fun b hb => h b (mem_drop hb))

/-- **主循环（从 0 起）**：`z` 块 `N` 格、`rest` 无 `hm` 时，`2N²+7N+6` 步停机。 -/
theorem loop_main (N : ℕ) (B : List ΓH) (R0 : List ΓH) (h : ∀ b ∈ R0, b ≠ hm) :
    headTM3.run (2 * N * N + 7 * N + 6)
      (cfH 2 (hz :: (List.replicate N hx ++ (hs :: B))) R0)
      = cfH 9 (List.replicate N hm ++ (hz :: (List.replicate N hw ++ (hs :: B)))) (R0.drop N) := by
  simpa using loop_main_aux N 0 B R0 h

/-! ## 与纯函数层对齐（已证） -/

/-- **与 `Tape.readHeader` 一致**：头部三段读回来就是 `(S, z, rest)`。 -/
theorem headTM3_pure (S : ℕ) (z rest : List Bool) :
    Tape.readHeader (CodeBits.unary S ++ (CodeBits.unary z.length ++ (z ++ rest)))
      = some (S, z, rest) :=
  Tape.readHeader_append S z rest

/-! ## 11. 主规格：`phase1` ∘ `loop_main` -/

/-- 步数（与 `headTM3_read3` 的算式逐字一致）。`S`、`n` 是两段的「额外」一元长度
（第一段 `o^(S+1)`、第二段 `o^(n+1)`，因为读头那格也属于段）。 -/
def headSteps3 (S n : ℕ) : ℕ :=
  (S + 1 + 1) + (n + 1 + 1) + (2 * (n + 1) * (n + 1) + 7 * (n + 1) + 6)

/-- `a^m ++ [a] = a^(m+1)`。 -/
theorem rep_append_one (m : ℕ) (a : ΓH) :
    List.replicate m a ++ [a] = List.replicate (m + 1) a := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show a :: (List.replicate k a ++ [a]) = a :: List.replicate (k + 1) a
    rw [ih]

/-- 从 `Z ++ R` 里去掉 `Z`（长度已知）就剩 `R`。 -/
theorem drop_of_length (Z R : List ΓH) : (Z ++ R).drop Z.length = R := by
  rw [List.drop_append, List.drop_length, List.nil_append, Nat.sub_self, List.drop_zero]

/-- **主规格**：第一二段 `o^(S+1) z o^(n+1) z` + 长度 `n+1` 的 `z` 块 + `R`，
整机 `headSteps3 S n` 步停机，得到 `y^(S+1) hs hw^(n+1) z2 hm^(n+1) | R`。
唯一假设：`z` 块与 `R` 里没有 `hm`（标记符号）。 -/
theorem headTM3_read3 (S n : ℕ) (Z R : List ΓH) (hZ : Z.length = n + 1)
    (h : ∀ b ∈ Z ++ R, b ≠ hm) :
    headTM3.run (headSteps3 S n)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
        (List.replicate (n + 1) ho ++ hz :: (Z ++ R))))
      = cfH 9 (List.replicate (n + 1) hm ++
          (hz :: (List.replicate (n + 1) hw ++ (hs :: List.replicate (S + 1) hy)))) R := by
  have hdrop : (Z ++ R).drop (n + 1) = R := by
    rw [← hZ]
    exact drop_of_length Z R
  have hinp : cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
      (List.replicate (n + 1) ho ++ hz :: (Z ++ R)))
      = ⟨0, [], ho, List.replicate S ho ++ hz ::
          (ho :: (List.replicate n ho ++ hz :: (Z ++ R)))⟩ := by
    simp only [List.replicate_succ, List.cons_append, cfH_cons]
  have hph : headTM3.run ((S + 1 + 1) + (n + 1 + 1))
      ⟨0, [], ho, List.replicate S ho ++ hz :: (ho :: (List.replicate n ho ++ hz :: (Z ++ R)))⟩
      = cfH 2 (hz :: (List.replicate (n + 1) hx ++ (hs :: List.replicate (S + 1) hy)))
          (Z ++ R) := by
    rw [phase1 S n [] (Z ++ R), rep_cons_append n hx (hs :: (List.replicate S hy ++ [hy])),
      rep_cons_append S hy [], List.append_nil]
  rw [headSteps3, hinp,
    TM.run_add (M := headTM3) ((S + 1 + 1) + (n + 1 + 1)) (2 * (n + 1) * (n + 1) + 7 * (n + 1) + 6),
    hph, loop_main (n + 1) (List.replicate (S + 1) hy) (Z ++ R) h, hdrop]

/-! ## 12. 停机后的整条带子（左→右） -/

/-- 整条带子（左→右）：左带倒序 ++ 读头 ++ 右带。
**注**：右带为空时读头那格是空白，字面上仍是带上的一格（TM 里「写空白」与「没写」不可区分）。 -/
def tapeBits (c : Cfg ℕ ΓH) : List ΓH :=
  c.left.reverse ++ c.head :: c.right

theorem tapeBits_cons (q : ℕ) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    tapeBits (cfH q L (a :: r)) = L.reverse ++ a :: r := by
  simp [tapeBits, cfH]

theorem tapeBits_nil (q : ℕ) (L : List ΓH) : tapeBits (cfH q L []) = L.reverse ++ [hz] := by
  simp [tapeBits, cfH]

theorem rev_rep (m : ℕ) (a : ΓH) : (List.replicate m a).reverse = List.replicate m a := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.reverse_cons, ih, rep_append_one, List.replicate_succ]

/-- 停机左带倒过来（左→右的带子形态）：`y^(S+1) hs hw^(n+1) z2 hm^(n+1)`。 -/
theorem rev_left (S n : ℕ) :
    (List.replicate (n + 1) hm ++ (hz :: (List.replicate (n + 1) hw ++
      (hs :: List.replicate (S + 1) hy)))).reverse
      = List.replicate (S + 1) hy ++ hs :: (List.replicate (n + 1) hw ++
          hz :: List.replicate (n + 1) hm) := by
  simp only [List.reverse_append, List.reverse_cons, rev_rep, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]

/-! ## 13. 解码器 `decHead`：从带子上读回 `(S, |z|, rest)` -/

theorem hs_ne_hy : hs ≠ hy := by decide

/-- 读 `y` 串，遇 `hs` 结束（返回计数）。 -/
def decY : List ΓH → Option (ℕ × List ΓH)
  | [] => none
  | c :: r => if c = hy then (decY r).map (fun p => (p.1 + 1, p.2))
              else if c = hs then some (0, r) else none

/-- 读 `hw` 串（计数器格），遇 `hz` 结束。 -/
def decW : List ΓH → Option (ℕ × List ΓH)
  | [] => none
  | c :: r => if c = hw then (decW r).map (fun p => (p.1 + 1, p.2))
              else if c = hz then some (0, r) else none

/-- 跳过 `hm` 标记块，剩下的是 `rest`。 -/
def skipM : List ΓH → List ΓH
  | [] => []
  | c :: r => if c = hm then skipM r else c :: r

/-- 从（左→右的）整条带子上读头部三段：`y^(S+1) hs hw^(n+1) hz hm^(n+1) rest`。 -/
def decHead (l : List ΓH) : Option (ℕ × ℕ × List ΓH) :=
  (decY l).bind (fun p => (decW p.2).bind (fun q =>
    some (p.1 - 1, q.1, skipM q.2)))

theorem decY_rep : ∀ (m : ℕ) (t : List ΓH),
    decY (List.replicate m hy ++ hs :: t) = some (m, t)
  | 0, t => by simp [decY, hs_ne_hy]
  | m + 1, t => by
    rw [List.replicate_succ]
    show (decY (List.replicate m hy ++ hs :: t)).map (fun p => (p.1 + 1, p.2)) = some (m + 1, t)
    rw [decY_rep m t]
    simp

theorem decW_rep : ∀ (m : ℕ) (t : List ΓH),
    decW (List.replicate m hw ++ hz :: t) = some (m, t)
  | 0, t => by simp [decW, hz_ne_hw]
  | m + 1, t => by
    rw [List.replicate_succ]
    show (decW (List.replicate m hw ++ hz :: t)).map (fun p => (p.1 + 1, p.2)) = some (m + 1, t)
    rw [decW_rep m t]
    simp

theorem skipM_eq_self (l : List ΓH) (h : ∀ b ∈ l, b ≠ hm) : skipM l = l := by
  cases l with
  | nil => rfl
  | cons a t =>
    have ha : a ≠ hm := h a (by simp)
    simp [skipM, ha]

theorem skipM_rep : ∀ (m : ℕ) (rest : List ΓH), (∀ b ∈ rest, b ≠ hm) →
    skipM (List.replicate m hm ++ rest) = rest
  | 0, rest, h => by simpa using skipM_eq_self rest h
  | m + 1, rest, h => by
    rw [List.replicate_succ]
    show skipM (hm :: (List.replicate m hm ++ rest)) = rest
    simp [skipM, skipM_rep m rest h]

/-- **解码规格**：三段读回来就是 `(S, n+1, rest)`。 -/
theorem decHead_spec (S n : ℕ) (rest : List ΓH) (h : ∀ b ∈ rest, b ≠ hm) :
    decHead (List.replicate (S + 1) hy ++ hs ::
      (List.replicate (n + 1) hw ++ hz :: (List.replicate (n + 1) hm ++ rest)))
      = some (S, n + 1, rest) := by
  unfold decHead
  rw [decY_rep (S + 1) _]
  simp only [Option.bind_some]
  rw [decW_rep (n + 1) _]
  simp only [Option.bind_some]
  rw [skipM_rep (n + 1) rest h]
  simp

/-- **解码收口（`rest` 非空）**：机器跑完的带子解码 = 输入的三段。 -/
theorem headTM3_read3_decodes (S n : ℕ) (Z : List ΓH) (r : ΓH) (rs : List ΓH)
    (hZ : Z.length = n + 1) (h : ∀ b ∈ Z ++ (r :: rs), b ≠ hm) :
    decHead (tapeBits (headTM3.run (headSteps3 S n)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
        (List.replicate (n + 1) ho ++ hz :: (Z ++ (r :: rs)))))))
      = some (S, n + 1, r :: rs) := by
  rw [headTM3_read3 S n Z (r :: rs) hZ h, tapeBits_cons, rev_left]
  simpa using decHead_spec S n (r :: rs) (fun b hb => h b (by simp [hb]))

/-- **解码收口（`rest` 为空）**：读头停在填充空白上，解码末尾看到一格空白。 -/
theorem headTM3_read3_decodes_nil (S n : ℕ) (Z : List ΓH) (hZ : Z.length = n + 1)
    (h : ∀ b ∈ Z, b ≠ hm) :
    decHead (tapeBits (headTM3.run (headSteps3 S n)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
        (List.replicate (n + 1) ho ++ hz :: (Z ++ []))))))
      = some (S, n + 1, [hz]) := by
  rw [headTM3_read3 S n Z [] (by simpa using hZ) (by simpa using h), tapeBits_nil, rev_left]
  simpa [List.cons_append, List.append_assoc] using decHead_spec S n [hz] (by simp [hz_ne_hm])

/-! ## 14. Bool 层：输入串 → 输出串 -/

/-- `headTM3.init` 在真实输入串上的形态。输入 = `unary (S+1) ++ unary (n+1) ++ z ++ rest`。 -/
theorem init_eq (S n : ℕ) (z rest : List Bool) :
    headTM3.init (CodeBits.unary (S + 1) ++ (CodeBits.unary (n + 1) ++ (z ++ rest)))
      = cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
          (List.replicate (n + 1) ho ++ hz :: (z.map inpB ++ rest.map inpB))) := by
  have h1 : CodeBits.unary (S + 1) ++ (CodeBits.unary (n + 1) ++ (z ++ rest))
      = true :: (List.replicate S true ++ false ::
          (List.replicate (n + 1) true ++ false :: (z ++ rest))) := by
    simp [CodeBits.unary, List.replicate_succ, List.cons_append, List.append_assoc]
  rw [h1, TM.init]
  simp [headTM3, cfH, inpB, List.map_replicate, List.replicate_succ, List.cons_append,
    List.append_assoc]

/-- **整机运行（Bool 层输入）**：`unary (S+1) ++ unary (n+1) ++ z ++ rest`。 -/
theorem headTM3_read3_run_bool (S n : ℕ) (z rest : List Bool) (hlen : z.length = n + 1) :
    headTM3.run (headSteps3 S n)
      (headTM3.init (CodeBits.unary (S + 1) ++ (CodeBits.unary (n + 1) ++ (z ++ rest))))
      = cfH 9 (List.replicate (n + 1) hm ++
          (hz :: (List.replicate (n + 1) hw ++ (hs :: List.replicate (S + 1) hy))))
          (rest.map inpB) := by
  rw [init_eq]
  have hZm : (z.map inpB).length = n + 1 := by rw [List.length_map, hlen]
  have hmem : ∀ b ∈ z.map inpB ++ rest.map inpB, b ≠ hm := by
    intro b hb
    simp only [List.mem_append, List.mem_map] at hb
    rcases hb with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
    · exact inpB_ne_hm x
    · exact inpB_ne_hm x
  rw [headTM3_read3 S n (z.map inpB) (rest.map inpB) hZm hmem]

/-- **与纯函数 `readHeader` 对齐**：机器解码出的 `(S, |z|)` = 纯函数读出的 `(S+1, |z|)` 各减哨兵。 -/
theorem headTM3_read3_decodes_pure (S n : ℕ) (z rest : List Bool) (hlen : z.length = n + 1) :
    (decHead (tapeBits (headTM3.run (headSteps3 S n)
      (headTM3.init (CodeBits.unary (S + 1) ++ (CodeBits.unary (n + 1) ++ (z ++ rest))))))).map
        (fun p => (p.1, p.2.1))
      = (Tape.readHeader (CodeBits.unary (S + 1) ++
          (CodeBits.unary (n + 1) ++ (z ++ rest)))).map
        (fun p => (p.1 - 1, p.2.1.length)) := by
  have hZm : (z.map inpB).length = n + 1 := by rw [List.length_map, hlen]
  have hmem : ∀ b ∈ z.map inpB ++ rest.map inpB, b ≠ hm := by
    intro b hb
    simp only [List.mem_append, List.mem_map] at hb
    rcases hb with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
    · exact inpB_ne_hm x
    · exact inpB_ne_hm x
  cases rest with
  | nil =>
    rw [init_eq]
    simp only [List.map_nil]
    rw [headTM3_read3_decodes_nil S n (z.map inpB) hZm (fun b hb => hmem b (by simp [hb])),
      ← hlen, Tape.readHeader_append]
    simp [hlen]
  | cons r rs =>
    rw [init_eq]
    simp only [List.map_cons]
    rw [headTM3_read3_decodes S n (z.map inpB) (inpB r) (List.map inpB rs) hZm
        (fun b hb => hmem b (by simp [hb])), ← hlen, Tape.readHeader_append]
    simp [hlen]

/-! ## 15. 通用件：任意机器「读一段一元 + 记成计数块」 -/

/-- 任意机器的单步（当前状态未停机时）。 -/
theorem headTM3_blank : headTM3.blank = hz := rfl

theorem stepGen (M : TM ℕ ΓH) (q q' : ℕ) (a a' : ΓH) (dd : Dir)
    (hA : q ≠ M.accept) (hR : q ≠ M.reject)
    (hδ : M.δ q a = (q', a', dd)) (L : List ΓH) (r : List ΓH) :
    M.run 1 ⟨q, L, a, r⟩ = M.move q' L a' r dd := by
  have hh : ¬ M.halted ⟨q, L, a, r⟩ := by
    show ¬(q = M.accept ∨ q = M.reject)
    simp [hA, hR]
  have hstep : M.step ⟨q, L, a, r⟩ = M.move q' L a' r dd := by
    unfold TM.step
    rw [if_neg hh, hδ]
  rw [show M.run 1 ⟨q, L, a, r⟩ = M.step ⟨q, L, a, r⟩ from rfl, hstep]

/-- 扫到 `o`：涂 `μ`，右移，状态不变。 -/
theorem stepGen_o (M : TM ℕ ΓH) (q : ℕ) (μ : ΓH)
    (hA : q ≠ M.accept) (hR : q ≠ M.reject)
    (hδ : M.δ q ho = (q, μ, Dir.right)) (L : List ΓH) (b : ΓH) (r : List ΓH) :
    M.run 1 ⟨q, L, ho, b :: r⟩ = ⟨q, μ :: L, b, r⟩ := by
  rw [stepGen M q q ho μ Dir.right hA hR hδ L (b :: r)]
  simp [TM.move]

/-- 撞到非 `o`（段结束）：写哨兵 `σ`，右移，转 `q'`。 -/
theorem stepGen_stop (M : TM ℕ ΓH) (q q' : ℕ) (σ : ΓH)
    (hA : q ≠ M.accept) (hR : q ≠ M.reject) (hbl : M.blank = hz)
    (hδ : M.δ q hz = (q', σ, Dir.right))
    (L : List ΓH) (t : List ΓH) :
    M.run 1 ⟨q, L, hz, t⟩ = cfH q' (σ :: L) t := by
  rw [stepGen M q q' hz σ Dir.right hA hR hδ L t]
  cases t with
  | nil => simp [TM.move, cfH, hbl]
  | cons b t' => simp [TM.move, cfH]

/-- **通用件**：扫一段一元 `o^(j+1)`（读头在第一个 `o`），涂成 `μ^(j+1)`，
撞 `z` 写哨兵 `σ` 并右移转 `q'`。步数 `j+2`。 -/
theorem scanGen (M : TM ℕ ΓH) (q q' : ℕ) (μ σ : ΓH)
    (hA : q ≠ M.accept) (hR : q ≠ M.reject) (hbl : M.blank = hz)
    (hδo : M.δ q ho = (q, μ, Dir.right))
    (hδn : M.δ q hz = (q', σ, Dir.right)) :
    ∀ (j : ℕ) (L : List ΓH) (t : List ΓH),
      M.run (j + 1 + 1) ⟨q, L, ho, List.replicate j ho ++ hz :: t⟩
        = cfH q' (σ :: (List.replicate j μ ++ μ :: L)) t := by
  intro j
  induction j with
  | zero =>
    intro L t
    show M.run (1 + 1) ⟨q, L, ho, hz :: t⟩ = cfH q' (σ :: μ :: L) t
    rw [TM.run_add (M := M) 1 1, stepGen_o M q μ hA hR hδo L hz t]
    exact stepGen_stop M q q' σ hA hR hbl hδn (μ :: L) t
  | succ k ih =>
    intro L t
    have hstep : M.run 1 ⟨q, L, ho, List.replicate (k + 1) ho ++ hz :: t⟩
        = ⟨q, μ :: L, ho, List.replicate k ho ++ hz :: t⟩ :=
      stepGen_o M q μ hA hR hδo L ho (List.replicate k ho ++ hz :: t)
    rw [show k + 1 + 1 + 1 = 1 + (k + 1 + 1) from by omega,
      TM.run_add (M := M) 1 (k + 1 + 1), hstep, ih (μ :: L),
      rep_cons_append k μ (μ :: L)]

/-! ## 16. `headTM3` 的新状态（9 = 扫 `k`、10 = 扫 `m`） -/

theorem d9_o : headTM3.δ 9 ho = (9, hk1, Dir.right) := by simp [headTM3]

theorem d9_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 9 g = (10, g, Dir.right) := by
  simp [headTM3, h]

theorem d10_o : headTM3.δ 10 ho = (10, hk2, Dir.right) := by simp [headTM3]

theorem d10_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 10 g = (11, g, Dir.right) := by
  simp [headTM3, h]

/-- 通用件套用到老状态 0：就是原来的 `scan1`（说明通用件覆盖了前三段的读法）。 -/
theorem scan1_gen (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨0, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 1 (hs :: (List.replicate j hy ++ hy :: L)) t :=
  scanGen headTM3 0 1 hy hs (by decide) (by decide) headTM3_blank d0_o (d0_other hz hz_ne_ho) j L t

/-- `k` 段：`o^(k+1) z` → `hk1^(k+1) z`，状态 9 → 10。 -/
theorem scanK (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨9, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 10 (hz :: (List.replicate j hk1 ++ hk1 :: L)) t :=
  scanGen headTM3 9 10 hk1 hz (by decide) (by decide) headTM3_blank d9_o (d9_other hz hz_ne_ho) j L t

/-- `m` 段：`o^(m+1) z` → `hk2^(m+1) z`，状态 10 → 11（停机）。 -/
theorem scanM (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨10, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 11 (hz :: (List.replicate j hk2 ++ hk2 :: L)) t :=
  scanGen headTM3 10 11 hk2 hz (by decide) (by decide) headTM3_blank d10_o (d10_other hz hz_ne_ho) j L t

/-! ## 17. 主规格：前三段（复用）+ 扫 `k` + 扫 `m` -/

/-- 整机步数。 -/
def headSteps2 (S n k m : ℕ) : ℕ := headSteps3 S n + ((k + 1 + 1) + (m + 1 + 1))

/-- `a^m` 里没有 `hm`。 -/
theorem ne_hm_rep : ∀ (j : ℕ) (a : ΓH), a ≠ hm → ∀ b ∈ List.replicate j a, b ≠ hm
  | 0, a, ha, b, hb => by simp at hb
  | j + 1, a, ha, b, hb => by
    rw [List.replicate_succ] at hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha
    · exact ne_hm_rep j a ha b hb'

theorem ne_hm_append {l₁ l₂ : List ΓH} (h₁ : ∀ b ∈ l₁, b ≠ hm) (h₂ : ∀ b ∈ l₂, b ≠ hm) :
    ∀ b ∈ l₁ ++ l₂, b ≠ hm := by
  intro b hb
  rcases List.mem_append.mp hb with hb₁ | hb₂
  · exact h₁ b hb₁
  · exact h₂ b hb₂

theorem ne_hm_cons {a : ΓH} {l : List ΓH} (ha : a ≠ hm) (hl : ∀ b ∈ l, b ≠ hm) :
    ∀ b ∈ a :: l, b ≠ hm := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact ha
  · exact hl b hb'

/-- **主规格**：读 `S, n, z`（`|Z| = n+1`）+ `k` + `m` 五段。
停机左带 = `hk2^(m+1) z hk1^(k+1) z hm^(n+1) z hw^(n+1) hs y^(S+1)`（右→左写法），
读头在 `R` 首格。假设：`Z ++ R` 无 `hm`。 -/
theorem headTM3_read5 (S n k m : ℕ) (Z R : List ΓH) (hZ : Z.length = n + 1)
    (h : ∀ b ∈ Z ++ R, b ≠ hm) :
    headTM3.run (headSteps2 S n k m)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
        (List.replicate (n + 1) ho ++ hz ::
          (Z ++ (List.replicate (k + 1) ho ++ hz ::
            (List.replicate (m + 1) ho ++ hz :: R))))))
      = cfH 11 (hz :: (List.replicate (m + 1) hk2 ++
          (hz :: (List.replicate (k + 1) hk1 ++
            (List.replicate (n + 1) hm ++
              (hz :: (List.replicate (n + 1) hw ++
                (hs :: List.replicate (S + 1) hy)))))))) R := by
  have hZ' : ∀ b ∈ Z, b ≠ hm := fun b hb => h b (List.mem_append_left _ hb)
  have hkblk : ∀ b ∈ List.replicate (k + 1) ho, b ≠ hm := ne_hm_rep (k + 1) ho (by decide)
  have htail : ∀ b ∈ hz :: (List.replicate (m + 1) ho ++ hz :: R), b ≠ hm :=
    ne_hm_cons (by decide) (ne_hm_append (ne_hm_rep (m + 1) ho (by decide))
      (ne_hm_cons (by decide) (fun b hb => h b (List.mem_append_right _ hb))))
  have hR' : ∀ b ∈ List.replicate (k + 1) ho ++ hz ::
      (List.replicate (m + 1) ho ++ hz :: R), b ≠ hm := ne_hm_append hkblk htail
  have hdrop : (Z ++ (List.replicate (k + 1) ho ++ hz ::
      (List.replicate (m + 1) ho ++ hz :: R))).drop (n + 1)
      = List.replicate (k + 1) ho ++ hz :: (List.replicate (m + 1) ho ++ hz :: R) := by
    rw [← hZ]
    exact drop_of_length Z _
  have hloop : headTM3.run (headSteps3 S n)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
        (List.replicate (n + 1) ho ++ hz ::
          (Z ++ (List.replicate (k + 1) ho ++ hz ::
            (List.replicate (m + 1) ho ++ hz :: R))))))
      = cfH 9 (List.replicate (n + 1) hm ++ (hz :: (List.replicate (n + 1) hw ++
          (hs :: List.replicate (S + 1) hy))))
          (List.replicate (k + 1) ho ++ hz :: (List.replicate (m + 1) ho ++ hz :: R)) := by
    rw [headTM3_read3 S n Z _ hZ (ne_hm_append hZ' hR')]
  rw [headSteps2, TM.run_add (M := headTM3) (headSteps3 S n) ((k + 1 + 1) + (m + 1 + 1)),
    hloop,
    rep_succ_append k ho (hz :: (List.replicate (m + 1) ho ++ hz :: R)),
    cfH_cons,
    TM.run_add (M := headTM3) (k + 1 + 1) (m + 1 + 1),
    scanGen headTM3 9 10 hk1 hz (by decide) (by decide) headTM3_blank d9_o
      (d9_other hz hz_ne_ho) k,
    rep_cons_append k hk1 (List.replicate (n + 1) hm ++
      (hz :: (List.replicate (n + 1) hw ++ (hs :: List.replicate (S + 1) hy)))),
    rep_succ_append m ho (hz :: R),
    cfH_cons,
    scanGen headTM3 10 11 hk2 hz (by decide) (by decide) headTM3_blank d10_o
      (d10_other hz hz_ne_ho) m,
    rep_cons_append m hk2 (hz :: (List.replicate (k + 1) hk1 ++
      (List.replicate (n + 1) hm ++
        (hz :: (List.replicate (n + 1) hw ++ (hs :: List.replicate (S + 1) hy))))))]

/-! ## 18. 带子（左→右）与解码 -/

/-- 停机左带倒过来 = 左→右的头部五段。 -/
theorem rev_left2 (S n k m : ℕ) :
    (hz :: (List.replicate (m + 1) hk2 ++
      (hz :: (List.replicate (k + 1) hk1 ++
        (List.replicate (n + 1) hm ++
          (hz :: (List.replicate (n + 1) hw ++
            (hs :: List.replicate (S + 1) hy)))))))).reverse
      = List.replicate (S + 1) hy ++ hs :: (List.replicate (n + 1) hw ++
          hz :: (List.replicate (n + 1) hm ++ (List.replicate (k + 1) hk1 ++
            hz :: (List.replicate (m + 1) hk2 ++ hz :: [])))) := by
  simp only [List.reverse_append, List.reverse_cons, rev_rep, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]

/-- 读 `hk1` 串，遇 `hz` 结束。 -/
def decK : List ΓH → Option (ℕ × List ΓH)
  | [] => none
  | c :: r => if c = hk1 then (decK r).map (fun p => (p.1 + 1, p.2))
              else if c = hz then some (0, r) else none

/-- 读 `hk2` 串，遇 `hz` 结束。 -/
def decM : List ΓH → Option (ℕ × List ΓH)
  | [] => none
  | c :: r => if c = hk2 then (decM r).map (fun p => (p.1 + 1, p.2))
              else if c = hz then some (0, r) else none

theorem hz_ne_hk1 : hz ≠ hk1 := hk1_ne_hz.symm
theorem hz_ne_hk2 : hz ≠ hk2 := hk2_ne_hz.symm

theorem decK_rep : ∀ (j : ℕ) (t : List ΓH),
    decK (List.replicate j hk1 ++ hz :: t) = some (j, t)
  | 0, t => by simp [decK, hz_ne_hk1]
  | j + 1, t => by
    rw [List.replicate_succ]
    show (decK (List.replicate j hk1 ++ hz :: t)).map (fun p => (p.1 + 1, p.2))
      = some (j + 1, t)
    rw [decK_rep j t]
    simp

theorem decM_rep : ∀ (j : ℕ) (t : List ΓH),
    decM (List.replicate j hk2 ++ hz :: t) = some (j, t)
  | 0, t => by simp [decM, hz_ne_hk2]
  | j + 1, t => by
    rw [List.replicate_succ]
    show (decM (List.replicate j hk2 ++ hz :: t)).map (fun p => (p.1 + 1, p.2))
      = some (j + 1, t)
    rw [decM_rep j t]
    simp

/-- `skipM` 只吃掉开头的 `hm` 块。 -/
theorem skipM_hm_rep (j : ℕ) (t : List ΓH) :
    skipM (List.replicate j hm ++ t) = skipM t := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show skipM (hm :: (List.replicate k hm ++ t)) = skipM t
    simp [skipM, ih]

/-- `skipM` 遇到非 `hm` 开头的块就原样返回。 -/
theorem skipM_rep_succ (j : ℕ) (a : ΓH) (ha : a ≠ hm) (t : List ΓH) :
    skipM (List.replicate (j + 1) a ++ t) = List.replicate (j + 1) a ++ t := by
  rw [List.replicate_succ]
  show skipM (a :: (List.replicate j a ++ t)) = a :: (List.replicate j a ++ t)
  simp [skipM, ha]

/-- 从整条带子上读五段：`y^(S+1) hs hw^(n+1) z hm^(n+1) hk1^(k+1) z hk2^(m+1) z rest`。 -/
def decHead2 (l : List ΓH) : Option (ℕ × ℕ × ℕ × ℕ × List ΓH) :=
  (decY l).bind (fun p => (decW p.2).bind (fun q => (decK (skipM q.2)).bind (fun u =>
    (decM u.2).map (fun v => (p.1 - 1, q.1, u.1 - 1, v.1 - 1, v.2)))))

/-- **解码规格**：读回 `(S, n+1, k, m, rest)`。 -/
theorem decHead2_spec (S n k m : ℕ) (rest : List ΓH) :
    decHead2 (List.replicate (S + 1) hy ++ hs ::
        (List.replicate (n + 1) hw ++ hz ::
          (List.replicate (n + 1) hm ++
            (List.replicate (k + 1) hk1 ++ hz ::
              (List.replicate (m + 1) hk2 ++ hz :: rest)))))
      = some (S, n + 1, k, m, rest) := by
  unfold decHead2
  rw [decY_rep (S + 1) _]
  simp only [Option.bind_some]
  rw [decW_rep (n + 1) _]
  simp only [Option.bind_some]
  rw [skipM_hm_rep (n + 1) (List.replicate (k + 1) hk1 ++ hz ::
    (List.replicate (m + 1) hk2 ++ hz :: rest))]
  rw [skipM_rep_succ k hk1 hk1_ne_hm (hz :: (List.replicate (m + 1) hk2 ++ hz :: rest))]
  rw [decK_rep (k + 1) (List.replicate (m + 1) hk2 ++ hz :: rest)]
  simp only [Option.bind_some]
  rw [decM_rep (m + 1) rest]
  simp

/-- **解码收口（`R` 非空）**：机器跑完的带子解码 = `(S, n+1, k, m, R)`。 -/
theorem headTM3_decodes5 (S n k m : ℕ) (Z : List ΓH) (r : ΓH) (rs : List ΓH)
    (hZ : Z.length = n + 1) (h : ∀ b ∈ Z ++ (r :: rs), b ≠ hm) :
    decHead2 (tapeBits (headTM3.run (headSteps2 S n k m)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
        (List.replicate (n + 1) ho ++ hz ::
          (Z ++ (List.replicate (k + 1) ho ++ hz ::
            (List.replicate (m + 1) ho ++ hz :: (r :: rs)))))))))
      = some (S, n + 1, k, m, r :: rs) := by
  rw [headTM3_read5 S n k m Z (r :: rs) hZ h, tapeBits_cons, rev_left2]
  simpa using decHead2_spec S n k m (r :: rs)

/-! ## 19. 剩余七段：`d, start, accept, reject, blank, inpF, inpT` -/

/-! ### 19.1 单步转移：状态 11..17（每段一个状态，撞 `z` 转下一段，17 → 18 停机） -/

theorem d11_o : headTM3.δ 11 ho = (11, hj, Dir.right) := by simp [headTM3]

theorem d11_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 11 g = (12, g, Dir.right) := by
  simp [headTM3, h]

theorem d12_o : headTM3.δ 12 ho = (12, hj, Dir.right) := by simp [headTM3]

theorem d12_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 12 g = (13, g, Dir.right) := by
  simp [headTM3, h]

theorem d13_o : headTM3.δ 13 ho = (13, hj, Dir.right) := by simp [headTM3]

theorem d13_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 13 g = (14, g, Dir.right) := by
  simp [headTM3, h]

theorem d14_o : headTM3.δ 14 ho = (14, hj, Dir.right) := by simp [headTM3]

theorem d14_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 14 g = (15, g, Dir.right) := by
  simp [headTM3, h]

theorem d15_o : headTM3.δ 15 ho = (15, hj, Dir.right) := by simp [headTM3]

theorem d15_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 15 g = (16, g, Dir.right) := by
  simp [headTM3, h]

theorem d16_o : headTM3.δ 16 ho = (16, hj, Dir.right) := by simp [headTM3]

theorem d16_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 16 g = (17, g, Dir.right) := by
  simp [headTM3, h]

theorem d17_o : headTM3.δ 17 ho = (17, hj, Dir.right) := by simp [headTM3]

theorem d17_other (g : ΓH) (h : g ≠ ho) : headTM3.δ 17 g = (18, g, Dir.right) := by
  simp [headTM3, h]

/-! ### 19.2 七个 `scanGen`：每段 `o^(j+1) z` → `hj^(j+1) z` -/

theorem scanD (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨11, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 12 (hz :: (List.replicate j hj ++ hj :: L)) t :=
  scanGen headTM3 11 12 hj hz (by decide) (by decide) headTM3_blank d11_o
    (d11_other hz hz_ne_ho) j L t

theorem scanSt (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨12, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 13 (hz :: (List.replicate j hj ++ hj :: L)) t :=
  scanGen headTM3 12 13 hj hz (by decide) (by decide) headTM3_blank d12_o
    (d12_other hz hz_ne_ho) j L t

theorem scanAc (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨13, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 14 (hz :: (List.replicate j hj ++ hj :: L)) t :=
  scanGen headTM3 13 14 hj hz (by decide) (by decide) headTM3_blank d13_o
    (d13_other hz hz_ne_ho) j L t

theorem scanRj (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨14, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 15 (hz :: (List.replicate j hj ++ hj :: L)) t :=
  scanGen headTM3 14 15 hj hz (by decide) (by decide) headTM3_blank d14_o
    (d14_other hz hz_ne_ho) j L t

theorem scanBl (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨15, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 16 (hz :: (List.replicate j hj ++ hj :: L)) t :=
  scanGen headTM3 15 16 hj hz (by decide) (by decide) headTM3_blank d15_o
    (d15_other hz hz_ne_ho) j L t

theorem scanF (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨16, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 17 (hz :: (List.replicate j hj ++ hj :: L)) t :=
  scanGen headTM3 16 17 hj hz (by decide) (by decide) headTM3_blank d16_o
    (d16_other hz hz_ne_ho) j L t

theorem scanT (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM3.run (j + 1 + 1) ⟨17, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 18 (hz :: (List.replicate j hj ++ hj :: L)) t :=
  scanGen headTM3 17 18 hj hz (by decide) (by decide) headTM3_blank d17_o
    (d17_other hz hz_ne_ho) j L t

/-! ### 19.3 主规格：12 段全读 -/

/-- 12 段的整机步数。 -/
def headSteps12 (S n k m d st ac rj bl f t : ℕ) : ℕ :=
  headSteps2 S n k m + (d + 1 + 1 + (st + 1 + 1 + (ac + 1 + 1 + (rj + 1 + 1 + (bl + 1 + 1 + (f + 1 + 1 + (t + 1 + 1)))))))

/-- **主规格**：读 `S, n, z`（`|Z| = n+1`）+ `k, m, d, start, accept, reject, blank, inpF, inpT` 共 12 段。
停机左带 = `hj^(t+1) z … hj^(d+1) z hk2^(m+1) z hk1^(k+1) hm^(n+1) z hw^(n+1) hs y^(S+1)`（右→左写法），
读头停在 `R` 首格。假设：`Z ++ 其余` 无 `hm`。 -/
theorem headTM3_spec (S n k m d st ac rj bl f t : ℕ) (Z R : List ΓH)
    (hZ : Z.length = n + 1)
    (h : ∀ b ∈ Z ++ (List.replicate (d + 1) ho ++ hz :: (List.replicate (st + 1) ho ++ hz :: (List.replicate (ac + 1) ho ++ hz :: (List.replicate (rj + 1) ho ++ hz :: (List.replicate (bl + 1) ho ++ hz :: (List.replicate (f + 1) ho ++ hz :: (List.replicate (t + 1) ho ++ hz :: (R)))))))), b ≠ hm) :
    headTM3.run (headSteps12 S n k m d st ac rj bl f t)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz :: (List.replicate (n + 1) ho ++ hz :: (Z ++ (List.replicate (k + 1) ho ++ hz :: (List.replicate (m + 1) ho ++ hz :: (List.replicate (d + 1) ho ++ hz :: (List.replicate (st + 1) ho ++ hz :: (List.replicate (ac + 1) ho ++ hz :: (List.replicate (rj + 1) ho ++ hz :: (List.replicate (bl + 1) ho ++ hz :: (List.replicate (f + 1) ho ++ hz :: (List.replicate (t + 1) ho ++ hz :: (R))))))))))))))
      = cfH 18 (hz :: (List.replicate (t + 1) hj ++ hz :: (List.replicate (f + 1) hj ++ hz :: (List.replicate (bl + 1) hj ++ hz :: (List.replicate (rj + 1) hj ++ hz :: (List.replicate (ac + 1) hj ++ hz :: (List.replicate (st + 1) hj ++ hz :: (List.replicate (d + 1) hj ++ hz :: (List.replicate (m + 1) hk2 ++ (hz :: (List.replicate (k + 1) hk1 ++ (List.replicate (n + 1) hm ++ (hz :: (List.replicate (n + 1) hw ++ (hs :: List.replicate (S + 1) hy))))))))))))))) R := by
  have hloop := headTM3_read5 S n k m Z (List.replicate (d + 1) ho ++ hz :: (List.replicate (st + 1) ho ++ hz :: (List.replicate (ac + 1) ho ++ hz :: (List.replicate (rj + 1) ho ++ hz :: (List.replicate (bl + 1) ho ++ hz :: (List.replicate (f + 1) ho ++ hz :: (List.replicate (t + 1) ho ++ hz :: (R)))))))) hZ h
  rw [headSteps12,
    TM.run_add (M := headTM3) (headSteps2 S n k m) (d + 1 + 1 + (st + 1 + 1 + (ac + 1 + 1 + (rj + 1 + 1 + (bl + 1 + 1 + (f + 1 + 1 + (t + 1 + 1))))))),
    hloop,
    TM.run_add (M := headTM3) (d + 1 + 1) (st + 1 + 1 + (ac + 1 + 1 + (rj + 1 + 1 + (bl + 1 + 1 + (f + 1 + 1 + (t + 1 + 1)))))),
    rep_succ_append d ho _, cfH_cons, scanD d, rep_cons_append d hj _,
    TM.run_add (M := headTM3) (st + 1 + 1) (ac + 1 + 1 + (rj + 1 + 1 + (bl + 1 + 1 + (f + 1 + 1 + (t + 1 + 1))))),
    rep_succ_append st ho _, cfH_cons, scanSt st, rep_cons_append st hj _,
    TM.run_add (M := headTM3) (ac + 1 + 1) (rj + 1 + 1 + (bl + 1 + 1 + (f + 1 + 1 + (t + 1 + 1)))),
    rep_succ_append ac ho _, cfH_cons, scanAc ac, rep_cons_append ac hj _,
    TM.run_add (M := headTM3) (rj + 1 + 1) (bl + 1 + 1 + (f + 1 + 1 + (t + 1 + 1))),
    rep_succ_append rj ho _, cfH_cons, scanRj rj, rep_cons_append rj hj _,
    TM.run_add (M := headTM3) (bl + 1 + 1) (f + 1 + 1 + (t + 1 + 1)),
    rep_succ_append bl ho _, cfH_cons, scanBl bl, rep_cons_append bl hj _,
    TM.run_add (M := headTM3) (f + 1 + 1) (t + 1 + 1),
    rep_succ_append f ho _, cfH_cons, scanF f, rep_cons_append f hj _,
    rep_succ_append t ho _, cfH_cons, scanT t, rep_cons_append t hj _]

/-- 停机左带倒过来 = 左→右的头部十二段。 -/
theorem rev_left3 (S n k m d st ac rj bl f t : ℕ) :
    (hz :: (List.replicate (t + 1) hj ++ hz :: (List.replicate (f + 1) hj ++ hz :: (List.replicate (bl + 1) hj ++ hz :: (List.replicate (rj + 1) hj ++ hz :: (List.replicate (ac + 1) hj ++ hz :: (List.replicate (st + 1) hj ++ hz :: (List.replicate (d + 1) hj ++ hz :: (List.replicate (m + 1) hk2 ++ (hz :: (List.replicate (k + 1) hk1 ++ (List.replicate (n + 1) hm ++ (hz :: (List.replicate (n + 1) hw ++ (hs :: List.replicate (S + 1) hy))))))))))))))).reverse
      = List.replicate (S + 1) hy ++ hs :: (List.replicate (n + 1) hw ++ hz :: (List.replicate (n + 1) hm ++ (List.replicate (k + 1) hk1 ++ hz :: (List.replicate (m + 1) hk2 ++ hz :: (List.replicate (d + 1) hj ++ hz :: (List.replicate (st + 1) hj ++ hz :: (List.replicate (ac + 1) hj ++ hz :: (List.replicate (rj + 1) hj ++ hz :: (List.replicate (bl + 1) hj ++ hz :: (List.replicate (f + 1) hj ++ hz :: (List.replicate (t + 1) hj ++ hz :: ([])))))))))))) := by
  simp only [List.reverse_append, List.reverse_cons, rev_rep, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]

/-! ### 19.4 解码：读回全部 11 个字段 -/

/-- 读 `hj` 串，遇 `hz` 结束（`decK` 同款，标记换成 `hj`）。 -/
def decJ : List ΓH → Option (ℕ × List ΓH)
  | [] => none
  | c :: r => if c = hj then (decJ r).map (fun p => (p.1 + 1, p.2))
              else if c = hz then some (0, r) else none

theorem decJ_rep : ∀ (j : ℕ) (t : List ΓH),
    decJ (List.replicate j hj ++ hz :: t) = some (j, t)
  | 0, t => by simp [decJ, hz_ne_hj]
  | j + 1, t => by
    rw [List.replicate_succ]
    show (decJ (List.replicate j hj ++ hz :: t)).map (fun p => (p.1 + 1, p.2))
      = some (j + 1, t)
    rw [decJ_rep j t]
    simp

/-- 从整条带子上读十二段头。 -/
def decHead3 (l : List ΓH) : Option (List ℕ × List ΓH) :=
  (decHead2 l).bind (fun p =>
    (decJ p.2.2.2.2).bind (fun a =>
      (decJ a.2).bind (fun b =>
        (decJ b.2).bind (fun c =>
          (decJ c.2).bind (fun d =>
            (decJ d.2).bind (fun e =>
              (decJ e.2).bind (fun g =>
                (decJ g.2).map (fun w =>
                  ([p.1, p.2.1, p.2.2.1, p.2.2.2.1,
                    a.1 - 1, b.1 - 1, c.1 - 1, d.1 - 1, e.1 - 1, g.1 - 1, w.1 - 1],
                   w.2)))))))))

/-- **解码规格**：读回 `([S, n+1, k, m, d, start, accept, reject, blank, inpF, inpT], rest)`。 -/
theorem decHead3_spec (S n k m d st ac rj bl f t : ℕ) (rest : List ΓH) :
    decHead3 (List.replicate (S + 1) hy ++ hs :: (List.replicate (n + 1) hw ++ hz :: (List.replicate (n + 1) hm ++ (List.replicate (k + 1) hk1 ++ hz :: (List.replicate (m + 1) hk2 ++ hz :: (List.replicate (d + 1) hj ++ hz :: (List.replicate (st + 1) hj ++ hz :: (List.replicate (ac + 1) hj ++ hz :: (List.replicate (rj + 1) hj ++ hz :: (List.replicate (bl + 1) hj ++ hz :: (List.replicate (f + 1) hj ++ hz :: (List.replicate (t + 1) hj ++ hz :: (rest)))))))))))))
      = some ([S, n + 1, k, m, d, st, ac, rj, bl, f, t], rest) := by
  unfold decHead3
  rw [decHead2_spec S n k m]
  simp [decJ_rep, Nat.add_sub_cancel]

/-- **解码收口（`R` 非空）**：机器跑完的带子解码 = `([S, n+1, k, m, 七段], R)`。 -/
theorem headTM3_decodes (S n k m d st ac rj bl f t : ℕ) (Z : List ΓH)
    (r : ΓH) (rs : List ΓH) (hZ : Z.length = n + 1)
    (h : ∀ b ∈ Z ++ (List.replicate (d + 1) ho ++ hz :: (List.replicate (st + 1) ho ++ hz :: (List.replicate (ac + 1) ho ++ hz :: (List.replicate (rj + 1) ho ++ hz :: (List.replicate (bl + 1) ho ++ hz :: (List.replicate (f + 1) ho ++ hz :: (List.replicate (t + 1) ho ++ hz :: ((r :: rs))))))))), b ≠ hm) :
    decHead3 (tapeBits (headTM3.run (headSteps12 S n k m d st ac rj bl f t)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz :: (List.replicate (n + 1) ho ++ hz :: (Z ++ (List.replicate (k + 1) ho ++ hz :: (List.replicate (m + 1) ho ++ hz :: (List.replicate (d + 1) ho ++ hz :: (List.replicate (st + 1) ho ++ hz :: (List.replicate (ac + 1) ho ++ hz :: (List.replicate (rj + 1) ho ++ hz :: (List.replicate (bl + 1) ho ++ hz :: (List.replicate (f + 1) ho ++ hz :: (List.replicate (t + 1) ho ++ hz :: ((r :: rs)))))))))))))))))
      = some ([S, n + 1, k, m, d, st, ac, rj, bl, f, t], r :: rs) := by
  rw [headTM3_spec S n k m d st ac rj bl f t Z (r :: rs) hZ h, tapeBits_cons, rev_left3]
  simpa using decHead3_spec S n k m d st ac rj bl f t (r :: rs)

/-! ### 19.5 与 `codeBits` 前部对齐（12 段全在 `headPrefix` 里） -/

/-- `CodeBits.unary n` 在 `inpB` 下就是 `ho^n hz`。 -/
theorem map_inpB_unary : ∀ (n : ℕ),
    List.map inpB (CodeBits.unary n) = List.replicate n ho ++ [hz]
  | 0 => by simp [CodeBits.unary, inpB]
  | n + 1 => by
    simp [CodeBits.unary, List.replicate_succ, map_inpB_unary n, inpB]

/-- **对齐**：`headTM3` 的输入串正是 `codeBits s z S` 的表段之前那 12 段（`headPrefix`），
只差把 `Bool` 读成 `ΓH`（`inpB`）。 -/
theorem headTM3_input_headPrefix (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    List.map inpB (Tape.headPrefix s z S)
      = List.replicate S ho ++ [hz] ++ List.replicate z.length ho ++ [hz] ++ List.map inpB z ++ List.replicate s.k ho ++ [hz] ++ List.replicate s.m ho ++ [hz] ++ List.replicate s.d ho ++ [hz] ++ List.replicate s.M.start.val ho ++ [hz] ++ List.replicate s.M.accept.val ho ++ [hz] ++ List.replicate s.M.reject.val ho ++ [hz] ++ List.replicate s.M.blank.val ho ++ [hz] ++ List.replicate (s.M.inp false).val ho ++ [hz] ++ List.replicate (s.M.inp true).val ho ++ [hz] := by
  simp only [Tape.headPrefix, List.map_append, map_inpB_unary, List.map_cons,
    List.map_nil, List.append_assoc, List.singleton_append, List.cons_append,
    List.nil_append]

end HeadTM3
end PvsNP

#print axioms PvsNP.HeadTM3.stepGen
#print axioms PvsNP.HeadTM3.scanGen
#print axioms PvsNP.HeadTM3.scan1_gen
#print axioms PvsNP.HeadTM3.scanK
#print axioms PvsNP.HeadTM3.scanM
#print axioms PvsNP.HeadTM3.headTM3_read5
#print axioms PvsNP.HeadTM3.rev_left2
#print axioms PvsNP.HeadTM3.decHead2_spec
#print axioms PvsNP.HeadTM3.headTM3_decodes5
#print axioms PvsNP.HeadTM3.headTM3_spec
#print axioms PvsNP.HeadTM3.rev_left3
#print axioms PvsNP.HeadTM3.decHead3_spec
#print axioms PvsNP.HeadTM3.headTM3_decodes
#print axioms PvsNP.HeadTM3.headTM3_input_headPrefix
