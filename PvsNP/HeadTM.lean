import PvsNP.TapeTable
import PvsNP.ParseSeg

/-!
# G5 切片三：读头部前三段（`headTM`）

输入带子（`ΓL` 层）形如

```
o^S  z  o^n  z  <z 块：n 个任意符号>  <rest>
```

（即 `unary S ++ unary |z| ++ z ++ rest` 经 `Bool → ΓL` 映射后的样子。）
本文件给出机器 `headTM`：

1. 状态 `0` 扫第一段一元 `o^S`，涂成 `y`；撞到 `z` 时把**这个 `z` 改写成哨兵 `hs`**，右移；
2. 状态 `1` 扫第二段一元 `o^n`，涂成 `x`；撞到这段的分隔符 `z2` 时右移，进入循环；
3. 状态 `2..6` 是**跳过 n 格的计数循环**：标记一格 `z` 块（写 `hm`），
   往左跨过 `z2` 吃掉一个计数器格 `x`（写 `hw`），再走回来标记下一格；
4. 状态 `7..8` 收尾：计数器吃完（撞到哨兵 `hs`）后右行穿过 `hw^n`、`z2`、`hm^n`，
   停在 `rest` 的第一个符号上。

## 布局（左 → 右）

```
y^S  hs  hw^n  z2  hm^n  rest
```

* `S` 的计数器 `y^S`（终止符哨兵 `hs` = 原第一段的 `z`）；
* `|z|` 的计数器 `hw^n`（数过/吃过的格数），终止符 `z2`；
* `z` 块 `hm^n`（跳过标记，内容丢弃 —— 任务要求「跳过不是解码」）；
* 读头停机在 `rest` 的第一个符号（`rest` 为空时读空白，与 `TM.init` 同约定）。

## 进度（G5b 第二轮，2026-11-27）

已完成并可编译（本 commit）：字母表/标记、机器定义、逐状态转移表、单步引理、
计数格运算引理（含 `rep_add`）、与原名的对齐引理，以及**运行级引理三块**：

* 行走引理：`walk_lk`（状态 3 左行过 `hm`）、`walk_eat`（状态 4 左行数 `hw`）、
  `walk_bk`（状态 5 右行过 `hw`）、`walk_bk2`（状态 6 右行过 `hm`）、
  `walk_ret`（状态 7 右行过 `hw`）、`walk_re2`（状态 8 右行过 `hm`）；
* 收尾合成：`ret_run`（`j+2` 步：过 `hw` 撞 `z2` 转状态 8）、`re2_run`（`j+2` 步：
  过 `hm` 转状态 9）；
* 扫描合成：`scan1`（状态 0，`j+2` 步）、`scan2`（状态 1，`j+2` 步）、
  `phase1`（两段合成，`(S+2)+(n+2)` 步）。

未完成：循环体、收尾、主规格、解码与 Bool 层（骨架与几何校正见新文件头的说明和 NOTES_G5B_PROGRESS.md）。

## 交付（目标；本 commit 只到第一块，见上）

目标清单：主配置等式（`headSteps S n` 步的逐字结果）、带子内容等式（剩下的就是 rest）、
解码往返（读回 S、|z|、rest）、与纯函数 readHeader 的对齐、Bool 层的整机运行式。

判据：零 sorry、零新公理（只有 propext / Classical.choice / Quot.sound）。
-/

namespace PvsNP
namespace HeadTM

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

/-! ## 2. 机器 -/

/-- 输入位映射：`true ↦ o`、`false ↦ z`。 -/
def inpB (b : Bool) : ΓH := if b then ho else hz

theorem inpB_ne_hm (b : Bool) : inpB b ≠ hm := by cases b <;> decide

/-- 状态：`0` 读第一段、`1` 读第二段、`2` 查位置、`3` 左行过标记、
`4` 数计数器格、`5` 右行回块、`6` 右行过标记、`7` 收尾右行、`8` 收尾过标记、
`9` 停机。 -/
def headTM : TM ℕ ΓH where
  start := 0
  accept := 9
  reject := 9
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
    | _ => if g = hm then (8, g, Dir.right) else (9, g, Dir.stay)

/-! ## 3. 配置构造器：右带为空时读空白 -/

def cfH (q : ℕ) (L : List ΓH) : List ΓH → Cfg ℕ ΓH
  | [] => ⟨q, L, hz, []⟩
  | a :: r => ⟨q, L, a, r⟩

theorem cfH_nil (q : ℕ) (L : List ΓH) : cfH q L [] = ⟨q, L, hz, []⟩ := rfl

theorem cfH_cons (q : ℕ) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    cfH q L (a :: r) = ⟨q, L, a, r⟩ := rfl

/-! ## 4. 转移表（逐状态） -/

theorem d0_o : headTM.δ 0 ho = (0, hy, Dir.right) := by simp [headTM]

theorem d0_other (g : ΓH) (h : g ≠ ho) : headTM.δ 0 g = (1, hs, Dir.right) := by
  simp [headTM, h]

theorem d1_o : headTM.δ 1 ho = (1, hx, Dir.right) := by simp [headTM]

theorem d1_other (g : ΓH) (h : g ≠ ho) : headTM.δ 1 g = (2, g, Dir.right) := by
  simp [headTM, h]

theorem d2 (g : ΓH) : headTM.δ 2 g = (3, g, Dir.left) := by simp [headTM]

theorem d3_hm : headTM.δ 3 hm = (3, hm, Dir.left) := by simp [headTM]

theorem d3_other (g : ΓH) (h : g ≠ hm) : headTM.δ 3 g = (4, g, Dir.left) := by
  simp [headTM, h]

theorem d4_hx : headTM.δ 4 hx = (5, hw, Dir.right) := by simp [headTM]

theorem d4_hw : headTM.δ 4 hw = (4, hw, Dir.left) := by simp [headTM, hw_ne_hx]

theorem d4_other (g : ΓH) (h1 : g ≠ hx) (h2 : g ≠ hw) :
    headTM.δ 4 g = (7, g, Dir.stay) := by simp [headTM, h1, h2]

theorem d5_z : headTM.δ 5 hz = (6, hz, Dir.right) := by simp [headTM]

theorem d5_other (g : ΓH) (h : g ≠ hz) : headTM.δ 5 g = (5, g, Dir.right) := by
  simp [headTM, h]

theorem d6_hm : headTM.δ 6 hm = (6, hm, Dir.right) := by simp [headTM]

theorem d6_other (g : ΓH) (h : g ≠ hm) : headTM.δ 6 g = (2, hm, Dir.right) := by
  simp [headTM, h]

theorem d7_z : headTM.δ 7 hz = (8, hz, Dir.right) := by simp [headTM]

theorem d7_other (g : ΓH) (h : g ≠ hz) : headTM.δ 7 g = (7, g, Dir.right) := by
  simp [headTM, h]

theorem d8_hm : headTM.δ 8 hm = (8, hm, Dir.right) := by simp [headTM]

theorem d8_other (g : ΓH) (h : g ≠ hm) : headTM.δ 8 g = (9, g, Dir.stay) := by
  simp [headTM, h]

/-! ## 5. 单步引理 -/

theorem step_run (st : ℕ) (hst : st ≠ 9) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (q' : ℕ) (a' : ΓH) (dd : Dir) (h : headTM.δ st a = (q', a', dd)) :
    headTM.run 1 ⟨st, l, a, r⟩ = headTM.move q' l a' r dd := by
  have hh : ¬ headTM.halted ⟨st, l, a, r⟩ := by
    show ¬(st = 9 ∨ st = 9)
    simp [hst]
  have hstep : headTM.step ⟨st, l, a, r⟩ = headTM.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show headTM.run 1 ⟨st, l, a, r⟩ = headTM.step ⟨st, l, a, r⟩ from rfl, hstep]

theorem st_chk (c : ΓH) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    headTM.run 1 ⟨2, c :: L, a, t⟩ = ⟨3, L, c, a :: t⟩ := by
  rw [step_run 2 (by decide) (c :: L) a t 3 a Dir.left (d2 a)]
  simp [TM.move]

theorem st_lk_hm (c : ΓH) (L : List ΓH) (t : List ΓH) :
    headTM.run 1 ⟨3, c :: L, hm, t⟩ = ⟨3, L, c, hm :: t⟩ := by
  rw [step_run 3 (by decide) (c :: L) hm t 3 hm Dir.left d3_hm]
  simp [TM.move]

theorem st_lk_other (c : ΓH) (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM.run 1 ⟨3, c :: L, a, t⟩ = ⟨4, L, c, a :: t⟩ := by
  rw [step_run 3 (by decide) (c :: L) a t 4 a Dir.left (d3_other a h)]
  simp [TM.move]

theorem st_eat_x (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM.run 1 ⟨4, L, hx, b :: t⟩ = ⟨5, hw :: L, b, t⟩ := by
  rw [step_run 4 (by decide) L hx (b :: t) 5 hw Dir.right d4_hx]
  simp [TM.move]

theorem st_eat_hw (c : ΓH) (L : List ΓH) (t : List ΓH) :
    headTM.run 1 ⟨4, c :: L, hw, t⟩ = ⟨4, L, c, hw :: t⟩ := by
  rw [step_run 4 (by decide) (c :: L) hw t 4 hw Dir.left d4_hw]
  simp [TM.move]

theorem st_eat_stop (L : List ΓH) (a : ΓH) (t : List ΓH) (h1 : a ≠ hx) (h2 : a ≠ hw) :
    headTM.run 1 ⟨4, L, a, t⟩ = ⟨7, L, a, t⟩ := by
  rw [step_run 4 (by decide) L a t 7 a Dir.stay (d4_other a h1 h2)]
  simp [TM.move]

theorem st_bk_hw (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM.run 1 ⟨5, L, hw, b :: t⟩ = ⟨5, hw :: L, b, t⟩ := by
  rw [step_run 5 (by decide) L hw (b :: t) 5 hw Dir.right (d5_other hw hw_ne_hz)]
  simp [TM.move]

theorem st_bk_z (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM.run 1 ⟨5, L, hz, b :: t⟩ = ⟨6, hz :: L, b, t⟩ := by
  rw [step_run 5 (by decide) L hz (b :: t) 6 hz Dir.right d5_z]
  simp [TM.move]

theorem st_bk2_hm (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM.run 1 ⟨6, L, hm, b :: t⟩ = ⟨6, hm :: L, b, t⟩ := by
  rw [step_run 6 (by decide) L hm (b :: t) 6 hm Dir.right d6_hm]
  simp [TM.move]

theorem st_bk2_mark (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM.run 1 ⟨6, L, a, t⟩ = cfH 2 (hm :: L) t := by
  rw [step_run 6 (by decide) L a t 2 hm Dir.right (d6_other a h)]
  cases t with
  | nil => simp [TM.move, cfH, headTM]
  | cons b t' => simp [TM.move, cfH]

theorem st_ret_pass (L : List ΓH) (a : ΓH) (b : ΓH) (t : List ΓH) (h : a ≠ hz) :
    headTM.run 1 ⟨7, L, a, b :: t⟩ = ⟨7, a :: L, b, t⟩ := by
  rw [step_run 7 (by decide) L a (b :: t) 7 a Dir.right (d7_other a h)]
  simp [TM.move]

theorem st_ret_z (L : List ΓH) (t : List ΓH) :
    headTM.run 1 ⟨7, L, hz, t⟩ = cfH 8 (hz :: L) t := by
  rw [step_run 7 (by decide) L hz t 8 hz Dir.right d7_z]
  cases t with
  | nil => simp [TM.move, cfH, headTM]
  | cons b t' => simp [TM.move, cfH]

theorem st_re2_hm (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM.run 1 ⟨8, L, hm, b :: t⟩ = ⟨8, hm :: L, b, t⟩ := by
  rw [step_run 8 (by decide) L hm (b :: t) 8 hm Dir.right d8_hm]
  simp [TM.move]

theorem st_re2_stop (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM.run 1 ⟨8, L, a, t⟩ = cfH 9 L (a :: t) := by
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
    headTM.run (j + 1) ⟨3, List.replicate j hm ++ b :: L, hm, t⟩
      = ⟨3, L, b, List.replicate j hm ++ hm :: t⟩ := by
  induction j generalizing L t with
  | zero => exact st_lk_hm b L t
  | succ k ih =>
    have hstep : headTM.run 1 ⟨3, List.replicate (k + 1) hm ++ b :: L, hm, t⟩
        = ⟨3, List.replicate k hm ++ b :: L, hm, hm :: t⟩ :=
      st_lk_hm hm (List.replicate k hm ++ b :: L) t
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih L (hm :: t),
      rep_cons_append k hm (hm :: t)]

/-- 状态 4 左行数计数器格：走过 `j` 个 `hw`，停在 `b`（≠ `hw`）上。 -/
theorem walk_eat (j : ℕ) (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM.run (j + 1) ⟨4, List.replicate j hw ++ b :: L, hw, t⟩
      = ⟨4, L, b, List.replicate j hw ++ hw :: t⟩ := by
  induction j generalizing L t with
  | zero => exact st_eat_hw b L t
  | succ k ih =>
    have hstep : headTM.run 1 ⟨4, List.replicate (k + 1) hw ++ b :: L, hw, t⟩
        = ⟨4, List.replicate k hw ++ b :: L, hw, hw :: t⟩ :=
      st_eat_hw hw (List.replicate k hw ++ b :: L) t
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih L (hw :: t),
      rep_cons_append k hw (hw :: t)]

/-- 状态 5 右行回块：走过 `j` 个 `hw`，停在 `hz` 上。 -/
theorem walk_bk (j : ℕ) (L t : List ΓH) :
    headTM.run (j + 1) ⟨5, L, hw, List.replicate j hw ++ hz :: t⟩
      = ⟨5, List.replicate j hw ++ hw :: L, hz, t⟩ := by
  induction j generalizing L with
  | zero => exact st_bk_hw L hz t
  | succ k ih =>
    have hstep : headTM.run 1 ⟨5, L, hw, List.replicate (k + 1) hw ++ hz :: t⟩
        = ⟨5, hw :: L, hw, List.replicate k hw ++ hz :: t⟩ :=
      st_bk_hw L hw (List.replicate k hw ++ hz :: t)
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih (hw :: L),
      rep_cons_append k hw (hw :: L)]

/-- 状态 6 右行过标记：走过 `j` 个 `hm`，停在 `a` 上。 -/
theorem walk_bk2 (j : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    headTM.run (j + 1) ⟨6, L, hm, List.replicate j hm ++ a :: t⟩
      = ⟨6, List.replicate j hm ++ hm :: L, a, t⟩ := by
  induction j generalizing L with
  | zero => exact st_bk2_hm L a t
  | succ k ih =>
    have hstep : headTM.run 1 ⟨6, L, hm, List.replicate (k + 1) hm ++ a :: t⟩
        = ⟨6, hm :: L, hm, List.replicate k hm ++ a :: t⟩ :=
      st_bk2_hm L hm (List.replicate k hm ++ a :: t)
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih (hm :: L),
      rep_cons_append k hm (hm :: L)]

/-- 状态 7 收尾右行：走过 `j` 个 `hw`，停在 `hz` 上。 -/
theorem walk_ret (j : ℕ) (L t : List ΓH) :
    headTM.run (j + 1) ⟨7, L, hw, List.replicate j hw ++ hz :: t⟩
      = ⟨7, List.replicate j hw ++ hw :: L, hz, t⟩ := by
  induction j generalizing L with
  | zero => exact st_ret_pass L hw hz t hw_ne_hz
  | succ k ih =>
    have hstep : headTM.run 1 ⟨7, L, hw, List.replicate (k + 1) hw ++ hz :: t⟩
        = ⟨7, hw :: L, hw, List.replicate k hw ++ hz :: t⟩ :=
      st_ret_pass L hw hw (List.replicate k hw ++ hz :: t) hw_ne_hz
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih (hw :: L),
      rep_cons_append k hw (hw :: L)]

/-- 状态 8 收尾过标记：走过 `j` 个 `hm`，停在 `a` 上。 -/
theorem walk_re2 (j : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    headTM.run (j + 1) ⟨8, L, hm, List.replicate j hm ++ a :: t⟩
      = ⟨8, List.replicate j hm ++ hm :: L, a, t⟩ := by
  induction j generalizing L with
  | zero => exact st_re2_hm L a t
  | succ k ih =>
    have hstep : headTM.run 1 ⟨8, L, hm, List.replicate (k + 1) hm ++ a :: t⟩
        = ⟨8, hm :: L, hm, List.replicate k hm ++ a :: t⟩ :=
      st_re2_hm L hm (List.replicate k hm ++ a :: t)
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep, ih (hm :: L),
      rep_cons_append k hm (hm :: L)]

/-- **收尾第一段**：状态 7 从 `hw` 起右行 `j+1` 步撞 `hz`，再一步转状态 8。 -/
theorem ret_run (j : ℕ) (L t : List ΓH) :
    headTM.run (j + 1 + 1) ⟨7, L, hw, List.replicate j hw ++ hz :: t⟩
      = cfH 8 (hz :: (List.replicate j hw ++ hw :: L)) t := by
  rw [TM.run_add (M := headTM) (j + 1) 1, walk_ret j L t]
  exact st_ret_z (List.replicate j hw ++ hw :: L) t

/-- **收尾第二段**：状态 8 走过 `j+1` 个 `hm` 后停在 `a`（≠ `hm`）并转状态 9。 -/
theorem re2_run (j : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM.run (j + 1 + 1) ⟨8, L, hm, List.replicate j hm ++ a :: t⟩
      = cfH 9 (List.replicate j hm ++ hm :: L) (a :: t) := by
  rw [TM.run_add (M := headTM) (j + 1) 1, walk_re2 j L a t]
  exact st_re2_stop (List.replicate j hm ++ hm :: L) a t h

/-! ## 7. 扫描引理（状态 0 / 1） -/

theorem st_s0_o (L : List ΓH) (b : ΓH) (r : List ΓH) :
    headTM.run 1 ⟨0, L, ho, b :: r⟩ = ⟨0, hy :: L, b, r⟩ := by
  rw [step_run 0 (by decide) L ho (b :: r) 0 hy Dir.right d0_o]
  simp [TM.move]

theorem st_s0_z (L : List ΓH) (g : ΓH) (r : List ΓH) (h : g ≠ ho) :
    headTM.run 1 ⟨0, L, g, r⟩ = cfH 1 (hs :: L) r := by
  rw [step_run 0 (by decide) L g r 1 hs Dir.right (d0_other g h)]
  cases r with
  | nil => simp [TM.move, cfH, headTM]
  | cons b r' => simp [TM.move, cfH]

theorem st_s1_o (L : List ΓH) (b : ΓH) (r : List ΓH) :
    headTM.run 1 ⟨1, L, ho, b :: r⟩ = ⟨1, hx :: L, b, r⟩ := by
  rw [step_run 1 (by decide) L ho (b :: r) 1 hx Dir.right d1_o]
  simp [TM.move]

theorem st_s1_z (L : List ΓH) (g : ΓH) (r : List ΓH) (h : g ≠ ho) :
    headTM.run 1 ⟨1, L, g, r⟩ = cfH 2 (g :: L) r := by
  rw [step_run 1 (by decide) L g r 2 g Dir.right (d1_other g h)]
  cases r with
  | nil => simp [TM.move, cfH, headTM]
  | cons b r' => simp [TM.move, cfH]

/-- 状态 0 扫第一段：`j` 个 `o` 在头后，涂成 `y`，撞 `hz` 转状态 1（写 `hs`）。 -/
theorem scan1 (j : ℕ) (L : List ΓH) (t : List ΓH) :
    headTM.run (j + 1 + 1) ⟨0, L, ho, List.replicate j ho ++ hz :: t⟩
      = cfH 1 (hs :: (List.replicate j hy ++ hy :: L)) t := by
  induction j generalizing L with
  | zero =>
    show headTM.run (1 + 1) ⟨0, L, ho, hz :: t⟩ = cfH 1 (hs :: hy :: L) t
    rw [TM.run_add (M := headTM) 1 1, st_s0_o L hz t]
    exact st_s0_z (hy :: L) hz t hz_ne_ho
  | succ k ih =>
    have hstep : headTM.run 1 ⟨0, L, ho, List.replicate (k + 1) ho ++ hz :: t⟩
        = ⟨0, hy :: L, ho, List.replicate k ho ++ hz :: t⟩ :=
      st_s0_o L ho (List.replicate k ho ++ hz :: t)
    rw [show k + 1 + 1 + 1 = 1 + (k + 1 + 1) from by omega, TM.run_add, hstep, ih (hy :: L),
      rep_cons_append k hy (hy :: L)]

/-- 状态 1 扫第二段：`j` 个 `o` 在头后，涂成 `x`，撞 `g`（≠`o`）转状态 2。 -/
theorem scan2 (j : ℕ) (L : List ΓH) (g : ΓH) (t : List ΓH) (h : g ≠ ho) :
    headTM.run (j + 1 + 1) ⟨1, L, ho, List.replicate j ho ++ g :: t⟩
      = cfH 2 (g :: (List.replicate j hx ++ hx :: L)) t := by
  induction j generalizing L with
  | zero =>
    show headTM.run (1 + 1) ⟨1, L, ho, g :: t⟩ = cfH 2 (g :: hx :: L) t
    rw [TM.run_add (M := headTM) 1 1, st_s1_o L g t]
    exact st_s1_z (hx :: L) g t h
  | succ k ih =>
    have hstep : headTM.run 1 ⟨1, L, ho, List.replicate (k + 1) ho ++ g :: t⟩
        = ⟨1, hx :: L, ho, List.replicate k ho ++ g :: t⟩ :=
      st_s1_o L ho (List.replicate k ho ++ g :: t)
    rw [show k + 1 + 1 + 1 = 1 + (k + 1 + 1) from by omega, TM.run_add, hstep, ih (hx :: L),
      rep_cons_append k hx (hx :: L)]

/-- **第一二段扫描合成**：`o^(S+1) z o^(n+1) z ...` 扫成 `hs` 哨兵 + `x^(n+1)` 计数格。 -/
theorem phase1 (S n : ℕ) (L0 : List ΓH) (t : List ΓH) :
    headTM.run ((S + 1 + 1) + (n + 1 + 1))
      ⟨0, L0, ho, List.replicate S ho ++ hz :: ho :: (List.replicate n ho ++ hz :: t)⟩
      = cfH 2 (hz :: (List.replicate n hx ++ hx :: (hs :: (List.replicate S hy ++ hy :: L0)))) t := by
  rw [TM.run_add (M := headTM) (S + 1 + 1) (n + 1 + 1)]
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
    headTM.run (j + 1 + 1) ⟨4, List.replicate j hw ++ hx :: L, hw, R0⟩
      = ⟨5, hw :: L, hw, List.replicate j hw ++ R0⟩ := by
  rw [TM.run_add (M := headTM) (j + 1) 1, walk_eat j L hx R0, rep_cons_append j hw R0,
    rep_succ_append j hw R0]
  exact st_eat_x L hw (List.replicate j hw ++ R0)

/-- **回程过计数器块**：状态 5 右行 `j` 格 `hw` 撞 `z2`，右移转状态 6。 -/
theorem bk_run (j : ℕ) (L : List ΓH) (b : ΓH) (t : List ΓH) :
    headTM.run (j + 1 + 1)
      ⟨5, hw :: L, hw, List.replicate j hw ++ hz :: b :: t⟩
      = ⟨6, hz :: (List.replicate (j + 1) hw ++ hw :: L), b, t⟩ := by
  rw [TM.run_add (M := headTM) (j + 1) 1, walk_bk j (hw :: L) (b :: t),
    rep_cons_append j hw (hw :: L)]
  exact st_bk_z (List.replicate (j + 1) hw ++ hw :: L) b t

/-- **标记一格**：状态 6 右行 `j` 格 `hm` 停在 `a`（≠`hm`），写 `hm` 回状态 2。 -/
theorem mark_run (j : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM.run (j + 1 + 1) ⟨6, L, hm, List.replicate j hm ++ a :: t⟩
      = cfH 2 (hm :: (List.replicate j hm ++ hm :: L)) t := by
  rw [TM.run_add (M := headTM) (j + 1) 1, walk_bk2 j L a t]
  exact st_bk2_mark (List.replicate j hm ++ hm :: L) a t h

/-- **一整圈**：状态 2 起，吃一格计数格 + 标记一格 `z` 块，回状态 2（`4k+5` 步）。 -/
theorem loop_iter (k : ℕ) (X' : List ΓH) (B : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM.run (4 * k + 5)
      (cfH 2 (List.replicate k hm ++ (hz :: (List.replicate k hw ++ (hx :: (X' ++ (hs :: B)))))) (a :: t))
      = cfH 2 (List.replicate (k + 1) hm ++ (hz :: (List.replicate (k + 1) hw ++ (X' ++ (hs :: B))))) t := by
  cases k with
  | zero =>
    show headTM.run (4 * 0 + 5) (cfH 2 (hz :: (hx :: (X' ++ (hs :: B)))) (a :: t))
      = cfH 2 (hm :: (hz :: (hw :: (X' ++ (hs :: B))))) t
    have h1 : headTM.run 1 (cfH 2 (hz :: (hx :: (X' ++ (hs :: B)))) (a :: t))
        = ⟨3, hx :: (X' ++ (hs :: B)), hz, a :: t⟩ := by
      rw [cfH_cons]; exact st_chk hz (hx :: (X' ++ (hs :: B))) a t
    have h2 : headTM.run 1 ⟨3, hx :: (X' ++ (hs :: B)), hz, a :: t⟩
        = ⟨4, X' ++ (hs :: B), hx, hz :: a :: t⟩ :=
      st_lk_other hx (X' ++ (hs :: B)) hz (a :: t) hz_ne_hm
    have h3 : headTM.run 1 ⟨4, X' ++ (hs :: B), hx, hz :: a :: t⟩
        = ⟨5, hw :: (X' ++ (hs :: B)), hz, a :: t⟩ :=
      st_eat_x (X' ++ (hs :: B)) hz (a :: t)
    have h4 : headTM.run 1 ⟨5, hw :: (X' ++ (hs :: B)), hz, a :: t⟩
        = ⟨6, hz :: (hw :: (X' ++ (hs :: B))), a, t⟩ :=
      st_bk_z (hw :: (X' ++ (hs :: B))) a t
    have h5 : headTM.run 1 ⟨6, hz :: (hw :: (X' ++ (hs :: B))), a, t⟩
        = cfH 2 (hm :: (hz :: (hw :: (X' ++ (hs :: B))))) t :=
      st_bk2_mark (hz :: (hw :: (X' ++ (hs :: B)))) a t h
    rw [show (4:ℕ) * 0 + 5 = 1 + (1 + (1 + (1 + 1))) from by omega,
      TM.run_add (M := headTM) 1 (1 + (1 + (1 + 1))), h1,
      TM.run_add (M := headTM) 1 (1 + (1 + 1)), h2,
      TM.run_add (M := headTM) 1 (1 + 1), h3,
      TM.run_add (M := headTM) 1 1, h4, h5]
  | succ k' =>
    show headTM.run (4 * (k' + 1) + 5)
        (cfH 2 (List.replicate (k' + 1) hm ++ (hz :: (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B)))))) (a :: t))
      = cfH 2 (List.replicate ((k' + 1) + 1) hm ++ (hz :: (List.replicate ((k' + 1) + 1) hw ++ (X' ++ (hs :: B))))) t
    have h1 : headTM.run 1
        (cfH 2 (List.replicate (k' + 1) hm ++ (hz :: (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B)))))) (a :: t))
        = ⟨3, List.replicate k' hm ++ (hz :: (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B))))), hm, a :: t⟩ := by
      rw [cfH_cons]; exact st_chk hm _ a t
    have h2 : headTM.run (k' + 1)
        ⟨3, List.replicate k' hm ++ (hz :: (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B))))), hm, a :: t⟩
        = ⟨3, List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B))), hz,
            List.replicate (k' + 1) hm ++ a :: t⟩ := by
      rw [walk_lk k' (List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B)))) hz (a :: t),
        rep_cons_append k' hm (a :: t)]
    have h3 : headTM.run 1
        ⟨3, List.replicate (k' + 1) hw ++ (hx :: (X' ++ (hs :: B))), hz, List.replicate (k' + 1) hm ++ a :: t⟩
        = ⟨4, List.replicate k' hw ++ (hx :: (X' ++ (hs :: B))), hw,
            hz :: (List.replicate (k' + 1) hm ++ a :: t)⟩ :=
      st_lk_other hw (List.replicate k' hw ++ (hx :: (X' ++ (hs :: B)))) hz _ hz_ne_hm
    have h4 : headTM.run ((k' + 1) + 1)
        ⟨4, List.replicate k' hw ++ (hx :: (X' ++ (hs :: B))), hw,
          hz :: (List.replicate (k' + 1) hm ++ a :: t)⟩
        = ⟨5, hw :: (X' ++ (hs :: B)), hw,
            List.replicate k' hw ++ (hz :: (List.replicate (k' + 1) hm ++ a :: t))⟩ :=
      eat_run k' (X' ++ (hs :: B)) (hz :: (List.replicate (k' + 1) hm ++ a :: t))
    have h5 : headTM.run ((k' + 1) + 1)
        ⟨5, hw :: (X' ++ (hs :: B)), hw,
          List.replicate k' hw ++ (hz :: (List.replicate (k' + 1) hm ++ a :: t))⟩
        = ⟨6, hz :: (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B)))), hm,
            List.replicate k' hm ++ a :: t⟩ := by
      rw [rep_succ_append k' hm (a :: t)]
      exact bk_run k' (X' ++ (hs :: B)) hm (List.replicate k' hm ++ a :: t)
    have h6 : headTM.run ((k' + 1) + 1)
        ⟨6, hz :: (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B)))), hm,
          List.replicate k' hm ++ a :: t⟩
        = cfH 2 (hm :: (List.replicate k' hm ++ (hm :: hz ::
            (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B))))))) t :=
      mark_run k' (hz :: (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B))))) a t h
    rw [show (4:ℕ) * (k' + 1) + 5
          = 1 + ((k' + 1) + (1 + (((k' + 1) + 1) + (((k' + 1) + 1) + ((k' + 1) + 1))))) from by omega,
      TM.run_add (M := headTM) 1 ((k' + 1) + (1 + (((k' + 1) + 1) + (((k' + 1) + 1) + ((k' + 1) + 1))))), h1,
      TM.run_add (M := headTM) (k' + 1) (1 + (((k' + 1) + 1) + (((k' + 1) + 1) + ((k' + 1) + 1)))), h2,
      TM.run_add (M := headTM) 1 (((k' + 1) + 1) + (((k' + 1) + 1) + ((k' + 1) + 1))), h3,
      TM.run_add (M := headTM) ((k' + 1) + 1) (((k' + 1) + 1) + ((k' + 1) + 1)), h4,
      TM.run_add (M := headTM) ((k' + 1) + 1) ((k' + 1) + 1), h5, h6,
      rep_cons_append k' hm (hz :: (List.replicate (k' + 1) hw ++ (hw :: (X' ++ (hs :: B))))),
      rep_cons_append (k' + 1) hw (X' ++ (hs :: B)),
      ← rep_succ_append (k' + 1) hm (hz :: (List.replicate ((k' + 1) + 1) hw ++ (X' ++ (hs :: B))))]

/-- `cfH` 形态的循环一圈（右带可为空）。 -/
theorem loop_iter_cf (k : ℕ) (X' : List ΓH) (B : List ΓH) (R0 : List ΓH)
    (h : ∀ b ∈ R0, b ≠ hm) :
    headTM.run (4 * k + 5)
      (cfH 2 (List.replicate k hm ++ (hz :: (List.replicate k hw ++ (hx :: (X' ++ (hs :: B)))))) R0)
      = cfH 2 (List.replicate (k + 1) hm ++ (hz :: (List.replicate (k + 1) hw ++ (X' ++ (hs :: B))))) (R0.drop 1) := by
  cases R0 with
  | nil => exact loop_iter k X' B hz [] hz_ne_hm
  | cons a t => exact loop_iter k X' B a t (h a (by simp))

/-! ## 9. 收尾两态（状态 2 → 9） -/

/-- **收尾·零格**：计数器块已空（`z` 块为空），6 步停机。 -/
theorem final_zero (B : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM.run 6 (cfH 2 (hz :: (hs :: B)) (a :: t)) = cfH 9 (hz :: (hs :: B)) (a :: t) := by
  have h1 : headTM.run 1 (cfH 2 (hz :: (hs :: B)) (a :: t)) = ⟨3, hs :: B, hz, a :: t⟩ := by
    rw [cfH_cons]; exact st_chk hz (hs :: B) a t
  have h2 : headTM.run 1 ⟨3, hs :: B, hz, a :: t⟩ = ⟨4, B, hs, hz :: a :: t⟩ :=
    st_lk_other hs B hz (a :: t) hz_ne_hm
  have h3 : headTM.run 1 ⟨4, B, hs, hz :: a :: t⟩ = ⟨7, B, hs, hz :: a :: t⟩ :=
    st_eat_stop B hs (hz :: a :: t) hs_ne_hx hs_ne_hw
  have h4 : headTM.run 1 ⟨7, B, hs, hz :: a :: t⟩ = ⟨7, hs :: B, hz, a :: t⟩ :=
    st_ret_pass B hs hz (a :: t) hs_ne_hz
  have h5 : headTM.run 1 ⟨7, hs :: B, hz, a :: t⟩ = cfH 8 (hz :: (hs :: B)) (a :: t) :=
    st_ret_z (hs :: B) (a :: t)
  have h6 : headTM.run 1 (cfH 8 (hz :: (hs :: B)) (a :: t))
      = cfH 9 (hz :: (hs :: B)) (a :: t) := by
    rw [cfH_cons]; exact st_re2_stop (hz :: (hs :: B)) a t h
  rw [show (6:ℕ) = 1 + (1 + (1 + (1 + (1 + 1)))) from by omega,
    TM.run_add (M := headTM) 1 (1 + (1 + (1 + (1 + 1)))), h1,
    TM.run_add (M := headTM) 1 (1 + (1 + (1 + 1))), h2,
    TM.run_add (M := headTM) 1 (1 + (1 + 1)), h3,
    TM.run_add (M := headTM) 1 (1 + 1), h4,
    TM.run_add (M := headTM) 1 1, h5, h6]

/-- **收尾·非零**：`z` 块有 `j+1` 格，`4(j+1)+6` 步停机、读头停在 `rest` 首符号。 -/
theorem final_succ (j : ℕ) (B : List ΓH) (a : ΓH) (t : List ΓH) (h : a ≠ hm) :
    headTM.run (4 * (j + 1) + 6)
      (cfH 2 (List.replicate (j + 1) hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B)))) (a :: t))
      = cfH 9 (List.replicate (j + 1) hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B)))) (a :: t) := by
  have h1 : headTM.run 1
      (cfH 2 (List.replicate (j + 1) hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B)))) (a :: t))
      = ⟨3, List.replicate j hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B))), hm, a :: t⟩ := by
    rw [cfH_cons]; exact st_chk hm _ a t
  have h2 : headTM.run (j + 1)
      ⟨3, List.replicate j hm ++ (hz :: (List.replicate (j + 1) hw ++ (hs :: B))), hm, a :: t⟩
      = ⟨3, List.replicate (j + 1) hw ++ (hs :: B), hz, List.replicate (j + 1) hm ++ a :: t⟩ := by
    rw [walk_lk j (List.replicate (j + 1) hw ++ (hs :: B)) hz (a :: t), rep_cons_append j hm (a :: t)]
  have h3 : headTM.run 1
      ⟨3, List.replicate (j + 1) hw ++ (hs :: B), hz, List.replicate (j + 1) hm ++ a :: t⟩
      = ⟨4, List.replicate j hw ++ (hs :: B), hw, hz :: (List.replicate (j + 1) hm ++ a :: t)⟩ :=
    st_lk_other hw (List.replicate j hw ++ (hs :: B)) hz _ hz_ne_hm
  have h4 : headTM.run (j + 1)
      ⟨4, List.replicate j hw ++ (hs :: B), hw, hz :: (List.replicate (j + 1) hm ++ a :: t)⟩
      = ⟨4, B, hs, List.replicate j hw ++ hw :: (hz :: (List.replicate (j + 1) hm ++ a :: t))⟩ :=
    walk_eat j B hs (hz :: (List.replicate (j + 1) hm ++ a :: t))
  have h5 : headTM.run 1
      ⟨4, B, hs, List.replicate j hw ++ hw :: (hz :: (List.replicate (j + 1) hm ++ a :: t))⟩
      = ⟨7, B, hs, List.replicate j hw ++ hw :: (hz :: (List.replicate (j + 1) hm ++ a :: t))⟩ :=
    st_eat_stop B hs _ hs_ne_hx hs_ne_hw
  have h6 : headTM.run 1
      ⟨7, B, hs, List.replicate j hw ++ hw :: (hz :: (List.replicate (j + 1) hm ++ a :: t))⟩
      = ⟨7, hs :: B, hw, List.replicate j hw ++ hz :: (List.replicate (j + 1) hm ++ a :: t)⟩ := by
    rw [rep_shift j hw (hz :: (List.replicate (j + 1) hm ++ a :: t))]
    exact st_ret_pass B hs hw (List.replicate j hw ++ hz :: (List.replicate (j + 1) hm ++ a :: t)) hs_ne_hz
  have h7 : headTM.run ((j + 1) + 1)
      ⟨7, hs :: B, hw, List.replicate j hw ++ hz :: (List.replicate (j + 1) hm ++ a :: t)⟩
      = cfH 8 (hz :: (List.replicate j hw ++ hw :: (hs :: B))) (List.replicate (j + 1) hm ++ a :: t) :=
    ret_run j (hs :: B) (List.replicate (j + 1) hm ++ a :: t)
  have h8 : headTM.run ((j + 1) + 1)
      (cfH 8 (hz :: (List.replicate j hw ++ hw :: (hs :: B))) (List.replicate (j + 1) hm ++ a :: t))
      = cfH 9 (List.replicate j hm ++ hm :: (hz :: (List.replicate j hw ++ hw :: (hs :: B)))) (a :: t) := by
    rw [rep_succ_append j hm (a :: t), cfH_cons]
    exact re2_run j _ a t h
  rw [show (4:ℕ) * (j + 1) + 6
        = 1 + ((j + 1) + (1 + ((j + 1) + (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1))))))) from by omega,
    TM.run_add (M := headTM) 1 ((j + 1) + (1 + ((j + 1) + (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1))))))), h1,
    TM.run_add (M := headTM) (j + 1) (1 + ((j + 1) + (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1)))))), h2,
    TM.run_add (M := headTM) 1 ((j + 1) + (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1))))), h3,
    TM.run_add (M := headTM) (j + 1) (1 + (1 + (((j + 1) + 1) + ((j + 1) + 1)))), h4,
    TM.run_add (M := headTM) 1 (1 + (((j + 1) + 1) + ((j + 1) + 1))), h5,
    TM.run_add (M := headTM) 1 (((j + 1) + 1) + ((j + 1) + 1)), h6,
    TM.run_add (M := headTM) ((j + 1) + 1) ((j + 1) + 1), h7, h8,
    rep_cons_append j hm (hz :: (List.replicate j hw ++ hw :: (hs :: B))),
    rep_cons_append j hw (hs :: B)]

/-- `cfH` 形态的收尾（右带可为空）。 -/
theorem final_all (k : ℕ) (B : List ΓH) (R0 : List ΓH) (h : ∀ b ∈ R0, b ≠ hm) :
    headTM.run (4 * k + 6)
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
      headTM.run (2 * p * p + 7 * p + 4 * k * p + 4 * k + 6)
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
    rw [TM.run_add (M := headTM) (4 * k + 5)
        (2 * p' * p' + 7 * p' + 4 * (k + 1) * p' + 4 * (k + 1) + 6),
      loop_iter_cf k (List.replicate p' hx) B R0 h,
      show k + (p' + 1) = (k + 1) + p' from by omega,
      show R0.drop (p' + 1) = (R0.drop 1).drop p' from by
        rw [List.drop_drop, Nat.add_comm]]
    exact ih (k + 1) B (R0.drop 1) (fun b hb => h b (mem_drop hb))

/-- **主循环（从 0 起）**：`z` 块 `N` 格、`rest` 无 `hm` 时，`2N²+7N+6` 步停机。 -/
theorem loop_main (N : ℕ) (B : List ΓH) (R0 : List ΓH) (h : ∀ b ∈ R0, b ≠ hm) :
    headTM.run (2 * N * N + 7 * N + 6)
      (cfH 2 (hz :: (List.replicate N hx ++ (hs :: B))) R0)
      = cfH 9 (List.replicate N hm ++ (hz :: (List.replicate N hw ++ (hs :: B)))) (R0.drop N) := by
  simpa using loop_main_aux N 0 B R0 h

/-! ## 与纯函数层对齐（已证） -/

/-- **与 `Tape.readHeader` 一致**：头部三段读回来就是 `(S, z, rest)`。 -/
theorem headTM_pure (S : ℕ) (z rest : List Bool) :
    Tape.readHeader (CodeBits.unary S ++ (CodeBits.unary z.length ++ (z ++ rest)))
      = some (S, z, rest) :=
  Tape.readHeader_append S z rest

/-! ## 11. 主规格：`phase1` ∘ `loop_main` -/

/-- 步数（与 `headTM_spec` 的算式逐字一致）。`S`、`n` 是两段的「额外」一元长度
（第一段 `o^(S+1)`、第二段 `o^(n+1)`，因为读头那格也属于段）。 -/
def headSteps (S n : ℕ) : ℕ :=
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
整机 `headSteps S n` 步停机，得到 `y^(S+1) hs hw^(n+1) z2 hm^(n+1) | R`。
唯一假设：`z` 块与 `R` 里没有 `hm`（标记符号）。 -/
theorem headTM_spec (S n : ℕ) (Z R : List ΓH) (hZ : Z.length = n + 1)
    (h : ∀ b ∈ Z ++ R, b ≠ hm) :
    headTM.run (headSteps S n)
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
  have hph : headTM.run ((S + 1 + 1) + (n + 1 + 1))
      ⟨0, [], ho, List.replicate S ho ++ hz :: (ho :: (List.replicate n ho ++ hz :: (Z ++ R)))⟩
      = cfH 2 (hz :: (List.replicate (n + 1) hx ++ (hs :: List.replicate (S + 1) hy)))
          (Z ++ R) := by
    rw [phase1 S n [] (Z ++ R), rep_cons_append n hx (hs :: (List.replicate S hy ++ [hy])),
      rep_cons_append S hy [], List.append_nil]
  rw [headSteps, hinp,
    TM.run_add (M := headTM) ((S + 1 + 1) + (n + 1 + 1)) (2 * (n + 1) * (n + 1) + 7 * (n + 1) + 6),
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
theorem headTM_decodes (S n : ℕ) (Z : List ΓH) (r : ΓH) (rs : List ΓH)
    (hZ : Z.length = n + 1) (h : ∀ b ∈ Z ++ (r :: rs), b ≠ hm) :
    decHead (tapeBits (headTM.run (headSteps S n)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
        (List.replicate (n + 1) ho ++ hz :: (Z ++ (r :: rs)))))))
      = some (S, n + 1, r :: rs) := by
  rw [headTM_spec S n Z (r :: rs) hZ h, tapeBits_cons, rev_left]
  simpa using decHead_spec S n (r :: rs) (fun b hb => h b (by simp [hb]))

/-- **解码收口（`rest` 为空）**：读头停在填充空白上，解码末尾看到一格空白。 -/
theorem headTM_decodes_nil (S n : ℕ) (Z : List ΓH) (hZ : Z.length = n + 1)
    (h : ∀ b ∈ Z, b ≠ hm) :
    decHead (tapeBits (headTM.run (headSteps S n)
      (cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
        (List.replicate (n + 1) ho ++ hz :: (Z ++ []))))))
      = some (S, n + 1, [hz]) := by
  rw [headTM_spec S n Z [] (by simpa using hZ) (by simpa using h), tapeBits_nil, rev_left]
  simpa [List.cons_append, List.append_assoc] using decHead_spec S n [hz] (by simp [hz_ne_hm])

/-! ## 14. Bool 层：输入串 → 输出串 -/

/-- `headTM.init` 在真实输入串上的形态。输入 = `unary (S+1) ++ unary (n+1) ++ z ++ rest`。 -/
theorem init_eq (S n : ℕ) (z rest : List Bool) :
    headTM.init (CodeBits.unary (S + 1) ++ (CodeBits.unary (n + 1) ++ (z ++ rest)))
      = cfH 0 [] (List.replicate (S + 1) ho ++ hz ::
          (List.replicate (n + 1) ho ++ hz :: (z.map inpB ++ rest.map inpB))) := by
  have h1 : CodeBits.unary (S + 1) ++ (CodeBits.unary (n + 1) ++ (z ++ rest))
      = true :: (List.replicate S true ++ false ::
          (List.replicate (n + 1) true ++ false :: (z ++ rest))) := by
    simp [CodeBits.unary, List.replicate_succ, List.cons_append, List.append_assoc]
  rw [h1, TM.init]
  simp [headTM, cfH, inpB, List.map_replicate, List.replicate_succ, List.cons_append,
    List.append_assoc]

/-- **整机运行（Bool 层输入）**：`unary (S+1) ++ unary (n+1) ++ z ++ rest`。 -/
theorem headTM_run_bool (S n : ℕ) (z rest : List Bool) (hlen : z.length = n + 1) :
    headTM.run (headSteps S n)
      (headTM.init (CodeBits.unary (S + 1) ++ (CodeBits.unary (n + 1) ++ (z ++ rest))))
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
  rw [headTM_spec S n (z.map inpB) (rest.map inpB) hZm hmem]

/-- **与纯函数 `readHeader` 对齐**：机器解码出的 `(S, |z|)` = 纯函数读出的 `(S+1, |z|)` 各减哨兵。 -/
theorem headTM_decodes_pure (S n : ℕ) (z rest : List Bool) (hlen : z.length = n + 1) :
    (decHead (tapeBits (headTM.run (headSteps S n)
      (headTM.init (CodeBits.unary (S + 1) ++ (CodeBits.unary (n + 1) ++ (z ++ rest))))))).map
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
    rw [headTM_decodes_nil S n (z.map inpB) hZm (fun b hb => hmem b (by simp [hb])),
      ← hlen, Tape.readHeader_append]
    simp [hlen]
  | cons r rs =>
    rw [init_eq]
    simp only [List.map_cons]
    rw [headTM_decodes S n (z.map inpB) (inpB r) (List.map inpB rs) hZm
        (fun b hb => hmem b (by simp [hb])), ← hlen, Tape.readHeader_append]
    simp [hlen]

end HeadTM
end PvsNP

#print axioms PvsNP.HeadTM.st_chk
#print axioms PvsNP.HeadTM.st_bk2_mark
#print axioms PvsNP.HeadTM.st_re2_stop
#print axioms PvsNP.HeadTM.rep_cons_append
#print axioms PvsNP.HeadTM.rep_add
#print axioms PvsNP.HeadTM.walk_lk
#print axioms PvsNP.HeadTM.walk_eat
#print axioms PvsNP.HeadTM.walk_bk
#print axioms PvsNP.HeadTM.walk_bk2
#print axioms PvsNP.HeadTM.walk_ret
#print axioms PvsNP.HeadTM.walk_re2
#print axioms PvsNP.HeadTM.ret_run
#print axioms PvsNP.HeadTM.re2_run
#print axioms PvsNP.HeadTM.scan1
#print axioms PvsNP.HeadTM.scan2
#print axioms PvsNP.HeadTM.phase1
#print axioms PvsNP.HeadTM.headTM_pure
#print axioms PvsNP.HeadTM.rep_shift
#print axioms PvsNP.HeadTM.eat_run
#print axioms PvsNP.HeadTM.bk_run
#print axioms PvsNP.HeadTM.mark_run
#print axioms PvsNP.HeadTM.loop_iter
#print axioms PvsNP.HeadTM.loop_iter_cf
#print axioms PvsNP.HeadTM.final_zero
#print axioms PvsNP.HeadTM.final_succ
#print axioms PvsNP.HeadTM.final_all
#print axioms PvsNP.HeadTM.mem_drop
#print axioms PvsNP.HeadTM.loop_main_aux
#print axioms PvsNP.HeadTM.loop_main
#print axioms PvsNP.HeadTM.headTM_spec
#print axioms PvsNP.HeadTM.tapeBits
#print axioms PvsNP.HeadTM.rev_left
#print axioms PvsNP.HeadTM.decHead_spec
#print axioms PvsNP.HeadTM.headTM_decodes
#print axioms PvsNP.HeadTM.headTM_decodes_nil
#print axioms PvsNP.HeadTM.tapeBits_cons
#print axioms PvsNP.HeadTM.skipM_rep
#print axioms PvsNP.HeadTM.init_eq
#print axioms PvsNP.HeadTM.headTM_run_bool
#print axioms PvsNP.HeadTM.headTM_decodes_pure
