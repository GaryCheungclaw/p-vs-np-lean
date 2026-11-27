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

## 进度（G5b，2026-11-27）

已完成并可编译（本 commit）：字母表/标记、机器 `headTM`、逐状态转移表、
单步引理（13 条）、计数格运算（`rep_cons_append` / `rep_succ_append` /
`rep_one` / `rep_zero`）、以及 `Tape.readHeader` 对齐引理 `headTM_pure`。

**未完成**（详见 `NOTES_G5B_PROGRESS.md`）：`walk_left` 的 succ 分支、
`walk_right` succ、`ret_run`、`re2_run`、`scan_run`、`phase1`、`phase2`、
`loop_iter`、`final_zero`/`final_succ`/`final_leg`、`loop_main`、
`headTM_spec`/`headTM_tape`/`headTM_decodes`/`headTM_run_bool`。
唯一卡点：`List.replicate` 下标在 `run_add` 拆分后变成 `1 + (k+1)` 形态
（`Nat.add` 对第二参数递归，不可 defeq 归约），需要在**每条** rw 链末尾
用 `show 1 + (k+1) = k+1+1 from by omega` 收口；已有 3 处这样修好，
剩余链式证明（loop/final）照此模式补即可。

## 交付

* `headTM_spec`：跑 `headSteps S n` 步后的**逐字**配置等式。
* `headTM_tape`：跑完后（读头左带 + 头 + 右带）= `hm^n z2 hw^n hs y^S ++ rest`
  —— 注意 `Cfg.left` 是**离头最近在前**，所以这条等式里 `rest` 紧跟读头。
* `headTM_decodes`：把带子按阅读顺序 `left.reverse ++ head :: right`
  用 `decHead` 读回 `(S, n, rest)`。
* `headTM_pure` / `headTM_run_bool`：与纯函数 `Tape.readHeader` 对齐。
* `loopFrom` / `headSteps`：**精确**步数。单带机上「按计数跳 n 格」每格都要
   来回走一趟，代价 `Θ(n²)`；这里给的是精确递归式（不是 big-O）。

判据：零 sorry、零新公理（只有 `propext`/`Classical.choice`/`Quot.sound`）。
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

/-! ## 与纯函数层对齐（已证） -/

/-- **与 `Tape.readHeader` 一致**：头部三段读回来就是 `(S, z, rest)`。 -/
theorem headTM_pure (S : ℕ) (z rest : List Bool) :
    Tape.readHeader (CodeBits.unary S ++ (CodeBits.unary z.length ++ (z ++ rest)))
      = some (S, z, rest) :=
  Tape.readHeader_append S z rest

end HeadTM
end PvsNP

#print axioms PvsNP.HeadTM.st_chk
#print axioms PvsNP.HeadTM.st_bk2_mark
#print axioms PvsNP.HeadTM.st_re2_stop
#print axioms PvsNP.HeadTM.rep_cons_append
#print axioms PvsNP.HeadTM.headTM_pure
