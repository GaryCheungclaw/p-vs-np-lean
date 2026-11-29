import PvsNP.CoeffStream

/-!
# D13：入口初始化桥 `initTM`（`PvsNP/InitBridge.lean`）

D12 交了取数机 `coeffTM`：入口形 `cfH 0 W (o^c ++ z :: rest)`。但流水线的真入口是
`roundIn a n L = cfH 0 L (hw^a ++ hx :: hw^n ++ [hz])`（寄存器布局，`hw`/`hx` 字母表）。
本文件造一台**转码机**把入口形变成取数机的流形，并把两段接起来。

## 1. 两遍扫描

```
roundIn a n L = cfH 0 L [ hw^a  hx  hw^n  hz ]
   ↓ 第一遍（右行改写）        hw ↦ o，hx ↦ z，终点 hz 掉头
cfH 1 (ho^{a-1} … )  ←  首格已打成 MARK（`hy`=acc 起头 / `hj`=零 acc 起头）
   ↓ 第二遍（左行归位）        跳过 o/z，撞 MARK 复原成 o/z 并回到状态 0
cfH 0 L (o^a ++ z :: (o^n ++ [hz]))      ← 正是 `coeffTM` 的入口流形
```

**为什么要 MARK**：`z` 就是空白 `hz`，左行归位时「空白」与「分隔符」不可分，扫不到边界。
所以在第一遍把流首格临时写成 `hy`/`hj`（=`MARKO`/`MARKZ`，记住首格原先是 `hw` 还是 `hx`），
归位撞上它就是流的左端；这也是本文件唯一新增的两个「符号用途」。

## 2. 交付

| 定理 | 内容 |
|---|---|
| `initBridge_run` | `run (2*(a+n)+3) (roundIn a n L) = cfH 0 L (o^a ++ z :: (o^n ++ [hz]))`（逐字） |
| `initBridge_steps` | 同上，步数写成 `2*(a+n)+3`（线性于 `a+n`，与 `L` 无关） |
| `readAll_run` | `k` 拍取数：`blocks cs` 流上跑 `k = cs.length` 个系数块，工作区累加成 `wsOf cs W` |
| `pipeline_run` | 初始化桥 + `k=2` 拍取数（系数 `a`、`n`），出口形显式 |
| `pipeline_run_one` | 初始化桥 + 单拍取数（只读第一块 `a`） |

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`（取数/迭代那侧沿用）。
-/

namespace PvsNP
namespace InitBridge

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn)

set_option maxHeartbeats 1000000

/-! ## 1. 两个标记符号（复用 `ΓH` 的既有格子） -/

/-- acc 块首格（原先是 `hw`）的临时标记。 -/
abbrev markO : ΓH := hy

/-- 零 acc（首格是 `hx`）的临时标记。 -/
abbrev markZ : ΓH := hj

/-! ## 2. 机器 -/

/-- 状态：`0` 打首格标记并起读，`1` 右行改写，`2` 左行归位，`4` 不用（停机哨）。 -/
def initδ : ℕ → ΓH → ℕ × ΓH × Dir
  | 0, g =>
      if g = hw then (1, markO, Dir.right)
      else if g = hx then (1, markZ, Dir.right)
      else (0, g, Dir.stay)                       -- 兜底：留在起始态（幂等）
  | 1, g =>
      if g = hw then (1, ho, Dir.right)
      else if g = hx then (1, hz, Dir.right)
      else (2, g, Dir.left)                       -- 终点 `hz`：掉头
  | 2, g =>
      if g = ho then (2, ho, Dir.left)
      else if g = hz then (2, hz, Dir.left)
      else if g = markO then (0, ho, Dir.stay)    -- 复原成 `o`
      else if g = markZ then (0, hz, Dir.stay)    -- 复原成 `z`
      else (0, g, Dir.stay)
  | _, g => (0, g, Dir.stay)

/-- 入口初始化转码机。 -/
def initTM : TM ℕ ΓH where
  start := 0
  accept := 4
  reject := 4
  blank := hz
  inp := fun b => if b then ho else hz
  δ := initδ

/-! ## 3. 单步引理（三个方向各一条通用件） -/

theorem initTM_δ0_hw : initTM.δ 0 hw = (1, markO, Dir.right) := by decide
theorem initTM_δ0_hx : initTM.δ 0 hx = (1, markZ, Dir.right) := by decide
theorem initTM_δ1_hw : initTM.δ 1 hw = (1, ho, Dir.right) := by decide
theorem initTM_δ1_hx : initTM.δ 1 hx = (1, hz, Dir.right) := by decide
theorem initTM_δ1_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hx) :
    initTM.δ 1 g = (2, g, Dir.left) := by
  simp [initTM, initδ, h1, h2]
theorem initTM_δ2_ho : initTM.δ 2 ho = (2, ho, Dir.left) := by decide
theorem initTM_δ2_hz : initTM.δ 2 hz = (2, hz, Dir.left) := by decide
theorem initTM_δ2_markO : initTM.δ 2 markO = (0, ho, Dir.stay) := by decide
theorem initTM_δ2_markZ : initTM.δ 2 markZ = (0, hz, Dir.stay) := by decide

/-- 通用右移一步（`cfH` 形式）。 -/
theorem step_right_gen (q q' : ℕ) (g a : ΓH) (L R : List ΓH)
    (hq : q ≠ 4) (hδ : initTM.δ q g = (q', a, Dir.right)) :
    initTM.step (⟨q, L, g, R⟩ : Cfg ℕ ΓH) = cfH q' (a :: L) R := by
  have hh : ¬ initTM.halted (⟨q, L, g, R⟩ : Cfg ℕ ΓH) := by
    simp only [TM.halted, initTM]; simp [hq]
  rw [TM.step, if_neg hh]
  dsimp only
  simp only [hδ]
  cases R <;> rfl

/-- 通用左移一步（显式 zipper 形式）。 -/
theorem step_left_gen (q q' : ℕ) (g a x : ΓH) (l R : List ΓH)
    (hq : q ≠ 4) (hδ : initTM.δ q g = (q', a, Dir.left)) :
    initTM.step (⟨q, x :: l, g, R⟩ : Cfg ℕ ΓH) = ⟨q', l, x, a :: R⟩ := by
  have hh : ¬ initTM.halted (⟨q, x :: l, g, R⟩ : Cfg ℕ ΓH) := by
    simp only [TM.halted, initTM]; simp [hq]
  rw [TM.step, if_neg hh]
  dsimp only
  simp only [hδ]
  simp [TM.move]

/-- 通用原地一步（`cfH` 形式）。 -/
theorem step_stay_gen (q q' : ℕ) (g a : ΓH) (L R : List ΓH)
    (hq : q ≠ 4) (hδ : initTM.δ q g = (q', a, Dir.stay)) :
    initTM.step (⟨q, L, g, R⟩ : Cfg ℕ ΓH) = cfH q' L (a :: R) := by
  have hh : ¬ initTM.halted (⟨q, L, g, R⟩ : Cfg ℕ ΓH) := by
    simp only [TM.halted, initTM]; simp [hq]
  rw [TM.step, if_neg hh]
  dsimp only
  simp only [hδ]
  rfl

theorem s0_hw (L R : List ΓH) :
    initTM.step (cfH 0 L (hw :: R)) = cfH 1 (markO :: L) R :=
  step_right_gen 0 1 hw markO L R (by decide) initTM_δ0_hw

theorem s0_hx (L R : List ΓH) :
    initTM.step (cfH 0 L (hx :: R)) = cfH 1 (markZ :: L) R :=
  step_right_gen 0 1 hx markZ L R (by decide) initTM_δ0_hx

theorem s1_hw (L R : List ΓH) :
    initTM.step (cfH 1 L (hw :: R)) = cfH 1 (ho :: L) R :=
  step_right_gen 1 1 hw ho L R (by decide) initTM_δ1_hw

theorem s1_hx (L R : List ΓH) :
    initTM.step (cfH 1 L (hx :: R)) = cfH 1 (hz :: L) R :=
  step_right_gen 1 1 hx hz L R (by decide) initTM_δ1_hx

theorem s2_ho (x : ΓH) (l R : List ΓH) :
    initTM.step ⟨2, x :: l, ho, R⟩ = ⟨2, l, x, ho :: R⟩ :=
  step_left_gen 2 2 ho ho x l R (by decide) initTM_δ2_ho

theorem s2_hz (x : ΓH) (l R : List ΓH) :
    initTM.step ⟨2, x :: l, hz, R⟩ = ⟨2, l, x, hz :: R⟩ :=
  step_left_gen 2 2 hz hz x l R (by decide) initTM_δ2_hz

theorem s2_markO (L R : List ΓH) :
    initTM.step (cfH 2 L (markO :: R)) = cfH 0 L (ho :: R) :=
  step_stay_gen 2 0 markO ho L R (by decide) initTM_δ2_markO

theorem s2_markZ (L R : List ΓH) :
    initTM.step (cfH 2 L (markZ :: R)) = cfH 0 L (hz :: R) :=
  step_stay_gen 2 0 markZ hz L R (by decide) initTM_δ2_markZ

theorem markZ_ne_markO : markZ ≠ markO := by decide

/-- 状态 2 上 MARKO → `o`（zipper 形式）。 -/
theorem z_markO (L R : List ΓH) :
    initTM.step (⟨2, L, markO, R⟩ : Cfg ℕ ΓH) = ⟨0, L, ho, R⟩ :=
  step_stay_gen 2 0 markO ho L R (by decide) initTM_δ2_markO

/-- 状态 2 上 MARKZ → `z`（zipper 形式）。 -/
theorem z_markZ (L R : List ΓH) :
    initTM.step (⟨2, L, markZ, R⟩ : Cfg ℕ ΓH) = ⟨0, L, hz, R⟩ :=
  step_stay_gen 2 0 markZ hz L R (by decide) initTM_δ2_markZ

/-! ## 4. 拼接小件 -/

theorem replicate_ho_cons (k : ℕ) (W : List ΓH) :
    List.replicate k ho ++ (ho :: W) = List.replicate (k + 1) ho ++ W := by
  rw [List.replicate_succ']
  simp

/-! ## 4b. 第一遍：右行改写一元块 -/

/-- `j` 个 `hw` 连续改写成 `ho`，左带累加，读头停在剩余部分。 -/
theorem s1_run (j : ℕ) (L R : List ΓH) :
    initTM.run j (cfH 1 L (List.replicate j hw ++ R))
      = cfH 1 (List.replicate j ho ++ L) R := by
  induction j generalizing L with
  | zero => simp [TM.run, cfH]
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, TM.run, s1_hw, ih (ho :: L),
      replicate_ho_cons]

/-- 状态 `1` 撞终点 `hz`：掉头（左侧非空）。 -/
theorem s1_hz (x : ΓH) (l R : List ΓH) :
    initTM.step (⟨1, x :: l, hz, R⟩ : Cfg ℕ ΓH) = ⟨2, l, x, hz :: R⟩ :=
  step_left_gen 1 2 hz hz x l R (by decide)
    (initTM_δ1_other hz (by decide) (by decide))

/-! ## 5. 第二遍：左行归位（两条，zipper 形式） -/

theorem run_cat (a b : ℕ) (X : Cfg ℕ ΓH) :
    initTM.run (a + b) X = initTM.run b (initTM.run a X) :=
  TM.run_add (M := initTM) a b X

theorem run_one' (X : Cfg ℕ ΓH) : initTM.run 1 X = initTM.step X := rfl

theorem run_two (X : Cfg ℕ ΓH) :
    initTM.run 2 X = initTM.step (initTM.step X) := rfl

/-- 从状态 `2`（读头在某个 `o`/`z` 上、左侧是待扫的 `ws`，`ws` 再往左是 MARK `m`）
走 `|ws|+2` 步：扫过 `ws`、复原 `m`、回到状态 `0`。 -/
theorem s2_walk (ws : List ΓH) (m g0 : ΓH) (L R : List ΓH)
    (hws : ∀ g ∈ ws, g = ho ∨ g = hz) (hg0 : g0 = ho ∨ g0 = hz)
    (hm : m = markO ∨ m = markZ) :
    initTM.run (ws.length + 2) (⟨2, ws ++ m :: L, g0, R⟩ : Cfg ℕ ΓH)
      = ⟨0, L, (if m = markO then ho else hz), List.reverse ws ++ g0 :: R⟩ := by
  induction ws generalizing g0 R with
  | nil =>
    rw [show ([] : List ΓH).length + 2 = 2 from rfl, run_two]
    simp only [List.nil_append]
    cases hg0 with
    | inl h =>
      subst h
      rw [s2_ho m L R]
      cases hm with
      | inl h => subst h; rw [z_markO]; simp
      | inr h => subst h; rw [z_markZ]; simp [markZ_ne_markO]
    | inr h =>
      subst h
      rw [s2_hz m L R]
      cases hm with
      | inl h => subst h; rw [z_markO]; simp
      | inr h => subst h; rw [z_markZ]; simp [markZ_ne_markO]
  | cons w ws' ih =>
    have hw' : w = ho ∨ w = hz := hws w List.mem_cons_self
    have hws' : ∀ g ∈ ws', g = ho ∨ g = hz :=
      fun g hg => hws g (List.mem_cons_of_mem _ hg)
    rw [show (w :: ws').length + 2 = (ws'.length + 2) + 1 from by simp, TM.run]
    have hstep : initTM.step (⟨2, (w :: ws') ++ m :: L, g0, R⟩ : Cfg ℕ ΓH)
        = ⟨2, ws' ++ m :: L, w, g0 :: R⟩ := by
      simp only [List.cons_append]
      cases hg0 with
      | inl h => subst h; exact s2_ho w (ws' ++ m :: L) R
      | inr h => subst h; exact s2_hz w (ws' ++ m :: L) R
    rw [hstep, ih w (g0 :: R) hws' hw']
    simp [List.reverse_cons]

/-- 从状态 `1` 撞终点 `hz` 起，`|ws|+2` 步内完成掉头 + 归位 + 复原。 -/
theorem s1_terminal (ws : List ΓH) (m : ΓH) (L R : List ΓH)
    (hws : ∀ g ∈ ws, g = ho ∨ g = hz) (hm : m = markO ∨ m = markZ) :
    initTM.run (ws.length + 2) (⟨1, ws ++ m :: L, hz, R⟩ : Cfg ℕ ΓH)
      = ⟨0, L, (if m = markO then ho else hz), List.reverse ws ++ hz :: R⟩ := by
  cases ws with
  | nil =>
    rw [show ([] : List ΓH).length + 2 = 2 from rfl, run_two]
    simp only [List.nil_append]
    rw [s1_hz m L R]
    cases hm with
    | inl h => subst h; rw [z_markO]; simp
    | inr h => subst h; rw [z_markZ]; simp [markZ_ne_markO]
  | cons w ws' =>
    have hw' : w = ho ∨ w = hz := hws w List.mem_cons_self
    have hws' : ∀ g ∈ ws', g = ho ∨ g = hz :=
      fun g hg => hws g (List.mem_cons_of_mem _ hg)
    rw [show (w :: ws').length + 2 = (ws'.length + 2) + 1 from by simp, TM.run,
      show (⟨1, (w :: ws') ++ m :: L, hz, R⟩ : Cfg ℕ ΓH)
        = ⟨1, w :: (ws' ++ m :: L), hz, R⟩ from rfl,
      s1_hz w (ws' ++ m :: L) R, s2_walk ws' m w L (hz :: R) hws' hw' hm]
    simp [List.reverse_cons]

theorem mem_rep_ho {n : ℕ} {g : ΓH} (h : g ∈ List.replicate n ho) : g = ho := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [List.replicate_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih h

theorem all_ho_hz_rep (n : ℕ) :
    ∀ g ∈ List.replicate n ho, g = ho ∨ g = hz :=
  fun g hg => Or.inl (mem_rep_ho hg)

theorem all_ho_hz_mix (n k : ℕ) :
    ∀ g ∈ List.replicate n ho ++ hz :: List.replicate k ho, g = ho ∨ g = hz := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact Or.inl (mem_rep_ho h)
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (mem_rep_ho h)

/-! ## 7. `initBridge_run`：入口形 → 流形 -/

/-- **`initBridge_run`**：`roundIn a n L` 经 `2*(a+n)+3` 步转成取数机的入口流形。
逐字：左带 `L` 一格未动，右带 `o^a z (o^n z)`。 -/
theorem initBridge_run (a n : ℕ) (L : List ΓH) :
    initTM.run (2 * (a + n) + 3) (roundIn a n L)
      = cfH 0 L (List.replicate a ho ++ hz :: (List.replicate n ho ++ [hz])) := by
  cases a with
  | zero =>
    rw [show roundIn 0 n L
          = cfH 0 L (hx :: (List.replicate n hw ++ [hz])) from by simp [roundIn]]
    rw [show 2 * (0 + n) + 3 = 1 + (n + ((List.replicate n ho).length + 2)) from by
      rw [List.length_replicate]; omega]
    rw [run_cat 1 (n + ((List.replicate n ho).length + 2)), run_one', s0_hx,
      run_cat n ((List.replicate n ho).length + 2), s1_run n (markZ :: L) [hz]]
    simp only [cfH_cons]
    rw [s1_terminal (List.replicate n ho) markZ L [] (all_ho_hz_rep n) (Or.inr rfl)]
    simp [markZ_ne_markO, List.reverse_replicate, List.replicate_succ, List.cons_append, cfH]
  | succ a' =>
    rw [show roundIn (a' + 1) n L
          = cfH 0 L (hw :: (List.replicate a' hw ++ hx :: (List.replicate n hw ++ [hz])))
          from by simp [roundIn, List.replicate_succ]]
    rw [show 2 * (a' + 1 + n) + 3
          = 1 + (a' + (1 + (n + ((List.replicate n ho ++ hz :: List.replicate a' ho).length + 2))))
          from by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.nil_append]
        omega]
    rw [run_cat 1 _,
      run_one', s0_hw,
      run_cat a' _, s1_run a' (markO :: L) _,
      run_cat 1 _, run_one', s1_hx,
      run_cat n _, s1_run n _ _]
    simp only [cfH_cons]
    rw [show (List.replicate n ho ++ hz :: (List.replicate a' ho ++ markO :: L))
          = (List.replicate n ho ++ hz :: List.replicate a' ho) ++ (markO :: L) from by
        simp [List.append_assoc]]
    rw [s1_terminal (List.replicate n ho ++ hz :: List.replicate a' ho) markO L []
      (all_ho_hz_mix n a') (Or.inl rfl)]
    simp [List.reverse_append, replicate_ho_cons, List.replicate_succ, List.cons_append, cfH]

/-- 步数展开版：`2*(a+n)+3` 就是线性闭式（与 `L` 无关）。 -/
theorem initBridge_steps (a n : ℕ) (L : List ΓH) :
    initTM.run (2 * (a + n) + 3) (roundIn a n L)
      = cfH 0 L (List.replicate a ho ++ hz :: (List.replicate n ho ++ [hz])) :=
  initBridge_run a n L

/-! ## 8. `decide` 小例 -/

example : initTM.run 3 (cfH 0 [] [hx, hz]) = cfH 0 [] [hz, hz] := by decide

example : initTM.run 5 (cfH 0 [] [hw, hx, hz]) = cfH 0 [] [ho, hz, hz] := by decide

example : initTM.run 9 (cfH 0 [] [hw, hw, hx, hw, hz])
    = cfH 0 [] [ho, ho, hz, ho, hz] := by decide

example : initTM.run 7 (cfH 0 [] [hx, hw, hw, hz])
    = cfH 0 [] [hz, ho, ho, hz] := by decide

/-! ## 9. k 拍取数：`readAll` -/

/-- 系数列表的流形（`c` 格 `o` + 一个分隔符 `z`）。 -/
def blocks : List ℕ → List ΓH
  | [] => []
  | c :: cs => List.replicate c ho ++ hz :: blocks cs

/-- 取完前面若干系数后的工作区（后读的在外层）。 -/
def wsOf : List ℕ → List ΓH → List ΓH
  | [], W => W
  | c :: cs, W => wsOf cs ((CoeffStream.hread :: List.replicate c hw) ++ W)

/-- 一步归位机：`δ _ g = (0, g, stay)`，把任意状态拨回起始态 `0`（不动带子）。 -/
def rearmTM : TM ℕ ΓH where
  start := 0
  accept := 0
  reject := 0
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun _ g => (0, g, Dir.stay)

theorem rearmTM_run_one (X : Cfg ℕ ΓH) :
    rearmTM.run 1 X = ⟨0, X.left, X.head, X.right⟩ := by
  obtain ⟨s, l, a, r⟩ := X
  by_cases h : s = 0
  · subst h; simp [TM.run, TM.step, TM.halted, rearmTM]
  · have hh : ¬ rearmTM.halted (⟨s, l, a, r⟩ : Cfg ℕ ΓH) := by
      simp only [TM.halted, rearmTM]; simp [h]
    rw [TM.run, TM.step, if_neg hh]
    dsimp only
    rfl

theorem rearm_run_cfH (W rest : List ΓH) :
    rearmTM.run 1 (cfH 2 W rest) = cfH 0 W rest := by
  rw [rearmTM_run_one]
  cases rest <;> rfl

/-- `k` 拍取数（每拍：`c+1` 步取块 + 1 步归位）。 -/
def readAllTM : List ℕ → Cfg ℕ ΓH → Cfg ℕ ΓH
  | [], X => X
  | c :: cs, X => readAllTM cs (rearmTM.run 1 (CoeffStream.coeffTM.run (c + 1) X))

/-- **`readAll_run`**：`blocks cs` 流上跑 `k = cs.length` 拍，工作区累加成 `wsOf cs W`，
流剩下 `rest` 一格未动、状态为 `0`（可继续下一段）。 -/
theorem readAll_run (cs : List ℕ) (W rest : List ΓH) :
    readAllTM cs (cfH 0 W (blocks cs ++ rest)) = cfH 0 (wsOf cs W) rest := by
  induction cs generalizing W with
  | nil => simp [readAllTM, blocks, wsOf, cfH]
  | cons c cs ih =>
    have hblocks : blocks (c :: cs) ++ rest
        = List.replicate c ho ++ hz :: (blocks cs ++ rest) := by
      simp [blocks, List.cons_append]
    rw [readAllTM, hblocks]
    have hread : CoeffStream.coeffTM.run (c + 1)
        (cfH 0 W (List.replicate c ho ++ hz :: (blocks cs ++ rest)))
        = cfH 2 (CoeffStream.hread :: List.replicate c hw ++ W) (blocks cs ++ rest) :=
      CoeffStream.coeffTM_run W c (blocks cs ++ rest)
    rw [hread, rearm_run_cfH]
    exact ih (CoeffStream.hread :: List.replicate c hw ++ W)

/-! ## 10. `pipeline_run`：初始化桥 + 取数 -/

/-- **`pipeline_run_one`**：初始化桥 + 单拍取数（只吃第一块 `a`）。 -/
theorem pipeline_run_one (a n : ℕ) (L : List ΓH) :
    CoeffStream.coeffTM.run (a + 1) (initTM.run (2 * (a + n) + 3) (roundIn a n L))
      = cfH 2 (CoeffStream.hread :: (List.replicate a hw ++ L)) (List.replicate n ho ++ [hz]) := by
  rw [initBridge_run, CoeffStream.coeffTM_run_steps]

/-- **`pipeline_run`**：初始化桥 + `k=2` 拍取数（系数 `a`、`n`），出口显式。 -/
theorem pipeline_run (a n : ℕ) (L : List ΓH) :
    readAllTM [a, n] (initTM.run (2 * (a + n) + 3) (roundIn a n L))
      = cfH 0 ((CoeffStream.hread :: List.replicate n hw)
          ++ ((CoeffStream.hread :: List.replicate a hw) ++ L)) [] := by
  rw [initBridge_run]
  have hb : blocks [a, n] ++ []
      = List.replicate a ho ++ hz :: (List.replicate n ho ++ [hz]) := by
    simp [blocks]
  rw [← hb, readAll_run]
  rfl

/-- 小例：`a=1, n=0`，初始化 + 单拍取数。 -/
example : CoeffStream.coeffTM.run 2 (initTM.run 5 (cfH 0 [] [hw, hx, hz]))
    = cfH 2 [CoeffStream.hread, hw] [hz] := by decide

end InitBridge
end PvsNP
