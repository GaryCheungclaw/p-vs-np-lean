import PvsNP.LayoutSegH

/-!
# `ReemitH`：重发机 `reemitTM` —— 按给定次序把源区的段逐段重写到目标区

上一棒（`PvsNP/LayoutSegH.lean`）的取舍结论（`NOTES_LAYOUTSEG_PLAN.md` §2）：
9 段重排走「重发机 B」——**按目标序读一段、写一段**到新区域，一台机一趟扫完，
次序由「写到哪」决定（`swapSegTM` 留作「只差一两格」时的补丁）。

本文件交这台机 + **一格重发**（`round_ge`，两分支全证）；整段重发（`copy_run`）与两段交换形（待建/下一棒）
本轮**待建**，配方与已写好的尾巴见 `NOTES_REEMIT_PLAN.md` §3/§4。

## §0 带上布局（单段重发）

```
hx  ho^n  |  hz  |  hz^(n+1)  |  hx   D
└─ 源区 ─┘  ↑定界   └─ 目标区 ─┘  ↑墙
```

* 源区：`ho^n`（`n` 个 `ho`），紧跟一个定界 `hz`；
* 目标区：`n+1` 个空白（`hz`，末尾那个留给新段的定界），再一堵墙 `hx`。

**出口**：源区被吃掉（整块变空白），目标区成为 `ho^n hz`：

```
hx  hz^(n+1)  |  ho^n  hz  |  hx  D
```

⇒ 源区**吃掉**（不是原地不动）——这是本文件的选择，写清在此；
要「源区不动」的版本须给读过的格子打标记（`hm`）再扫一遍还原，
配方见 `NOTES_REEMIT_PLAN.md` §4。

## §1 手法：一格一格地「吃 + 渡」

段是 `ho` 串，带上唯一有位置信息的是定界 `hz`。所以「读一段 = 数 `ho` 个数 + 写
`ho^n` `hz` 到新位置」最省的做法是**逐格摆渡**：读一格（吃掉它）→ 走到目标区末尾
（目标区的终点 = 「第一个空白」）→ 写一个 `ho` → 走回来。

不用计数器、不用符号缓冲（状态只装相位），代价是每格一个来回。

**回程怎么找得到读头游标**？靠「吃掉」本身当标记：源区左边是**已吃的空白**、
右边是**未读的 `ho`**，两者之间就是游标（从右边走过来，第一个非 `ho`；从左边走过去，
第一个 `ho`）。所以扫描规则全是「`ho` 就继续、`hz` 就转向」——两种符号就够。

## §2 相位（状态 `0..5`，`9` accept / `10` reject）

| 相 | 干什么 | 遇 `ho` | 遇 `hz` |
|---|---|---|---|
| 0 | 游标 | 吃掉（写 `hz`），转 1 | 全吃光了 ⇒ accept |
| 1 | 离开被吃的格 | — | 向右一格，转 2 |
| 2 | 扫过源区剩余 `ho` | 右 | 到定界 ⇒ 右一格（进目标区），转 3 |
| 3 | 扫过目标区已写的 `ho` | 右 | 到第一个空白 ⇒ **写 `ho`**、左一格，转 4 |
| 4 | 扫回定界 | 左 | 定界 ⇒ 左一格，转 5 |
| 5 | 扫回游标 | 左 | 到已吃的空白 ⇒ 右一格，转 0 |

## 交付（零 sorry、零 admit）

* `reemitTM` / `reemitδ` / 10 条单步（`p0_eat … p5_hz`）/ 4 条扫描（`skip2…skip5`）；
* `atSrc` / `atDone` / `roundCost` / **`round_ge`**（一格重发，`v ≥ 2` 两分支全证）；
* 平整件：`rh_rep_cons` / `rh_rep_cons'` / `rh_cs` / `run_zero` / `run_one` / `tapeStr`。

**未交（本轮）**：

1. `round_last`（`v = 1` 最后一格）→ `allSteps` / `copyAll_run` / `reemitIn` / `reemitOut` /（待建/下一棒）
   `copy_run` / `copy_tape_out` / 2 个 `decide`（即 ①）。这几件已经写好，但 `round_last` 的（待建/下一棒）
   中间格局还差一格 `hz` 配平没调通（纯手抄错位，非设计问题）。**源码存在
   `scratch/ReemitH_tail_20261129.txt`（从 `round_last` 到文件尾，逐字保留）**，下一棒把（待建）
   那几处 `hz ::` 对齐就能接着跑。
2. 两段交换形 `reemitTwo_run`（`A B ↦ B A`，即 ②）：本机的「写」次序 = 「读」次序（都从左往右），（待建/下一棒）
   换序必须**从右往左读**源区，而那要求被吃掉的格子留**等长标记** `hm`（否则已吃区与定界同为
   `hz`，走不回游标），再在收尾把 `hm` 扫回 `hz`。配方与相位表见 `NOTES_REEMIT_PLAN.md` §4。

> 配平踩的坑（值得记）：`List.append` 结合律**不是**定义相等，`simpa` / `convert` 都拿
> 结构字面量 `{ state := …, left := … }` 里的 `++` 没办法；**能用的是 `rw`**（纯语法、能钻
> 进结构字面量），或把 `have` 的型逐字写成引理给出的形状。本文件先用 `rw [List.append_assoc]`
> 把目标右嵌套、再用 `simp only … at hstep` 把引理侧右嵌套，两边对上才 `exact`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ReemitH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## 0. 共用小件 -/

/-- 带串（与 `UniformCell.tapeStr` 同一口径）。 -/
abbrev tapeStr {Q : Type} (c : Cfg Q ΓH) : List ΓH :=
  UniformCell.tapeStr c

/-- 一格拼接（复用 `UniformCell` 的那条）。 -/
theorem rh_rep_cons (k : ℕ) (μ : ΓH) (L : List ΓH) :
    List.replicate k μ ++ μ :: L = List.replicate (k + 1) μ ++ L :=
  UniformCell.cs_rep_cons k μ L

/-- 反向那一格（`μ :: (rep ++ L) ⇒ rep ++ μ :: L`，配平用）。 -/
theorem rh_rep_cons' (k : ℕ) (μ : ΓH) (L : List ΓH) :
    μ :: (List.replicate k μ ++ L) = List.replicate k μ ++ μ :: L :=
  (rh_rep_cons k μ L).symm

/-- `++` 左结合 ⇒ `a ++ b :: X ++ Y` 改写成 `a ++ b :: (X ++ Y)`（配平用）。 -/
theorem rh_cs (A : List ΓH) (b : ΓH) (X : List ΓH) (Y : List ΓH) :
    A ++ b :: X ++ Y = A ++ b :: (X ++ Y) := by
  simp only [List.append_assoc, List.cons_append]

/-! ## 1. 机器 -/

/-- 转移表（相位 `0..5`；`9` accept、`10` reject）。 -/
def reemitδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 0 then (if g = ho then (1, hz, Dir.stay) else (9, g, Dir.stay))
  else if s = 1 then (2, g, Dir.right)
  else if s = 2 then (if g = ho then (2, ho, Dir.right) else (3, hz, Dir.right))
  else if s = 3 then (if g = ho then (3, ho, Dir.right) else (4, ho, Dir.left))
  else if s = 4 then (if g = ho then (4, ho, Dir.left) else (5, hz, Dir.left))
  else if s = 5 then (if g = ho then (5, ho, Dir.left) else (0, hz, Dir.right))
  else (9, g, Dir.stay)

/-- **重发机**：一格一格把源区的段搬到目标区（源区吃掉）。 -/
def reemitTM : TM ℕ ΓH where
  start := 0
  accept := 9
  reject := 10
  blank := hz
  inp := inpB
  δ := reemitδ

/-- `run 1 = step`。 -/
theorem run_zero (c : Cfg ℕ ΓH) : reemitTM.run 0 c = c := rfl

theorem run_one (c : Cfg ℕ ΓH) : reemitTM.run 1 c = reemitTM.step c := by
  simp [TM.run]

/-! ## 2. 十条单步 -/

theorem p0_eat (L : List ΓH) (R : List ΓH) :
    reemitTM.step (⟨0, L, ho, R⟩ : Cfg ℕ ΓH) = ⟨1, L, hz, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

theorem p0_done (L : List ΓH) (R : List ΓH) :
    reemitTM.step (⟨0, L, hz, R⟩ : Cfg ℕ ΓH) = ⟨9, L, hz, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

theorem p1_right (g : ΓH) (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTM.step (⟨1, L, g, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, g :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

theorem p2_right (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTM.step (⟨2, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, ho :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

theorem p2_hz (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTM.step (⟨2, L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨3, hz :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

theorem p3_right (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTM.step (⟨3, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨3, ho :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

/-- 写一格：第一个空白上写 `ho`、读头左移（转相 4）。 -/
theorem p3_write (a : ΓH) (L' : List ΓH) (R : List ΓH) :
    reemitTM.step (⟨3, a :: L', hz, R⟩ : Cfg ℕ ΓH) = ⟨4, L', a, ho :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

theorem p4_left (a : ΓH) (L' : List ΓH) (R : List ΓH) :
    reemitTM.step (⟨4, a :: L', ho, R⟩ : Cfg ℕ ΓH) = ⟨4, L', a, ho :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

theorem p4_hz (a : ΓH) (L' : List ΓH) (R : List ΓH) :
    reemitTM.step (⟨4, a :: L', hz, R⟩ : Cfg ℕ ΓH) = ⟨5, L', a, hz :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

theorem p5_left (a : ΓH) (L' : List ΓH) (R : List ΓH) :
    reemitTM.step (⟨5, a :: L', ho, R⟩ : Cfg ℕ ΓH) = ⟨5, L', a, ho :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

theorem p5_hz (L : List ΓH) (b : ΓH) (R : List ΓH) :
    reemitTM.step (⟨5, L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨0, hz :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, reemitTM, reemitδ]

/-! ## 3. 四条扫描（`ho` 串整段跨过） -/

/-- 相 2 的扫描：读头压在源区 `ho` 上，右边还有 `k` 个 `ho`，扫到定界 `hz` 为止
（`k+1` 步：起点那个 `ho` 也算一格）。 -/
theorem skip2 (k : ℕ) (L : List ΓH) (R : List ΓH) :
    reemitTM.run (k + 1) (⟨2, L, ho, List.replicate k ho ++ hz :: R⟩ : Cfg ℕ ΓH)
      = ⟨2, List.replicate (k + 1) ho ++ L, hz, R⟩ := by
  induction k generalizing L with
  | zero => simp [TM.run, p2_right]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, TM.run,
      p2_right L ho (List.replicate k ho ++ hz :: R), ih (ho :: L)]
    simp [rh_rep_cons]

/-- 相 3 的扫描：读头压在目标区第一个 `ho` 上，右边还有 `k` 个 `ho`，扫到第一个空白为止
（`k` 步，落在最后一个已写 `ho` 上）。 -/
theorem skip3 (k : ℕ) (L : List ΓH) (c : ΓH) (R : List ΓH) :
    reemitTM.run k (⟨3, L, ho, List.replicate k ho ++ c :: R⟩ : Cfg ℕ ΓH)
      = ⟨3, List.replicate k ho ++ L, ho, c :: R⟩ := by
  induction k generalizing L with
  | zero => simp [TM.run]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, TM.run,
      p3_right L ho (List.replicate k ho ++ c :: R), ih (ho :: L)]
    simp [List.replicate_succ, rh_rep_cons]

/-- 相 4 的扫描：读头压在目标区最后一个 `ho` 上，左边还有 `k` 个 `ho`，扫到定界 `hz`
为止（`k+1` 步）。 -/
theorem skip4 (k : ℕ) (L : List ΓH) (R : List ΓH) :
    reemitTM.run (k + 1) (⟨4, List.replicate k ho ++ hz :: L, ho, R⟩ : Cfg ℕ ΓH)
      = ⟨4, L, hz, List.replicate (k + 1) ho ++ R⟩ := by
  induction k generalizing R with
  | zero => simp [TM.run, p4_left]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, TM.run,
      p4_left ho (List.replicate k ho ++ hz :: L) R, ih (ho :: R)]
    simp [rh_rep_cons]

/-- 相 5 的扫描：读头压在源区最后一个未读 `ho` 上，左边还有 `k` 个未读 `ho`，
扫到已吃的空白为止（`k+1` 步）。 -/
theorem skip5 (k : ℕ) (L : List ΓH) (R : List ΓH) :
    reemitTM.run (k + 1) (⟨5, List.replicate k ho ++ hz :: L, ho, R⟩ : Cfg ℕ ΓH)
      = ⟨5, L, hz, List.replicate (k + 1) ho ++ R⟩ := by
  induction k generalizing R with
  | zero => simp [TM.run, p5_left]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, TM.run,
      p5_left ho (List.replicate k ho ++ hz :: L) R, ih (ho :: R)]
    simp [rh_rep_cons]

/-! ## 4. 不变式：`atSrc`（游标格局）与 `atDone`（全吃完） -/

/-- **游标格局**：左边 `j` 格已吃（空白）+ 左墙；读头压在游标 `ho` 上；右边还有 `v-1`
个未读 `ho`，然后定界，然后目标区已写 `j` 个 `ho`，然后 `v+1` 个空白，然后右墙。
（`v` = 未读格数，含读头那格；`j` = 已吃 = 已写。） -/
def atSrc (v j : ℕ) (D : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, List.replicate j hz ++ [hx], ho,
    List.replicate (v - 1) ho ++ hz :: List.replicate j ho ++ List.replicate (v + 1) hz
      ++ hx :: D⟩

/-- **全吃完**：左边 `e` 格已吃 + 左墙，读头压在定界 `hz` 上，目标区 `ho^e`。 -/
def atDone (e : ℕ) (D : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, List.replicate e hz ++ [hx], hz, List.replicate e ho ++ hz :: hx :: D⟩

/-- 一格重发的步数（`ℕ` 截断减法，边界情形自动落到 `0`）。 -/
def roundCost (v j : ℕ) : ℕ :=
  1 + (1 + ((v - 1) + (1 + ((j + 1) + (j + (1 + ((v - 1) + 1)))))))

/-! ## 5. 一格重发 -/

/-- **一格重发（还能继续跑，`v ≥ 2`）**：`atSrc v j ↦ atSrc (v-1) (j+1)`。 -/
theorem round_ge (v j : ℕ) (D : List ΓH) (hv : 2 ≤ v) :
    reemitTM.run (roundCost v j) (atSrc v j D) = atSrc (v - 1) (j + 1) D := by
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 := ⟨v - 2, by omega⟩
  have hsub : v' + 2 - 1 = v' + 1 := by omega
  rw [hsub]
  cases j with
  | zero =>
    have hc : roundCost (v' + 2) 0
        = 1 + (1 + ((v' + 1) + (1 + (1 + (1 + ((v' + 1) + 1)))))) := by
      unfold roundCost; omega
    have hs : atSrc (v' + 2) 0 D
        = ⟨0, [hx], ho,
            List.replicate (v' + 1) ho ++ hz :: List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      unfold atSrc; simp
    have ht : atSrc (v' + 1) 1 D
        = ⟨0, hz :: [hx], ho,
            List.replicate v' ho ++ hz :: ho :: List.replicate (v' + 1 + 1) hz ++ hx :: D⟩ := by
      unfold atSrc; simp
    rw [hc, hs, ht]
    have e1 : reemitTM.run 1 (⟨0, [hx], ho,
        List.replicate (v' + 1) ho ++ hz :: List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨1, [hx], hz,
          List.replicate (v' + 1) ho ++ hz :: List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      rw [run_one]
      exact p0_eat [hx]
        (List.replicate (v' + 1) ho ++ hz :: List.replicate (v' + 2 + 1) hz ++ hx :: D)
    have e2 : reemitTM.run 1 (⟨1, [hx], hz,
        List.replicate (v' + 1) ho ++ hz :: List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨2, hz :: [hx], ho,
          List.replicate v' ho ++ hz :: List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact 
        p1_right hz [hx] ho
          (List.replicate v' ho ++ hz :: List.replicate (v' + 2 + 1) hz ++ hx :: D)
    have e3 : reemitTM.run (v' + 1) (⟨2, hz :: [hx], ho,
        List.replicate v' ho ++ hz :: List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨2, List.replicate (v' + 1) ho ++ hz :: [hx], hz,
          List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      have hstep := skip2 v' (hz :: [hx]) (List.replicate (v' + 2 + 1) hz ++ hx :: D)
      try simp only [List.append_assoc, List.cons_append] at hstep
      repeat rw [List.append_assoc]
      repeat rw [List.cons_append]
      exact hstep
    have e4 : reemitTM.run 1 (⟨2, List.replicate (v' + 1) ho ++ hz :: [hx], hz,
        List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨3, hz :: (List.replicate (v' + 1) ho ++ hz :: [hx]), hz,
          List.replicate (v' + 2) hz ++ hx :: D⟩ := by
      rw [List.replicate_succ]
      exact 
        p2_hz (List.replicate (v' + 1) ho ++ hz :: [hx]) hz
          (List.replicate (v' + 2) hz ++ hx :: D)
    have e5 : reemitTM.run 1 (⟨3, hz :: (List.replicate (v' + 1) ho ++ hz :: [hx]), hz,
        List.replicate (v' + 2) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨4, List.replicate (v' + 1) ho ++ hz :: [hx], hz,
          ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ := by
      rw [run_one]
      exact 
        p3_write hz (List.replicate (v' + 1) ho ++ hz :: [hx])
          (List.replicate (v' + 2) hz ++ hx :: D)
    have e6 : reemitTM.run 1 (⟨4, List.replicate (v' + 1) ho ++ hz :: [hx], hz,
        ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨5, List.replicate v' ho ++ hz :: [hx], ho,
          hz :: ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact 
        p4_hz ho (List.replicate v' ho ++ hz :: [hx])
          (ho :: List.replicate (v' + 2) hz ++ hx :: D)
    have e7 : reemitTM.run (v' + 1) (⟨5, List.replicate v' ho ++ hz :: [hx], ho,
        hz :: ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨5, [hx], hz,
          List.replicate (v' + 1) ho ++ hz :: ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ := by
      have hstep := skip5 v' [hx] (hz :: ho :: List.replicate (v' + 2) hz ++ hx :: D)
      try simp only [List.append_assoc, List.cons_append] at hstep
      repeat rw [List.append_assoc]
      repeat rw [List.cons_append]
      exact hstep
    have e8 : reemitTM.run 1 (⟨5, [hx], hz,
        List.replicate (v' + 1) ho ++ hz :: ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨0, hz :: [hx], ho,
          List.replicate v' ho ++ hz :: ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact 
        p5_hz [hx] ho
          (List.replicate v' ho ++ hz :: ho :: List.replicate (v' + 2) hz ++ hx :: D)
    rw [TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4, TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, e8]
  | succ j' =>
    have hc : roundCost (v' + 2) (j' + 1)
        = 1 + (1 + ((v' + 1) + (1 + (j' + (1 + (1 + ((j' + 1) + (1 + ((v' + 1) + 1))))))))) := by
      unfold roundCost; omega
    have hs : atSrc (v' + 2) (j' + 1) D
        = ⟨0, List.replicate (j' + 1) hz ++ [hx], ho,
            List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) ho
              ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      unfold atSrc; simp
    have ht : atSrc (v' + 1) (j' + 2) D
        = ⟨0, List.replicate (j' + 1 + 1) hz ++ [hx], ho,
            List.replicate v' ho ++ hz :: List.replicate (j' + 1 + 1) ho
              ++ List.replicate (v' + 1 + 1) hz ++ hx :: D⟩ := by
      unfold atSrc; simp
    rw [hc, hs, ht]
    have e1 : reemitTM.run 1 (⟨0, List.replicate (j' + 1) hz ++ [hx], ho,
        List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) ho
          ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨1, List.replicate (j' + 1) hz ++ [hx], hz,
          List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) ho
            ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      rw [run_one]
      exact p0_eat (List.replicate (j' + 1) hz ++ [hx])
        (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) ho
          ++ List.replicate (v' + 2 + 1) hz ++ hx :: D)
    have e2 : reemitTM.run 1 (⟨1, List.replicate (j' + 1) hz ++ [hx], hz,
        List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) ho
          ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨2, hz :: List.replicate (j' + 1) hz ++ [hx], ho,
          List.replicate v' ho ++ hz :: List.replicate (j' + 1) ho
            ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact 
        p1_right hz (List.replicate (j' + 1) hz ++ [hx]) ho
          (List.replicate v' ho ++ hz :: List.replicate (j' + 1) ho
            ++ List.replicate (v' + 2 + 1) hz ++ hx :: D)
    have e3 : reemitTM.run (v' + 1) (⟨2, hz :: List.replicate (j' + 1) hz ++ [hx], ho,
        List.replicate v' ho ++ hz :: List.replicate (j' + 1) ho
          ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨2, List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx], hz,
          List.replicate (j' + 1) ho ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      have hstep := skip2 v' (hz :: List.replicate (j' + 1) hz ++ [hx]) (List.replicate (j' + 1) ho ++ List.replicate (v' + 2 + 1) hz ++ hx :: D)
      try simp only [List.append_assoc, List.cons_append] at hstep
      repeat rw [List.append_assoc]
      repeat rw [List.cons_append]
      exact hstep
    have e4 : reemitTM.run 1 (⟨2, List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx], hz,
        List.replicate (j' + 1) ho ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨3, hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]), ho,
          List.replicate j' ho ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact 
        p2_hz (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]) ho
          (List.replicate j' ho ++ List.replicate (v' + 2 + 1) hz ++ hx :: D)
    have e5 : reemitTM.run j' (⟨3, hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]), ho,
        List.replicate j' ho ++ List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨3, List.replicate j' ho ++ hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]), ho,
          List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ := by
      have hstep := skip3 j' (hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx])) hz (List.replicate (v' + 2) hz ++ hx :: D)
      try simp only [List.append_assoc, List.cons_append] at hstep
      repeat rw [List.append_assoc]
      repeat rw [List.cons_append]
      exact hstep
    have e6 : reemitTM.run 1 (⟨3, List.replicate j' ho ++ hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]), ho,
        List.replicate (v' + 2 + 1) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨3, ho :: (List.replicate j' ho ++ hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx])), hz,
          List.replicate (v' + 2) hz ++ hx :: D⟩ := by
      rw [List.replicate_succ]
      exact 
        p3_right (List.replicate j' ho ++ hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]))
          hz (List.replicate (v' + 2) hz ++ hx :: D)
    have e7 : reemitTM.run 1 (⟨3, ho :: (List.replicate j' ho ++ hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx])), hz,
        List.replicate (v' + 2) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨4, List.replicate j' ho ++ hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]), ho,
          ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ := by
      rw [run_one]
      exact 
        p3_write ho (List.replicate j' ho ++ hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]))
          (List.replicate (v' + 2) hz ++ hx :: D)
    have e8 : reemitTM.run (j' + 1) (⟨4, List.replicate j' ho ++ hz :: (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]), ho,
        ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨4, List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx], hz,
          List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ := by
      have hstep := skip4 j' (List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx]) (ho :: List.replicate (v' + 2) hz ++ hx :: D)
      try simp only [List.append_assoc, List.cons_append] at hstep
      repeat rw [List.append_assoc]
      repeat rw [List.cons_append]
      exact hstep
    have e9 : reemitTM.run 1 (⟨4, List.replicate (v' + 1) ho ++ hz :: List.replicate (j' + 1) hz ++ [hx], hz,
        List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D⟩ : Cfg ℕ ΓH)
        = ⟨5, List.replicate v' ho ++ hz :: List.replicate (j' + 1) hz ++ [hx], ho,
          hz :: (List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D)⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact 
        p4_hz ho (List.replicate v' ho ++ hz :: List.replicate (j' + 1) hz ++ [hx])
          (List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D)
    have e10 : reemitTM.run (v' + 1) (⟨5, List.replicate v' ho ++ hz :: List.replicate (j' + 1) hz ++ [hx], ho,
        hz :: (List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D)⟩ : Cfg ℕ ΓH)
        = ⟨5, List.replicate (j' + 1) hz ++ [hx], hz,
          List.replicate (v' + 1) ho ++ hz :: (List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D)⟩ := by
      have hstep := skip5 v' (List.replicate (j' + 1) hz ++ [hx]) (hz :: (List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D))
      try simp only [List.append_assoc, List.cons_append] at hstep
      repeat rw [List.append_assoc]
      repeat rw [List.cons_append]
      exact hstep
    have e11 : reemitTM.run 1 (⟨5, List.replicate (j' + 1) hz ++ [hx], hz,
        List.replicate (v' + 1) ho ++ hz :: (List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D)⟩ : Cfg ℕ ΓH)
        = ⟨0, hz :: List.replicate (j' + 1) hz ++ [hx], ho,
          List.replicate v' ho ++ hz :: (List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D)⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact 
        p5_hz (List.replicate (j' + 1) hz ++ [hx]) ho
          (List.replicate v' ho ++ hz :: (List.replicate (j' + 1) ho ++ ho :: List.replicate (v' + 2) hz ++ hx :: D))
    rw [TM.run_add, e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4, TM.run_add, e5, TM.run_add, e6, TM.run_add, e7, TM.run_add, e8, TM.run_add, e9, TM.run_add, e10, e11]
    simp [List.replicate_succ, List.replicate_succ', List.cons_append, List.append_assoc, rh_rep_cons']

end ReemitH
end PvsNP
