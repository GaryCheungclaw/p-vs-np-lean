import PvsNP.UniformStepFetch

/-!
# P33 C5：`o` 块段 → 状态段搬运机 `segOut3TM`（`NOTES_P31_RUNTIME_FETCH` §7 缺口 1）

起点 `126bafb`。本文件只**新增**，不改任何已存在的 `.lean`。

## 机器在干什么

`fetch3H` 出口左带是 `o` 块段（`out3` 形：`hz` 隔开的 `ho` 块），`stepRTM` 入口左带是
状态段 `entryL n q q' = z · hw^q' · z · ho^(q+1) · z^n`。本文件造一台真机 `segOut3TM`
把「`q'` 块 + 旧状态块 + 长度计数区」搬成 `entryL`：

```
入口左带：z · ho^q' · z · ho^(q+1) · (hx^n ++ [hctr])       读头在段右侧任意格
出口左带：z · hw^q' · z · ho^(q+1) · z^(n+1)  =  entryL (n+1) q q'
```

* `q'` 块改写成 `hw`（新状态在带上「标记」形）；
* 旧状态块 `ho^(q+1)` 原样保留（`setStateFrom` 之后才擦成 `hz`）；
* 计数区 `hx^n ++ hctr` 改写成 `z^(n+1)`：**长度从头到尾在带上**，状态里不烧任何计数
  （`hx^n` 是 `fetch3H` 计数器 `hx^(len+1)` 的形状，`hctr` 是计数器哨兵）；
* 读头回到 `hs` 上停（`hs` 是「状态段右端」的哨兵，`stepRTM` 入口读头就压在 `hs`）。

步数闭式：`2·(hx 个数) + 2q + 2q' + 10`。

## 不能假装的地方（如实）

真正的 `out3 q' g' dcode X` 段里，`q'` 块**外侧**还有 `dcode`、`g'` 两个 `o` 块
（`out3 a b c` 的 `c` 在近端）。这两块的内容进 `entryL` 是进不去的（`entryL` 里只有
`q'`），它们要去右带的参数区（`regionRight W g' q' d`）。把那两块**删掉**意味着把整段
向读头方向挪 `dcode+g'+2` 格——那是「弃置区」那台机（§7 第 1 条的剩余部分），本机
不假装做它：本机的入口是**已经清掉那两块**的带形（`z · ho^q' · z · ho^(q+1) · 计数区`）。
`srcTrim` 一节把这件事写成显式断言，不藏。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace SegOut3

open PvsNP.HeadTM3
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.UniformStepWire
open PvsNP.SkipDyn (hctr)
open PvsNP.PrepSeqH (NoHaltG)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 1. 机器 -/

/-- 状态：`0` 写 `hs` 左行、`1` 过第一格 `z`、`2` 读 `q'` 块（`ho ↦ hw`）、
`3` 读旧状态块（原样）、`4` 数计数器（`hx ↦ hz`）、`5` 右行回 `hs`、`6` 停机。
全程只有 `6` 是停机态。 -/
def segOut3TM : TM ℕ ΓH where
  start := 0
  accept := 6
  reject := 6
  blank := hz
  inp := inpB
  δ := fun q g =>
    match q with
    | 0 => (1, hs, Dir.left)
    | 1 => (2, g, Dir.left)
    | 2 => if g = ho then (2, hw, Dir.left) else (3, g, Dir.left)
    | 3 => if g = ho then (3, ho, Dir.left) else (4, g, Dir.stay)
    | 4 => if g = hx then (4, hz, Dir.left) else (5, hz, Dir.right)
    | 5 => if g = hs then (6, hs, Dir.stay) else (5, g, Dir.right)
    | _ => (6, g, Dir.stay)

theorem hs_ne_ho : hs ≠ ho := by decide

theorem segOut3TM_accept : segOut3TM.accept = 6 := rfl
theorem segOut3TM_reject : segOut3TM.reject = 6 := rfl
theorem segOut3TM_blank : segOut3TM.blank = hz := rfl

/-! ## 2. 转移引理 -/

theorem d0 (g : ΓH) : segOut3TM.δ 0 g = (1, hs, Dir.left) := rfl

theorem d1 (g : ΓH) : segOut3TM.δ 1 g = (2, g, Dir.left) := rfl

theorem d2_ho : segOut3TM.δ 2 ho = (2, hw, Dir.left) := by simp [segOut3TM]

theorem d2_other (g : ΓH) (h : g ≠ ho) : segOut3TM.δ 2 g = (3, g, Dir.left) := by
  simp [segOut3TM, h]

theorem d3_ho : segOut3TM.δ 3 ho = (3, ho, Dir.left) := by simp [segOut3TM]

theorem d3_other (g : ΓH) (h : g ≠ ho) : segOut3TM.δ 3 g = (4, g, Dir.stay) := by
  simp [segOut3TM, h]

theorem d4_hx : segOut3TM.δ 4 hx = (4, hz, Dir.left) := by simp [segOut3TM]

theorem d4_other (g : ΓH) (h : g ≠ hx) : segOut3TM.δ 4 g = (5, hz, Dir.right) := by
  simp [segOut3TM, h]

theorem d5_hs : segOut3TM.δ 5 hs = (6, hs, Dir.stay) := by simp [segOut3TM]

theorem d5_other (g : ΓH) (h : g ≠ hs) : segOut3TM.δ 5 g = (5, g, Dir.right) := by
  simp [segOut3TM, h]

/-! ## 3. 单步 -/

/-- 通用单步：`δ st a = (st', a', dd)` 且 `st ≠ 6`。 -/
theorem stp (st : ℕ) (hst : st ≠ 6) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (st' : ℕ) (a' : ΓH) (dd : Dir) (h : segOut3TM.δ st a = (st', a', dd)) :
    segOut3TM.run 1 ⟨st, l, a, r⟩ = segOut3TM.move st' l a' r dd := by
  have hh : ¬ segOut3TM.halted ⟨st, l, a, r⟩ := by
    show ¬(st = 6 ∨ st = 6)
    simp [hst]
  have hstep : segOut3TM.step ⟨st, l, a, r⟩ = segOut3TM.move st' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show segOut3TM.run 1 ⟨st, l, a, r⟩ = segOut3TM.step ⟨st, l, a, r⟩ from rfl, hstep]

theorem move_left (s : ℕ) (c : ΓH) (L : List ΓH) (ρ : ΓH) (r : List ΓH) :
    segOut3TM.move s (c :: L) ρ r Dir.left = ⟨s, L, c, ρ :: r⟩ := rfl

theorem move_right (s : ℕ) (L : List ΓH) (ρ : ΓH) (b : ΓH) (r2 : List ΓH) :
    segOut3TM.move s L ρ (b :: r2) Dir.right = ⟨s, ρ :: L, b, r2⟩ := rfl

theorem move_stay (s : ℕ) (L : List ΓH) (ρ : ΓH) (r : List ΓH) :
    segOut3TM.move s L ρ r Dir.stay = ⟨s, L, ρ, r⟩ := rfl

/-- 阶段 0：写 `hs`、左移一格。 -/
theorem s0 (c : ΓH) (L : List ΓH) (x : ΓH) (r : List ΓH) :
    segOut3TM.run 1 ⟨0, c :: L, x, r⟩ = ⟨1, L, c, hs :: r⟩ := by
  rw [stp 0 (by decide) (c :: L) x r 1 hs Dir.left (d0 x), move_left]

/-- 阶段 1：过第一格 `z`。 -/
theorem s1 (c : ΓH) (L : List ΓH) (r : List ΓH) :
    segOut3TM.run 1 ⟨1, c :: L, hz, r⟩ = ⟨2, L, c, hz :: r⟩ := by
  rw [stp 1 (by decide) (c :: L) hz r 2 hz Dir.left (d1 hz), move_left]

/-- 记一笔：`ρ^(k+1) ++ (ρ :: r) = ρ^(k+2) ++ r`。 -/
theorem rep_append (k : ℕ) (ρ : ΓH) (r : List ΓH) :
    List.replicate (k + 1) ρ ++ (ρ :: r) = List.replicate (k + 1 + 1) ρ ++ r := by
  conv_rhs => rw [List.replicate_succ']
  rw [List.append_assoc, List.singleton_append]

/-- 通用扫描：`a+1` 格 `σ` 全改写成 `ρ`，读头回到块后那一格。 -/
theorem scanMark (st : ℕ) (σ ρ : ΓH) (hst : st ≠ 6)
    (hd : segOut3TM.δ st σ = (st, ρ, Dir.left)) (a : ℕ) :
    ∀ (c : ΓH) (L : List ΓH) (r : List ΓH),
      segOut3TM.run (a + 1) ⟨st, List.replicate a σ ++ (c :: L), σ, r⟩
        = ⟨st, L, c, List.replicate (a + 1) ρ ++ r⟩ := by
  induction a with
  | zero =>
    intro c L r
    show segOut3TM.run 1 ⟨st, c :: L, σ, r⟩ = ⟨st, L, c, ρ :: r⟩
    rw [stp st hst (c :: L) σ r st ρ Dir.left hd, move_left]
  | succ k ih =>
    intro c L r
    have hstep : segOut3TM.run 1 ⟨st, List.replicate (k + 1) σ ++ (c :: L), σ, r⟩
        = ⟨st, List.replicate k σ ++ (c :: L), σ, ρ :: r⟩ := by
      rw [List.replicate_succ]
      show segOut3TM.run 1 ⟨st, σ :: (List.replicate k σ ++ (c :: L)), σ, r⟩
        = ⟨st, List.replicate k σ ++ (c :: L), σ, ρ :: r⟩
      rw [stp st hst (σ :: (List.replicate k σ ++ (c :: L))) σ r st ρ Dir.left hd,
        move_left]
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add (M := segOut3TM), hstep,
      ih c L (ρ :: r), rep_append, show 1 + (k + 1) = k + 1 + 1 from by omega]

/-- 阶段 2：读 `q'` 块（`ho ↦ hw`）。 -/
theorem s2 (a : ℕ) (c : ΓH) (L : List ΓH) (r : List ΓH) :
    segOut3TM.run (a + 1) ⟨2, List.replicate a ho ++ (c :: L), ho, r⟩
      = ⟨2, L, c, List.replicate (a + 1) hw ++ r⟩ :=
  scanMark 2 ho hw (by decide) d2_ho a c L r

/-- 阶段 2 出口：撞到非 `ho`。 -/
theorem s2x (c : ΓH) (L : List ΓH) (g : ΓH) (hg : g ≠ ho) (r : List ΓH) :
    segOut3TM.run 1 ⟨2, c :: L, g, r⟩ = ⟨3, L, c, g :: r⟩ := by
  rw [stp 2 (by decide) (c :: L) g r 3 g Dir.left (d2_other g hg), move_left]

/-- 阶段 3：读旧状态块（原样保留）。 -/
theorem s3 (a : ℕ) (c : ΓH) (L : List ΓH) (r : List ΓH) :
    segOut3TM.run (a + 1) ⟨3, List.replicate a ho ++ (c :: L), ho, r⟩
      = ⟨3, L, c, List.replicate (a + 1) ho ++ r⟩ :=
  scanMark 3 ho ho (by decide) d3_ho a c L r

/-- 阶段 3 出口：撞到非 `ho`（`stay`，不改格）。 -/
theorem s3x (L : List ΓH) (g : ΓH) (hg : g ≠ ho) (r : List ΓH) :
    segOut3TM.run 1 ⟨3, L, g, r⟩ = ⟨4, L, g, r⟩ := by
  rw [stp 3 (by decide) L g r 4 g Dir.stay (d3_other g hg), move_stay]

/-- 阶段 4：数计数器（`hx ↦ hz`）。 -/
theorem s4 (a : ℕ) (c : ΓH) (L : List ΓH) (r : List ΓH) :
    segOut3TM.run (a + 1) ⟨4, List.replicate a hx ++ (c :: L), hx, r⟩
      = ⟨4, L, c, List.replicate (a + 1) hz ++ r⟩ :=
  scanMark 4 hx hz (by decide) d4_hx a c L r

/-- 阶段 4 出口：撞到 `hctr`（`hctr ↦ hz`，右移一格掉头）。 -/
theorem s4x (l : List ΓH) (g : ΓH) (hg : g ≠ hx) (b : ΓH) (r2 : List ΓH) :
    segOut3TM.run 1 ⟨4, l, g, b :: r2⟩ = ⟨5, hz :: l, b, r2⟩ := by
  rw [stp 4 (by decide) l g (b :: r2) 5 hz Dir.right (d4_other g hg), move_right]

/-- 阶段 5 撞 `hs`：停机。 -/
theorem s5_hs (l : List ΓH) (r : List ΓH) :
    segOut3TM.run 1 ⟨5, l, hs, r⟩ = ⟨6, l, hs, r⟩ := by
  rw [stp 5 (by decide) l hs r 6 hs Dir.stay d5_hs, move_stay]

/-- 阶段 5 过一格（非 `hs`）。 -/
theorem s5_pass (l : List ΓH) (g : ΓH) (hg : g ≠ hs) (b : ΓH) (r2 : List ΓH) :
    segOut3TM.run 1 ⟨5, l, g, b :: r2⟩ = ⟨5, g :: l, b, r2⟩ := by
  rw [stp 5 (by decide) l g (b :: r2) 5 g Dir.right (d5_other g hg), move_right]

/-- 阶段 5 右行 `cells` 再撞 `hs`（不含最后停机那一步）。 -/
theorem retPrev (cells : List ΓH) (l : List ΓH) (g : ΓH) (hg : g ≠ hs)
    (hng : ∀ x ∈ cells, x ≠ hs) (t : List ΓH) :
    segOut3TM.run (cells.length + 1) ⟨5, l, g, cells ++ hs :: t⟩
      = ⟨5, cells.reverse ++ (g :: l), hs, t⟩ := by
  induction cells generalizing l g with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
    rw [s5_pass l g hg hs t]
  | cons c cs ih =>
    have hc : c ≠ hs := hng c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x ≠ hs := fun x hx => hng x (List.mem_cons_of_mem c hx)
    have hstep : segOut3TM.run 1 ⟨5, l, g, c :: (cs ++ hs :: t)⟩
        = ⟨5, g :: l, c, cs ++ hs :: t⟩ := s5_pass l g hg c (cs ++ hs :: t)
    rw [show (c :: cs).length + 1 = 1 + (cs.length + 1) from by
      simp only [List.length_cons]; omega,
      TM.run_add (M := segOut3TM), List.cons_append, hstep,
      ih (g :: l) c hc hcs, List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 4. 段形与长度记账 -/

/-- `entryL` 的展开形（带上顺序）。 -/
theorem entryL_eq (nn q q' : ℕ) :
    entryL nn q q' = [hz] ++ (List.replicate q' hw ++ ([hz] ++ (List.replicate (q + 1) ho
      ++ List.replicate nn hz))) := by
  simp only [entryL, List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append,
    List.cons_append]

/-- 入口左带（`q'` 块 + 旧状态块 + 计数区）。 -/
def srcSeg (q q' K : ℕ) : List ΓH :=
  [hz] ++ (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
    ++ (List.replicate K hx ++ [hctr]))))

/-- 计数区的长度记账：`K` 个 `hx` 加一个 `hctr` 哨兵 ⇒ `K+1` 格空白。 -/
theorem srcSeg_blank_cost (K : ℕ) :
    (List.replicate K hx ++ [hctr]).length = K + 1 := by
  simp

/-- 返回段（读头回到 `hs` 时经过的格子，`nearest-first` 的反面）。 -/
def retCells (K q q' : ℕ) : List ΓH :=
  List.replicate (K - 1) hz ++ (List.replicate (q + 1) ho
    ++ ([hz] ++ (List.replicate q' hw ++ [hz])))

/-! ## 5. 主定理（`K ≥ 1`：计数器非空） -/

theorem noHaltG_iff_state (c : Cfg ℕ ΓH) :
    segOut3TM.halted c ↔ c.state = 6 := by
  simp [TM.halted, segOut3TM_accept, segOut3TM_reject]

/-- 入口带拆成一格一格的形（`q'`、`q+1`、`K = n+1` 三个块各露出首格）。 -/
theorem srcSeg_eq (q q' n : ℕ) (hq' : 1 ≤ q') :
    srcSeg q q' (n + 1)
      = hz :: (ho :: (List.replicate (q' - 1) ho
          ++ (hz :: (ho :: (List.replicate q ho
            ++ (hx :: (List.replicate n hx ++ [hctr]))))))) := by
  have h1 : List.replicate q' ho = ho :: List.replicate (q' - 1) ho := by
    conv_lhs => rw [show q' = (q' - 1) + 1 from by omega]
    rw [List.replicate_succ]
  rw [srcSeg, h1]
  simp only [List.replicate_succ, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc]

/-- 收尾计数：`hz^n ++ [hz] ++ [hz] = hz^(n+2)`。 -/
theorem hz_two (n : ℕ) :
    List.replicate n hz ++ [hz, hz] = List.replicate (n + 2) hz := by
  rw [show ([hz, hz] : List ΓH) = [hz] ++ [hz] from rfl, ← List.append_assoc,
    ← List.replicate_succ', ← List.replicate_succ']

/-- **搬运段（停机前一步）**：`srcSeg q q' (n+1)` 跑 `2·(n+1)+2q+2q'+9` 步，落在状态 `5`、
读头压着 `hs`、左带**逐字**已是 `entryL (n+2) q q'`（再一步就停）。 -/
theorem segOut3_run_pre (q q' n : ℕ) (hq' : 1 ≤ q') (x : ΓH) (r0 : List ΓH) :
    segOut3TM.run (2 * (n + 1) + 2 * q + 2 * q' + 9)
      ⟨0, srcSeg q q' (n + 1), x, r0⟩
      = ⟨5, entryL (n + 2) q q', hs, r0⟩ := by
  rw [srcSeg_eq q q' n hq']
  set A2 : List ΓH := List.replicate (q' - 1) ho with hA2
  set A3 : List ΓH := List.replicate q ho with hA3
  set A4 : List ΓH := List.replicate n hx ++ [hctr] with hA4
  set R4 : List ΓH := hz :: (List.replicate q' hw ++ (hz :: hs :: r0)) with hR4
  set R5 : List ΓH := List.replicate (q + 1) ho ++ R4 with hR5
  set C5 : List ΓH := List.replicate n hz ++ (List.replicate (q + 1) ho
    ++ (hz :: (List.replicate q' hw ++ [hz]))) with hC5
  -- 十段
  have e1 : segOut3TM.run 1
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨1, ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4))))), hz, hs :: r0⟩ :=
    s0 hz (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))) x r0
  have e2 : segOut3TM.run 1
      ⟨1, ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4))))), hz, hs :: r0⟩
      = ⟨2, A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))), ho, hz :: hs :: r0⟩ :=
    s1 ho (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4))))) (hs :: r0)
  have e3 : segOut3TM.run (q' - 1 + 1)
      ⟨2, A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))), ho, hz :: hs :: r0⟩
      = ⟨2, ho :: (A3 ++ (hx :: A4)), hz,
          List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0)⟩ :=
    s2 (q' - 1) hz (ho :: (A3 ++ (hx :: A4))) (hz :: hs :: r0)
  have e4 : segOut3TM.run 1
      ⟨2, ho :: (A3 ++ (hx :: A4)), hz, List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0)⟩
      = ⟨3, A3 ++ (hx :: A4), ho,
          hz :: (List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0))⟩ :=
    s2x ho (A3 ++ (hx :: A4)) hz (by decide)
      (List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0))
  have e4' : List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0)
      = List.replicate q' hw ++ (hz :: hs :: r0) := by
    rw [show q' - 1 + 1 = q' from by omega]
  have e5 : segOut3TM.run (q + 1)
      ⟨3, A3 ++ (hx :: A4), ho, R4⟩
      = ⟨3, A4, hx, R5⟩ := by
    rw [hA3, hR5]
    exact s3 q hx A4 R4
  have e6 : segOut3TM.run 1 ⟨3, A4, hx, R5⟩ = ⟨4, A4, hx, R5⟩ :=
    s3x A4 hx (by decide) R5
  have e7 : segOut3TM.run (n + 1) ⟨4, A4, hx, R5⟩
      = ⟨4, [], hctr, List.replicate (n + 1) hz ++ R5⟩ := by
    rw [hA4]
    exact s4 n hctr [] R5
  have e8 : segOut3TM.run 1 ⟨4, [], hctr, List.replicate (n + 1) hz ++ R5⟩
      = ⟨5, [hz], hz, C5 ++ hs :: r0⟩ := by
    have hcfg : List.replicate (n + 1) hz ++ R5 = hz :: (C5 ++ hs :: r0) := by
      rw [show List.replicate (n + 1) hz = hz :: List.replicate n hz from by
        rw [List.replicate_succ], hR5, hR4, hC5]
      simp
    rw [hcfg]
    exact s4x [] hctr (by decide) hz (C5 ++ hs :: r0)
  have e9 : segOut3TM.run (C5.length + 1) ⟨5, [hz], hz, C5 ++ hs :: r0⟩
      = ⟨5, C5.reverse ++ (hz :: [hz]), hs, r0⟩ :=
    retPrev C5 [hz] hz (by decide) (by
      intro y hy
      have hy' : y = hz ∨ y = ho ∨ y = hw := by
        simp only [hC5, List.mem_append, List.mem_cons, List.mem_singleton,
          List.mem_replicate] at hy
        tauto
      rcases hy' with rfl | rfl | rfl
      · exact fun e => hs_ne_hz e.symm
      · exact fun e => hs_ne_ho e.symm
      · exact fun e => hs_ne_hw e.symm) r0
  -- 拼链
  have T1 : segOut3TM.run 1
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨1, ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4))))), hz, hs :: r0⟩ := e1
  have T2 : segOut3TM.run (1 + 1)
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨2, A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))), ho, hz :: hs :: r0⟩ := by
    rw [TM.run_add (M := segOut3TM), T1, e2]
  have T3 : segOut3TM.run (1 + 1 + (q' - 1 + 1))
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨2, ho :: (A3 ++ (hx :: A4)), hz,
          List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0)⟩ := by
    rw [TM.run_add (M := segOut3TM), T2, e3]
  have T4 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1)
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨3, A3 ++ (hx :: A4), ho,
          hz :: (List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0))⟩ := by
    rw [TM.run_add (M := segOut3TM), T3, e4]
  have T5 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1))
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨3, A4, hx, R5⟩ := by
    rw [TM.run_add (M := segOut3TM), T4, e4', e5]
  have T6 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1)
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨4, A4, hx, R5⟩ := by
    rw [TM.run_add (M := segOut3TM), T5, e6]
  have T7 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1 + (n + 1))
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨4, [], hctr, List.replicate (n + 1) hz ++ R5⟩ := by
    rw [TM.run_add (M := segOut3TM), T6, e7]
  have T8 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1 + (n + 1) + 1)
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨5, [hz], hz, C5 ++ hs :: r0⟩ := by
    rw [TM.run_add (M := segOut3TM), T7, e8]
  have T9 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1 + (n + 1) + 1
        + (C5.length + 1))
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨5, C5.reverse ++ (hz :: [hz]), hs, r0⟩ := by
    rw [TM.run_add (M := segOut3TM), T8, e9]
  have hlen : C5.length = n + q + q' + 3 := by
    simp [hC5]
    omega
  have hstep : 2 * (n + 1) + 2 * q + 2 * q' + 9
      = 1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1 + (n + 1) + 1 + (C5.length + 1) := by
    rw [hlen]
    omega
  rw [hstep, T9]
  congr 2
  rw [entryL_eq, hC5]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc]
  rw [hz_two n]

/-- **主定理（`K = n+1`，计数器非空）**：`srcSeg q q' (n+1)` 段跑
`2·(n+1) + 2q + 2q' + 10` 步，出口左带**逐字**是 `entryL (n+2) q q'`、读头在 `hs`、
状态 `6`（唯一停机态）。 -/
theorem segOut3_run_succ (q q' n : ℕ) (hq' : 1 ≤ q') (x : ΓH) (r0 : List ΓH) :
    segOut3TM.run (2 * (n + 1) + 2 * q + 2 * q' + 10)
      ⟨0, srcSeg q q' (n + 1), x, r0⟩
      = ⟨6, entryL (n + 2) q q', hs, r0⟩ := by
  have hT : 2 * (n + 1) + 2 * q + 2 * q' + 10
      = (2 * (n + 1) + 2 * q + 2 * q' + 9) + 1 := by omega
  rw [hT, TM.run_add (M := segOut3TM), segOut3_run_pre q q' n hq' x r0,
    s5_hs (entryL (n + 2) q q') r0]

/-- **不停机**：整段 `2·(n+1)+2q+2q'+10` 步之内（不含终点）状态恒 `≠ 6`。
手法：「终点前一步状态是 `5`」+ `TM.not_halted_run_le` 倒推。 -/
theorem segOut3_noHalt (q q' n : ℕ) (hq' : 1 ≤ q') (x : ΓH) (r0 : List ΓH) :
    ∀ i < 2 * (n + 1) + 2 * q + 2 * q' + 10,
      (segOut3TM.run i ⟨0, srcSeg q q' (n + 1), x, r0⟩).state ≠ 6 := by
  have hk : ¬ segOut3TM.halted
      (segOut3TM.run (2 * (n + 1) + 2 * q + 2 * q' + 9)
        ⟨0, srcSeg q q' (n + 1), x, r0⟩) := by
    rw [segOut3_run_pre q q' n hq' x r0]
    simp [TM.halted, segOut3TM_accept, segOut3TM_reject]
  intro i hi
  have hnh : ¬ segOut3TM.halted
      (segOut3TM.run i ⟨0, srcSeg q q' (n + 1), x, r0⟩) :=
    TM.not_halted_run_le segOut3TM (k := 2 * (n + 1) + 2 * q + 2 * q' + 9)
      (by omega) hk
  intro hstate
  exact hnh (by simpa [TM.halted, segOut3TM_accept, segOut3TM_reject] using hstate)


/-- **不停机（`NoHaltG` 形）**：`K = n+1` 的主定理出口前，全程不进停机态。 -/
theorem segOut3_NoHaltG (q q' n : ℕ) (hq' : 1 ≤ q') (x : ΓH) (r0 : List ΓH) :
    NoHaltG segOut3TM ⟨0, srcSeg q q' (n + 1), x, r0⟩
      (2 * (n + 1) + 2 * q + 2 * q' + 10) :=
  fun i hi h => segOut3_noHalt q q' n hq' x r0 i hi ((noHaltG_iff_state _).mp h)

/-! ## 5b. 一般 `K ≥ 1` 形（计数器长度不烧进状态） -/

/-- **主定理（一般 `K ≥ 1`）**：`srcSeg q q' K` 段跑 `2K + 2q + 2q' + 10` 步，
出口左带逐字是 `entryL (K+1) q q'`、读头在 `hs`、右带原样。 -/
theorem segOut3_run (q q' K : ℕ) (hq' : 1 ≤ q') (hK : 1 ≤ K) (x : ΓH) (r0 : List ΓH) :
    segOut3TM.run (2 * K + 2 * q + 2 * q' + 10) ⟨0, srcSeg q q' K, x, r0⟩
      = ⟨6, entryL (K + 1) q q', hs, r0⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  exact segOut3_run_succ q q' n hq' x r0

theorem segOut3_NoHaltG' (q q' K : ℕ) (hq' : 1 ≤ q') (hK : 1 ≤ K) (x : ΓH) (r0 : List ΓH) :
    NoHaltG segOut3TM ⟨0, srcSeg q q' K, x, r0⟩ (2 * K + 2 * q + 2 * q' + 10) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  exact segOut3_NoHaltG q q' n hq' x r0

/-! ## 6. `decide` 实例（真跑，逐字对照） -/

/-- `q=2, q'=1, n=0`：18 步 → `entryL 2 2 1`。 -/
example :
    segOut3TM.run (2 * 1 + 2 * 2 + 2 * 1 + 10) ⟨0, srcSeg 2 1 1, hx, [hs]⟩
      = ⟨6, entryL 2 2 1, hs, [hs]⟩ := by
  decide

/-- `q=0, q'=1, n=1`：16 步 → `entryL 3 0 1`。 -/
example :
    segOut3TM.run (2 * 2 + 2 * 0 + 2 * 1 + 10) ⟨0, srcSeg 0 1 2, hx, []⟩
      = ⟨6, entryL 3 0 1, hs, []⟩ := by
  decide

/-- `q=1, q'=3, n=2`：24 步 → `entryL 4 1 3`。 -/
example :
    segOut3TM.run (2 * 3 + 2 * 1 + 2 * 3 + 10) ⟨0, srcSeg 1 3 3, hz, [ho]⟩
      = ⟨6, entryL 4 1 3, hs, [ho]⟩ := by
  decide

/-! ## 7. 公理审计 -/

#print axioms PvsNP.SegOut3.segOut3TM
#print axioms PvsNP.SegOut3.segOut3_run_pre
#print axioms PvsNP.SegOut3.segOut3_run_succ
#print axioms PvsNP.SegOut3.segOut3_noHalt
#print axioms PvsNP.SegOut3.segOut3_run
#print axioms PvsNP.SegOut3.segOut3_NoHaltG
#print axioms PvsNP.SegOut3.segOut3_NoHaltG'

end SegOut3
end PvsNP
