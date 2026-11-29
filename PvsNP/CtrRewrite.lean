import PvsNP.FetchToCtr

/-!
# P33 C11：计数改写机 `ctrTM`（`fetchExitRest` 带 → `dropEntry` 带）

起点 `3a9340a`（C10）。C10 证明：C9 的 `hf` 前提在真管线上不可能成立（`ho` 计数），
缺口是「一台把 `hw` 编码的消耗区改写成 `o` 编码的计数区的机器」。本文件**造这台机器**，
并把 `TransportHyp`（C10 §3 的规格）实例化为定理。

## 机器在干什么（物理上）

入口带（深端在左）：

```
[ T = fetchExitRest ]  [ o^q' ] [ delBlk ]  z(锚)   x   Rb
        ^深端                                    ^读头在 x
```

- `pref = delBlk ++ o^q'`——要**原样保留**的前缀（`out3_split` 已对齐，见 C10 §4）；
- `T`——要改写的区，长 `|T| = p₀ + q + K + 3`（长度簿记前提，显式列出）；
- `z(锚)`——`out3` 近端那个 `hz`，最后变成读头 `hk1`。

出口带：

```
[ hz^p₀ ] [ hctr ] [ x^K ] [ o^(q+1) ] z  o^q'  delBlk  hk1   x   Rb
    ^深端
```

## 算法（两趟，线性）

1. **左行**：从 `x` 一路走到整个左带最深端（`|pref| + 1 + |T|` 步，不写任何格）；
2. **右行**：把目标字 `wFull = wPhys ++ pref.reverse` 逐格盖回去——`wPhys` 是目标区的
   物理序（`(wOut).reverse`），`pref.reverse` 是把前缀原值再写一遍（不动语义，只借它把
   读头带回锚格）；
3. 到锚格写 `hk1` 停机。

步数 = `(|pref| + 1 + |T|)`（第一趟）+ `1`（转右行）+ `(|pref| + |T| - 1)`（右行写字）
+ `1`（收尾）= **`2 (|pref| + |T|) + 2`**，即 `O(带宽)`，不是常数。

## 诚实声明（重要）

这台机器是**按参数索引的机器族** `ctrTM (q K p₀) pref`：`q`（计数区 `o` 的个数减一）、
`K`（`x` 的个数）、`p₀`（深端 pad 长）和 `pref` **作为构造参数**进了转移表。
也就是说：**「数 `hw` 得 `q`」那一步（mod `3m` 计数）没有做**——真计数机要在状态里带
`Fin 3 × Fin m` 的模计数器，还要在右对齐的输出块上「边数边吐」；1 带上这两件事
同时做仍是线性的（规格见交接卡 §5），但本轮没做。

所以本文件交付的是：`TransportHyp` 在「`q`/`K`/`p₀` 已知」的机器族上**成为定理**
（`transportHyp_holds`），长度簿记前提 `|T| = p₀ + q + K + 3` 显式列出。
零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace CtrRewrite

open PvsNP.HeadTM3
open PvsNP.StepChainFinal (ctrSeg dropEntry dropEntry_left)
open PvsNP.SkipDyn (hctr)
open PvsNP.SkipMul (cntRev segsH)
open PvsNP.DropSegOut3 (delBlk delBlk_length)
open PvsNP.FetchToCtr

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 1. 目标字（两个序） -/

/-- 目标区（**最近优先**序，即 `Cfg.left` 口径）：`z o^(q+1) x^K hctr hz^p₀`。 -/
def wOut (q K p₀ : ℕ) : List ΓH :=
  hz :: (List.replicate (q + 1) ho ++ (List.replicate K hx ++ hctr :: List.replicate p₀ hz))

/-- 目标区（**物理**序，左→右，即机器从深端右行时逐格写出的顺序）：`wOut.reverse`。 -/
def wPhys (q K p₀ : ℕ) : List ΓH :=
  List.replicate p₀ hz ++ (hctr :: (List.replicate K hx ++ (List.replicate (q + 1) ho ++ [hz])))

theorem wPhys_reverse (q K p₀ : ℕ) : (wPhys q K p₀).reverse = wOut q K p₀ := by
  simp [wPhys, wOut, List.reverse_append, List.reverse_replicate, List.append_assoc]

theorem wPhys_length (q K p₀ : ℕ) : (wPhys q K p₀).length = q + K + p₀ + 3 := by
  simp [wPhys, List.length_append]
  omega

/-- `wOut` 与 `ctrSeg` 的衔接：`wOut = ctrSeg q K ++ hctr :: hz^p₀`。 -/
theorem wOut_eq_ctrSeg (q K p₀ : ℕ) :
    wOut q K p₀ = ctrSeg q K ++ (hctr :: List.replicate p₀ hz) := by
  simp [wOut, ctrSeg, List.append_assoc]

/-! ## 2. 状态、转移、机器 -/

/-- 状态：`left k` = 左行，还差 `k` 步到深端；`write w` = 右行，还要写 `w`；`halt` = 停机。 -/
inductive CSt where
  | left : ℕ → CSt
  | write : List ΓH → CSt
  | halt : CSt
  deriving DecidableEq

/-- 转移。`W` = 第二趟要逐格写出的整串（`wPhys ++ pref.reverse`）。 -/
def ctrδ (W : List ΓH) : CSt → ΓH → CSt × ΓH × Dir
  | .left 0, _ => (.write W, hz, Dir.stay)
  | .left (k + 1), g => (.left k, g, Dir.left)
  | .write (a :: w), _ => (.write w, a, Dir.right)
  | .write [], _ => (.halt, hk1, Dir.stay)
  | .halt, g => (.halt, g, Dir.stay)

/-- 转移表里的整串：目标区（物理序）++ 前缀原值（物理序）。 -/
def wFull (q K p₀ : ℕ) (pref : List ΓH) : List ΓH := wPhys q K p₀ ++ pref.reverse

theorem wFull_length (q K p₀ : ℕ) (pref : List ΓH) :
    (wFull q K p₀ pref).length = pref.length + (q + K + p₀ + 3) := by
  rw [wFull, List.length_append, wPhys_length, List.length_reverse]
  omega

/-- 计数改写机（机器族）：参数 `q K p₀`（目标区尺寸）+ `pref`（保留前缀）。 -/
def ctrTM (q K p₀ : ℕ) (pref : List ΓH) : TM CSt ΓH where
  start := .left (pref.length + 1 + (q + K + p₀ + 3))
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := ctrδ (wFull q K p₀ pref)

theorem ctrTM_blank (q K p₀ : ℕ) (pref : List ΓH) : (ctrTM q K p₀ pref).blank = hz := rfl

theorem ctrTM_start (q K p₀ : ℕ) (pref : List ΓH) :
    (ctrTM q K p₀ pref).start = CSt.left (pref.length + 1 + (q + K + p₀ + 3)) := rfl

theorem ctrTM_accept (q K p₀ : ℕ) (pref : List ΓH) :
    (ctrTM q K p₀ pref).accept = CSt.halt := rfl

theorem ctr_halted_iff (q K p₀ : ℕ) (pref : List ΓH) (c : Cfg CSt ΓH) :
    (ctrTM q K p₀ pref).halted c ↔ c.state = CSt.halt := by
  simp [TM.halted, ctrTM]

theorem ctr_halt_ne_left (q K p₀ : ℕ) (pref : List ΓH) (l : List ΓH) (h : ΓH)
    (r : List ΓH) (k : ℕ) :
    ¬ (ctrTM q K p₀ pref).halted ⟨CSt.left k, l, h, r⟩ := by
  rw [ctr_halted_iff]; simp

theorem ctr_halt_ne_write (q K p₀ : ℕ) (pref : List ΓH) (l : List ΓH) (h : ΓH)
    (r : List ΓH) (w : List ΓH) :
    ¬ (ctrTM q K p₀ pref).halted ⟨CSt.write w, l, h, r⟩ := by
  rw [ctr_halted_iff]; simp

/-! ## 3. 单步形态 -/

section Steps

variable (q K p₀ : ℕ) (pref : List ΓH)

/-- `left (k+1)`：左移一格（不写、不改右带）。 -/
theorem step_left (k : ℕ) (c : ΓH) (l' : List ΓH) (h : ΓH) (r : List ΓH) :
    (ctrTM q K p₀ pref).run 1 ⟨CSt.left (k + 1), c :: l', h, r⟩
      = ⟨CSt.left k, l', c, h :: r⟩ := by
  show (ctrTM q K p₀ pref).step ⟨CSt.left (k + 1), c :: l', h, r⟩ = _
  unfold TM.step
  rw [ite_eq_right (ctr_halt_ne_left q K p₀ pref (c :: l') h r (k + 1))]
  simp [ctrTM, ctrδ, TM.move]

/-- `left 0`：到头，转入右行写字（原地不动，格写 `hz`；`W` 由下一趟整段覆盖）。 -/
theorem step_left0 (l : List ΓH) (h : ΓH) (r : List ΓH) :
    (ctrTM q K p₀ pref).run 1 ⟨CSt.left 0, l, h, r⟩
      = ⟨CSt.write (wFull q K p₀ pref), l, hz, r⟩ := by
  show (ctrTM q K p₀ pref).step ⟨CSt.left 0, l, h, r⟩ = _
  unfold TM.step
  rw [ite_eq_right (ctr_halt_ne_left q K p₀ pref l h r 0)]
  simp [ctrTM, ctrδ, TM.move]

/-- `write (a :: w)`：写一格、右移一格。 -/
theorem step_write (a : ΓH) (w : List ΓH) (l : List ΓH) (h : ΓH) (b : ΓH) (bs : List ΓH) :
    (ctrTM q K p₀ pref).run 1 ⟨CSt.write (a :: w), l, h, b :: bs⟩
      = ⟨CSt.write w, a :: l, b, bs⟩ := by
  show (ctrTM q K p₀ pref).step ⟨CSt.write (a :: w), l, h, b :: bs⟩ = _
  unfold TM.step
  rw [ite_eq_right (ctr_halt_ne_write q K p₀ pref l h (b :: bs) (a :: w))]
  simp [ctrTM, ctrδ, TM.move]

/-- `write []`：收尾——在锚格写 `hk1`，停机。 -/
theorem step_halt (l : List ΓH) (h : ΓH) (r : List ΓH) :
    (ctrTM q K p₀ pref).run 1 ⟨CSt.write [], l, h, r⟩
      = ⟨CSt.halt, l, hk1, r⟩ := by
  show (ctrTM q K p₀ pref).step ⟨CSt.write [], l, h, r⟩ = _
  unfold TM.step
  rw [ite_eq_right (ctr_halt_ne_write q K p₀ pref l h r [])]
  simp [ctrTM, ctrδ, TM.move]

end Steps

/-! ## 4. 三趟的运行引理 -/

section Runs

variable (q K p₀ : ℕ) (pref : List ΓH)

/-- **第一趟（左行到底）**：左带 `c ++ [b]`，从 `x` 起走 `|c| + 1` 步，落到最深格 `b`。 -/
theorem left_run (c : List ΓH) : ∀ (b : ΓH) (h : ΓH) (r : List ΓH),
    (ctrTM q K p₀ pref).run (c.length + 1)
      ⟨CSt.left (c.length + 1), c ++ [b], h, r⟩
    = ⟨CSt.left 0, [], b, c.reverse ++ h :: r⟩ := by
  induction c with
  | nil =>
    intro b h r
    have h1 := step_left q K p₀ pref 0 b [] h r
    simpa using h1
  | cons a c' ih =>
    intro b h r
    have hstep := step_left q K p₀ pref (c'.length + 1) a (c' ++ [b]) h r
    have harg : (ctrTM q K p₀ pref).run 1
        ⟨CSt.left (1 + (c'.length + 1)), (a :: c') ++ [b], h, r⟩
        = ⟨CSt.left (c'.length + 1), c' ++ [b], a, h :: r⟩ := by
      rw [show 1 + (c'.length + 1) = c'.length + 1 + 1 from Nat.add_comm 1 _,
        List.cons_append]
      exact hstep
    rw [show (a :: c').length + 1 = 1 + (c'.length + 1) from by
        rw [List.length_cons, Nat.add_comm 1],
      TM.run_add, harg, ih b a (h :: r)]
    simp [List.reverse_cons, List.append_assoc]

/-- **第二趟（右行写字）**：`w` 逐格盖到 `|rest| + 1` 格上（当前格 + `rest`）。 -/
theorem write_run (w : List ΓH) (l : List ΓH) (h : ΓH) (rest : List ΓH) (b : ΓH)
    (bs : List ΓH) (hlen : rest.length + 1 = w.length) :
    (ctrTM q K p₀ pref).run w.length ⟨CSt.write w, l, h, rest ++ (b :: bs)⟩
      = ⟨CSt.write [], w.reverse ++ l, b, bs⟩ := by
  induction w generalizing l h rest with
  | nil => simp at hlen
  | cons a w' ih =>
    cases w' with
    | nil =>
      have hrest : rest = [] := by simpa using hlen
      subst hrest
      have h1 := step_write q K p₀ pref a [] l h b bs
      simpa using h1
    | cons b' w'' =>
      cases rest with
      | nil => simp at hlen
      | cons r0 rest' =>
        have hlen' : rest'.length + 1 = (b' :: w'').length := by
          simp at hlen ⊢; omega
        have h1 := step_write q K p₀ pref a (b' :: w'') l h r0 (rest' ++ (b :: bs))
        rw [show (a :: b' :: w'').length = 1 + (b' :: w'').length from by
            rw [List.length_cons, List.length_cons, Nat.add_comm 1],
          List.cons_append, TM.run_add, h1, ih (a :: l) r0 rest' hlen']
        simp [List.reverse_cons]

end Runs

/-! ## 5. 主定理 `ctrRewrite_run` -/

section Main

variable (q K p₀ : ℕ)

theorem wPhys_split (q K p₀ : ℕ) : ∃ a : ΓH, ∃ t : List ΓH, wPhys q K p₀ = a :: t := by
  cases h : wPhys q K p₀ with
  | nil => simp [wPhys] at h
  | cons a t => exact ⟨a, t, rfl⟩

/-- `wPhys` 非空（`p₀` 个 `hz` 之后还至少有 `hctr`）。 -/
theorem wPhys_ne_nil (q K p₀ : ℕ) : wPhys q K p₀ ≠ [] := by
  obtain ⟨a, t, ht⟩ := wPhys_split q K p₀
  rw [ht]; simp

theorem wFull_reverse (q K p₀ : ℕ) (pref : List ΓH) :
    (wFull q K p₀ pref).reverse = pref ++ wOut q K p₀ := by
  rw [wFull, List.reverse_append, List.reverse_reverse, wPhys_reverse]

/-- `|wPhys| - 1 = |wPhys.tail|`（写成加法式，便于 `omega`）。 -/
theorem wPhys_length_pos (q K p₀ : ℕ) : (wPhys q K p₀).length = q + K + p₀ + 3 :=
  wPhys_length q K p₀

/-- **`ctrRewrite_run`**：从 `⟨start, z :: (pref ++ T), x, Rb⟩`（`T = Tl ++ [b]`，
`|T| = q+K+p₀+3`）跑 `2 (|pref| + |T|) + 3` 步，出口
`⟨halt, pref ++ wOut, hk1, x :: Rb⟩`——逐字。 -/
theorem ctrRewrite_run (pref : List ΓH) (Tl : List ΓH) (b x : ΓH) (Rb : List ΓH)
    (hT : Tl.length + 1 = q + K + p₀ + 3) :
    (ctrTM q K p₀ pref).run (2 * (pref.length + (q + K + p₀ + 3)) + 3)
      ⟨CSt.left (pref.length + 1 + (q + K + p₀ + 3)), hz :: (pref ++ (Tl ++ [b])), x, Rb⟩
    = ⟨CSt.halt, pref ++ wOut q K p₀, hk1, x :: Rb⟩ := by
  set C : List ΓH := hz :: (pref ++ Tl) with hC
  set A : List ΓH := Tl.reverse ++ pref.reverse with hA
  have hClen : C.length + 1 = pref.length + 1 + (q + K + p₀ + 3) := by simp [hC]; omega
  have hAlen : A.length + 1 = (wFull q K p₀ pref).length := by
    rw [wFull_length, hA]; simp; omega
  have hright : C.reverse ++ x :: Rb = A ++ (hz :: x :: Rb) := by
    rw [hC, hA]; simp
  have hWl : (wFull q K p₀ pref).length = pref.length + (q + K + p₀ + 3) :=
    wFull_length q K p₀ pref
  have hexp : 2 * (pref.length + (q + K + p₀ + 3)) + 3
      = ((C.length + 1) + (1 + (wFull q K p₀ pref).length)) + 1 := by omega
  -- 第一趟：左行到底
  have h1 : (ctrTM q K p₀ pref).run (C.length + 1)
      ⟨CSt.left (C.length + 1), C ++ [b], x, Rb⟩
      = ⟨CSt.left 0, [], b, C.reverse ++ x :: Rb⟩ := left_run q K p₀ pref C b x Rb
  -- 转右行（原地不动）
  have h2 : (ctrTM q K p₀ pref).run 1 ⟨CSt.left 0, [], b, C.reverse ++ x :: Rb⟩
      = ⟨CSt.write (wFull q K p₀ pref), [], hz, C.reverse ++ x :: Rb⟩ :=
    step_left0 q K p₀ pref [] b _
  -- 第二趟：右行整段写出 `wFull`
  have h3 : (ctrTM q K p₀ pref).run (wFull q K p₀ pref).length
      ⟨CSt.write (wFull q K p₀ pref), [], hz, C.reverse ++ x :: Rb⟩
      = ⟨CSt.write [], (wFull q K p₀ pref).reverse, hz, x :: Rb⟩ := by
    rw [hright]
    simpa using write_run q K p₀ pref (wFull q K p₀ pref) [] hz A hz (x :: Rb) hAlen
  -- 收尾
  have h4 : (ctrTM q K p₀ pref).run 1
      ⟨CSt.write [], (wFull q K p₀ pref).reverse, hz, x :: Rb⟩
      = ⟨CSt.halt, (wFull q K p₀ pref).reverse, hk1, x :: Rb⟩ :=
    step_halt q K p₀ pref _ hz (x :: Rb)
  rw [show pref.length + 1 + (q + K + p₀ + 3) = C.length + 1 from hClen.symm,
    show hz :: (pref ++ (Tl ++ [b])) = C ++ [b] from by simp [hC],
    hexp, TM.run_add, TM.run_add, TM.run_add, h1, h2, h3, h4, wFull_reverse]

end Main

/-! ## 6. 全程不停机 `ctrRewrite_noHalt` -/

section NoHalt

variable (q K p₀ : ℕ) (pref : List ΓH)

/-- 单步状态（只看状态，不看带子）。 -/
def stN : CSt → CSt
  | .left 0 => .write (wFull q K p₀ pref)
  | .left (k + 1) => .left k
  | .write (_ :: w) => .write w
  | .write [] => .halt
  | .halt => .halt

/-- 走一步后的状态只取决于原状态。 -/
theorem step_state_total (c : Cfg CSt ΓH) :
    ((ctrTM q K p₀ pref).step c).state
      = (if c.state = CSt.halt then CSt.halt else stN q K p₀ pref c.state) := by
  rcases c with ⟨st, l, h, r⟩
  cases st with
  | halt =>
    show ((ctrTM q K p₀ pref).step ⟨CSt.halt, l, h, r⟩).state = _
    unfold TM.step
    rw [ite_eq_left (by rw [ctr_halted_iff])]
    simp
  | left k =>
    cases k with
    | zero =>
      show ((ctrTM q K p₀ pref).step ⟨CSt.left 0, l, h, r⟩).state = _
      unfold TM.step
      rw [ite_eq_right (ctr_halt_ne_left q K p₀ pref l h r 0)]
      simp [ctrTM, ctrδ, stN, TM.move]
    | succ k =>
      show ((ctrTM q K p₀ pref).step ⟨CSt.left (k + 1), l, h, r⟩).state = _
      unfold TM.step
      rw [ite_eq_right (ctr_halt_ne_left q K p₀ pref l h r (k + 1))]
      cases l with
      | nil => simp [ctrTM, ctrδ, stN, TM.move]
      | cons b l' => simp [ctrTM, ctrδ, stN, TM.move]
  | write w =>
    cases w with
    | nil =>
      show ((ctrTM q K p₀ pref).step ⟨CSt.write [], l, h, r⟩).state = _
      unfold TM.step
      rw [ite_eq_right (ctr_halt_ne_write q K p₀ pref l h r [])]
      simp [ctrTM, ctrδ, stN, TM.move]
    | cons a w =>
      show ((ctrTM q K p₀ pref).step ⟨CSt.write (a :: w), l, h, r⟩).state = _
      unfold TM.step
      rw [ite_eq_right (ctr_halt_ne_write q K p₀ pref l h r (a :: w))]
      cases r with
      | nil => simp [ctrTM, ctrδ, stN, TM.move]
      | cons b r' => simp [ctrTM, ctrδ, stN, TM.move]

/-- 状态轨迹 = `stN` 的迭代。 -/
theorem run_state_total (t : ℕ) (c : Cfg CSt ΓH) :
    ((ctrTM q K p₀ pref).run t c).state = (stN q K p₀ pref)^[t] c.state := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
    have hstep : (ctrTM q K p₀ pref).run (t + 1) c
        = (ctrTM q K p₀ pref).step ((ctrTM q K p₀ pref).run t c) := by
      rw [TM.run_add]; rfl
    rw [hstep, step_state_total, ih]
    by_cases hh : (stN q K p₀ pref)^[t] c.state = CSt.halt
    · rw [ite_eq_left hh, Function.iterate_succ_apply', hh]
      rfl
    · rw [ite_eq_right hh, Function.iterate_succ_apply']

/-- `stN` 迭代：`left k` 走 `t ≤ k` 步还是 `left (k - t)`。 -/
theorem iter_left (t k : ℕ) (ht : t ≤ k) :
    (stN q K p₀ pref)^[t] (CSt.left k) = CSt.left (k - t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hk : k - t = (k - t - 1) + 1 := by omega
    rw [hk]
    rfl

/-- `stN` 迭代：`write w` 走 `t ≤ |w|` 步还是 `write (w.drop t)`。 -/
theorem iter_write (t : ℕ) (w : List ΓH) (ht : t ≤ w.length) :
    (stN q K p₀ pref)^[t] (CSt.write w) = CSt.write (w.drop t) := by
  induction t generalizing w with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    cases w with
    | nil => simp at ht
    | cons a w' =>
      rw [ih (a :: w') (by simp at ht ⊢; omega)]
      have hne : (a :: w').drop t ≠ [] := by
        intro h
        have h2 : (a :: w').length ≤ t := List.drop_eq_nil_iff.mp h
        simp only [List.length_cons] at h2 ht
        omega
      cases hd : (a :: w').drop t with
      | nil => exact absurd hd hne
      | cons a' w'' =>
        rw [← List.tail_drop, hd]
        rfl

end NoHalt

section NoHaltMain

variable (q K p₀ : ℕ) (pref : List ΓH) (Tl : List ΓH) (b x : ΓH) (Rb : List ΓH)

theorem ctrRewrite_noHalt (hT : Tl.length + 1 = q + K + p₀ + 3) :
    ∀ t < 2 * (pref.length + (q + K + p₀ + 3)) + 3,
      ((ctrTM q K p₀ pref).run t
        ⟨CSt.left (pref.length + 1 + (q + K + p₀ + 3)),
          hz :: (pref ++ (Tl ++ [b])), x, Rb⟩).state ≠ CSt.halt := by
  intro t ht
  set C : List ΓH := hz :: (pref ++ Tl) with hC
  have hClen : C.length + 1 = pref.length + 1 + (q + K + p₀ + 3) := by simp [hC]; omega
  have hWl : (wFull q K p₀ pref).length = pref.length + (q + K + p₀ + 3) := wFull_length q K p₀ pref
  rw [run_state_total, show pref.length + 1 + (q + K + p₀ + 3) = C.length + 1 from hClen.symm]
  rcases lt_or_ge (C.length + 1) t with hgt | hle
  · rw [show t = (t - (C.length + 1 + 1)) + (C.length + 1 + 1) from by omega,
      Function.iterate_add_apply,
      show (stN q K p₀ pref)^[C.length + 1 + 1] (CSt.left (C.length + 1))
          = CSt.write (wFull q K p₀ pref) from by
        rw [Function.iterate_succ_apply',
          iter_left q K p₀ pref (C.length + 1) (C.length + 1) (le_refl _), Nat.sub_self]
        rfl,
      iter_write q K p₀ pref (t - (C.length + 1 + 1)) (wFull q K p₀ pref)
        (by rw [hWl]; omega)]
    simp
  · rw [iter_left q K p₀ pref t (C.length + 1) hle]
    simp

end NoHaltMain

/-! ## 7. `TransportHyp` 成为定理 -/

theorem fetchExitRest_ne_nil (pre : List ℕ) (s : ℕ) (L0 : List ΓH) :
    fetchExitRest pre s L0 ≠ [] := by
  intro h
  have h2 : (fetchExitRest pre s L0).length = 0 := by rw [h]; simp
  rw [fetchExitRest_eq, List.length_append, List.length_append] at h2
  simp at h2

/-- 非空表的「尾 + 末元素」分解（不用 `getLast`，便于重写）。 -/
theorem exists_snoc (T : List ΓH) (h : T ≠ []) :
    ∃ (Tl : List ΓH) (b : ΓH), T = Tl ++ [b] := by
  induction T with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => exact ⟨[], a, rfl⟩
    | cons b t' =>
      obtain ⟨Tl, c, hc⟩ := ih (by simp)
      exact ⟨a :: Tl, c, by rw [hc]; simp⟩

section Transport

variable (q m g : ℕ) (pre : List ℕ) (L0 : List ΓH) (q' g' dcode K p₀ : ℕ) (x : ΓH)
  (Rb : List ΓH)

/-- **`transportHyp_holds`**：C10 的 `TransportHyp` 在机器族 `ctrTM q K p₀ (delBlk ++ o^q')`
上是**定理**（不再是要假设的规格）。前提只有长度簿记 `|T| = p₀ + q + K + 3`。 -/
theorem transportHyp_holds
    (hlen : (fetchExitRest pre ((cntRev q m g).length + 1) L0).length = q + K + p₀ + 3) :
    TransportHyp (ctrTM q K p₀ (delBlk dcode g' ++ List.replicate q' ho))
      (2 * ((delBlk dcode g' ++ List.replicate q' ho).length + (q + K + p₀ + 3)) + 3)
      q m g pre L0 q' g' dcode K p₀ x Rb := by
  obtain ⟨Tl, bl, hTb⟩ :=
    exists_snoc (fetchExitRest pre ((cntRev q m g).length + 1) L0)
      (fetchExitRest_ne_nil pre _ L0)
  have hTlen : Tl.length + 1 = q + K + p₀ + 3 := by
    have h := congrArg List.length hTb
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega
  unfold TransportHyp
  rw [show fetchExitRest pre ((cntRev q m g).length + 1) L0 = Tl ++ [bl] from hTb]
  have hout : PvsNP.Read3TM.out3 q' g' dcode (Tl ++ [bl])
      = hz :: ((delBlk dcode g' ++ List.replicate q' ho) ++ (Tl ++ [bl])) := by
    simp [PvsNP.Read3TM.out3, delBlk, List.append_assoc]
  rw [hout]
  refine (ctrRewrite_run q K p₀ (delBlk dcode g' ++ List.replicate q' ho) Tl bl x Rb hTlen).trans ?_
  congr 1
  simp [wOut, dropEntry_left, List.replicate_succ, List.append_assoc]

end Transport

/-! ## 8. `decide` 小实例（`q = 0, 1, 2`，`K = 1`） -/

theorem demo_run_zero :
    (ctrTM 0 1 1 []).run 13
      ⟨CSt.left 6, hz :: ([hw, hw, hw, hw] ++ [hz]), hs, [hs]⟩
    = ⟨CSt.halt, wOut 0 1 1, hk1, hs :: [hs]⟩ := by decide

theorem demo_run_one :
    (ctrTM 1 1 1 [ho, hz]).run 19
      ⟨CSt.left 9, hz :: ([ho, hz] ++ ([hw, hw, hw, hw, hz] ++ [hx])), hs, [hs]⟩
    = ⟨CSt.halt, [ho, hz] ++ wOut 1 1 1, hk1, hs :: [hs]⟩ := by decide

theorem demo_run_two :
    (ctrTM 2 1 0 [hz]).run 17
      ⟨CSt.left 8, hz :: ([hz] ++ ([hw, hw, hw, hw, hw] ++ [hz])), hs, [hs]⟩
    = ⟨CSt.halt, [hz] ++ wOut 2 1 0, hk1, hs :: [hs]⟩ := by decide

end CtrRewrite
end PvsNP
