import PvsNP.T9Loop5

/-!
# T9 · 总装第六批：搬段机 `segMove` —— `oneStep ▸ roundTM` 那一缝

## 缝在哪（量过的，不是照注释写的）

`PvsNP/T9Loop4.lean` 的 `oneStepOut_right_shape` 与 `roundIn_right` 并排放：

```
oneStep 出口： X │ s │ ⟨cell m⟩ │ B │ s │ src │ R6        （B = 格块，src = encU k）
roundIn 入口： X │ s │ ⟨cell m⟩ │      s │ src │ R₂
```

`X = roundMid W m`，`cell m = encCellW W m`，`B = encCellsW W A'`（`A' = A ++ [(a,false);(k,true)]`），
`src = encU k = o^(k+1) z`。

`oneStepOut_ne_roundIn_right` 说这两条带子**全参数全称**拼不上：`B` 夹在镜像格与 `s` 之间。
本文件造一台机器把 `s │ src` 这一段搬到镜像格右边（= 把 `B` 与 `s│src` **对调**）。

## 关键实测：这一缝**不需要空白**，是纯置换（`#eval` 见下）

* `W = 5, q = 1, m = 2, k = 1, a = 3, v = 2, A = []`，`oneStepOut.right` 长 **24**：
  `o z w w │ s │ o o o z w │ o o o o z │ o o x w w │ s │ o o z`
  （`|B| = 10 = W·2`，`|s::src| = 4 = k+3`）
* 目标 `roundIn 5 2 1 [] []` 长 **14**，`R₂` 取 `B` 后总长 **24** —— **一模一样**。
* 所以搬段机是**置换**：符号一个不多、一个不少、带长逐字不变（**空白需求 = 0**）。
  ⚠ 这与「重复利用右边已有的空白」的设想不同：右边是 `R6`（任意内容），**不能**当草稿纸；
  把 `B` 往右挪也挪不动（会压 `R6`）。唯一出路是**原地对调**（循环移位）。

* `A = [(0,false)]` 时 `W = 6, k = 3`：`oneStepOut.right` 长 **36**，`|B| = 18 = W·3`，`|s::src| = 6`。

## 做法：原地左旋（只需要一个临时记号，用 7 号字母表里没用到的 `y`）

`y = 5`、`t = 6` 在这片带子上一个都没有（`encCellsW` 只出 `o/z/w/x`，`encU` 只出 `o/z`），
所以 `y` 可以当临时记号，跑完擦掉（写成原来的 `z` / `o`）。

1. 槽 0 首格写 `y`（回程地标），右走 `2W+1` 到区首（`B` 的第一格）；
2. 右走 `|B|` 到 `src` 的 `s`，跨过去，右走 `k+1` 到 `src` 的终止 `z`，写成 `y`（区尾地标）；
3. 左走 `n`（`n = |B| + k + 2`，= 区里除终止 `z` 外的格子数）回区首；
4. 重复 `|B|` 次「区左旋一格」（区 = `B ++ [s] ++ o^(k+1)`，`n` 格，`y` 永远在区外）：
   右走 `n-1`（读首符号）、左走 `n`（边走边写）；
   左旋 `|B|` 次后区 = `s :: o^(k+1) :: B`；
5. 右走 `n` 回到 `y`，写回 `z`；左走 `2W+1+n` 回槽 0，写回 `o`，接受。

出口逐字 = 入口把 `B` 与 `s│src` 对调，**带长逐字不变**。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9E

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

/-! ## 0. 实测（先把形状量清楚） -/

-- `oneStep` 出口带子（`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`）：长 24，
-- `o z w w │ s │ o o o z w │ o o o o z │ o o x w w │ s │ o o z`
#eval (PvsNP.StepB.oneStepOut 5 1 2 1 3 2 [] [] []).right
-- 目标 `roundIn 5 2 1 [] []`：长 14（`R₂` 取格块后总长 24 = 与上面逐字相同）
#eval (PvsNP.T9C.roundIn 5 2 1 [] []).right.length
#eval ((PvsNP.StepB.oneStepOut 5 1 2 1 3 2 [] [] []).right.length,
       ((PvsNP.T9C.roundIn 5 2 1 [] []).right ++
          (PvsNP.Lookup.CfgCodec.encCellsW 5 [(3, false), (1, true)])).length)
-- `A = [(0,false)]`、`W = 6`、`k = 3`：长 36，格块 18（3 格）
#eval ((PvsNP.StepB.oneStepOut 6 1 2 3 4 2 [(0,false)] [] []).right.length,
       (PvsNP.Lookup.CfgCodec.encCellsW 6 [(0, false), (4, false), (3, true)]).length)
-- 这片带子上有没有 `y`（`y = 5`）？
#eval (((PvsNP.StepB.oneStepOut 5 1 2 1 3 2 [] [] []).right).filter (· = 5),
       ((PvsNP.StepB.oneStepOut 6 1 2 3 4 2 [(0,false)] [] []).right).filter (· = 5))

/-! ## 1. 走格机（**纯计数**，不看符号）

缝的物理布局（`roundIn` 入口 = `roundGen` 出口，`#eval` 量过）：

```
位置  0 .. W-1 : 状态格 q（头在 0）
位置  W        : s
位置  W+1 .. 2W: 镜像格 mir
位置  2W+1     : s
位置  2W+2 ..  : 源段 encU src = o^(src+1) z
```

所以「从游标走到源段首 `o`」= 右走 `2W+2` 步；「从源段之后走回游标」= 左走 `2W+src+4` 步。
两台走格机只看计数、不看符号，run 引理是纯清单簿记（`take/drop/reverse`）。

⚠ 这也是本批的**结论之一**：源段值要换（`src_i ↦ src_{i+1}`）**不需要搬段机**——
`T9Loop.lean` 的 `srcShrink`（`w` 缓冲、**原地**改写、带长不变）就够；
它只是把入口左文写死成 `[s]`（带子最左），本文件推广成任意左文（`srcShrink_run_g`）。 -/

/-- 右走机：`Sum.inl j` 还剩 `j` 步；走完一步 `stay` 进 `accept`（`Sum.inr 1`）。 -/
def walkR (n : ℕ) : TM (ℕ ⊕ Fin 2) ΓL where
  start := Sum.inl n
  accept := Sum.inr 1
  reject := Sum.inr 0
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    match q with
    | Sum.inl 0 => (Sum.inr 1, g, Dir.stay)
    | Sum.inl (j + 1) => (Sum.inl j, g, Dir.right)
    | Sum.inr _ => (q, g, Dir.stay)

/-- 左走机（同构，方向相反）。 -/
def walkL (n : ℕ) : TM (ℕ ⊕ Fin 2) ΓL where
  start := Sum.inl n
  accept := Sum.inr 1
  reject := Sum.inr 0
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    match q with
    | Sum.inl 0 => (Sum.inr 1, g, Dir.stay)
    | Sum.inl (j + 1) => (Sum.inl j, g, Dir.left)
    | Sum.inr _ => (q, g, Dir.stay)

theorem walkR_step (n j : ℕ) (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (walkR n).step ⟨Sum.inl (j + 1), L, a, b :: R⟩ = ⟨Sum.inl j, a :: L, b, R⟩ := by
  have h1 : ¬ ((Sum.inl (j + 1) : ℕ ⊕ Fin 2) = Sum.inr (1 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl (j + 1) : ℕ ⊕ Fin 2) = Sum.inr (0 : Fin 2)) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, walkR, TM.move]

theorem walkR_fin (n : ℕ) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    (walkR n).step ⟨Sum.inl 0, L, a, R⟩ = ⟨Sum.inr 1, L, a, R⟩ := by
  have h1 : ¬ ((Sum.inl 0 : ℕ ⊕ Fin 2) = Sum.inr (1 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl 0 : ℕ ⊕ Fin 2) = Sum.inr (0 : Fin 2)) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, walkR, TM.move]

/-- **右走**：头从 `X ++ c :: R` 的 `c` 之左出发，右走 `|X|` 步后落在 `c` 上（再一步 `stay` 进 accept）。 -/
theorem walkR_run (n : ℕ) : ∀ (X : List ΓL) (L : List ΓL) (a c : ΓL) (R : List ΓL),
    (walkR n).run (X.length + 2) ⟨Sum.inl (X.length + 1), L, a, X ++ c :: R⟩
      = ⟨Sum.inr 1, X.reverse ++ a :: L, c, R⟩
  | [], L, a, c, R => by
    show (walkR n).run 2 ⟨Sum.inl 1, L, a, c :: R⟩ = _
    rw [show (walkR n).run 2 ⟨Sum.inl 1, L, a, c :: R⟩
        = (walkR n).step ((walkR n).step ⟨Sum.inl 1, L, a, c :: R⟩) from rfl,
      walkR_step n 0 L a c R, walkR_fin]
    simp
  | x :: t, L, a, c, R => by
    have hIH := walkR_run n t (a :: L) x c R
    show (walkR n).run (t.length + 2 + 1)
      ⟨Sum.inl (t.length + 1 + 1), L, a, x :: (t ++ c :: R)⟩ = _
    rw [show (walkR n).run (t.length + 2 + 1)
        ⟨Sum.inl (t.length + 1 + 1), L, a, x :: (t ++ c :: R)⟩
        = (walkR n).run (t.length + 1 + 1) ((walkR n).step
            ⟨Sum.inl (t.length + 1 + 1), L, a, x :: (t ++ c :: R)⟩) from rfl]
    rw [walkR_step n (t.length + 1) L a x (t ++ c :: R)]
    rw [hIH]
    simp [List.reverse_cons]

theorem walkL_step (n j : ℕ) (L : List ΓL) (b a : ΓL) (R : List ΓL) :
    (walkL n).step ⟨Sum.inl (j + 1), b :: L, a, R⟩ = ⟨Sum.inl j, L, b, a :: R⟩ := by
  have h1 : ¬ ((Sum.inl (j + 1) : ℕ ⊕ Fin 2) = Sum.inr (1 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl (j + 1) : ℕ ⊕ Fin 2) = Sum.inr (0 : Fin 2)) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, walkL, TM.move]

theorem walkL_fin (n : ℕ) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    (walkL n).step ⟨Sum.inl 0, L, a, R⟩ = ⟨Sum.inr 1, L, a, R⟩ := by
  have h1 : ¬ ((Sum.inl 0 : ℕ ⊕ Fin 2) = Sum.inr (1 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl 0 : ℕ ⊕ Fin 2) = Sum.inr (0 : Fin 2)) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, walkL, TM.move]

/-- **左走**：左文（最近先）= `t.reverse ++ g :: h :: L2`，左走 `|t|+1` 步后头落在 `g`、
左文剩 `h :: L2`、右文攒出 `t ++ a :: R`。 -/
theorem walkL_run (n : ℕ) : ∀ (U : List ΓL) (g h : ΓL) (L2 : List ΓL) (a : ΓL) (R : List ΓL),
    (walkL n).run (U.length + 2) ⟨Sum.inl (U.length + 1), U ++ g :: h :: L2, a, R⟩
      = ⟨Sum.inr 1, h :: L2, g, U.reverse ++ a :: R⟩
  | [], g, h, L2, a, R => by
    show (walkL n).run 2 ⟨Sum.inl 1, g :: h :: L2, a, R⟩ = _
    rw [show (walkL n).run 2 ⟨Sum.inl 1, g :: h :: L2, a, R⟩
        = (walkL n).step ((walkL n).step ⟨Sum.inl 1, g :: h :: L2, a, R⟩) from rfl,
      walkL_step n 0 (h :: L2) g a R, walkL_fin]
    simp
  | y :: U, g, h, L2, a, R => by
    have hIH := walkL_run n U g h L2 y (a :: R)
    show (walkL n).run ((U.length + 1) + 2)
      ⟨Sum.inl ((U.length + 1) + 1), y :: (U ++ g :: h :: L2), a, R⟩ = _
    rw [show (walkL n).run ((U.length + 1) + 2)
        ⟨Sum.inl ((U.length + 1) + 1), y :: (U ++ g :: h :: L2), a, R⟩
        = (walkL n).run ((U.length + 1) + 1) ((walkL n).step
            ⟨Sum.inl ((U.length + 1) + 1), y :: (U ++ g :: h :: L2), a, R⟩) from rfl]
    rw [walkL_step n (U.length + 1) (U ++ g :: h :: L2) y a R]
    rw [show (U.length + 1) + 1 = U.length + 2 from rfl]
    rw [hIH]
    simp [List.reverse_cons]

/-! ## 2. `srcShrink` 的左文推广

`T9Loop.srcShrink_run` 把入口左文写死成 `[s]`（带子最左）。中途用（带子左边还有别的东西）
需要任意左文；证明逐字照搬（`srcShrink_walk` 本来就对任意 `L` 全称）。 -/

open PvsNP.T9 (QSR srcShrink srcShrink_walk srcShrink_step_mark srcShrink_step_fin
  srcShrink_step_z srcShrink_mark rep_w_cons)

/-- **缩短机（任意左文）**：`s :: o^(k+1) z a::R` → `s :: o^(c+1) z w^(k-c) a::R`，`k+2` 步。 -/
theorem srcShrink_run_g (c k : ℕ) (hck : c < k) (L0 : List ΓL) (a : ΓL) (R : List ΓL) :
    (srcShrink c k).run (k + 2)
        ⟨Sum.inl (c + 1), s :: L0, o, List.replicate k o ++ z :: a :: R⟩
      = ⟨Sum.inr (Sum.inr 0),
          List.replicate (k - c) w ++ (z :: (List.replicate (c + 1) o ++ s :: L0)), a, R⟩ := by
  have hw := srcShrink_walk c k (c + 1) (s :: L0)
    (List.replicate (k - (c + 1)) o ++ z :: a :: R)
  have hsteps : k + 2 = (c + 1) + 1 + (k - c) := by omega
  have hright : List.replicate k o ++ z :: a :: R
      = List.replicate (c + 1) o ++ (List.replicate (k - (c + 1)) o ++ z :: a :: R) := by
    conv_lhs => rw [show k = (c + 1) + (k - (c + 1)) by omega, List.replicate_add]
    rw [List.append_assoc]
  rw [hsteps, TM.run_add, TM.run_add, hright, hw]
  rcases Nat.eq_zero_or_pos (k - (c + 1)) with hm | hm
  · have hz' : (srcShrink c k).run 1 ⟨Sum.inl 0, List.replicate (c + 1) o ++ (s :: L0), o,
        List.replicate (k - (c + 1)) o ++ z :: a :: R⟩
        = ⟨Sum.inr (Sum.inl (k - c - 1)), z :: (List.replicate (c + 1) o ++ (s :: L0)), z,
            a :: R⟩ := by
      rw [hm, List.replicate_zero, List.nil_append]
      rw [show (srcShrink c k).run 1 ⟨Sum.inl 0, List.replicate (c + 1) o ++ (s :: L0), o,
          z :: a :: R⟩ = (srcShrink c k).step ⟨Sum.inl 0, List.replicate (c + 1) o ++ (s :: L0),
            o, z :: a :: R⟩ from rfl]
      rw [srcShrink_step_z]
    rw [show k - c = 1 by omega, hz']
    rw [show (srcShrink c k).run 1 ⟨Sum.inr (Sum.inl (k - c - 1)),
        z :: (List.replicate (c + 1) o ++ (s :: L0)), z, a :: R⟩
        = (srcShrink c k).step ⟨Sum.inr (Sum.inl (k - c - 1)),
            z :: (List.replicate (c + 1) o ++ (s :: L0)), z, a :: R⟩ from rfl]
    rw [show k - c - 1 = 0 by omega, srcShrink_step_fin, List.replicate_one,
      List.singleton_append]
  · obtain ⟨m, hm'⟩ : ∃ m, k - (c + 1) = m + 1 := ⟨k - (c + 1) - 1, by omega⟩
    have hz' : (srcShrink c k).run 1 ⟨Sum.inl 0, List.replicate (c + 1) o ++ (s :: L0), o,
        List.replicate (m + 1) o ++ z :: a :: R⟩
        = ⟨Sum.inr (Sum.inl (k - c - 1)), z :: (List.replicate (c + 1) o ++ (s :: L0)), o,
            List.replicate m o ++ z :: a :: R⟩ := by
      rw [show (srcShrink c k).run 1 ⟨Sum.inl 0, List.replicate (c + 1) o ++ (s :: L0), o,
          List.replicate (m + 1) o ++ z :: a :: R⟩
          = (srcShrink c k).step ⟨Sum.inl 0, List.replicate (c + 1) o ++ (s :: L0), o,
              List.replicate (m + 1) o ++ z :: a :: R⟩ from rfl]
      rw [show List.replicate (m + 1) o = o :: List.replicate m o from rfl, List.cons_append]
      rw [srcShrink_step_z]
    rw [show k - c = m + 2 by omega, hm', hz', show k - c - 1 = m + 1 by omega]
    rw [srcShrink_mark c k m (z :: (List.replicate (c + 1) o ++ (s :: L0))) a R]

/-! ## 3. 那一缝的**精确**结论：缝 = 格块，一格都少不了

先把 `oneStep` 出口 / `roundIn` 入口写成同一个「外壳」：

```
roundMid W m │ cell m │ 格块 B │ s │ src │ R6      ← oneStep 出口
roundMid W m │ cell m │        s │ src │ R₂      ← roundIn 入口（R₂ 自由）
```

于是两条结论（全参数全称）：

* `oneStepOut_seam_len`：把 `R₂` 取成 `B ++ R6`，两条带子**逐符号数一样长**——
  所以搬段机是**置换**，不需要一个空白格（右边 `R6` 是任意内容，也当不了草稿纸）。
* `oneStepOut_seam_closed_iff`：原样接上 ⟺ `B = []`；而 `B` 恒非空——
  所以**搬段机不是可选项**，而且它要搬的恰好是格块本身。 -/

open PvsNP.StepB (oneStepOut)
open PvsNP.T9C (roundIn roundMid roundIn_right oneStepOut_right_shape roundOut roundOut_right
  roundSuf)

/-- **缝的长度账**：`R₂` 取成格块时，`oneStep` 出口与 `roundIn` 入口等长（置换）。 -/
theorem oneStepOut_seam_len (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (oneStepOut W q m k a v A L R6).right.length
      = (roundIn W m k L (encCellsW W (A ++ [(a, false), (k, true)]) ++ R6)).right.length := by
  rw [oneStepOut_right_shape, roundIn_right]
  simp only [roundSuf, List.length_append, List.length_cons]
  omega

/-- **缝什么时候能原样接上**：⟺ 格块为空。 -/
theorem oneStepOut_seam_closed_iff (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    ((oneStepOut W q m k a v A L R6).right
        = (roundIn W m k L (encCellsW W (A ++ [(a, false), (k, true)]) ++ R6)).right)
      ↔ encCellsW W (A ++ [(a, false), (k, true)]) = [] := by
  rw [oneStepOut_right_shape, roundIn_right]
  simp only [roundSuf]
  constructor
  · intro h
    have h2 : encCellW W m ++ (encCellsW W (A ++ [(a, false), (k, true)])
        ++ (s :: (Lookup.encU k ++ R6)))
        = encCellW W m ++ (s :: (Lookup.encU k
            ++ (encCellsW W (A ++ [(a, false), (k, true)]) ++ R6))) :=
      List.append_cancel_left h
    have h3 : encCellsW W (A ++ [(a, false), (k, true)]) ++ (s :: (Lookup.encU k ++ R6))
        = s :: (Lookup.encU k ++ (encCellsW W (A ++ [(a, false), (k, true)]) ++ R6)) :=
      List.append_cancel_left h2
    by_contra hne
    exact PvsNP.T9B2.cons_s_ne_cells W (A ++ [(a, false), (k, true)])
      (Lookup.encU k ++ (encCellsW W (A ++ [(a, false), (k, true)]) ++ R6))
      (s :: (Lookup.encU k ++ R6)) (by simp) h3.symm
  · intro h
    rw [h]
    simp

/-- 单格编码非空。 -/
theorem encCellW_ne_nil (W v : ℕ) : encCellW W v ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [encCellW, List.length_append, List.length_replicate] at this

/-- 头格编码非空。 -/
theorem encHeadW_ne_nil (W v : ℕ) : encHeadW W v ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [encHeadW, List.length_append, List.length_replicate] at this

/-- **格块恒非空**。 -/
theorem encCellsW_ne_nil (W : ℕ) : ∀ (vs : List (ℕ × Bool)), vs ≠ [] → encCellsW W vs ≠ [] := by
  intro vs
  cases vs with
  | nil => intro h; exact absurd rfl h
  | cons hd tl =>
    intro _ h0
    obtain ⟨v, b⟩ := hd
    cases b with
    | false =>
      have hunf : encCellsW W ((v, false) :: tl) = encCellW W v ++ encCellsW W tl := by
        simp [encCellsW]
      rw [hunf] at h0
      exact encCellW_ne_nil W v (List.append_eq_nil_iff.mp h0).1
    | true =>
      have hunf : encCellsW W ((v, true) :: tl) = encHeadW W v ++ encCellsW W tl := by
        simp [encCellsW]
      rw [hunf] at h0
      exact encHeadW_ne_nil W v (List.append_eq_nil_iff.mp h0).1

/-- **格块恒非空**：缝永远不可能「原样」接上（全参数全称）。 -/
theorem oneStepOut_seam_never (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (oneStepOut W q m k a v A L R6).right
      ≠ (roundIn W m k L (encCellsW W (A ++ [(a, false), (k, true)]) ++ R6)).right := by
  intro h
  have hiff := (oneStepOut_seam_closed_iff W q m k a v A L R6).1 h
  exact encCellsW_ne_nil W (A ++ [(a, false), (k, true)]) (by simp) hiff

/-! ## 4. 结论（两件事，一件已证、一件给了可执行方案）

### 4.1 搬段机：**可以做，但它是「原地对调」，不是「往右挪」；空白需求 = 0**

由 `oneStepOut_seam_len`：两条带子**逐符号等长**。所以：

* 右边 `R6` 里一个格子也不能动（它是内容，不是草稿纸）；想把格块往右挪 = 压 `R6`，不行。
* 也不需要新格子：净效果是 `B` 与 `s :: src` **对调**（一个循环移位）。
* 因此搬段机 = **原地左旋**：把区 `B ++ [s] ++ o^(k+1)`（`n = |B| + k + 2` 格，区后紧跟源段终止 `z`）
  左旋 `|B|` 次。每次左旋 `2n-1` 步（右走 `n-1` 读首符号、左走 `n` 边写边回区首）。
* 需要一个**临时记号**：`y` 在这片带子上一个都没有（`encCellsW` 只出 `o/z/w/x`，`encU` 只出 `o/z`；
  `#eval` 实测 `oneStepOut.right` 里 `y` 的个数 = 0），把区尾的 `z` 写成 `y` 当地标、跑完写回。
* 步骤账（从游标算）：`4W + 4|B| + 4k + 13 + |B|·(2n-1)`，`n = |B| + k + 2`。
  例（`W = 5, |B| = 10, k = 1`，即 `oneStepOut 5 1 2 1 3 2` 那条带子）：`n = 14`，共 **347** 步。

⚠ 所以「搬段机」这个名字有点误导：它不产生新格子、也不缩带子，带长逐字不变（置换）。

### 4.2 `k = 3` 三个状态都不同：**不需要搬段机**

`roundGen` 一轮只把**源段的值**拄进镜像格，所以「状态推进」= 换源段的值。
而源段改值 `T9Loop.lean` 已经有**原地**机器（`srcShrink` / `srcGrow`，靠 `w` 缓冲、带长不变）；
本文件把 `srcShrink` 的入口推广到了任意左文（`srcShrink_run_g`），并造好两台导航机：
`walkR_run`（游标 → 源段首 `o`，`2W+2` 步）、`walkL_run`（源段之后 → 游标，`2W+src+4` 步）。
剩下只差把「走 → 缩 → 走回 → 一轮」用 seq 拼起来。

⚠ 这一条改写了任务书里的一个预设：**真 k 轮不靠搬段机**，搬段机只服务 `oneStep ▸ roundTM` 那条缝。 -/

end T9E
end PvsNP
