import PvsNP.StepLeftWrite
import PvsNP.StepOneStep

/-!
# T3 左方向 · 接缝分析：`navL ▸ munchRun ▸ copyRun`（左向整趟）出口能不能喂回主链？

本文件只做**接缝判定**（不改别人模块、不动 `StepLeftWrite.lean`），三件事：

1. **第一道墙（可证、全参数）**：`PvsNP.StepLeftWrite.copyRunL_spec` 要
   `hL : ∀ c ∈ g :: L1, c ≠ x`；而 `navL` 的出口左文里状态槽还带着 `readState` 涂的
   `x^(q+1)`（`navLOut.left`），**任何**把 `navLOut.left` 拆成 `o^(z0+1) ++ g :: L1` 的
   拆法都让 `hL` 不成立（`navL_seam_hL`）。⇒ `navL ▸ copyRunL` **无法**用现有
   `copyRunL_spec` 直接拼出来。`hL` 本身在证明里没被用过（`roundL` 里那个假设带下划线前缀，就是「未使用」），
   删掉它即可 —— 这是零成本修法。
2. **出口形状（`#eval` 实测 + 逐字核）**：左向整趟出口 =
   ```
   物理序： L.rev | s | x^(q+1) z w^(W-q-2) | s | 格子们 | s | o^(k+1) | ⟨z⟩ | R6
   格子们 = (m,false) :: A' ++ (k,true) :: (a,false) :: (v,false) :: []
   ```
   即：**目标格 = `encHeadW W k`（`o^(k+1) x w^(W-k-2)`）✓、旧头格 = `encCellW W a` ✓、
   尾部 `s :: o^(k+1) :: z :: R6` 原样复原 ✓、每格长度不变 ✓、头**左移一格** ✓**。
   数值见 §3（三组参数真跑）。
3. **喂回主链的结论**：**不能逐字喂回**，差三处（§3.4 列清）；其中两处是「回槽那套」
   （`toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`）没做左向版，一处是
   `navL` 的尾部要一般化（头格后面「恰好一格」→「任意尾部」）。

判据：零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepLeftSeam

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 第一道墙：`copyRunL_spec` 的 `hL` 在 `navL` 出口上不可能成立 -/

/-- `x^(n+1) ++ K` 里一定有 `x`。 -/
theorem x_mem_rep_x_succ (n : ℕ) (K : List ΓL) : x ∈ List.replicate (n + 1) x ++ K := by
  refine List.mem_append.mpr (Or.inl ?_)
  rw [List.mem_replicate]
  exact ⟨by omega, rfl⟩

/-- **`navL` 出口左文含 `x`**：状态槽被 `readState` 涂成 `x^(q+1)`，一直在左文里
（只要 `L` 自己没把它挡住 —— 左文是 `… ++ x^(q+1) ++ s :: L`，与 `L` 无关）。 -/
theorem navLOut_left_mem_x (W q m a v z0 k : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL) :
    x ∈ (navLOut W q m a v z0 k A' L R6).left := by
  simp only [navLOut]
  apply List.mem_append.mpr
  right
  apply List.mem_append.mpr
  right
  apply List.mem_append.mpr
  right
  apply List.mem_cons_of_mem
  apply List.mem_append.mpr
  right
  apply List.mem_cons_of_mem
  exact x_mem_rep_x_succ q (s :: L)

/-- **第一道墙（全参数）**：把 `navLOut.left` 拆成 `o^(z0+1) ++ g :: L1` 之后，
`g :: L1` 一定含 `x`。⇒ `copyRunL_spec` 的 `hL` 永远拿不到。 -/
theorem navL_seam_hL (W q m a v z0 k : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hsplit : (navLOut W q m a v z0 k A' L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1) :
    ¬ ∀ c ∈ g :: L1, c ≠ x := by
  intro hne
  have hx : x ∈ (navLOut W q m a v z0 k A' L R6).left := navLOut_left_mem_x _ _ _ _ _ _ _ _ _ _
  rw [hsplit] at hx
  rcases List.mem_append.mp hx with h | h
  · rw [List.mem_replicate] at h
    exact absurd h.2 (by decide)
  · exact hne x h rfl

#print axioms PvsNP.StepLeftSeam.navL_seam_hL

/-! ## 2. 左向整趟：`leftRound = navL ▸ copyRunL`（`TM.seq`）

只是形状对齐用；run 等式在 §5（`leftRound_run`，前提是 `copyRunL_spec` 先删掉 `hL`，已删）。 -/

/-- 左向整趟（navL ▸ munchRun ▸ copyRun）。 -/
def leftRound : TM (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ΓL := navL.seq copyRunL

/-- 左向整趟的入口（与 `StepB.oneStepIn` 的带子逐字相同，`navLIn_tape`）。 -/
def leftRoundIn (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inl (navLIn W q m k a v z0 A' L R6).state,
    (navLIn W q m k a v z0 A' L R6).left,
    (navLIn W q m k a v z0 A' L R6).head,
    (navLIn W q m k a v z0 A' L R6).right⟩

/-- 左向整趟的总步数：`navL` + 交接 1 + 磨段 `3(z0+1)+2` + 交接 1 + 写段。 -/
def leftSteps (W a z0 m : ℕ) (A' : List (ℕ × Bool)) (RestLen : ℕ) : ℕ :=
  navLsteps W a z0 A' + 1
    + (3 * (z0 + 1) + 2 + 1
        + (m * (2 * (W - 1 + RestLen) + 8) + ((W - 1 - m + RestLen) + 3 * m + 6)))

/-- 左向**写段**出口（`copyRunL_spec` 的出口，状态 `8`，头在残余段 `z` 上）。 -/
def leftWriteOut (W m : ℕ) (Rest L1 R6 : List ΓL) (g : ΓL) : Cfg (Fin 5 ⊕ Fin 10) ΓL :=
  ⟨Sum.inr 8, List.replicate m o
      ++ (s :: ((List.replicate (W - 1 - m) w ++ Rest).reverse
        ++ (x :: (List.replicate m o ++ g :: L1)))), z, R6⟩

/-- 左向整趟（`navL ▸ munchRun ▸ copyRun`）的出口：与写段出口同形，状态裹一层。 -/
def leftRoundOut (W m : ℕ) (Rest L1 R6 : List ΓL) (g : ΓL) :
    Cfg (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inr (Sum.inr 8), List.replicate m o
      ++ (s :: ((List.replicate (W - 1 - m) w ++ Rest).reverse
        ++ (x :: (List.replicate m o ++ g :: L1)))), z, R6⟩

/-! ## 3. 形状账（`#eval` 实测，见 `scratch/probe_seam.lean`）

三组参数真跑（`leftRound.run (leftSteps …)`，三组都落在状态 `8`）：

| 组 | W q m k a v z0 A' | Rest 长 | 步数 | 出口格子表 |
|---|---|---|---|---|
| 1 | 5 1 2 1 3 2 1 `[]` | 10 | **138** | `[(2,f),(1,t),(3,f),(2,f)]` |
| 2 | 6 3 1 2 4 1 2 `[]` | 12 | **205** | `[(1,f),(2,t),(4,f),(1,f)]` |
| 3 | 6 2 2 1 2 3 0 `[(0,f)]` | 12 | **159** | `[(2,f),(0,f),(1,t),(2,f),(3,f)]` |

（`m` = 写段轮数 = 残余段的 `o` 数 = `k+1`；格子表是 `vm`=镜像格、`A'`、`(k,t)`=新头格、`(a,f)`=旧头格、`(v,f)`=下一格。）

组 1 出口物理带子（`s` 分隔、`⟨z⟩` 头；每格长 `W=5`）：

```
ss x x z w w | s | o o o z w | o o x w w | o o o o z | o o o z w | s | o o ⟨z⟩
   状态槽(q=1)     镜像(2)      目标=encHeadW 5 1   旧头(a=3)    v=2        残余复原
```

对照 `oneStepIn`（同一组参数）物理带子（头在状态槽第一个 `o`，格子表同长、只差哪一格带标记）：

```
ss ⟨o⟩ o z w w | s | o o o z w | o o z w w | o o o o x | o o o z w | s | o o z
                     镜像(2)      z0 格(1)     头格(a=3,t)   v=2
```

`#eval` 真跑的两条附注：① 组 2 写段轮数必须是 `k+1=3`（不是镜像格的 `1`），否则停在
状态 `2`（左扫中）——这是写段「把残余段 `o^(k+1)` 搬进目标格」的直接后果；
② `Rest` 里的 `w` 个数不影响机器（`Rest` 是任意的 `s`/`x`-free 段），但要让「旧头格 +
`v` 格」的语义对上，`Rest` 必须取 `o^(a+1) ++ z :: (w^(W-(a+2)) ++ encCellW W v)`。

### 3.4 逐字核：差在哪（这是本批的结论）

**能对上的**（左向整趟本身没问题）：
* 目标格写成 `encHeadW W k` = `o^(k+1) x w^(W-k-2)` ✓（组 1：`ooxww`，k=1）；
* 旧头格降级成 `encCellW W a` ✓；下一格 `encCellW W v` 原样 ✓；
* 残余源段复原成 `s :: o^(k+1) :: z :: R6` ✓（`copyRun` 自己把 `y` 改回 `o`）；
* 每格长度仍 `W`（原地改写，不插不退）✓；头**左移一格** ✓（格子序号 −1）。

**还缺的三处**（⇒ 要补活，不是「形状错了」）：
1. **状态槽**：出口是 `x^(q+1) z w^(W-q-2)`（`readState` 的标记），`oneStepIn` 要
   `o^(q+1) z w^(W-q-2)`；而且新状态（镜像格那个 `m`）**还没写进状态槽**。
   ⇒ 要 dir=1 那套的 `rearm ▸ slotWriteS`。
2. **头的位置**：出口头停在**最右残余段的 `z`** 上、状态 `8`；`oneStepIn` 的头在**状态槽第一个 `o`** 上。
   ⇒ 要 `toMark3`（数三个 `s` 回槽）+ `slotNavX` + `toSlot0`。
   ⚑ **好消息**：出口左文的结构与 dir=1 的 `stepA` 出口（`midA`）**同形**——
   `o^(k+1) ++ s :: (X2 ++ s :: (X3 ++ s :: P))`，其中 `X3.rev = x^(q+1) ++ z :: w^(W-q-2)`
   正好是 `swC0 W q`。所以这五台**机本身原样能用**，只是 `seg_*` 的形状引理写死在 dir=1 的
   `swCells`/`swTail` 上，要按左向的 `X2` 重写一遍形状定理（机器不动）。
3. **格子表尾部多一格**：左向出口 = `(m,f) :: A' ++ (k,t) :: (a,f) :: (v,f) :: []`（头格后面**两格**，
   因为左向不把 `v` 那格当「新头格」吃掉——新头格是左边的 `z0` 格），
   而 `navLIn` / `oneStepIn` 要 `((m,f) :: A) ++ (a,t) :: (v,f) :: []`（头格后面**恰好一格**）。
   ⇒ 要把 `navL` 的入口尾部一般化成「头格后任意尾部（无 `x`）」：带子长度不变，**不是**插格；
   这一步同时也是让 `phase12` 的出口（`encCellsW W A ++ o^(v+1)` 之后还挂着 `B`）能直接喂左向的前提
   （dir=1 那边 `B = []` 是巧合，左向不是）。**不能**把多出来的那格删掉（带长单调：不许缩短）。

结论：**左向整趟本身是对的**（出口逐字核过：目标格 = `encHeadW W k`、旧头格 = `encCellW W a`、
`v` 格原样、残余段复原、每格长 `W`、头左移一格）；**接回主链要三件活**：
(a) `copyRunL_spec` 删 `hL`（§1 已证它拿不到，证明里本来也没用）；
(b) 回槽五台机 `toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0` 的左向形状引理（机器复用）；
(c) `navL` 入口尾部一般化（「恰好一格」→「任意尾部」）。做完 (a)(b)(c)，左向就能按
dir=1 的同一张循环表跑（`oneStepL ▸ phase12`，`phase12` 与方向无关）。
-/

end StepLeftSeam
end PvsNP

/-! ## 4. 拼 `navL` 需要的拆分件（补 `hL` 之后就能直接用）

`navL` 出口左文是 `o^(z0+1) ++ ((encCellsW W A').reverse ++ ((encCellW W m).reverse ++ …))`，
要喂给 `munchRun` 就得把它拆成 `o^(z0+1) ++ g :: L` 并证明 `g ≠ o`。
下面的 `ctxW_head` 就是这个拆分（`cellW_rev_head` 是单格版）。 -/

namespace PvsNP
namespace StepLeftSeam

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite

set_option maxHeartbeats 2000000

/-- `(A ++ c :: B).reverse = B.reverse ++ c :: A.reverse`。 -/
theorem rev_append_cons (A : List ΓL) (c : ΓL) (B : List ΓL) :
    (A ++ c :: B).reverse = B.reverse ++ c :: A.reverse := by
  rw [List.reverse_append, List.reverse_cons, List.append_assoc]
  simp

/-- **单格反转的头**：`(encCellW W v).reverse` 的第一个符号是 `w`（填非空）或 `z`（填空）。 -/
theorem cellW_rev_head (W v : ℕ) :
    ∃ g L, (encCellW W v).reverse = g :: L ∧ (g = w ∨ g = z) := by
  have hcell : encCellW W v
      = List.replicate (v + 1) o ++ z :: List.replicate (W - (v + 2)) w := rfl
  rw [hcell, rev_append_cons, List.reverse_replicate]
  rcases Nat.eq_zero_or_pos (W - (v + 2)) with hp | hp
  · rw [hp, List.replicate_zero, List.nil_append]
    exact ⟨z, (List.replicate (v + 1) o).reverse, rfl, Or.inr rfl⟩
  · obtain ⟨p', hp'⟩ : ∃ p', W - (v + 2) = p' + 1 := ⟨W - (v + 2) - 1, by omega⟩
    rw [hp', List.replicate_succ]
    exact ⟨w, List.replicate p' w ++ z :: (List.replicate (v + 1) o).reverse, rfl, Or.inl rfl⟩

/-- **格子串反转的头**：`(encCellsW W l).reverse ++ ((encCellW W m).reverse ++ Z)` 的第一个符号
一定不是 `o`（是 `w` 或 `z`，来自最靠左那一格的终止符/填充）。 -/
theorem ctxW_head : ∀ (W : ℕ) (l : List (ℕ × Bool)) (m : ℕ) (Z : List ΓL),
    (∀ p ∈ l, p.2 = false) →
    ∃ g L, (encCellsW W l).reverse ++ ((encCellW W m).reverse ++ Z) = g :: L ∧ g ≠ o
  | W, [], m, Z, _ => by
    obtain ⟨g, L0, hL0, hg⟩ := cellW_rev_head W m
    refine ⟨g, L0 ++ Z, ?_, ?_⟩
    · rw [show encCellsW W ([] : List (ℕ × Bool)) = [] from rfl, List.reverse_nil,
        List.nil_append, hL0]
      rfl
    · rcases hg with rfl | rfl <;> decide
  | W, (v, b) :: t, m, Z, h => by
    have hb : b = false := h (v, b) (List.mem_cons_self ..)
    subst hb
    have h' : ∀ p ∈ t, p.2 = false := fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨g, L, hh, hg⟩ := ctxW_head W t v ((encCellW W m).reverse ++ Z) h'
    refine ⟨g, L, ?_, hg⟩
    show (encCellW W v ++ encCellsW W t).reverse ++ ((encCellW W m).reverse ++ Z) = g :: L
    rw [List.reverse_append, List.append_assoc]
    exact hh

/-- **`navL` 出口左文的拆分**（`munchRun` 的入口形状）。 -/
theorem navLOut_split (W q m a v z0 k : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hA : ∀ p ∈ A', p.2 = false) :
    ∃ g L1, (navLOut W q m a v z0 k A' L R6).left
        = List.replicate (z0 + 1) o ++ g :: L1
      ∧ g ≠ o := by
  obtain ⟨g, L1, hsplit, hg⟩ :=
    ctxW_head W A' m (s :: (List.replicate (W - (q + 2)) w
      ++ z :: (List.replicate (q + 1) x ++ s :: L))) hA
  refine ⟨g, L1, ?_, hg⟩
  simp only [navLOut]
  rw [hsplit]

#print axioms PvsNP.StepLeftSeam.ctxW_head
#print axioms PvsNP.StepLeftSeam.navLOut_split

/-! ## 5. 左向整趟的 run 等式（`navL ▸ copyRunL`）

写段左边的 `Rest` = 出口要跨过的那一段：旧头格 `encCellW W a` + 下一格 `encCellW W v`。
写段轮数 = 残余段的 `o` 数 = `k+1`（目标格要写成 `encHeadW W k`）。 -/

/-- 写段要跨过的 `Rest`：`o^(a+1) z w^(W-(a+2))`（旧头格）+ `encCellW W v`（下一格）。 -/
def leftRest (W a v : ℕ) : List ΓL :=
  List.replicate (a + 1) o ++ z :: (List.replicate (W - (a + 2)) w ++ encCellW W v)

/-- 左向写段（链 `munchRun ▸ copyRun`）的步数。 -/
def leftMstep (W z0 r : ℕ) (RestLen : ℕ) : ℕ :=
  3 * (z0 + 1) + 2 + 1
    + (r * (2 * (W - 1 + RestLen) + 8) + ((W - 1 - r + RestLen) + 3 * r + 6))

/-- `encCellW W v` 里没有 `s`。 -/
theorem encCellW_ne_s (W v : ℕ) : ∀ c ∈ encCellW W v, c ≠ s := by
  intro c hc
  have h : encCellW W v = List.replicate (v + 1) o
      ++ z :: List.replicate (W - (v + 2)) w := rfl
  rw [h] at hc
  rcases List.mem_append.mp hc with hc | hc
  · rw [(List.mem_replicate.mp hc).2]; decide
  · rcases List.mem_cons.mp hc with hc | hc
    · rw [hc]; decide
    · rw [(List.mem_replicate.mp hc).2]; decide

/-- `encCellW W v` 里没有 `x`。 -/
theorem encCellW_ne_x (W v : ℕ) : ∀ c ∈ encCellW W v, c ≠ x := by
  intro c hc
  have h : encCellW W v = List.replicate (v + 1) o
      ++ z :: List.replicate (W - (v + 2)) w := rfl
  rw [h] at hc
  rcases List.mem_append.mp hc with hc | hc
  · rw [(List.mem_replicate.mp hc).2]; decide
  · rcases List.mem_cons.mp hc with hc | hc
    · rw [hc]; decide
    · rw [(List.mem_replicate.mp hc).2]; decide

/-- `leftRest` 里没有 `s`。 -/
theorem leftRest_ne_s (W a v : ℕ) : ∀ c ∈ leftRest W a v, c ≠ s := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · rw [(List.mem_replicate.mp h1).2]; decide
  · rcases List.mem_cons.mp h2 with rfl | h3
    · decide
    · rcases List.mem_append.mp h3 with h4 | h5
      · rw [(List.mem_replicate.mp h4).2]; decide
      · exact encCellW_ne_s W v c h5

/-- `leftRest` 里没有 `x`。 -/
theorem leftRest_ne_x (W a v : ℕ) : ∀ c ∈ leftRest W a v, c ≠ x := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · rw [(List.mem_replicate.mp h1).2]; decide
  · rcases List.mem_cons.mp h2 with rfl | h3
    · decide
    · rcases List.mem_append.mp h3 with h4 | h5
      · rw [(List.mem_replicate.mp h4).2]; decide
      · exact encCellW_ne_x W v c h5

/-- **左向整趟的 run + 全程不停机**：`navL ▸ munchRun ▸ copyRun` 从 `navLIn` 跑到写段出口
（状态 `Sum.inr (Sum.inr 8)`，头在残余段 `z` 上）。`m` = 镜像格值，`k` = 新符号
（写段轮数 = `k+1`）。 -/
theorem leftRound_run_aux (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (ha : a + 2 ≤ W) (hv : v + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) (hAW : ∀ p ∈ A', p.1 + 2 ≤ W)
    (hk : k + 3 ≤ W)
    (hsplit : (navLOut W q m a v z0 k A' L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1)
    (hg : g ≠ o) :
    leftRound.run (navLsteps W a z0 A' + 1 + leftMstep W z0 (k + 1) (leftRest W a v).length)
        (leftRoundIn W q m k a v z0 A' L R6)
        = leftRoundOut W (k + 1) (leftRest W a v) L1 R6 g
      ∧ ∀ i < navLsteps W a z0 A' + 1 + leftMstep W z0 (k + 1) (leftRest W a v).length,
          (leftRound.run i (leftRoundIn W q m k a v z0 A' L R6)).state ≠ leftRound.accept
          ∧ (leftRound.run i (leftRoundIn W q m k a v z0 A' L R6)).state ≠ leftRound.reject := by
  have hnav := navL_run W q m k a v z0 A' L R6 hq hm ha hv hz0 hA hAW
  have hnavS := navL_run_state W q m k a v z0 A' L R6 hq hm ha hv hz0 hA hAW
  have hout : navLOut W q m a v z0 k A' L R6
      = ⟨Sum.inr (Sum.inr (2 : Fin 4)), List.replicate (z0 + 1) o ++ g :: L1, x,
          List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
            ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellW W v
              ++ s :: (List.replicate (k + 1) o ++ z :: R6))))⟩ := by
    have hl : (navLOut W q m a v z0 k A' L R6).left
        = List.replicate (z0 + 1) o ++ g :: L1 := hsplit
    simp only [navLOut] at hl ⊢
    rw [hl]
  have hmain := copyRunL_run W (k + 1) z0 (leftRest W a v) L1 R6 g hg
    (leftRest_ne_s W a v) (leftRest_ne_x W a v) hz0 (by omega) (by omega)
  have hmainS := copyRunL_run_state W (k + 1) z0 (leftRest W a v) L1 R6 g hg
    (leftRest_ne_s W a v) (leftRest_ne_x W a v) hz0 (by omega) (by omega)
  have hR : List.replicate (W - (z0 + 2)) w ++ leftRest W a v
        ++ s :: (List.replicate (k + 1) o ++ z :: R6)
      = List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
          ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellW W v
            ++ s :: (List.replicate (k + 1) o ++ z :: R6)))) := by
    simp only [leftRest, List.append_assoc, List.cons_append]
  rw [hR] at hmain
  -- `copyRunL` 的入口 = 落点配置（left = `o^(z0+1) ++ g :: L1`）
  have hmainL : copyRunL.run (leftMstep W z0 (k + 1) (leftRest W a v).length)
      ⟨Sum.inl (0 : Fin 5), List.replicate (z0 + 1) o ++ g :: L1, x,
        List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
          ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellW W v
            ++ s :: (List.replicate (k + 1) o ++ z :: R6))))⟩
      = leftWriteOut W (k + 1) (leftRest W a v) L1 R6 g := by
    simpa only [leftWriteOut, leftMstep] using hmain
  rw [hR] at hmainS
  have hseq := Search5Run.seq_round navL copyRunL rfl (navLIn W q m k a v z0 A' L R6)
    (navLsteps W a z0 A')
    ⟨Sum.inr (Sum.inr (2 : Fin 4)), List.replicate (z0 + 1) o ++ g :: L1, x,
      List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
        ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellW W v
          ++ s :: (List.replicate (k + 1) o ++ z :: R6))))⟩
    (hnav.trans hout) hnavS (by rfl)
    (leftMstep W z0 (k + 1) (leftRest W a v).length)
    (leftWriteOut W (k + 1) (leftRest W a v) L1 R6 g)
    hmainL hmainS
  simp only [leftRound, leftRoundIn, leftWriteOut, leftRoundOut] at hseq ⊢
  exact hseq

/-- **左向整趟**（run 等式）。 -/
theorem leftRound_run (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (ha : a + 2 ≤ W) (hv : v + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) (hAW : ∀ p ∈ A', p.1 + 2 ≤ W)
    (hk : k + 3 ≤ W)
    (hsplit : (navLOut W q m a v z0 k A' L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1)
    (hg : g ≠ o) :
    leftRound.run (navLsteps W a z0 A' + 1 + leftMstep W z0 (k + 1) (leftRest W a v).length)
      (leftRoundIn W q m k a v z0 A' L R6)
      = leftRoundOut W (k + 1) (leftRest W a v) L1 R6 g :=
  (leftRound_run_aux W q m k a v z0 A' L R6 g L1 hq hm ha hv hz0 hA hAW hk hsplit hg).1

/-- **左向整趟全程不停机**。 -/
theorem leftRound_safe (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (ha : a + 2 ≤ W) (hv : v + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) (hAW : ∀ p ∈ A', p.1 + 2 ≤ W)
    (hk : k + 3 ≤ W)
    (hsplit : (navLOut W q m a v z0 k A' L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1)
    (hg : g ≠ o) :
    ∀ i < navLsteps W a z0 A' + 1 + leftMstep W z0 (k + 1) (leftRest W a v).length,
      (leftRound.run i (leftRoundIn W q m k a v z0 A' L R6)).state ≠ leftRound.accept
      ∧ (leftRound.run i (leftRoundIn W q m k a v z0 A' L R6)).state ≠ leftRound.reject :=
  (leftRound_run_aux W q m k a v z0 A' L R6 g L1 hq hm ha hv hz0 hA hAW hk hsplit hg).2

#print axioms PvsNP.StepLeftSeam.leftRound_run
#print axioms PvsNP.StepLeftSeam.leftRound_safe

#print axioms PvsNP.StepLeftSeam.leftRound_run

end StepLeftSeam
end PvsNP
