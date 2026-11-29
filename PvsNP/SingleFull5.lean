/-
# D44 相六：`singleTM5` —— 把 `unparkTM`（翻转）+ `stampTM`（成戳）并进同一台单机

## 结论（§0）

D43 的物理一拍是三段两台（`singleTM4 ▸ unparkTM ▸ stampTM`，`IterPhysical.iterStepP`）。
本文件把它们并成**一台机器、一条 δ 表** `singleTM5`，并给出「整趟 + 翻转」的端点等式。

### 关键发现：**|S| + 1 步的逐字端点不可达，必须多花一步**

`singleTM4` 的出口（`IterPhysical.singleTM4_exit`）是
`⟨70+c+n, hw^n ++ hx :: hw^(a*n+c) ++ (hz :: hz :: hz^(a+n) ++ L), hz, []⟩`
（左带近端在前 ⇒ 翻转过程中读头读到的符号序列是）

  `hz` → `hw`（`n` 个）→ `hx` → `hw`（`a*n+c-1` 个）→（下一格）`hz`。

要落点是 `roundIn (a*n+c) n (hz::hz^(a+n+1)++L)`，读头必须**恰好**左移
`|S| = a*n+c+1+n` 格（再多一格就读头越界、带面多一个 `hw`）。
但 `|S|` 依赖数据 `a`（`a*n+c-1` 个 `hw` 是变长的），而 δ 只能看 `(状态, 当前符号)`：
对 `a` 与 `a+1` 两条运行，前 `n+2` 步读到的符号、走过的状态**完全相同**，
故 δ 给出的动作序列也完全相同；于是「哪一步该停」不可能同时对上两者。
**⇒ 端点逐字相等 + 步数 = 原步数 + |S| + 1 是做不到的**（不是证不出来，是真命题不成立）。

### 可做的版本（本文件）：多花 1 步，端点**逐字相等**

δ5 在 `70+c+n` 上向左走（= 翻转），在 `71+c+n` 上「读到 `hz` 就右移一格并归零」
（因为 `hz` 是块后第一格，唯一的本地可辨终点）。于是：

* 第 1 步（`(70+c+n, hz)`）左移 → 进翻转态 `71+c+n`；
* 之后 `|S|-1` 步穿过块的 `|S|-1` 格（全部 `hw`/`hx`，仍左移）；
  ——这 `|S|` 步与 `unparkTM` 的 `|S|` 步**写同样的符号、移同样的方向**，
  所以带面与 `unpark` 的出口逐字相同，状态是 `71+c+n`；
* 再 1 步（读到块尾那个 `hw`）左移 → 读头到块外第一格 `hz`；
* 最后 1 步（读到 `hz`）**右移一格、状态 `0`** —— 正好把这一格 `hz` 换回左带，
  读头落回块的最后一格 `hw`。

净效果：`|S| + 2` 步后 `⟨0, hz::hz::hz^(a+n)++L, block.reverse的头, ...⟩`
——**与 `iterStepP`（`singleTM4 ▸ unpark ▸ stamp`）的端点逐字相同**，
只多花 1 步（`|S|+2` 而不是 `|S|+1`）。

零 sorry / 零 admit；未改任何已存在 `.lean`；公理 ⊆ {propext, Quot.sound, Classical.choice}。
-/
import PvsNP.IterPhysical

namespace PvsNP
namespace SingleFull5

open PvsNP.HeadTM3

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

/-! ## 1. `singleδ5` / `singleTM5` -/

/-- **相六 δ**：`q < 70+c+n` 与 `singleδ4` 逐条相同；`70+c+n` 起补两拍
（`70+c+n`：翻转第一步；`71+c+n`：翻转本体，读到 `hz` 就右移归零）。 -/
def singleδ5 (n c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q < 70 + c + n then PvsNP.SingleFull4.singleδ4 n c q g
  else if q = 70 + c + n then (71 + c + n, g, Dir.left)
  else if q = 71 + c + n then
    (if g = hz then (0, hz, Dir.right) else (71 + c + n, g, Dir.left))
  else (0, g, Dir.stay)

/-- **一台机（D44 版）**：只改 δ 与停机状态（`72+c+n`，本趟永不到达）。 -/
def singleTM5 (n c : ℕ) : TM ℕ ΓH :=
  { PvsNP.SingleFull4.singleTM4 n c with
    accept := 72 + c + n
    reject := 72 + c + n
    δ := singleδ5 n c }

theorem delta5 (n c : ℕ) : (singleTM5 n c).δ = singleδ5 n c := rfl

theorem singleδ5_of_lt (n c q : ℕ) (g : ΓH) (h : q < 70 + c + n) :
    singleδ5 n c q g = PvsNP.SingleFull4.singleδ4 n c q g := by
  unfold singleδ5
  rw [if_pos h]

/-- 出口态 `70+c+n`：无条件左移（翻转起步）。 -/
theorem singleδ5_E (n c : ℕ) (g : ΓH) :
    singleδ5 n c (70 + c + n) g = (71 + c + n, g, Dir.left) := by
  unfold singleδ5
  rw [if_neg (by omega), if_pos rfl]

/-- 翻转态读到 `hz`：右移一格、状态归零（本地可辨的终点）。 -/
theorem singleδ5_F_hz (n c : ℕ) :
    singleδ5 n c (71 + c + n) hz = (0, hz, Dir.right) := by
  unfold singleδ5
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  simp

/-- 翻转态读到非 `hz`：继续左移、状态不动。 -/
theorem singleδ5_F_other (n c : ℕ) (g : ΓH) (h : g ≠ hz) :
    singleδ5 n c (71 + c + n) g = (71 + c + n, g, Dir.left) := by
  unfold singleδ5
  rw [if_neg (by omega), if_neg (by omega), if_neg h]
  simp

/-- 停机判定：状态 `= 72+c+n`（本趟永不出现，故整趟不会被「冻结」）。 -/
theorem halted5_iff (n c : ℕ) (cfg : Cfg ℕ ΓH) :
    (singleTM5 n c).halted cfg ↔ cfg.state = 72 + c + n := by
  rcases cfg with ⟨q, l, a, r⟩
  simp only [TM.halted, singleTM5]
  constructor
  · rintro (h | h) <;> omega
  · intro h; left; exact h

/-- 翻转途中不停机（状态 `71+c+n`、`0` 都不是停机态）。 -/
theorem not_halted5 (n c : ℕ) (q : ℕ) (hq : q ≠ 72 + c + n)
    (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ¬ (singleTM5 n c).halted (cfH q L (a :: R)) := by
  rw [halted5_iff]
  simp [cfH]
  exact hq

/-! ## 2. 翻转单步：两个状态各一条 -/

/-- `70+c+n` 上一步（左带有货）：左移、进翻转态。 -/
theorem stepE_cons (n c : ℕ) (b a : ΓH) (L' R : List ΓH) :
    (singleTM5 n c).step (cfH (70 + c + n) (b :: L') (a :: R))
      = cfH (71 + c + n) L' (b :: a :: R) := by
  have hh := not_halted5 n c (70 + c + n) (by omega) (b :: L') a R
  rw [TM.step, if_neg hh]
  change (singleTM5 n c).move (singleδ5 n c (70 + c + n) a).1 (b :: L')
      (singleδ5 n c (70 + c + n) a).2.1 R (singleδ5 n c (70 + c + n) a).2.2
    = cfH (71 + c + n) L' (b :: a :: R)
  rw [singleδ5_E n c a]
  simp [TM.move, cfH]

/-- 翻转态一步（读 `b`）：读 `hz` 就右移归零，否则左移。 -/
theorem stepF_cons (n c : ℕ) (b a : ΓH) (L' R : List ΓH) (hb : a ≠ hz) :
    (singleTM5 n c).step (cfH (71 + c + n) (b :: L') (a :: R))
      = cfH (71 + c + n) L' (b :: a :: R) := by
  have hh := not_halted5 n c (71 + c + n) (by omega) (b :: L') a R
  rw [TM.step, if_neg hh]
  change (singleTM5 n c).move (singleδ5 n c (71 + c + n) a).1 (b :: L')
      (singleδ5 n c (71 + c + n) a).2.1 R (singleδ5 n c (71 + c + n) a).2.2
    = cfH (71 + c + n) L' (b :: a :: R)
  rw [singleδ5_F_other n c a hb]
  simp [TM.move, cfH]

/-- 翻转态一步（读 `hz`）：右移一格、状态归零。 -/
theorem stepF_hz (n c : ℕ) (b : ΓH) (L' : List ΓH) (b' : ΓH) (R : List ΓH) :
    (singleTM5 n c).step (cfH (71 + c + n) (b :: L') (hz :: b' :: R))
      = cfH 0 (hz :: b :: L') (b' :: R) := by
  have hh := not_halted5 n c (71 + c + n) (by omega) (b :: L') hz (b' :: R)
  rw [TM.step, if_neg hh]
  change (singleTM5 n c).move (singleδ5 n c (71 + c + n) hz).1 (b :: L')
      (singleδ5 n c (71 + c + n) hz).2.1 (b' :: R) (singleδ5 n c (71 + c + n) hz).2.2
    = cfH 0 (hz :: b :: L') (b' :: R)
  rw [singleδ5_F_hz n c]
  simp [TM.move, cfH]

/-! ## 3. 翻转链：`71+c+n` 上穿过一串非 `hz` 格子 -/

/-- **翻转链**：从 `cfH (71+c+n) (S ++ L) (hd :: T)` 出发，只要 `S` 与 `hd` 都不是 `hz`，
`|S|` 步就把 `S` 逐格搬回右带（与 `StreamPark.unpark_aux` 同一本书，只是状态换成 `71+c+n`）。 -/
theorem chain_F (n c : ℕ) :
    ∀ (S L T : List ΓH) (hd : ΓH), (∀ x ∈ S, x ≠ hz) → hd ≠ hz →
      (singleTM5 n c).run S.length (cfH (71 + c + n) (S ++ L) (hd :: T))
        = cfH (71 + c + n) L (S.reverse ++ hd :: T)
  | [], L, T, hd, _, _ => by simp [TM.run]
  | a :: S', L, T, hd, hS, hhd => by
    have ha : a ≠ hz := hS a (by simp)
    show (singleTM5 n c).run (S'.length + 1) (cfH (71 + c + n) (a :: (S' ++ L)) (hd :: T))
        = cfH (71 + c + n) L ((a :: S').reverse ++ hd :: T)
    rw [TM.run, stepF_cons n c a hd (S' ++ L) T hhd]
    rw [chain_F n c S' L (hd :: T) a (fun x hx => hS x (by simp [hx])) ha]
    simp

/-! ## 4. 整趟：相一~五（`singleTM4`）+ 相六（本机），端点与
`singleTM4 ▸ unparkTM ▸ stampTM` **逐字相等**（多花 1 步） -/

/-- `replicate` 拆头（`m ≥ 1`）。 -/
theorem rep_succ5 {m : ℕ} (hm : 1 ≤ m) (x : ΓH) :
    List.replicate m x = x :: List.replicate (m - 1) x :=
  PvsNP.IterPhysical.rep_succ_loc hm x

theorem hx_ne_hz5 : hx ≠ hz := by decide

/-- 块 `hw^(n-1) ++ hx :: hw^(a*n+c)` 的元素都不是 `hz`。 -/
theorem block_mem_ne_hz (n c a : ℕ) :
    ∀ x ∈ (List.replicate (n - 1) hw ++ hx :: List.replicate (a*n + c) hw), x ≠ hz := by
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hx
  rcases hx with ⟨_, h⟩ | h | ⟨_, h⟩
  · subst h; exact PvsNP.HeadTM3.hw_ne_hz
  · subst h; exact hx_ne_hz5
  · subst h; exact PvsNP.HeadTM3.hw_ne_hz

/-- `hw` 块的「尾补一格」：`hw^(k-1) ++ [hw] = hw^k`（`k ≥ 1`）。 -/
theorem rep_snoc5 {k : ℕ} : List.replicate k hw ++ [hw] = hw :: List.replicate k hw := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [show List.replicate (j + 1) hw = hw :: List.replicate j hw from rfl,
      List.cons_append, ih]

/-- **块的倒置**：`(hw^(n-1) ++ hx :: hw^m).reverse = hw :: (hw^(m-1) ++ hx :: hw^(n-1))`。 -/
theorem Brev (n c a : ℕ) (hac : 1 ≤ a*n + c) :
    (List.replicate (n - 1) hw ++ hx :: List.replicate (a*n + c) hw).reverse
      = hw :: (List.replicate (a*n + c - 1) hw ++ hx :: List.replicate (n - 1) hw) := by
  rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.reverse_replicate,
    List.append_assoc, rep_succ5 hac, List.cons_append]
  simp

/-- **翻转后两步**：左移一格（读到块外第一格 `hz`）再右移一格归零 —— 两拍互逆，带面还原。 -/
theorem flip_end2 (n c : ℕ) (x : ΓH) (Lz' : List ΓH) (b : ΓH) (hb : b ≠ hz)
    (R : List ΓH) :
    (singleTM5 n c).run 2 (cfH (71 + c + n) (hz :: x :: Lz') (b :: R))
      = cfH 0 (hz :: x :: Lz') (b :: R) := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add (m := 1)]
  rw [show (singleTM5 n c).run 1 (cfH (71 + c + n) (hz :: x :: Lz') (b :: R))
      = cfH (71 + c + n) (x :: Lz') (hz :: b :: R) from by
    rw [show (singleTM5 n c).run 1 _ = (singleTM5 n c).step _ from rfl]
    rw [stepF_cons n c hz b (x :: Lz') R hb]]
  rw [show (singleTM5 n c).run 1 (cfH (71 + c + n) (x :: Lz') (hz :: b :: R))
      = cfH 0 (hz :: x :: Lz') (b :: R) from by
    rw [show (singleTM5 n c).run 1 _ = (singleTM5 n c).step _ from rfl]
    rw [stepF_hz n c x Lz' b R]]

/-- 尾段对齐：`(hw^(m-1) ++ hx :: hw^(n-1)) ++ [hw, hz] = hw^(m-1) ++ hx :: (hw^n ++ [hz])`。 -/
theorem tail_eq (n m : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (List.replicate (m - 1) hw ++ hx :: List.replicate (n - 1) hw) ++ [hw, hz]
      = List.replicate (m - 1) hw ++ hx :: (List.replicate n hw ++ [hz]) := by
  rw [PvsNP.IterPhysical.rep_tail_loc hn]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **相六（合并版）**：从 `singleTM4` 的出口出发，`|S| + 2` 步（`|S| = a*n+c+1+n`）
落到 `roundIn (a*n+c) n (hz :: hz^(a+n+1) ++ L)` —— 也就是 `singleTM4 ▸ unparkTM ▸ stampTM`
的端点逐字不变。 -/
theorem singleTM5_flip (n c a : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    (singleTM5 n c).run (a*n + c + 1 + n + 2)
        ((PvsNP.SingleFull4.singleTM4 n c).run
          (PvsNP.IterPhysical.singleSteps a n c)
          (PvsNP.HornerPoly.roundIn a n L))
      = cfH 0 (hz :: hz :: (List.replicate (a+n) hz ++ L))
          (List.replicate (a*n + c) hw ++ hx :: (List.replicate n hw ++ [hz])) := by
  have hac : 1 ≤ a*n + c := by
    have h1 : 1 ≤ a*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  rw [PvsNP.IterPhysical.singleTM4_exit n c a ha hc hn L]
  set B : List ΓH := List.replicate (n - 1) hw ++ hx :: List.replicate (a*n + c) hw with hB
  have hsplit : List.replicate n hw ++ hx :: List.replicate (a*n + c) hw = hw :: B := by
    rw [rep_succ5 hn, List.cons_append]
  have hlen : B.length + 2 = a*n + c + 1 + n + 1 := by
    simp [hB, List.length_append, List.length_cons, List.length_replicate]
    omega
  -- 第一步：`70+c+n` 左移（读 `hz`），进翻转态
  rw [show a*n + c + 1 + n + 2 = 1 + (B.length + 2) from by omega]
  rw [TM.run_add (m := 1)]
  rw [show (singleTM5 n c).run 1 (cfH (70 + c + n)
        ((List.replicate n hw ++ hx :: List.replicate (a*n + c) hw)
          ++ (hz :: hz :: (List.replicate (a+n) hz ++ L))) (hz :: []))
      = cfH (71 + c + n) (B ++ (hz :: hz :: (List.replicate (a+n) hz ++ L))) (hw :: hz :: []) from by
      rw [hsplit, List.cons_append]
      rw [show (singleTM5 n c).run 1 _ = (singleTM5 n c).step _ from rfl, stepE_cons]]
  -- 翻转链：`B`（`|S|-1` 格，全部非 `hz`）逐格搬回右带
  rw [show B.length + 2 = B.length + (1 + 1) from by omega]
  rw [TM.run_add (m := B.length),
    chain_F n c B (hz :: hz :: (List.replicate (a+n) hz ++ L)) (hz :: []) hw
      (block_mem_ne_hz n c a) PvsNP.HeadTM3.hw_ne_hz]
  -- 后两步：左移一格（读块尾 `hw`）到块外第一格 `hz`，再右移一格归零 —— 带面还原
  rw [Brev n c a hac, List.cons_append]
  rw [flip_end2 n c hz (List.replicate (a+n) hz ++ L) hw PvsNP.HeadTM3.hw_ne_hz
    ((List.replicate (a*n + c - 1) hw ++ hx :: List.replicate (n - 1) hw) ++ hw :: hz :: [])]
  rw [tail_eq n (a*n + c) hac hn, rep_succ5 hac]
  simp only [List.cons_append]

/-! ## 5. 相一~五在两机上同步：`step_agree45` / `run_agree45` -/

/-- 状态 `< 70+c+n` 时两机一步相同（`δ5 = δ4`；`TM4` 只在 `70+c+n` 停，`TM5` 只在 `72+c+n` 停）。 -/
theorem step_agree45 (n c : ℕ) (cfg : Cfg ℕ ΓH) (h : cfg.state < 70 + c + n) :
    (singleTM5 n c).step cfg = (PvsNP.SingleFull4.singleTM4 n c).step cfg := by
  rcases cfg with ⟨q, L, a, R⟩
  have hq : q < 70 + c + n := by simpa using h
  have h5 : ¬ (singleTM5 n c).halted ⟨q, L, a, R⟩ := by
    rw [halted5_iff]
    simp only [Cfg.state]
    omega
  have h4 : ¬ (PvsNP.SingleFull4.singleTM4 n c).halted ⟨q, L, a, R⟩ := by
    rw [PvsNP.SingleFull4.halted4_iff]
    simp only [Cfg.state]
    omega
  rw [TM.step, TM.step, if_neg h5, if_neg h4]
  change (singleTM5 n c).move (singleδ5 n c q a).1 L (singleδ5 n c q a).2.1 R
      (singleδ5 n c q a).2.2
    = (PvsNP.SingleFull4.singleTM4 n c).move
        (PvsNP.SingleFull4.singleδ4 n c q a).1 L (PvsNP.SingleFull4.singleδ4 n c q a).2.1 R
        (PvsNP.SingleFull4.singleδ4 n c q a).2.2
  rw [singleδ5_of_lt n c q a hq]
  rfl

/-- **`run_agree45`**：只要 `singleTM4` 沿途状态都 `< 70+c+n`（也就是还没到停机态），
两台机跑同样步数结果逐字相同。 -/
theorem run_agree45 (n c : ℕ) :
    ∀ (j : ℕ) (cfg : Cfg ℕ ΓH),
      (∀ i, i < j → ((PvsNP.SingleFull4.singleTM4 n c).run i cfg).state < 70 + c + n) →
      (singleTM5 n c).run j cfg = (PvsNP.SingleFull4.singleTM4 n c).run j cfg
  | 0, _, _ => rfl
  | j + 1, cfg, h => by
    have h0 := h 0 (by omega)
    have hs : ∀ i, (PvsNP.SingleFull4.singleTM4 n c).run (i + 1) cfg
        = (PvsNP.SingleFull4.singleTM4 n c).run i
            ((PvsNP.SingleFull4.singleTM4 n c).step cfg) := by
      intro i
      rw [show i + 1 = 1 + i from by omega, TM.run_add (m := 1)]
      rfl
    calc (singleTM5 n c).run (j + 1) cfg
        = (singleTM5 n c).run j ((singleTM5 n c).step cfg) := by
          rw [show j + 1 = 1 + j from by omega, TM.run_add (m := 1)]
          rfl
      _ = (singleTM5 n c).run j ((PvsNP.SingleFull4.singleTM4 n c).step cfg) := by
          rw [step_agree45 n c cfg h0]
      _ = (PvsNP.SingleFull4.singleTM4 n c).run j
            ((PvsNP.SingleFull4.singleTM4 n c).step cfg) :=
          run_agree45 n c j ((PvsNP.SingleFull4.singleTM4 n c).step cfg)
            (fun i hi => by rw [← hs i]; exact h (i + 1) (by omega))
      _ = (PvsNP.SingleFull4.singleTM4 n c).run (j + 1) cfg := (hs j).symm

/-! ## 6. 整趟：`singleTM5` 一条 `run` 走完相一~六，端点 = `iterStepP` 的端点 -/

/-- **`singleTM5_run`**：整趟（相一~五 `singleTM4` 原样 + 相六合并版）——
前提只有一条「`singleTM4` 沿途不停在 `70+c+n`」（= 式 (1)，见 NOTES_D44_SIX §4：
这是**唯一**剩余，且与相六无关，纯相一~五的状态界）。
步数 = 原步数 `singleSteps` + 翻转 `a*n+c+1+n` + **2**。 -/
theorem singleTM5_run (n c a : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH)
    (hbd : ∀ i, i < PvsNP.IterPhysical.singleSteps a n c →
      ((PvsNP.SingleFull4.singleTM4 n c).run i (PvsNP.HornerPoly.roundIn a n L)).state
        < 70 + c + n) :
    (singleTM5 n c).run
        (PvsNP.IterPhysical.singleSteps a n c + (a*n + c + 1 + n) + 2)
        (PvsNP.HornerPoly.roundIn a n L)
      = cfH 0 (hz :: hz :: (List.replicate (a+n) hz ++ L))
          (List.replicate (a*n + c) hw ++ hx :: (List.replicate n hw ++ [hz])) := by
  rw [show PvsNP.IterPhysical.singleSteps a n c + (a*n + c + 1 + n) + 2
        = PvsNP.IterPhysical.singleSteps a n c + (a*n + c + 1 + n + 2) from by omega,
    TM.run_add (m := PvsNP.IterPhysical.singleSteps a n c),
    run_agree45 n c (PvsNP.IterPhysical.singleSteps a n c)
      (PvsNP.HornerPoly.roundIn a n L) hbd]
  exact singleTM5_flip n c a ha hc hn L

/-- **物理一拍（单机版）**：一台 `singleTM5` 跑 `roundSteps5` 步。 -/
def roundSteps5 (a n c : ℕ) : ℕ := PvsNP.IterPhysical.singleSteps a n c + (a*n + c + 1 + n) + 2

def iterStepS (a n c : ℕ) (X : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  (singleTM5 n c).run (roundSteps5 a n c) X

/-- **`iterStep_single`**：一拍就是**这一台单机**——落点与名义 `iterStep`（以及三段两台
`iterStepP`）的端点逐字相同。 -/
theorem iterStep_single (a n c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH)
    (hbd : ∀ i, i < PvsNP.IterPhysical.singleSteps a n c →
      ((PvsNP.SingleFull4.singleTM4 n c).run i (PvsNP.HornerPoly.roundIn a n L)).state
        < 70 + c + n) :
    iterStepS a n c (PvsNP.HornerPoly.roundIn a n L)
      = PvsNP.IterPhysical.iterStepP a n c (PvsNP.HornerPoly.roundIn a n L) := by
  unfold iterStepS roundSteps5
  rw [singleTM5_run n c a ha hc hn L hbd,
    PvsNP.IterPhysical.flip_stamped n c a ha hc hn L,
    PvsNP.HornerPoly.roundIn]
  rw [show a + n + 1 = (a + n) + 1 from by omega, rep_succ5 (by omega : 1 ≤ (a+n) + 1)]
  rw [show (a + n) + 1 - 1 = a + n from by omega]
  simp only [List.cons_append]

end SingleFull5
end PvsNP
