import PvsNP.PolySteps
import PvsNP.SpaceAccount

/-!
# T9 接口：把「段步数是多项式」变成 `SpaceDecider.d`

`PvsNP/SpaceSim.lean` 的 `SpaceDecider` 只有四个字段，其中 `d` 是空间指数：
`acceptsInSpace s.M x (x.length ^ s.d + s.d)`。本文件把 `d` 的**来源**钉死成两条路，
一条能用、一条不能用，都是显式 `d`。

## 两条路（这是本批最重要的结论）

**A. 多项式时间路线**（`exists_d_of_polyStep` / `spaceDecider_d_of_polyStep`）
若整趟步数 `steps`、每步空间 `space` 都是 `PolyStep`，则存在单一 `d`，使
`acceptsInSpace M x (|x|^d + d)` 等于真跑结果。`d` 显式：
`d = max (q.eval 1 + q.natDegree) (p.eval 1 + p.natDegree) + 1`，
其中 `q`、`p` 是 `polyStep_to_poly` 给出的 `C·(X+1)^D`。

**B. `configCount` 路线**（`exists_d_of_space_polyStep`）
只需要**空间**是多项式；时间只要是「塞得进 `configCount k m S`」就行。
`configCount` 是 `k(S+1)(m+1)^S + 1`，**指数级**的预算 —— 这正是 T9 枚举循环
（`2^m` 趟）唯一走得通的路：`2^m` 不是多项式（`not_polyStep_enum_loop`），
所以路线 A 对真实枚举循环**失效**，必须先证清 `2^m · poly(m) ≤ configCount k m (n^d+d)`。

也就是说：**`d` 存在，但「路线 A 直接给」的直觉是错的**；路线 B 缺的是一条纯算术
（`2^m ≤ (m+1)^S` 一类），见 `NOTES_T9_gaps.md` 的 G4。

判据：零 sorry / 零 admit，公理只有 propext / Classical.choice / Quot.sound。
-/

namespace PvsNP

/-! ## 1. 路线 A：步数 + 空间都是多项式 ⇒ 单一指数 `d` -/

/-- **T9 接口主引理（路线 A）**。`steps`、`space` 都是 `PolyStep` ⇒
存在单一 `d`（显式，见文件头）使 `acceptsInSpace M x (n^d + d)` 等于「`t` 步后是否 accept」。

`1 ≤ k` 是把「步数塞进 `configCount`」那一项消掉的条件（`Fin k` 非空）。 -/
theorem exists_d_of_polyStep {steps space : ℕ → ℕ}
    (hs : PolyStep steps) (hq : PolyStep space) :
    ∃ d, ∀ (n k m : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
      (c : Cfg (Fin k) (Fin m)) (t : ℕ),
      1 ≤ k → x.length = n →
      (∀ i ≤ t, (M.run i (M.init x)).space ≤ space n) →
      M.run t (M.init x) = c → M.halted c → t ≤ steps n →
      acceptsInSpace M x (n ^ d + d) = decide (c.state = M.accept) := by
  obtain ⟨q, hqb⟩ := polyStep_to_poly hq
  obtain ⟨p, hpb⟩ := polyStep_to_poly hs
  obtain ⟨D, hD⟩ := exists_plan_two q p
  refine ⟨D, ?_⟩
  intro n k m M x c t hk hxn hspace hrun hh ht
  refine TM.acceptsInSpace_of_run (b := space n) (S := n ^ D + D) M x ?_
    (fun i hi => by simpa [hxn] using hspace i hi) hrun hh ?_
  · calc space n ≤ q.eval n := hqb n
      _ ≤ n ^ D + D := (hD n).1
  · refine le_configCount_of_le_mul ?_
    have h1 : t ≤ n ^ D + D := le_trans ht (le_trans (hpb n) (hD n).2)
    have h4 : n ^ D + D ≤ k * (n ^ D + D + 1) := by
      calc n ^ D + D ≤ n ^ D + D + 1 := by omega
        _ = 1 * (n ^ D + D + 1) := by ring
        _ ≤ k * (n ^ D + D + 1) := Nat.mul_le_mul_right _ hk
    omega

/-- **填 `SpaceDecider.d` 的形状（路线 A）**：给一台机器和它的两步账，
`steps`/`space` 都是 `PolyStep` ⇒ 有一个常数 `d` 让**所有**输入都在预算
`|x|^d + d` 内跑出真实答案。这正是 `SpaceDecider.d` 要的「一个数管所有 `x`」。 -/
theorem spaceDecider_d_of_polyStep {k m : ℕ} (hk : 1 ≤ k) (M : TM (Fin k) (Fin m))
    (steps space : ℕ → ℕ) (hs : PolyStep steps) (hq : PolyStep space)
    (hspace : ∀ x : List Bool, ∀ i ≤ steps x.length,
      (M.run i (M.init x)).space ≤ space x.length)
    (hhalt : ∀ x : List Bool, M.halted (M.run (steps x.length) (M.init x))) :
    ∃ d, ∀ x : List Bool, acceptsInSpace M x (x.length ^ d + d)
      = decide ((M.run (steps x.length) (M.init x)).state = M.accept) := by
  obtain ⟨d, hd⟩ := exists_d_of_polyStep hs hq
  refine ⟨d, fun x => ?_⟩
  exact hd x.length k m M x (M.run (steps x.length) (M.init x)) (steps x.length)
    hk rfl (hspace x) rfl (hhalt x) (le_refl _)

/-! ## 2. 路线 B：只要空间是多项式（时间只要求「塞进 configCount」） -/

/-- **T9 接口（路线 B）**：`space` 是多项式 ⇒ 存在 `d`；时间不要求多项式，
只要求 `t ≤ configCount k m (n^d + d)`（枚举循环的 `2^m` 走这一条）。 -/
theorem exists_d_of_space_polyStep {space : ℕ → ℕ} (hq : PolyStep space) :
    ∃ d, ∀ (n k m : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
      (c : Cfg (Fin k) (Fin m)) (t : ℕ),
      x.length = n →
      (∀ i ≤ t, (M.run i (M.init x)).space ≤ space n) →
      M.run t (M.init x) = c → M.halted c → t ≤ configCount k m (n ^ d + d) →
      acceptsInSpace M x (n ^ d + d) = decide (c.state = M.accept) := by
  obtain ⟨q, hqb⟩ := polyStep_to_poly hq
  obtain ⟨D, hD⟩ := exists_plan_two q q
  refine ⟨D, ?_⟩
  intro n k m M x c t hxn hspace hrun hh ht
  refine TM.acceptsInSpace_of_run (b := space n) (S := n ^ D + D) M x ?_
    (fun i hi => by simpa [hxn] using hspace i hi) hrun hh ht
  calc space n ≤ q.eval n := hqb n
    _ ≤ n ^ D + D := (hD n).1

/-- **填 `SpaceDecider.d` 的形状（路线 B）**：唯一的条件是把步数塞进 `configCount`。 -/
theorem spaceDecider_d_of_configFit {k m : ℕ} (M : TM (Fin k) (Fin m))
    (steps space : ℕ → ℕ) (hq : PolyStep space)
    (hspace : ∀ x : List Bool, ∀ i ≤ steps x.length,
      (M.run i (M.init x)).space ≤ space x.length)
    (hhalt : ∀ x : List Bool, M.halted (M.run (steps x.length) (M.init x))) :
    ∃ d, (∀ x : List Bool, steps x.length ≤ configCount k m (x.length ^ d + d)) →
      ∀ x : List Bool, acceptsInSpace M x (x.length ^ d + d)
        = decide ((M.run (steps x.length) (M.init x)).state = M.accept) := by
  obtain ⟨d, hd⟩ := exists_d_of_space_polyStep hq
  refine ⟨d, fun hfit x => ?_⟩
  exact hd x.length k m M x (M.run (steps x.length) (M.init x)) (steps x.length)
    rfl (hspace x) rfl (hhalt x) (hfit x)

/-! ## 3. 两条路的判据（把「什么时候能用哪条」写成定理） -/

/-- 路线 A 的前提（`steps` 是多项式）在枚举循环上**不成立**：`2^m·(b+2m+7)` 不是多项式。
这条把「不能用路线 A 糊 T9」写成可检查的命题。 -/
theorem routeA_unavailable_for_enum_loop (b : ℕ) :
    ¬ PolyStep (fun m => 2 ^ m * (b + 2 * m + 7)) :=
  not_polyStep_enum_loop b

end PvsNP
