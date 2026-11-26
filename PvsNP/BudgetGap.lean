import PvsNP.SpaceMono2

/-!
# 「空间调大不改结论」的**反例**：本路线接不到 `PSPACE` 口径的原因

`CodeEmit.acceptsInSpace_mono_space` 只有**一个方向**：

    acc(M, x, S) = true → S ≤ S' → acc(M, x, S') = true

反方向**是假的**，本文件给出一台具体机器把它打成 `false`。

## 为什么这和 `codeOracle` 路线有关

`CodePrinter` 的链在非空输入上产出的预算字段是 `padLen (s.d+1) |x|`，
而 `PSPACE` 的口径是 `|x|^(s.d) + s.d`。两者只差「预算大小」，看上去
`SpaceMono2.pow_add_le_padLen_succ` + `acceptsInSpace_mono_space` 就能接上 ——
但那两条只给 `x ∈ L → 打印机接受`。

要拿到 `(打印机接受 → x ∈ L)` 就得要**下**单调：`acc(M,x,S') = true → acc(M,x,S) = true`。
本文件证明这条**不成立**（`acceptsInSpace_not_mono_space`），机器是
「一路右移、读到空白就接受」：

* `S = 1`：输入 `[true]` 的初始格局空间恰好 1，但第一步右移就撑到 2 ⇒ `runInSpace` 返回 `none` ⇒ `false`；
* `S = 46`：空间够，2 步后接受 ⇒ `true`。

（`46 = padLen 1 1 = 2·blk 3 2 = 2·(2³·3-1)`，正好是 `d = 0, n = 1` 时链会吐出的预算。）

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

/-- 反例机器（`Fin 3` 状态、`Fin 2` 字母）：状态 0 一路右移，
读到空白就进接受态 1；其余状态原地不动。 -/
def ceTM : TM (Fin 3) (Fin 2) :=
  TM.ofData
    ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 2), (fun _ => (1 : Fin 2)),
      fun q g =>
        match q.val with
        | 0 => if g.val = 0 then ((1 : Fin 3), g, Dir.stay)
               else ((0 : Fin 3), g, Dir.right)
        | 1 => ((1 : Fin 3), g, Dir.stay)
        | _ => ((2 : Fin 3), g, Dir.stay))

/-- 预算 1：输入 `[true]` 第一步就撑破空间 ⇒ 拒绝。 -/
theorem ceTM_acc_one : acceptsInSpace ceTM [true] 1 = false := by
  decide

/-- 预算 46（= `padLen 1 1`）：空间够，2 步后接受。 -/
theorem ceTM_acc_fortySix : acceptsInSpace ceTM [true] 46 = true := by
  decide

/-- **单调性不是双边的**：空间调大**会**把 `false` 变成 `true`。 -/
theorem acceptsInSpace_not_mono_space :
    ¬ (∀ (k m : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool) (S S' : ℕ),
        S ≤ S' → acceptsInSpace M x S' = true → acceptsInSpace M x S = true) := by
  intro h
  have h1 : acceptsInSpace ceTM [true] 1 = true :=
    h 3 2 ceTM [true] 1 46 (by omega) ceTM_acc_fortySix
  rw [ceTM_acc_one] at h1
  exact absurd h1 (by decide)

/-- `padLen 1 1 = 46`（链在 `d = 0, n = 1` 时吐出的预算值）。 -/
theorem padLen_one_one : padLen 1 1 = 46 := by
  unfold padLen PowProof.blk
  rw [Nat.log_one_right]
  norm_num

/-- **`codeOracle` 路线最后一步的反例**：存在合法的 `PSPACE` 见证 `s`（
`L = {x | acc(s.M, x, |x|^d + d)}`）以及输入 `x`，使

* 打印机（预算 `padLen (d+1) |x|`）会说 **接受**，
* 但 `x ∉ L`。

即：`pow_add_le_padLen_succ`（预算变大）+ `acceptsInSpace_mono_space`（小 ⇒ 大）
**只够推出 `L ⊆ 打印机语言`**，反方向是假的 —— 「链上预算 `padLen`」这条路线
在**同一个见证机**上是接不到 `PSPACE` 口径的。修法要么换预算（打印 `|x|^d + d`），
要么要求见证机真的停机（`acceptsInSpace_eq_of_le_of_halts` 的前提），
要么建解释器（把 `s` 换成 clocked 版）。 -/
theorem naive_padLen_bridge_fails :
    ∃ (s : SpaceDecider) (L : Language),
      (∀ x, x ∈ L ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true) ∧
      ∃ x, acceptsInSpace s.M x (padLen (s.d + 1) x.length) = true ∧ x ∉ L := by
  refine ⟨⟨3, 2, ceTM, 0⟩, {x | acceptsInSpace ceTM x 1 = true}, ?_, [true], ?_, ?_⟩
  · -- `L` 的口径就是预算 `0^0 + 0 = 1`
    intro x
    simp
  · -- 预算 `padLen (0+1) 1 = 46` 下接受
    show acceptsInSpace ceTM [true] (padLen (0 + 1) [true].length) = true
    rw [show ([true] : List Bool).length = 1 from rfl, show (0 : ℕ) + 1 = 1 from rfl,
      padLen_one_one]
    exact ceTM_acc_fortySix
  · -- 但小预算下拒绝 ⇒ 不在 `L` 里
    intro hmem
    have h : acceptsInSpace ceTM [true] 1 = true := hmem
    rw [ceTM_acc_one] at h
    exact absurd h (by decide)

end PvsNP

#print axioms PvsNP.ceTM_acc_one
#print axioms PvsNP.ceTM_acc_fortySix
#print axioms PvsNP.acceptsInSpace_not_mono_space
#print axioms PvsNP.naive_padLen_bridge_fails
