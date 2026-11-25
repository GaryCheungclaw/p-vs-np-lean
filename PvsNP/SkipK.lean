import PvsNP.SegNav

/-!
# 跳过 k 段一元（`SegNav.skip2` 的推广）

五段表的线性检索里，「推进到下一项」和「命中后从 `g` 的副本跳到 `q'`」都是同一个动作：
**从任意一段的第一个 `o` 出发，往右数 `k` 个段终止符 `z`，落在第 `k+1` 段的第一个符号上**。
`SegNav.skip2` 是 `k = 2` 的特例（已提交）；这里做成**通用版**，一次拿到 1..5。

带子形状（`groups`）：

```
groups [a, b, c] = o^(a+1) z  o^(b+1) z  o^(c+1) z     （就是 encU a ++ encU b ++ encU c）
```

机器 `skipZ k` 用**自然数当状态**（`TM ℕ ΓL`）：状态 `j` = 「正在走第 j 段」，
读到 `o` 原地右行、读到 `z` 进 `j+1`，到 `k` 就接受（= 第 k 段之后）。
用 `ℕ` 而不是 `Fin _` 是为了让 `k` 是参数（`Fin (k+2)` 的归纳写不出来）；
反正装配时所有机器最终都要重编成一台 `Fin K`，这里省一层。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace SkipK

open PvsNP Lookup

/-! ## 1. 段串 -/

/-- 一串一元段的拼接。 -/
def groups (gs : List ℕ) : List ΓL := (gs.map encU).flatten

theorem groups_cons (a : ℕ) (t : List ℕ) : groups (a :: t) = encU a ++ groups t := by
  simp [groups]

theorem groups_cons_eq (a : ℕ) (t : List ℕ) :
    groups (a :: t) = o :: (List.replicate a o ++ z :: groups t) := by
  simp [groups_cons, encU_eq, List.cons_append]

theorem reverse_encU (n : ℕ) : (encU n).reverse = z :: List.replicate (n + 1) o := by
  simp [encU]

/-- 段串反过来：`(groups (a :: t))^R = (groups t)^R ++ z o^(a+1)`。 -/
theorem groups_rev_cons (a : ℕ) (t : List ℕ) :
    (groups (a :: t)).reverse = (groups t).reverse ++ (z :: List.replicate (a + 1) o) := by
  rw [groups_cons, List.reverse_append, reverse_encU]

/-- 段串的「反着摆」版本：`rgroups [a,b] = (z o^(b+1)) ++ (z o^(a+1))`。 -/
def rgroups : List ℕ → List ΓL
  | [] => []
  | g :: t => rgroups t ++ (z :: List.replicate (g + 1) o)

theorem groups_rev_eq : ∀ (gs : List ℕ), (groups gs).reverse = rgroups gs
  | [] => by simp [groups, rgroups]
  | a :: t => by rw [groups_rev_cons, groups_rev_eq t]; rfl

/-- `o^n ++ o :: L = o^(n+1) ++ L`（整形的钥匙）。 -/
theorem rep_cons (n : ℕ) (L : List ΓL) :
    List.replicate n o ++ o :: L = List.replicate (n + 1) o ++ L := by
  simp [List.replicate_succ']

/-- `o^n ++ (o :: L) = o :: (o^n ++ L)`（把左边的 `o` 提到前面）。 -/
theorem rep_cons' : ∀ (n : ℕ) (L : List ΓL),
    List.replicate n o ++ o :: L = o :: (List.replicate n o ++ L)
  | 0, _ => rfl
  | n + 1, L => by
    show o :: (List.replicate n o ++ o :: L) = o :: (o :: (List.replicate n o ++ L))
    rw [rep_cons' n L]

/-! ## 2. 机器 -/

/-- 跳过 `k` 段一元：状态 `j` 走第 `j` 段，读到 `z` 进 `j+1`，`k` 接受。 -/
def skipZ (k : ℕ) : TM ℕ ΓL where
  start := 0
  accept := k
  reject := k + 1
  blank := z
  inp := fun _ => o
  δ := fun j g =>
    if j < k then
      (if g = o then (j, o, Dir.right)
       else if g = z then (j + 1, z, Dir.right)
       else (k + 1, g, Dir.stay))
    else (j, g, Dir.stay)

/-! ## 3. 单步 -/

theorem run1_o (k j : ℕ) (hj : j < k) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (skipZ k).run 1 ⟨j, L, o, c :: R⟩ = ⟨j, o :: L, c, R⟩ := by
  have hk : j ≠ k := by omega
  have hk' : j ≠ k + 1 := by omega
  show (skipZ k).step ⟨j, L, o, c :: R⟩ = _
  rw [TM.step]
  have hnh : ¬(skipZ k).halted ⟨j, L, o, c :: R⟩ := by
    rintro (h | h)
    · exact hk h
    · exact hk' h
  rw [if_neg hnh]
  simp [skipZ, hj, TM.move]

theorem run1_z (k j : ℕ) (hj : j < k) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (skipZ k).run 1 ⟨j, L, z, c :: R⟩ = ⟨j + 1, z :: L, c, R⟩ := by
  have hk : j ≠ k := by omega
  have hk' : j ≠ k + 1 := by omega
  have hzo : z ≠ o := by decide
  show (skipZ k).step ⟨j, L, z, c :: R⟩ = _
  rw [TM.step]
  have hnh : ¬(skipZ k).halted ⟨j, L, z, c :: R⟩ := by
    rintro (h | h)
    · exact hk h
    · exact hk' h
  rw [if_neg hnh]
  simp [skipZ, hj, TM.move, hzo]

/-- 走到不该出现的符号上：进拒绝态（兜底，原地不动）。 -/
theorem run1_bad (k j : ℕ) (hj : j < k) (L : List ΓL) (c : ΓL) (R : List ΓL)
    (ho : c ≠ o) (hz : c ≠ z) :
    (skipZ k).run 1 ⟨j, L, c, R⟩ = ⟨k + 1, L, c, R⟩ := by
  have hk : j ≠ k := by omega
  have hk' : j ≠ k + 1 := by omega
  show (skipZ k).step ⟨j, L, c, R⟩ = _
  rw [TM.step]
  have hnh : ¬(skipZ k).halted ⟨j, L, c, R⟩ := by
    rintro (h | h)
    · exact hk h
    · exact hk' h
  rw [if_neg hnh]
  simp [skipZ, hj, TM.move, ho, hz]

/-! ## 4. 走完一段：`o^(n+1) z` -/

/-- 状态 `j` 下右行走过 `n` 个 `o`，停在 `z` 上。 -/
theorem walk_o (k j : ℕ) (hj : j < k) (n : ℕ) (L : List ΓL) (R : List ΓL) :
    (skipZ k).run (n + 1) ⟨j, L, o, List.replicate n o ++ z :: R⟩
      = ⟨j, List.replicate (n + 1) o ++ L, z, R⟩ := by
  induction n generalizing L with
  | zero => simpa using run1_o k j hj L z R
  | succ n ih =>
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    rw [show List.replicate (n + 1) o ++ z :: R = o :: (List.replicate n o ++ z :: R) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [TM.run_add, run1_o k j hj L o (List.replicate n o ++ z :: R), ih (o :: L),
      rep_cons (n + 1) L, show 1 + (n + 1) = n + 1 + 1 from by omega]

/-- 走完一整段（值 `n`：`o^(n+1) z`），进状态 `j+1`，停在下一段的第一个符号上。 -/
theorem walk_group (k j : ℕ) (hj : j < k) (n : ℕ) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (skipZ k).run (n + 2) ⟨j, L, o, List.replicate n o ++ z :: c :: R⟩
      = ⟨j + 1, z :: (List.replicate (n + 1) o ++ L), c, R⟩ := by
  rw [show n + 2 = (n + 1) + 1 by omega, TM.run_add,
    walk_o k j hj n L (c :: R), run1_z k j hj _ c R]

/-! ## 5. 连走 `m` 段 -/

/-- 连走：从第 `j` 段开始，走完 `a :: t` 这些段，落在它们后面第一个符号上。 -/
theorem skipZ_aux (k a : ℕ) :
    ∀ (t : List ℕ) (j : ℕ) (L : List ΓL) (c : ΓL) (R : List ΓL),
      j + (a :: t).length ≤ k →
      (skipZ k).run ((a :: t).sum + 2 * (a :: t).length)
          ⟨j, L, o, List.replicate a o ++ z :: (groups t ++ c :: R)⟩
        = ⟨j + (a :: t).length, (groups (a :: t)).reverse ++ L, c, R⟩
  | [], j, L, c, R, hj => by
    have h1 : j + 1 ≤ k := by simpa using hj
    have hlt : j < k := by omega
    have h := walk_group k j hlt a L c R
    simpa [groups, reverse_encU, List.append_assoc] using h
  | b :: t, j, L, c, R, hj => by
    have hlen3 : (a :: b :: t).length = (b :: t).length + 1 := by simp
    have hlt : j < k := by omega
    have hb : j + 1 + (b :: t).length ≤ k := by omega
    have hsum : (a :: b :: t).sum = a + (b :: t).sum := by simp
    have hlen2 : (a :: b :: t).length = 1 + (b :: t).length := by omega
    rw [hsum, hlen2,
      show a + (b :: t).sum + 2 * (1 + (b :: t).length)
        = (a + 2) + ((b :: t).sum + 2 * (b :: t).length) by omega]
    rw [groups_cons_eq b t]
    have hshape : List.replicate a o ++ z :: (o :: (List.replicate b o ++ z :: groups t) ++ c :: R)
        = List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: (groups t ++ c :: R)) := by
      simp [List.append_assoc]
    rw [hshape]
    rw [TM.run_add, walk_group k j hlt a L o (List.replicate b o ++ z :: (groups t ++ c :: R))]
    rw [skipZ_aux k b t (j + 1) (z :: (List.replicate (a + 1) o ++ L)) c R hb]
    rw [groups_rev_cons a (b :: t)]
    simp [List.append_assoc]
    omega

/-- **主引理**：`skipZ k` 从第一段第一个 `o` 出发，走完 `a :: t`（共 `k` 段），
落在第 `k+1` 段的第一个符号上。步数 `Σ段长 + 2k`。 -/
theorem skipZ_run (k a : ℕ) (t : List ℕ) (h : (a :: t).length = k)
    (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (skipZ k).run ((a :: t).sum + 2 * k)
        ⟨0, L, o, List.replicate a o ++ z :: (groups t ++ c :: R)⟩
      = ⟨k, (groups (a :: t)).reverse ++ L, c, R⟩ := by
  have h0 : 0 + (a :: t).length ≤ k := by omega
  have hh := skipZ_aux k a t 0 L c R h0
  rw [h] at hh
  simpa using hh

#print axioms PvsNP.SkipK.skipZ_run

/-! ## 6. 具体形状（1 / 3 / 4 / 5 段，检索直接用） -/

/-- 跳一段。 -/
theorem skip1_run (a : ℕ) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (skipZ 1).run (a + 2) ⟨0, L, o, List.replicate a o ++ z :: c :: R⟩
      = ⟨1, z :: (List.replicate (a + 1) o ++ L), c, R⟩ :=
  walk_group 1 0 (by decide) a L c R

/-- 跳三段：`o^(a+1) z o^(b+1) z o^(c+1) z` → 停在第 4 段第一个符号上。 -/
theorem skip3_run (a b c : ℕ) (L : List ΓL) (d : ΓL) (R : List ΓL) :
    (skipZ 3).run (a + b + c + 6)
      ⟨0, L, o, List.replicate a o ++ z :: (o :: (List.replicate b o ++ z ::
        (o :: (List.replicate c o ++ z :: d :: R))))⟩
      = ⟨3, rgroups [a, b, c] ++ L, d, R⟩ := by
  have h := skipZ_run 3 a [b, c] (by simp) L d R
  rw [show a + b + c + 6 = a + (b + c) + 6 by omega]
  simpa [groups, encU, rgroups, List.replicate_succ, rep_cons', List.append_assoc, groups_rev_eq] using h

/-- 跳四段。 -/
theorem skip4_run (a b c e : ℕ) (L : List ΓL) (d : ΓL) (R : List ΓL) :
    (skipZ 4).run (a + b + c + e + 8)
      ⟨0, L, o, List.replicate a o ++ z :: (o :: (List.replicate b o ++ z ::
        (o :: (List.replicate c o ++ z :: (o :: (List.replicate e o ++ z :: d :: R))))))⟩
      = ⟨4, rgroups [a, b, c, e] ++ L, d, R⟩ := by
  have h := skipZ_run 4 a [b, c, e] (by simp) L d R
  rw [show a + b + c + e + 8 = a + (b + (c + e)) + 8 by omega]
  simpa [groups, encU, rgroups, List.replicate_succ, rep_cons', List.append_assoc, groups_rev_eq] using h

/-- 跳五段：走完一整项，落在下一项（或表尾哨兵）上。 -/
theorem skip5_run (a b c e f : ℕ) (L : List ΓL) (d : ΓL) (R : List ΓL) :
    (skipZ 5).run (a + b + c + e + f + 10)
      ⟨0, L, o, List.replicate a o ++ z :: (o :: (List.replicate b o ++ z ::
        (o :: (List.replicate c o ++ z :: (o :: (List.replicate e o ++ z ::
          (o :: (List.replicate f o ++ z :: d :: R))))))))⟩
      = ⟨5, rgroups [a, b, c, e, f] ++ L, d, R⟩ := by
  have h := skipZ_run 5 a [b, c, e, f] (by simp) L d R
  rw [show a + b + c + e + f + 10 = a + (b + (c + (e + f))) + 10 by omega]
  simpa [groups, encU, rgroups, List.replicate_succ, rep_cons', List.append_assoc, groups_rev_eq] using h

#print axioms PvsNP.SkipK.skip1_run
#print axioms PvsNP.SkipK.skip3_run
#print axioms PvsNP.SkipK.skip5_run

/-! ## 7. 具体验算 -/

-- 两段各值 1：`o o z | o o z | o` → 停在第三个 `o` 上（`1+1+4 = 6` 步），与 `SegNav.skip2_run` 一致
example : (skipZ 2).run 6 ⟨0, [], o, [o, z, o, o, z, o]⟩
    = ⟨2, [z, o, o, z, o, o], o, []⟩ := by decide

-- 一段值 2：`o o o z | o` → 停在 `o`（`2+2 = 4` 步）
example : (skipZ 1).run 4 ⟨0, [], o, [o, o, z, o]⟩ = ⟨1, [z, o, o, o], o, []⟩ := by decide

-- 表尾兜底：五段（每段值 0）之后跟 `s`（哨兵）→ 停在 `s` 上（`0+0+10` 步）
example : (skipZ 5).run 10 ⟨0, [], o, [z, o, z, o, z, o, z, o, z, s]⟩
    = ⟨5, [z, o, z, o, z, o, z, o, z, o], s, []⟩ := by decide

-- 段长不等（a=1,b=2,c=0）：数 z 不看长度，一样停对（`1+2+0+6 = 9` 步）
example : (skipZ 3).run 9 ⟨0, [], o, [o, z, o, o, o, z, z, o]⟩
    = ⟨3, [z, z, o, o, o, z, o, o], o, []⟩ := by decide

end SkipK
end PvsNP
