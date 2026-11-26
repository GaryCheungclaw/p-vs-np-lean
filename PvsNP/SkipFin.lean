import PvsNP.SkipK
import PvsNP.Lookup5

/-!
# `Fin` 状态的跳段机 `skipF k`（`SkipK.skipZ` 的有限状态版）

`SkipK.skipZ k : TM ℕ ΓL` 用自然数当状态（为了让 `k` 是参数），而装配成一整台 `Fin K`
的机器时必须没有 `ℕ`。本文件把状态压成 `Fin (k+2)`：状态 `j` = 正在走第 j 段，
读到 `o` 原地右行、读到 `z` 进 `j+1`，到 `k` 接受（`k+1` 拒绝）。

* 入口：`⟨st k 0, L, o, encU a ++ groups t ++ c :: R⟩`（段串第一个 `o`）
* 出口：`⟨st k k, groups (a::t) 反着 ++ L, c, R⟩`（第 k+1 段的第一个符号上）
* 步数：`Σ段长 + 2k`（与 `skipZ_run` 逐字一致）
* 另有：走的过程中状态 `< k`（`skipF_safe`，`seq`/`branch` 的副条件）

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace SkipFin

open PvsNP Lookup SkipK

/-- 状态的规范写法：`j` 夹到 `k+1`（`k+1` = 拒绝态，`k` = 接受态）。 -/
def st (k j : ℕ) : Fin (k + 2) :=
  ⟨min j (k + 1), Nat.lt_succ_of_le (Nat.min_le_right j (k + 1))⟩

theorem st_val_of_le {k j : ℕ} (h : j ≤ k + 1) : (st k j).val = j := by
  simp [st, Nat.min_eq_left h]

/-- 跳过 `k` 段一元（`Fin` 状态版）。 -/
def skipF (k : ℕ) : TM (Fin (k + 2)) ΓL where
  start := st k 0
  accept := st k k
  reject := st k (k + 1)
  blank := z
  inp := fun _ => o
  δ := fun j g =>
    if j.val < k then
      (if g = o then (j, o, Dir.right)
       else if g = z then (st k (j.val + 1), z, Dir.right)
       else (st k (k + 1), g, Dir.stay))
    else (j, g, Dir.stay)

/-! ## 1. 状态的算术小工具 -/

/-- `j < k` 时 `st k j` 的值就是 `j`。 -/
theorem st_val_lt {k j : ℕ} (hj : j < k) : (st k j).val = j :=
  st_val_of_le (k := k) (j := j) (Nat.le_of_lt (Nat.lt_succ_of_lt hj))

/-- 进一格：`j < k` 时 `st k (j+1)` 的值为 `(st k j).val + 1`。 -/
theorem st_next {k j : ℕ} (hj : j < k) : (st k (j + 1)).val = (st k j).val + 1 := by
  have h1 : (st k (j + 1)).val = j + 1 :=
    st_val_of_le (k := k) (j := j + 1) (Nat.succ_le_succ (Nat.le_of_lt hj))
  have h2 : (st k j).val = j := st_val_lt hj
  rw [h1, h2]

theorem st_ne_accept {k j : ℕ} (hj : j < k) : st k j ≠ st k k := by
  intro h
  have hv := congrArg Fin.val h
  rw [st_val_lt hj, st_val_of_le (k := k) (j := k) (by omega)] at hv
  exact absurd hv (by omega)

theorem st_ne_reject {k j : ℕ} (hj : j < k) : st k j ≠ st k (k + 1) := by
  intro h
  have hv := congrArg Fin.val h
  rw [st_val_lt hj, st_val_of_le (k := k) (j := k + 1) le_rfl] at hv
  exact absurd hv (by omega)

/-! ## 2. 单步 -/

theorem not_halted {k j : ℕ} (hj : j < k) (L : List ΓL) (a : ΓL) (r : List ΓL) :
    ¬(skipF k).halted ⟨st k j, L, a, r⟩ := by
  rintro (h | h)
  · exact st_ne_accept hj h
  · exact st_ne_reject hj h

theorem delta_o {k j : ℕ} (hj : j < k) :
    (skipF k).δ (st k j) o = (st k j, o, Dir.right) := by
  have hv : (st k j).val = j := st_val_lt hj
  simp [skipF, hv, hj]

theorem delta_z {k j : ℕ} (hj : j < k) :
    (skipF k).δ (st k j) z = (st k (j + 1), z, Dir.right) := by
  have hv : (st k j).val = j := st_val_lt hj
  have hzo : (z : ΓL) ≠ o := by decide
  simp [skipF, hv, hj, hzo]

theorem run1_o (k j : ℕ) (hj : j < k) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (skipF k).run 1 ⟨st k j, L, o, c :: R⟩ = ⟨st k j, o :: L, c, R⟩ := by
  show (skipF k).step ⟨st k j, L, o, c :: R⟩ = _
  rw [TM.step, if_neg (not_halted hj L o (c :: R)), delta_o hj]
  simp [TM.move]

theorem run1_z (k j : ℕ) (hj : j < k) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (skipF k).run 1 ⟨st k j, L, z, c :: R⟩ = ⟨st k (j + 1), z :: L, c, R⟩ := by
  show (skipF k).step ⟨st k j, L, z, c :: R⟩ = _
  rw [TM.step, if_neg (not_halted hj L z (c :: R)), delta_z hj]
  simp [TM.move]

/-! ## 3. 走完一段 -/

/-- 状态 `j` 下右行走过 `n` 个 `o`，停在 `z` 上。 -/
theorem walk_o (k j : ℕ) (hj : j < k) (n : ℕ) (L : List ΓL) (R : List ΓL) :
    (skipF k).run (n + 1) ⟨st k j, L, o, List.replicate n o ++ z :: R⟩
      = ⟨st k j, List.replicate (n + 1) o ++ L, z, R⟩ := by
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
    (skipF k).run (n + 2) ⟨st k j, L, o, List.replicate n o ++ z :: c :: R⟩
      = ⟨st k (j + 1), z :: (List.replicate (n + 1) o ++ L), c, R⟩ := by
  rw [show n + 2 = (n + 1) + 1 by omega, TM.run_add,
    walk_o k j hj n L (c :: R), run1_z k j hj _ c R]

/-! ## 4. 连走 `m` 段 -/

theorem skipF_aux (k a : ℕ) :
    ∀ (t : List ℕ) (j : ℕ) (L : List ΓL) (c : ΓL) (R : List ΓL),
      j + (a :: t).length ≤ k →
      (skipF k).run ((a :: t).sum + 2 * (a :: t).length)
          ⟨st k j, L, o, List.replicate a o ++ z :: (groups t ++ c :: R)⟩
        = ⟨st k (j + (a :: t).length), (groups (a :: t)).reverse ++ L, c, R⟩
  | [], j, L, c, R, hj => by
    have h1 : j + 1 ≤ k := by simpa using hj
    have hlt : j < k := by omega
    have h := walk_group k j hlt a L c R
    have hst : st k (j + 1) = st k (j + ([a].length)) := by
      rw [show ([a].length) = 1 from rfl, show j + 1 = j + 1 from rfl]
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
    rw [skipF_aux k b t (j + 1) (z :: (List.replicate (a + 1) o ++ L)) c R hb]
    rw [groups_rev_cons a (b :: t)]
    simp [List.append_assoc]
    congr 1
    omega

/-- **主引理**：`skipF k` 从第一段第一个 `o` 出发，走完 `a :: t`（共 `k` 段），
落在第 `k+1` 段的第一个符号上。步数 `Σ段长 + 2k`（与 `skipZ_run` 逐字一致）。 -/
theorem skipF_run (k a : ℕ) (t : List ℕ) (h : (a :: t).length = k)
    (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (skipF k).run ((a :: t).sum + 2 * k)
        ⟨st k 0, L, o, List.replicate a o ++ z :: (groups t ++ c :: R)⟩
      = ⟨st k k, (groups (a :: t)).reverse ++ L, c, R⟩ := by
  have h0 : 0 + (a :: t).length ≤ k := by omega
  have hh := skipF_aux k a t 0 L c R h0
  rw [h] at hh
  simpa using hh

/-- 段串接上尾巴：`(groups (a :: t)).tail ++ X = o^a ++ z :: (groups t ++ X)`。 -/
theorem groups_tail_cons (a : ℕ) (t : List ℕ) (X : List ΓL) :
    (groups (a :: t)).tail ++ X = List.replicate a o ++ z :: (groups t ++ X) := by
  rw [SkipK.groups_cons_eq a t]
  simp [List.cons_append, List.append_assoc]

/-! ## 5. 前缀安全：走的过程中状态 `< k` -/

/-- 走一段（`o^n` 之后是 `z`）的前 `n+1` 步：状态恒为 `st k j`。 -/
theorem walk_o_state (k j : ℕ) (hj : j < k) :
    ∀ (n i : ℕ) (L : List ΓL) (X : List ΓL), i ≤ n + 1 →
      ((skipF k).run i ⟨st k j, L, o, List.replicate n o ++ z :: X⟩).state = st k j
  | 0, i, L, X, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    rcases Nat.lt_or_ge i 1 with h | h
    · have h0 : i = 0 := by omega
      subst h0
      rfl
    · have h1 : i = 1 := by omega
      subst h1
      rw [show List.replicate 0 o ++ z :: X = z :: X from by
        rw [List.replicate_zero, List.nil_append]]
      rw [run1_o k j hj L z X]
  | n + 1, i, L, X, hi => by
    rcases i with _ | i'
    · rfl
    · have hi' : i' ≤ n + 1 := by omega
      have hstep : (skipF k).run 1 ⟨st k j, L, o, List.replicate (n + 1) o ++ z :: X⟩
          = ⟨st k j, o :: L, o, List.replicate n o ++ z :: X⟩ := by
        rw [show List.replicate (n + 1) o ++ z :: X = o :: (List.replicate n o ++ z :: X) from by
          rw [List.replicate_succ, List.cons_append]]
        exact run1_o k j hj L o (List.replicate n o ++ z :: X)
      rw [show i' + 1 = 1 + i' by omega, TM.run_add, hstep]
      exact walk_o_state k j hj n i' (o :: L) X hi'

/-- **`skipF k` 的前缀安全（核心）**：读头在某段第一个 `o` 上、右边是段串余下部分，
走 `gs.sum + 2*|gs|` 步之内状态的值 `< k`。 -/
theorem skip_prefix_state (k : ℕ) :
    ∀ (gs : List ℕ) (j : ℕ) (L : List ΓL) (X : List ΓL) (i : ℕ),
      j + gs.length ≤ k → i < gs.sum + 2 * gs.length →
      ((skipF k).run i ⟨st k j, L, o, (groups gs).tail ++ X⟩).state.val < k
  | [], j, L, X, i, _, hi => by
    simp at hi
  | a :: t, j, L, X, i, hj, hi => by
    have hjlt : j < k := by
      have h1 : 0 < (a :: t).length := by simp
      omega
    rw [groups_tail_cons a t X]
    rcases Nat.lt_or_ge i (a + 2) with hlt | hge
    · have hs : ((skipF k).run i ⟨st k j, L, o,
          List.replicate a o ++ z :: (groups t ++ X)⟩).state = st k j :=
        walk_o_state k j hjlt a i L (groups t ++ X) (by omega)
      rw [hs, st_val_lt hjlt]
      omega
    · obtain ⟨i'', rfl⟩ : ∃ i'', i = a + 2 + i'' := ⟨i - (a + 2), by omega⟩
      cases t with
      | nil =>
        simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hi
        omega
      | cons b t =>
        have hg : groups (b :: t) ++ X
            = o :: (List.replicate b o ++ z :: (groups t ++ X)) :=
          Lookup5.groups_cons_right b t X
        rw [hg]
        rw [TM.run_add (M := skipF k) (a + 2) i'',
          walk_group k j hjlt a L o (List.replicate b o ++ z :: (groups t ++ X))]
        rw [← groups_tail_cons b t X]
        refine skip_prefix_state k (b :: t) (j + 1)
          (z :: (List.replicate (a + 1) o ++ L)) X i'' ?_ ?_
        · simp only [List.length_cons] at hj ⊢
          omega
        · simp only [List.length_cons, List.sum_cons] at hi ⊢
          omega

/-- **`skipF k` 的前缀安全**（`seq` 副条件的形状）：前 `Σ+2k` 步状态既不是接受态也不是拒绝态。 -/
theorem skipF_safe (k : ℕ) (gs : List ℕ) (hglen : gs.length = k) (L : List ΓL)
    (X : List ΓL) (i : ℕ) (hi : i < gs.sum + 2 * k) :
    ((skipF k).run i ⟨st k 0, L, o, (groups gs).tail ++ X⟩).state ≠ (skipF k).accept ∧
    ((skipF k).run i ⟨st k 0, L, o, (groups gs).tail ++ X⟩).state ≠ (skipF k).reject := by
  have h := skip_prefix_state k gs 0 L X i (by omega) (by omega)
  constructor
  · intro hc
    have hv : ((skipF k).run i ⟨st k 0, L, o, (groups gs).tail ++ X⟩).state.val = k := by
      rw [hc]
      simp [skipF, st]
    rw [hv] at h; omega
  · intro hc
    have hv : ((skipF k).run i ⟨st k 0, L, o, (groups gs).tail ++ X⟩).state.val = k + 1 := by
      rw [hc]
      simp [skipF, st]
    rw [hv] at h; omega

/-! ## 6. 具体验算 -/

-- 两段各值 1：`o o z | o o z | o` → 停在第三个 `o` 上（`1+1+4 = 6` 步）
example : (skipF 2).run 6 ⟨st 2 0, [], o, [o, z, o, o, z, o]⟩
    = ⟨st 2 2, [z, o, o, z, o, o], o, []⟩ := by decide

-- 表尾兜底：五段（每段值 0）之后跟 `s`（哨兵）→ 停在 `s` 上（`0+0+10` 步）
example : (skipF 5).run 10 ⟨st 5 0, [], o, [z, o, z, o, z, o, z, o, z, s]⟩
    = ⟨st 5 5, [z, o, z, o, z, o, z, o, z, o], s, []⟩ := by decide

end SkipFin
end PvsNP

#print axioms PvsNP.SkipFin.skipF_run
#print axioms PvsNP.SkipFin.skipF_safe
