import PvsNP.Search5
import PvsNP.Seq

/-!
# T3 · 8c：单机总定理（把一回合的接力串成一台 `TM.seq` 机）

> ⚠️ 本文件交的是 `search5_run_miss` 和 `search5_run_end` 两条（不等 / 表尾）；
> **命中分支不在这一台机上**（`hit_clearGap_toGap_reject` 证明了它做不了），命中走 `Branch` + `Search5.hit_landing` 那一路。

`Search5.lean` 交的是「按带子形状的四段接力」（`round_q_miss` 等），但缺一台**单机**：
一回合里四台微码的状态空间不同（`Fin 4` / `Fin 3` / `ℕ` / `Fin 3`），`TM.run_add` 串不起来。

本文件补上缺的那半：

1. **前缀引理**（`Seq.seq_run_accept_from'` 的副条件）：每台微码在「进接受态之前」状态恒为工作态
   * `cg_safe`：`clearGap` 前 `n+3` 步状态 ∈ {2, 0}（≠ 1 接受、≠ 3 拒绝）；
   * `tg_safe`：`toGap` 前 `k+2` 步状态恒为 `0`；
   * `skip_safe`：`skipZ k` 前 `S+2k` 步状态 `< k`（≠ `k` 接受、≠ `k+1` 拒绝）；
2. **一次交接的合成引理** `seq_round`：给 `M` 的「跑完落点 + 前段不停机」和 `N` 的
   「跑完落点 + 后段不停机」，一次拿到复合机的「跑完落点 + 全程不停机」；
3. **单机** `search5 k = clearGap ▸ toGap ▸ skipZ k ▸ toGap`（四段 `TM.seq` 串成一台）；
4. 主定理（同一台 `search5 k`）：
   * `search5_run_miss`：q/g 不等 → 停在下一项 `seg0` 第一个 `o`（循环不变式原样）；
   * `search5_run_end`：表尾哨兵 → 拒绝态；
   * 命中：`hit_clearGap_toGap_reject` 证明**这台机做不了命中落点**（清缝把 `seg1` 擦掉、
     `seg1` 的终止符 `z` 留在右边第一格 → `toGap` 拒绝），所以命中分支必须另走
     `stepRight ▸ skipZ 1`（`Search5.hit_landing`）；
5. 2 项表（缝 `G = 2`、`q/g ≤ 2`）的 `decide` 实例。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Search5Run

open PvsNP Lookup Lookup5 SplitTable SkipK GapFill

set_option maxHeartbeats 1000000

/-! ## 1. `clearGap` 的前缀安全 -/

/-- 擦除态（`0`）：从 `⟨0, o^k ++ (w :: L), d, R⟩`（`d = o ∨ d = z`）出发，
走 `k+1` 步之内状态恒为 `0`（第 `k+2` 步才进接受态 `1`）。 -/
theorem cg_run_zero : ∀ (k j : ℕ) (L : List ΓL) (d : ΓL) (R : List ΓL),
    j ≤ k + 1 → (d = o ∨ d = z) →
    (clearGap.run j ⟨0, List.replicate k o ++ (w :: L), d, R⟩).state = (0 : Fin 4)
  | 0, j, L, d, R, hj, hd => by
    have hj' : j ≤ 1 := by simpa using hj
    rcases Nat.lt_or_ge j 1 with h | h
    · have h0 : j = 0 := by omega
      subst h0
      rfl
    · have h1 : j = 1 := by omega
      subst h1
      rw [show List.replicate 0 o ++ (w :: L) = w :: L from by
        rw [List.replicate_zero, List.nil_append]]
      rw [cg_step w L d R hd]
  | k + 1, j, L, d, R, hj, hd => by
    have hstep : clearGap.run 1 ⟨0, List.replicate (k + 1) o ++ (w :: L), d, R⟩
        = ⟨0, List.replicate k o ++ (w :: L), o, w :: R⟩ := by
      rw [show List.replicate (k + 1) o ++ (w :: L)
          = o :: (List.replicate k o ++ (w :: L)) from by
        rw [List.replicate_succ, List.cons_append]]
      exact cg_step o (List.replicate k o ++ (w :: L)) d R hd
    rcases j with _ | j
    · rfl
    · rw [show j + 1 = 1 + j by omega, TM.run_add, hstep]
      exact cg_run_zero k j L o (w :: R) (by omega) (Or.inl rfl)

/-- **`clearGap` 的前缀安全**：从入口格局 `⟨2, c :: (o^n ++ w :: L0), o, R⟩` 出发，
前 `n+3` 步（接受态出现在第 `n+3` 步）状态既不是接受态 `1` 也不是拒绝态 `3`。 -/
theorem cg_safe (n : ℕ) (L0 R : List ΓL) (c : ΓL) (hc : c = o ∨ c = z) (i : ℕ)
    (hi : i < n + 3) :
    (clearGap.run i ⟨2, c :: (List.replicate n o ++ (w :: L0)), o, R⟩).state ≠ (1 : Fin 4) ∧
    (clearGap.run i ⟨2, c :: (List.replicate n o ++ (w :: L0)), o, R⟩).state ≠ (3 : Fin 4) := by
  rcases Nat.lt_or_ge i 1 with h | h
  · have h0 : i = 0 := by omega
    subst h0
    have hst : (clearGap.run 0 ⟨2, c :: (List.replicate n o ++ (w :: L0)), o, R⟩).state
        = (2 : Fin 4) := rfl
    rw [hst]
    exact ⟨by decide, by decide⟩
  · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    subst hj
    have hjn : j ≤ n + 1 := by omega
    have hst : (clearGap.run (j + 1) ⟨2, c :: (List.replicate n o ++ (w :: L0)), o, R⟩).state
        = (0 : Fin 4) := by
      rw [show j + 1 = 1 + j by omega, TM.run_add,
        cg_shim c (List.replicate n o ++ (w :: L0)) o R,
        cg_run_zero n j L0 c (o :: R) hjn hc]
    rw [hst]
    exact ⟨by decide, by decide⟩

/-! ## 2. `toGap` 的前缀安全 -/

/-- 扫缝态（`0`）：从 `⟨0, L, w, w^k ++ d :: R⟩` 出发，走 `k+1` 步之内状态恒为 `0`
（第 `k+2` 步才进接受 / 拒绝态）。 -/
theorem tg_run_zero : ∀ (k : ℕ) (j : ℕ) (L : List ΓL) (d : ΓL) (R : List ΓL),
    j ≤ k + 1 → (toGap.run j ⟨0, L, w, List.replicate k w ++ d :: R⟩).state = (0 : Fin 3)
  | 0, j, L, d, R, hj => by
    have hj' : j ≤ 1 := by simpa using hj
    rcases Nat.lt_or_ge j 1 with h | h
    · have h0 : j = 0 := by omega
      subst h0
      rfl
    · have h1 : j = 1 := by omega
      subst h1
      rw [show List.replicate 0 w ++ d :: R = d :: R from by
        rw [List.replicate_zero, List.nil_append]]
      rw [toGap_step_w L d R]
  | k + 1, j, L, d, R, hj => by
    have hstep : toGap.run 1 ⟨0, L, w, List.replicate (k + 1) w ++ d :: R⟩
        = ⟨0, w :: L, w, List.replicate k w ++ d :: R⟩ := by
      rw [show List.replicate (k + 1) w ++ d :: R
          = w :: (List.replicate k w ++ d :: R) from by
        rw [List.replicate_succ, List.cons_append]]
      exact toGap_step_w L w (List.replicate k w ++ d :: R)
    rcases j with _ | j
    · rfl
    · rw [show j + 1 = 1 + j by omega, TM.run_add, hstep]
      exact tg_run_zero k j (w :: L) d R (by omega)

/-- **`toGap` 的前缀安全**：缝里 `k` 个 `w` 之后是任意符号 `d`，
前 `k+2` 步状态恒为 `0`（接受 / 拒绝都在第 `k+2` 步才发生）。 -/
theorem tg_safe (k : ℕ) (L R : List ΓL) (d : ΓL) (i : ℕ) (hi : i < k + 2) :
    (toGap.run i ⟨0, L, w, List.replicate k w ++ d :: R⟩).state ≠ (1 : Fin 3) ∧
    (toGap.run i ⟨0, L, w, List.replicate k w ++ d :: R⟩).state ≠ (2 : Fin 3) := by
  have h : (toGap.run i ⟨0, L, w, List.replicate k w ++ d :: R⟩).state = (0 : Fin 3) :=
    tg_run_zero k i L d R (by omega)
  rw [h]
  exact ⟨by decide, by decide⟩

/-! ## 3. `skipZ k` 的前缀安全 -/

/-- 走一段（`o^n` 之后是 `z`）的前 `n+1` 步：状态恒为 `j`。 -/
theorem walk_o_state (k j : ℕ) (hj : j < k) :
    ∀ (n i : ℕ) (L : List ΓL) (X : List ΓL), i ≤ n + 1 →
      ((skipZ k).run i ⟨j, L, o, List.replicate n o ++ z :: X⟩).state = j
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
      rw [SkipK.run1_o k j hj L z X]
  | n + 1, i, L, X, hi => by
    rcases i with _ | i'
    · rfl
    · have hi' : i' ≤ n + 1 := by omega
      have hstep : (skipZ k).run 1 ⟨j, L, o, List.replicate (n + 1) o ++ z :: X⟩
          = ⟨j, o :: L, o, List.replicate n o ++ z :: X⟩ := by
        rw [show List.replicate (n + 1) o ++ z :: X = o :: (List.replicate n o ++ z :: X) from by
          rw [List.replicate_succ, List.cons_append]]
        exact SkipK.run1_o k j hj L o (List.replicate n o ++ z :: X)
      rw [show i' + 1 = 1 + i' by omega, TM.run_add, hstep]
      exact walk_o_state k j hj n i' (o :: L) X hi'

/-- 段串接上尾巴：`(groups (a :: t)).tail ++ X = o^a ++ z :: (groups t ++ X)`。 -/
theorem groups_tail_cons (a : ℕ) (t : List ℕ) (X : List ΓL) :
    (groups (a :: t)).tail ++ X = List.replicate a o ++ z :: (groups t ++ X) := by
  rw [SkipK.groups_cons_eq a t]
  simp [List.cons_append, List.append_assoc]

/-- **`skipZ k` 的前缀安全（核心）**：读头在某段第一个 `o` 上、右边是段串 `gs` 的余下部分，
走 `gs.sum + 2*|gs|` 步之内状态 `< k`。 -/
theorem skip_prefix_state (k : ℕ) :
    ∀ (gs : List ℕ) (j : ℕ) (L : List ΓL) (X : List ΓL) (i : ℕ),
      j + gs.length ≤ k → i < gs.sum + 2 * gs.length →
      ((skipZ k).run i ⟨j, L, o, (groups gs).tail ++ X⟩).state < k
  | [], j, L, X, i, _, hi => by
    simp at hi
  | a :: t, j, L, X, i, hj, hi => by
    have hjlt : j < k := by
      have h1 : 0 < (a :: t).length := by simp
      omega
    rw [groups_tail_cons a t X]
    rcases Nat.lt_or_ge i (a + 2) with hlt | hge
    · have hs : ((skipZ k).run i ⟨j, L, o,
          List.replicate a o ++ z :: (groups t ++ X)⟩).state = j :=
        walk_o_state k j hjlt a i L (groups t ++ X) (by omega)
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
        rw [TM.run_add (M := skipZ k) (a + 2) i'',
          SkipK.walk_group k j hjlt a L o (List.replicate b o ++ z :: (groups t ++ X))]
        rw [← groups_tail_cons b t X]
        refine skip_prefix_state k (b :: t) (j + 1)
          (z :: (List.replicate (a + 1) o ++ L)) X i'' ?_ ?_
        · simp only [List.length_cons] at hj ⊢
          omega
        · simp only [List.length_cons, List.sum_cons] at hi ⊢
          omega

/-- **`skipZ k` 的前缀安全**（`seq` 副条件的形状，带子形状与 `advance_q` 一致）。 -/
theorem skip_safe (k : ℕ) (gs : List ℕ) (hglen : gs.length = k) (L : List ΓL)
    (X : List ΓL) (i : ℕ) (hi : i < gs.sum + 2 * k) :
    ((skipZ k).run i ⟨0, L, o, (groups gs).tail ++ X⟩).state ≠ k ∧
    ((skipZ k).run i ⟨0, L, o, (groups gs).tail ++ X⟩).state ≠ k + 1 := by
  have h := skip_prefix_state k gs 0 L X i (by omega) (by omega)
  exact ⟨by omega, by omega⟩

/-! ## 3b. `skipZ` 的 `seq` 形状（带子与 `advance_q` 逐字一致） -/

/-- `skip_safe` 的显式带子版本：`o^q0 z groups(rest) X`。 -/
theorem skip_safe_tape (k : ℕ) (q0 : ℕ) (rest : List ℕ)
    (hglen : (q0 :: rest).length = k) (L X : List ΓL) (i : ℕ)
    (hi : i < (q0 :: rest).sum + 2 * k) :
    ((skipZ k).run i ⟨0, L, o, List.replicate q0 o ++ z :: (groups rest ++ X)⟩).state ≠ k ∧
    ((skipZ k).run i ⟨0, L, o, List.replicate q0 o ++ z :: (groups rest ++ X)⟩).state ≠ k + 1 := by
  have hgt := groups_tail_cons q0 rest X
  have h := skip_safe k (q0 :: rest) hglen L X i hi
  rw [hgt] at h
  exact h

/-! ## 4. 一次交接：复合机的落点 + 全程不停机 -/

/-- **`seq` 的一次交接**：`M` 跑 `t` 步落在 `c'`（且前 `t` 步不停机），`N` 从 `c'` 跑 `s` 步落在 `c''`
（且前 `s` 步不停机），则 `M ▸ N` 跑 `t+1+s` 步落在 `c''`，并且全程不停机。 -/
theorem seq_round {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ ΓL) (N : TM Q₂ ΓL) (hbl : M.blank = N.blank)
    (c : Cfg Q₁ ΓL) (t : ℕ) (c' : Cfg Q₁ ΓL) (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept)
    (s : ℕ) (c'' : Cfg Q₂ ΓL)
    (hrunN : N.run s ⟨N.start, c'.left, c'.head, c'.right⟩ = c'')
    (hN : ∀ i < s, (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.accept ∧
      (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.reject) :
    (M.seq N).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inr c''.state, c''.left, c''.head, c''.right⟩
    ∧ ∀ i < t + 1 + s,
        ((M.seq N).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
            ≠ Sum.inr N.accept
        ∧ ((M.seq N).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
            ≠ Sum.inr N.reject := by
  have hmid : (M.seq N).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr N.start, c'.left, c'.head, c'.right⟩ := by
    rw [TM.run_succ (M := M.seq N) t, TM.seq_run_inl_from M N c t hM, hrun, hacc]
    exact TM.seq_step_accept M N c'.left c'.head c'.right
  constructor
  · rw [TM.seq_run_accept_from' M N hbl c c' hrun hM hacc s hN, hrunN]
  · intro i hi
    rcases Nat.lt_or_ge i (t + 1) with h1 | h1
    · have hr := TM.seq_run_inl_from M N c i (fun j hj => hM j (by omega))
      rw [hr]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
    · obtain ⟨k, hk_eq⟩ : ∃ k, i = t + 1 + k := ⟨i - (t + 1), by omega⟩
      subst hk_eq
      have hk : k < s := by omega
      rw [TM.run_add (M := M.seq N) (t + 1) k, hmid,
        TM.seq_run_inr M N hbl c'.left c'.head c'.right k (fun j hj => hN j (by omega))]
      have hk' := hN k hk
      exact ⟨fun h => hk'.1 (Sum.inr.inj h), fun h => hk'.2 (Sum.inr.inj h)⟩

/-! ## 5. 单机 `search5`：清缝 ▸ 扫回缝尾 ▸ 跳 `k` 段 ▸ 扫到下一项 -/

/-- `search5` 的前缀：清缝 ▸ 扫回缝尾 ▸ 跳 `k` 段（差最后一跳）。 -/
def search5pre (k : ℕ) : TM ((Fin 4 ⊕ Fin 3) ⊕ ℕ) ΓL :=
  (clearGap.seq toGap).seq (skipZ k)

/-- **一回合的推进机**：`clearGap ▸ toGap ▸ skipZ k ▸ toGap`（四段串成一台）。
`k` = 从当前段数到「下一项的空缝」要跨过的段数（从 `seg0` 起是 5，从 `seg1` 起是 4）。 -/
def search5 (k : ℕ) : TM (((Fin 4 ⊕ Fin 3) ⊕ ℕ) ⊕ Fin 3) ΓL :=
  (search5pre k).seq toGap

/-- **前三段的落点**（`search5` 跑到最后一个 `toGap` 之前）：头落在下一项的空缝第一个 `w` 上。 -/
theorem search5_to_gap (a : ℕ) (t : List ℕ) (k : ℕ) (hglen : (a :: t).length = k)
    (n G : ℕ) (L0 R : List ΓL) (c d : ΓL) (hc : c = o ∨ c = z) :
    (search5pre k).run ((n + 3) + 1 + ((n + 1) + 2) + 1 + ((a :: t).sum + 2 * k))
        ⟨Sum.inl (Sum.inl (2 : Fin 4)),
          c :: (List.replicate n o ++ (w :: L0)), o,
          (groups (a :: t)).tail ++ w :: (List.replicate G w ++ d :: R)⟩
      = ⟨Sum.inr k,
          (groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0, w,
          List.replicate G w ++ d :: R⟩
    ∧ ∀ i < ((n + 3) + 1 + ((n + 1) + 2) + 1 + ((a :: t).sum + 2 * k)),
        ((search5pre k).run i
          ⟨Sum.inl (Sum.inl (2 : Fin 4)),
            c :: (List.replicate n o ++ (w :: L0)), o,
            (groups (a :: t)).tail ++ w :: (List.replicate G w ++ d :: R)⟩).state
            ≠ Sum.inr (skipZ k).accept
        ∧ ((search5pre k).run i
          ⟨Sum.inl (Sum.inl (2 : Fin 4)),
            c :: (List.replicate n o ++ (w :: L0)), o,
            (groups (a :: t)).tail ++ w :: (List.replicate G w ++ d :: R)⟩).state
            ≠ Sum.inr (skipZ k).reject := by
  set Z : List ΓL := List.replicate G w ++ d :: R with hZ
  rw [show (groups (a :: t)).tail ++ w :: Z
      = List.replicate a o ++ z :: (groups t ++ w :: Z) from groups_tail_cons a t (w :: Z)]
  set Y : List ΓL := List.replicate a o ++ z :: (groups t ++ w :: Z) with hY
  have hcg := GapFill.clearGap_run n L0 Y c hc
  have htg := GapFill.clearGap_to_toGap n L0 Y c hc
  have hA : ((clearGap.seq toGap).run ((n + 3) + 1 + ((n + 1) + 2))
        ⟨Sum.inl (2 : Fin 4), c :: (List.replicate n o ++ (w :: L0)), o, Y⟩
      = ⟨Sum.inr (1 : Fin 3), List.replicate (n + 2) w ++ L0, o, Y⟩)
      ∧ ∀ i < ((n + 3) + 1 + ((n + 1) + 2)),
          ((clearGap.seq toGap).run i
            ⟨Sum.inl (2 : Fin 4), c :: (List.replicate n o ++ (w :: L0)), o, Y⟩).state
              ≠ Sum.inr toGap.accept
          ∧ ((clearGap.seq toGap).run i
            ⟨Sum.inl (2 : Fin 4), c :: (List.replicate n o ++ (w :: L0)), o, Y⟩).state
              ≠ Sum.inr toGap.reject :=
    seq_round clearGap toGap rfl ⟨2, c :: (List.replicate n o ++ (w :: L0)), o, Y⟩ (n + 3)
      ⟨1, L0, w, List.replicate (n + 1) w ++ o :: Y⟩ hcg
      (fun i hi => cg_safe n L0 Y c hc i hi) rfl ((n + 1) + 2)
      ⟨1, List.replicate (n + 2) w ++ L0, o, Y⟩ htg
      (fun i hi => tg_safe (n + 1) L0 Y o i hi)
  have hskip : (skipZ k).run ((a :: t).sum + 2 * k)
      ⟨0, List.replicate (n + 2) w ++ L0, o,
        List.replicate a o ++ z :: (groups t ++ w :: Z)⟩
      = ⟨k, (groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0, w, Z⟩ := by
    simpa [List.append_assoc] using
      SkipK.skipZ_run k a t hglen (List.replicate (n + 2) w ++ L0) w Z
  have hB : ((clearGap.seq toGap).seq (skipZ k)).run
        (((n + 3) + 1 + ((n + 1) + 2)) + 1 + ((a :: t).sum + 2 * k))
        ⟨Sum.inl (Sum.inl (2 : Fin 4)), c :: (List.replicate n o ++ (w :: L0)), o, Y⟩
      = ⟨Sum.inr k, (groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0, w, Z⟩
      ∧ ∀ i < (((n + 3) + 1 + ((n + 1) + 2)) + 1 + ((a :: t).sum + 2 * k)),
          (((clearGap.seq toGap).seq (skipZ k)).run i
            ⟨Sum.inl (Sum.inl (2 : Fin 4)), c :: (List.replicate n o ++ (w :: L0)), o, Y⟩).state
              ≠ Sum.inr (skipZ k).accept
          ∧ (((clearGap.seq toGap).seq (skipZ k)).run i
            ⟨Sum.inl (Sum.inl (2 : Fin 4)), c :: (List.replicate n o ++ (w :: L0)), o, Y⟩).state
              ≠ Sum.inr (skipZ k).reject :=
    seq_round (clearGap.seq toGap) (skipZ k) rfl
      ⟨Sum.inl (2 : Fin 4), c :: (List.replicate n o ++ (w :: L0)), o, Y⟩
      ((n + 3) + 1 + ((n + 1) + 2))
      ⟨Sum.inr (1 : Fin 3), List.replicate (n + 2) w ++ L0, o, Y⟩ hA.1 hA.2 rfl
      ((a :: t).sum + 2 * k)
      ⟨k, (groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0, w, Z⟩
      hskip
      (fun i hi => skip_safe_tape k a t hglen (List.replicate (n + 2) w ++ L0) (w :: Z) i hi)
  exact ⟨hB.1, hB.2⟩

/-- **主定理（q/g 不等）**：`search5 k` 从「当前项 `seg0` 第一个 `o`、左边缝里是清得掉的副本残迹」
出发，跑完一回合后**回到循环不变式**（停在下一项 `seg0` 第一个 `o` 上，接受态）。

步数：`(n+3) + 1 + ((n+1)+2) + 1 + (Σ + 2k) + 1 + (G+2)`。 -/
theorem search5_run_miss (a : ℕ) (t : List ℕ) (k : ℕ) (hglen : (a :: t).length = k)
    (n G : ℕ) (L0 R : List ΓL) (c : ΓL) (hc : c = o ∨ c = z) :
    ((search5 k).run ((n + 3) + 1 + ((n + 1) + 2) + 1 + ((a :: t).sum + 2 * k) + 1 + (G + 2))
        ⟨Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))),
          c :: (List.replicate n o ++ (w :: L0)), o,
          (groups (a :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩
      = ⟨Sum.inr (1 : Fin 3),
          List.replicate (G + 1) w ++
            ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0), o, R⟩)
    ∧ ∀ i < ((n + 3) + 1 + ((n + 1) + 2) + 1 + ((a :: t).sum + 2 * k) + 1 + (G + 2)),
        ((search5 k).run i
          ⟨Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))),
            c :: (List.replicate n o ++ (w :: L0)), o,
            (groups (a :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩).state
            ≠ Sum.inr toGap.accept
        ∧ ((search5 k).run i
          ⟨Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))),
            c :: (List.replicate n o ++ (w :: L0)), o,
            (groups (a :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩).state
            ≠ Sum.inr toGap.reject := by
  have hB := search5_to_gap a t k hglen n G L0 R c o hc
  have htg := toGap_run G ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0) R
  exact seq_round (search5pre k) toGap rfl
    ⟨Sum.inl (Sum.inl (2 : Fin 4)),
      c :: (List.replicate n o ++ (w :: L0)), o,
      (groups (a :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩
    ((n + 3) + 1 + ((n + 1) + 2) + 1 + ((a :: t).sum + 2 * k))
    ⟨Sum.inr k,
      (groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0, w,
      List.replicate G w ++ o :: R⟩ hB.1 hB.2 rfl (G + 2)
    ⟨1, List.replicate (G + 1) w ++
      ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0), o, R⟩ htg
    (fun i hi => tg_safe G ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0) R o i hi)

/-- **表尾兜底**：同一个 `search5 k`，最后一跳落到表尾哨兵 `s` 上 → 整台机进**拒绝态**。 -/
theorem search5_run_end (a : ℕ) (t : List ℕ) (k : ℕ) (hglen : (a :: t).length = k)
    (n G : ℕ) (L0 R : List ΓL) (c : ΓL) (hc : c = o ∨ c = z) :
    ((search5 k).run ((n + 3) + 1 + ((n + 1) + 2) + 1 + ((a :: t).sum + 2 * k) + 1 + (G + 2))
        ⟨Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))),
          c :: (List.replicate n o ++ (w :: L0)), o,
          (groups (a :: t)).tail ++ w :: (List.replicate G w ++ s :: R)⟩
      = ⟨Sum.inr (2 : Fin 3),
          List.replicate (G + 1) w ++
            ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0), s, R⟩) := by
  have hB := search5_to_gap a t k hglen n G L0 R c s hc
  have htg := toGap_run_s G ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0) R
  exact (seq_round (search5pre k) toGap rfl
    ⟨Sum.inl (Sum.inl (2 : Fin 4)),
      c :: (List.replicate n o ++ (w :: L0)), o,
      (groups (a :: t)).tail ++ w :: (List.replicate G w ++ s :: R)⟩
    ((n + 3) + 1 + ((n + 1) + 2) + 1 + ((a :: t).sum + 2 * k))
    ⟨Sum.inr k,
      (groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0, w,
      List.replicate G w ++ s :: R⟩ hB.1 hB.2 rfl (G + 2)
    ⟨2, List.replicate (G + 1) w ++
      ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0), s, R⟩ htg
    (fun i hi => tg_safe G ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0) R s i hi)).1

/-! ## 5b. 命中落点（同一个 `search5`：`k = 1` 的实例）

`cmpU_eq` 收尾时读头停在**表项第 2 段（`seg1`）的终止符 `z`** 上，左边是
`seg1` 自己的 `o`、副本的 `z`、副本的 `o`、然后是缝里的 `w`：

```
左: o^(γ+1) z o^(γ+1) w^G ...     头: z     右: seg2 (q') ...
    └─seg1──┘ └─副本──┘ └缝┘
```

`clearGap` 从这里往左擦掉 `seg1` 与副本（撞到缝的 `w` 停），`toGap` 再往右扫 ——
**正好落在 `seg2`（`q'` 段）第一个 `o` 上**；再 `skipZ 1` 跳一段就到 `seg3`（`g'` 段）第一个 `o`。
这就是命中的两个落点，和「不等」时是**同一台机器**（只是 `k = 1`）。 -/

/-- 擦一串 `o`/`z`（读头 `d` 也是 `o`/`z`），停在 `w` 上进接受态。 -/
theorem cg_erase_pre : ∀ (pre : List ΓL) (L : List ΓL) (d : ΓL) (R : List ΓL),
    (∀ c ∈ pre, c = o ∨ c = z) → (d = o ∨ d = z) →
    clearGap.run (pre.length + 2) ⟨0, pre ++ (w :: L), d, R⟩
      = ⟨1, L, w, List.replicate (pre.length + 1) w ++ R⟩
  | [], L, d, R, _, hd => by
    have h1 : clearGap.run 1 ⟨0, ([] : List ΓL) ++ (w :: L), d, R⟩ = ⟨0, L, w, w :: R⟩ := by
      rw [List.nil_append]
      exact cg_step w L d R hd
    have h2 : clearGap.run 1 ⟨0, L, w, w :: R⟩ = ⟨1, L, w, w :: R⟩ := cg_stop L (w :: R)
    rw [show ([].length : ℕ) + 2 = 1 + 1 by simp, TM.run_add, h1, h2]
    simp
  | c :: pre, L, d, R, hpre, hd => by
    have hc : c = o ∨ c = z := hpre c (by simp)
    have hpre' : ∀ e ∈ pre, e = o ∨ e = z := fun e he => hpre e (by simp [he])
    have hstep : clearGap.run 1 ⟨0, (c :: pre) ++ (w :: L), d, R⟩
        = ⟨0, pre ++ (w :: L), c, w :: R⟩ := by
      rw [List.cons_append]
      exact cg_step c (pre ++ (w :: L)) d R hd
    have ih := cg_erase_pre pre L c (w :: R) hpre' hc
    rw [show ((c :: pre).length + 2) = 1 + (pre.length + 2) by
        simp only [List.length_cons]; omega,
      TM.run_add, hstep, ih, rep_w (pre.length + 1) R,
      show pre.length + 1 + 1 = (c :: pre).length + 1 by
        simp only [List.length_cons]]

/-- 擦除期间状态恒为 `0`（前 `|pre|+1` 步）。 -/
theorem cg_pre_safe : ∀ (pre : List ΓL) (L : List ΓL) (d : ΓL) (R : List ΓL) (i : ℕ),
    (∀ c ∈ pre, c = o ∨ c = z) → (d = o ∨ d = z) → i ≤ pre.length + 1 →
    ((clearGap.run i ⟨0, pre ++ (w :: L), d, R⟩).state = (0 : Fin 4))
  | [], L, d, R, i, _, hd, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    rcases Nat.lt_or_ge i 1 with h | h
    · have h0 : i = 0 := by omega
      subst h0
      rfl
    · have h1 : i = 1 := by omega
      subst h1
      have hstep : clearGap.run 1 ⟨0, ([] : List ΓL) ++ (w :: L), d, R⟩
          = ⟨0, L, w, w :: R⟩ := by
        rw [List.nil_append]
        exact cg_step w L d R hd
      rw [hstep]
  | c :: pre, L, d, R, i, hpre, hd, hi => by
    have hc : c = o ∨ c = z := hpre c (by simp)
    have hpre' : ∀ e ∈ pre, e = o ∨ e = z := fun e he => hpre e (by simp [he])
    rcases i with _ | i'
    · rfl
    · have hi' : i' ≤ pre.length + 1 := by
        simp only [List.length_cons] at hi
        omega
      have hstep : clearGap.run 1 ⟨0, (c :: pre) ++ (w :: L), d, R⟩
          = ⟨0, pre ++ (w :: L), c, w :: R⟩ := by
        rw [List.cons_append]
        exact cg_step c (pre ++ (w :: L)) d R hd
      rw [show i' + 1 = 1 + i' by omega, TM.run_add, hstep]
      exact cg_pre_safe pre L c (w :: R) i' hpre' hc hi'

/-- `o^(n+1) ++ X = o :: (o^n ++ X)`。 -/
theorem rep_succ_cons (n : ℕ) (X : List ΓL) :
    List.replicate (n + 1) o ++ X = o :: (List.replicate n o ++ X) := by
  rw [List.replicate_succ, List.cons_append]

/-- **命中的清缝**：从「头在 `seg1` 的 `z`、左边是 `seg1` + 副本 + 缝」擦到缝里，步数 `2γ+5`。

注意右边留下来的是 `w^(2γ+3) ++ z :: R` —— `seg1` 的终止符 `z` 留在擦净区的右边第一格
（它在读头右边，擦不到）。 -/
theorem cg_hit (γ : ℕ) (L0 R : List ΓL) :
    clearGap.run (2 * γ + 5)
      ⟨2, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0), z, R⟩
      = ⟨1, L0, w, List.replicate (2 * γ + 3) w ++ z :: R⟩ := by
  have hpre : ∀ c ∈ (List.replicate γ o ++ z :: List.replicate (γ + 1) o), c = o ∨ c = z := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact Or.inl (List.eq_of_mem_replicate h1)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate h3)
  have hlen : (List.replicate γ o ++ z :: List.replicate (γ + 1) o).length = 2 * γ + 2 := by
    simp [List.length_append, List.length_replicate]
    omega
  have hsh : List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0)
      = o :: ((List.replicate γ o ++ z :: List.replicate (γ + 1) o) ++ (w :: L0)) := by
    rw [rep_succ_cons]
    congr 1
    rw [List.append_assoc, List.cons_append]
  have hshim : clearGap.run 1
      ⟨2, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0), z, R⟩
      = ⟨0, (List.replicate γ o ++ z :: List.replicate (γ + 1) o) ++ (w :: L0), o, z :: R⟩ := by
    rw [hsh]
    exact cg_shim o ((List.replicate γ o ++ z :: List.replicate (γ + 1) o) ++ (w :: L0)) z R
  rw [show 2 * γ + 5 = 1 + ((List.replicate γ o ++ z :: List.replicate (γ + 1) o).length + 2) by
      rw [hlen]; omega,
    TM.run_add, hshim,
    cg_erase_pre (List.replicate γ o ++ z :: List.replicate (γ + 1) o) L0 o (z :: R) hpre (Or.inl rfl),
    hlen]

/-- 命中清缝期间不停机（前 `2γ+5` 步）。 -/
theorem cg_hit_safe (γ : ℕ) (L0 R : List ΓL) (i : ℕ) (hi : i < 2 * γ + 5) :
    (clearGap.run i
      ⟨2, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0), z, R⟩).state
      ≠ (1 : Fin 4) ∧
    (clearGap.run i
      ⟨2, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0), z, R⟩).state
      ≠ (3 : Fin 4) := by
  have hpre : ∀ c ∈ (List.replicate γ o ++ z :: List.replicate (γ + 1) o), c = o ∨ c = z := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact Or.inl (List.eq_of_mem_replicate h1)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate h3)
  have hlen : (List.replicate γ o ++ z :: List.replicate (γ + 1) o).length = 2 * γ + 2 := by
    simp [List.length_append, List.length_replicate]
    omega
  have hsh : List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0)
      = o :: ((List.replicate γ o ++ z :: List.replicate (γ + 1) o) ++ (w :: L0)) := by
    rw [rep_succ_cons]
    congr 1
    rw [List.append_assoc, List.cons_append]
  rcases Nat.lt_or_ge i 1 with h | h
  · have h0 : i = 0 := by omega
    subst h0
    have hst : (clearGap.run 0
        ⟨2, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0), z, R⟩).state
        = (2 : Fin 4) := rfl
    rw [hst]
    exact ⟨by decide, by decide⟩
  · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    subst hj
    have hjn : j ≤ (List.replicate γ o ++ z :: List.replicate (γ + 1) o).length + 1 := by
      rw [hlen]; omega
    have hst : (clearGap.run (j + 1)
        ⟨2, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0), z, R⟩).state
        = (0 : Fin 4) := by
      rw [show j + 1 = 1 + j by omega, TM.run_add]
      have hshim : clearGap.run 1
          ⟨2, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0), z, R⟩
          = ⟨0, (List.replicate γ o ++ z :: List.replicate (γ + 1) o) ++ (w :: L0), o, z :: R⟩ := by
        rw [hsh]
        exact cg_shim o ((List.replicate γ o ++ z :: List.replicate (γ + 1) o) ++ (w :: L0)) z R
      rw [hshim,
        cg_pre_safe (List.replicate γ o ++ z :: List.replicate (γ + 1) o) L0 o (z :: R) j hpre
          (Or.inl rfl) hjn]
    rw [hst]
    exact ⟨by decide, by decide⟩

/-- `toGap` 在缝里扫到「既不是 `o` 也不是 `w`」的符号（这里是 `z`）就进拒绝态。 -/
theorem toGap_run_bad (n : ℕ) (L : List ΓL) (d : ΓL) (R : List ΓL) (hw : d ≠ w) (ho : d ≠ o) :
    toGap.run (n + 2) ⟨0, L, w, List.replicate n w ++ d :: R⟩
      = ⟨2, List.replicate (n + 1) w ++ L, d, R⟩ := by
  induction n generalizing L with
  | zero =>
    have h0 : List.replicate 0 w ++ d :: R = d :: R := rfl
    rw [h0, show 0 + 2 = 1 + 1 by omega, TM.run_add, toGap_step_w L d R,
      toGap_step_bad (w :: L) d R hw ho]
    rfl
  | succ n ih =>
    rw [show n + 2 + 1 = 1 + (n + 2) by omega]
    rw [show List.replicate (n + 1) w ++ d :: R
        = w :: (List.replicate n w ++ d :: R) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [TM.run_add, toGap_step_w L w (List.replicate n w ++ d :: R), ih (w :: L),
      rep_w (n + 1) L]

/-- **命中分支走「清缝 ▸ 扫缝」会拒绝**：`clearGap` 擦净之后，右边第一个非 `w` 是 `seg1` 的
终止符 `z`（它一直在读头右边，擦不到），所以 `toGap` 直接进拒绝态。

这就是 8c 命中分支**必须**另走 `stepRight ▸ skipZ 1`（`Search5.hit_landing`）的原因：
「清缝 ▸ 扫缝」这台机只能做「推进」，做不了「命中落点」。 -/
theorem hit_clearGap_toGap_reject (γ : ℕ) (L0 R : List ΓL) :
    (clearGap.seq toGap).run ((2 * γ + 5) + 1 + ((2 * γ + 3) + 2))
      ⟨Sum.inl (2 : Fin 4),
        List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0), z, R⟩
      = ⟨Sum.inr (2 : Fin 3), List.replicate (2 * γ + 4) w ++ L0, z, R⟩ := by
  have hcg := cg_hit γ L0 R
  have htg := toGap_run_bad (2 * γ + 3) L0 z R (by decide) (by decide)
  exact (seq_round clearGap toGap rfl
    ⟨2, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ w :: L0), z, R⟩
    (2 * γ + 5) ⟨1, L0, w, List.replicate (2 * γ + 3) w ++ z :: R⟩ hcg
    (fun i hi => cg_hit_safe γ L0 R i hi) rfl ((2 * γ + 3) + 2)
    ⟨2, List.replicate (2 * γ + 3 + 1) w ++ L0, z, R⟩ htg
    (fun i hi => tg_safe (2 * γ + 3) L0 R z i hi)).1

/-! ## 6. 2 项表的具体验算（缝 `G = 2`、五项值 ≤ 2、`n = 1`）

带子布局（第一项 `(1,1,1,1,1)`、缝 `G = 2`）：

```
左: z (残留副本的终止符) ++ o ++ w     头: o (seg0 第一个 o)
右: o z o o z o o z o o z o o z | w w w | o        ← 五项 + 「缝的第一个 w」+ 缝尾
                                  └ seg4 的 z ┘
```

跑 `30 = 4+1+4+1+15+1+4` 步后停在第二项的 `seg0` 第一个 `o` 上（`Sum.inr 1` = 接受）。 -/

/-- **验算 1（q/g 不等 → 下一项 seg0）**。 -/
example : (search5 5).run 30
    ⟨Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))),
      z :: (List.replicate 1 o ++ [w]), o,
      (groups (1 :: [1, 1, 1, 1])).tail ++ w :: (List.replicate 2 w ++ o :: [])⟩
    = ⟨Sum.inr (1 : Fin 3),
        [w, w, w] ++ ((groups (1 :: [1, 1, 1, 1])).reverse ++ [w, w, w]), o, []⟩ := by decide

/-- **验算 2（表尾哨兵 → 拒绝态）**：同样的带子，缝尾是 `s` 而不是 `o`，整台机进 `Sum.inr 2`。 -/
example : (search5 5).run 30
    ⟨Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))),
      z :: (List.replicate 1 o ++ [w]), o,
      (groups (1 :: [1, 1, 1, 1])).tail ++ w :: (List.replicate 2 w ++ s :: [])⟩
    = ⟨Sum.inr (2 : Fin 3),
        [w, w, w] ++ ((groups (1 :: [1, 1, 1, 1])).reverse ++ [w, w, w]), s, []⟩ := by decide

/-- **验算 3（g 不等 → 从 `seg1` 起跳 4 段）**：同一台机的 `k = 4` 实例，`27 = 4+1+4+1+12+1+4` 步。 -/
example : (search5 4).run 27
    ⟨Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))),
      z :: (List.replicate 1 o ++ [w]), o,
      (groups (1 :: [1, 1, 1])).tail ++ w :: (List.replicate 2 w ++ o :: [])⟩
    = ⟨Sum.inr (1 : Fin 3),
        [w, w, w] ++ ((groups (1 :: [1, 1, 1])).reverse ++ [w, w, w]), o, []⟩ := by decide

end Search5Run
end PvsNP

#print axioms PvsNP.Search5Run.cg_safe
#print axioms PvsNP.Search5Run.tg_safe
#print axioms PvsNP.Search5Run.skip_safe
#print axioms PvsNP.Search5Run.seq_round
#print axioms PvsNP.Search5Run.search5_to_gap
#print axioms PvsNP.Search5Run.search5_run_miss
#print axioms PvsNP.Search5Run.search5_run_end
#print axioms PvsNP.Search5Run.cg_erase_pre
#print axioms PvsNP.Search5Run.cg_hit
#print axioms PvsNP.Search5Run.hit_clearGap_toGap_reject
