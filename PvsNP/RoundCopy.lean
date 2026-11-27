import PvsNP.HoldCfgH
import PvsNP.WalkWall
import PvsNP.Seq

/-!
# S1b：一回合复制机 `roundTM`（复制 ▸ 写分隔 ▸ 回墙）

一回合 = `holdCfgH ▸ emitSep ▸ toWall`：

```
⟨3, L, hs, hw^ℓ⟩  ──cost(n,ℓ)──▶  ⟨0, hw^(n+ℓ) ++ (hs :: L'), hz, []⟩
                   ──1──▶        ⟨0, 同处, hz, []⟩        （写分隔）
                   ──1──▶        ⟨inr (inl 1), 同处, hz, []⟩（交接）
                   ──n+ℓ+2──▶    ⟨inr (inr 0), L, hs, hw^(n+ℓ) ++ [hz]⟩
```

## 本轮产出

1. `holdCfgH_spec_tail`：`holdCfgH_spec` 的**尾部推广**——副本区已有 `ℓ` 个符号时
   的成本闭式 `cost(n,ℓ) = 2n² + 7n + 4 + (2n+1)·ℓ`（`ℓ = 0` 时退化成已绿的
   `holdCfgH_spec_replicate`）。
2. `emitSepTM`：在副本右邻的空白格写 `hz`，原地不动（1 步）。
3. `roundTM := holdCfgH.seq (emitSepTM.seq toWallTM)`：类型 `Fin 6 ⊕ (Fin 3 ⊕ Fin 3)`，
   深度固定为 3，**与回合数无关**。
4. `round_run` / `round_safe`：一回合的完整规格（步数 + 落点 + 全程不停机）。

## 步数（实测与公式对得上）

```
roundCost(n,ℓ) = (2n² + 7n + 4 + (2n+1)ℓ) + 1 + (1 + 1 + ((n+ℓ)+2))
               = 2n² + 7n + 4 + (2n+1)ℓ + (n+ℓ) + 5
```

`holdCfgH` 段 `t + (2n+1)ℓ`、`emitSep` 1 步、两次 `seq` 交接各 1 步、
回墙 `(n+ℓ) + 2` 步。

## 左侧带子参数化

源段左边（第一道墙之左）的带子内容由 `A` 参数化——**计数器就摆在那里**（本轮不造）。

判据：零 sorry、零 admit、无新 axiom。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace RoundCopy

open PvsNP HeadTM3 HoldCfgH WalkWall

/-! ## 0. 通用件 -/

@[simp] theorem hcfg_accept_eq : holdCfgH.accept = 0 := rfl

@[simp] theorem hcfg_reject_eq : holdCfgH.reject = 1 := rfl

/-- 一步之内的安全：起点不停机，则第 0 步也不停机。 -/
theorem one_safe {Q Γ : Type} [DecidableEq Q] {M : TM Q Γ} {c : Cfg Q Γ}
    (h0 : c.state ≠ M.accept) (h1 : c.state ≠ M.reject) :
    ∀ i < 1, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  exact ⟨h0, h1⟩

/-- `q ≠ 0` ⟹ `q ≠ holdCfgH.accept`（给 `one_safe` 喂封闭类型的证据用）。 -/
theorem acc_ne (q : Fin 6) (h : q ≠ 0) : q ≠ holdCfgH.accept := by
  have h0 : holdCfgH.accept = 0 := rfl
  rw [h0]
  exact h

/-- `q ≠ 1` ⟹ `q ≠ holdCfgH.reject`。 -/
theorem rej_ne (q : Fin 6) (h : q ≠ 1) : q ≠ holdCfgH.reject := by
  have h1 : holdCfgH.reject = 1 := rfl
  rw [h1]
  exact h

/-- **分段安全**：前段 `t₁` 步安全、落点之后 `t₂` 步安全 ⟹ 合起来安全。 -/theorem safe_append {Q Γ : Type} [DecidableEq Q] {M : TM Q Γ} {c c' : Cfg Q Γ} {t₁ t₂ : ℕ}
    (hrun : M.run t₁ c = c')
    (h1 : ∀ i < t₁, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (h2 : ∀ i < t₂, (M.run i c').state ≠ M.accept ∧ (M.run i c').state ≠ M.reject) :
    ∀ i < t₁ + t₂, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject := by
  intro i hi
  rcases Nat.lt_or_ge i t₁ with h | h
  · exact h1 i h
  · rw [show i = t₁ + (i - t₁) from by omega, TM.run_add (M := M), hrun]
    exact h2 (i - t₁) (by omega)

/-- **一次交接的合成**（`Search5Run.seq_round` 的任意字母表版）：
`M` 用 `t` 步接受、`N` 再用 `s` 步，拿走「跑完落点 + 全程不停机」两个分量。 -/
theorem seq_round_gen {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] {Γ : Type}
    (M : TM Q₁ Γ) (N : TM Q₂ Γ) (hbl : M.blank = N.blank)
    (c : Cfg Q₁ Γ) (t : ℕ) (c' : Cfg Q₁ Γ) (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept)
    (s : ℕ) (c'' : Cfg Q₂ Γ)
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

/-! ## 1. 走块的安全（状态恒定的那些步）

`holdCfgH` 的每个相位都是「状态恒定的一段走程」，所以段内的状态永远不是 `0`（接受）
也不是 `1`（拒绝）。下面五条按走程形状给出「前 `j+1` 步都不停机」。 -/

/-- 右行（撞到 `d` 为止）：段内状态恒为 `q`。 -/
theorem walkR_safe (q : Fin 6) (c : ΓH) (j : ℕ) {L : List ΓH} {d : ΓH} {R : List ΓH}
    (h0 : q ≠ 0) (h1 : q ≠ 1) (h : holdCfgH.δ q c = (q, c, Dir.right)) :
    ∀ i < j + 1, (holdCfgH.run i ⟨q, L, c, List.replicate j c ++ (d :: R)⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨q, L, c, List.replicate j c ++ (d :: R)⟩).state ≠ 1 := by
  induction j generalizing L d R with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨h0, h1⟩
  | succ k ih =>
    intro i hi
    rcases i with _ | p
    · exact ⟨h0, h1⟩
    · have hp : p < k + 1 := by omega
      rw [show p + 1 = 1 + p from by omega, TM.run_add (M := holdCfgH) 1 p]
      have hstep : holdCfgH.run 1 ⟨q, L, c, List.replicate (k + 1) c ++ (d :: R)⟩
          = ⟨q, c :: L, c, List.replicate k c ++ (d :: R)⟩ := by
        rw [step_run q h0 h1 L c (List.replicate (k + 1) c ++ (d :: R)) q c Dir.right h]
        rw [List.replicate_succ, List.cons_append]
        simp [TM.move]
      rw [hstep]
      exact ih (L := c :: L) p hp

/-- 右行到空白：段内状态恒为 `q`。 -/
theorem walkZ_safe (q : Fin 6) (c : ΓH) (j : ℕ) {L : List ΓH}
    (h0 : q ≠ 0) (h1 : q ≠ 1) (h : holdCfgH.δ q c = (q, c, Dir.right)) :
    ∀ i < j + 1, (holdCfgH.run i ⟨q, L, c, List.replicate j c⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨q, L, c, List.replicate j c⟩).state ≠ 1 := by
  induction j generalizing L with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨h0, h1⟩
  | succ k ih =>
    intro i hi
    rcases i with _ | p
    · exact ⟨h0, h1⟩
    · have hp : p < k + 1 := by omega
      rw [show p + 1 = 1 + p from by omega, TM.run_add (M := holdCfgH) 1 p]
      have hstep : holdCfgH.run 1 ⟨q, L, c, List.replicate (k + 1) c⟩
          = ⟨q, c :: L, c, List.replicate k c⟩ := by
        rw [step_run q h0 h1 L c (List.replicate (k + 1) c) q c Dir.right h]
        rw [List.replicate_succ]
        simp [TM.move]
      rw [hstep]
      exact ih (L := c :: L) p hp

/-- 左行（撞到 `d` 为止）：段内状态恒为 `q`。 -/
theorem walkL_safe (q : Fin 6) (c : ΓH) (j : ℕ) {L : List ΓH} {d : ΓH} {R : List ΓH}
    (h0 : q ≠ 0) (h1 : q ≠ 1) (h : holdCfgH.δ q c = (q, c, Dir.left)) :
    ∀ i < j + 1, (holdCfgH.run i ⟨q, List.replicate j c ++ (d :: L), c, R⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨q, List.replicate j c ++ (d :: L), c, R⟩).state ≠ 1 := by
  induction j generalizing L d R with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨h0, h1⟩
  | succ k ih =>
    intro i hi
    rcases i with _ | p
    · exact ⟨h0, h1⟩
    · have hp : p < k + 1 := by omega
      rw [show p + 1 = 1 + p from by omega, TM.run_add (M := holdCfgH) 1 p]
      have hstep : holdCfgH.run 1 ⟨q, List.replicate (k + 1) c ++ (d :: L), c, R⟩
          = ⟨q, List.replicate k c ++ (d :: L), c, c :: R⟩ := by
        rw [List.replicate_succ, List.cons_append]
        rw [step_run q h0 h1 (c :: (List.replicate k c ++ (d :: L))) c R q c Dir.left h]
        simp [TM.move]
      rw [hstep]
      exact ih (R := c :: R) p hp

/-- 从第二道墙起、状态 `2` 的右行到底：段内状态恒为 `2`。 -/
theorem walkZ2_safe (j : ℕ) {L : List ΓH} :
    ∀ i < j + 1, (holdCfgH.run i ⟨2, L, hs, List.replicate j hw⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨2, L, hs, List.replicate j hw⟩).state ≠ 1 := by
  cases j with
  | zero =>
    exact one_safe (M := holdCfgH) (c := ⟨2, L, hs, []⟩) (acc_ne 2 (by simp))
      (rej_ne 2 (by simp))
  | succ k =>
    rw [List.replicate_succ]
    have hstep : holdCfgH.run 1 ⟨2, L, hs, hw :: List.replicate k hw⟩
        = ⟨2, hs :: L, hw, List.replicate k hw⟩ := by
      rw [step_run 2 (by simp) (by simp) L hs (hw :: List.replicate k hw) 2 hs Dir.right
        d2_hs]
      simp [TM.move]
    intro i hi
    exact safe_append (M := holdCfgH) hstep
      (one_safe (M := holdCfgH) (c := ⟨2, L, hs, hw :: List.replicate k hw⟩)
        (acc_ne 2 (by simp)) (rej_ne 2 (by simp)))
      (walkZ_safe 2 hw k (by simp) (by simp) d2_ho) i (by omega)

/-- 从第二道墙起、状态 `5` 的右行到底：段内状态恒为 `5`。 -/
theorem walkZ2_5_safe (j : ℕ) {L : List ΓH} :
    ∀ i < j + 1, (holdCfgH.run i ⟨5, L, hs, List.replicate j hw⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨5, L, hs, List.replicate j hw⟩).state ≠ 1 := by
  cases j with
  | zero =>
    exact one_safe (M := holdCfgH) (c := ⟨5, L, hs, []⟩) (acc_ne 5 (by simp))
      (rej_ne 5 (by simp))
  | succ k =>
    rw [List.replicate_succ]
    have hstep : holdCfgH.run 1 ⟨5, L, hs, hw :: List.replicate k hw⟩
        = ⟨5, hs :: L, hw, List.replicate k hw⟩ := by
      rw [step_run 5 (by simp) (by simp) L hs (hw :: List.replicate k hw) 5 hs Dir.right
        d5_hs]
      simp [TM.move]
    intro i hi
    exact safe_append (M := holdCfgH) hstep
      (one_safe (M := holdCfgH) (c := ⟨5, L, hs, hw :: List.replicate k hw⟩)
        (acc_ne 5 (by simp)) (rej_ne 5 (by simp)))
      (walkZ_safe 5 hw k (by simp) (by simp) d5_ho) i (by omega)

/-! ## 2. 尾部推广：副本区已有 `ℓ` 个符号 -/

/-- **单子轮（带 `ℓ`）**：源侧还剩 `a ≥ 1` 个 `hw`，已抄 `k` 个，副本区另有 `ℓ` 个。
成本 `4k + 2ℓ + 7`（比原版每个走程多走 `ℓ`）。 -/
theorem roundStep_tail (a k ℓ : ℕ) (ha : 1 ≤ a) (L0 : List ΓH) :
    holdCfgH.run (4 * k + 2 * ℓ + 7)
        ⟨4, List.replicate a hw ++ L0, hw,
          List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩
      = ⟨4, List.replicate (a - 1) hw ++ L0, hw,
          List.replicate (k + 1) ctxA ++ (hs :: List.replicate (k + ℓ + 1) hw)⟩ := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [show 4 * k + 2 * ℓ + 7
      = 1 + (k + 1 + ((k + ℓ) + 1 + (1 + ((k + ℓ) + 1 + (1 + (k + 1)))))) from by omega]
  rw [TM.run_add, st_mark, TM.run_add, walkR ctxA k d2_ctxA]
  rw [TM.run_add, walkZ2 (k + ℓ)]
  rw [TM.run_add, st_write]
  rw [TM.run_add, walkL 3 hw (k + ℓ) (by simp) (by simp) d3_ho]
  rw [TM.run_add, rep_head k ctxA (List.replicate (a' + 1) hw ++ L0), st_wall3]
  rw [show List.replicate (a' + 1) hw ++ L0 = hw :: (List.replicate a' hw ++ L0) from by
    rw [List.replicate_succ]
    rfl]
  rw [walkL 4 ctxA k (by simp) (by simp) d4_ctxA]
  rw [show a' + 1 - 1 = a' from by omega]
  simp [rep_cons_append]

/-- **最后一轮（带 `ℓ`）**：源侧只剩一个 `hw`，读完回到第一道墙。 -/
theorem roundLast_tail (k ℓ : ℕ) (A0 : List ΓH) :
    holdCfgH.run (4 * k + 2 * ℓ + 7)
        ⟨4, hs :: A0, hw, List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩
      = ⟨4, A0, hs,
          List.replicate (k + 1) ctxA ++ (hs :: List.replicate ((k + 1) + ℓ) hw)⟩ := by
  rw [show 4 * k + 2 * ℓ + 7
      = 1 + (k + 1 + ((k + ℓ) + 1 + (1 + ((k + ℓ) + 1 + (1 + (k + 1)))))) from by omega]
  rw [TM.run_add, st_mark, TM.run_add, walkR ctxA k d2_ctxA]
  rw [TM.run_add, walkZ2 (k + ℓ)]
  rw [TM.run_add, st_write]
  rw [TM.run_add, walkL 3 hw (k + ℓ) (by simp) (by simp) d3_ho]
  rw [TM.run_add, rep_head k ctxA (hs :: A0), st_wall3]
  rw [walkL 4 ctxA k (by simp) (by simp) d4_ctxA]
  simp [rep_cons_append, show k + ℓ + 1 = (k + 1) + ℓ from by omega]

/-- 跑 `k` 轮（`k ≤ n-1`），副本区初始有 `ℓ` 个符号。成本 `2k² + 5k + 2ℓk`。 -/
theorem loop_iter_tail (n : ℕ) : ∀ (k : ℕ), k ≤ n - 1 → 0 < n → (L0 : List ΓH) → (ℓ : ℕ) →
    holdCfgH.run (2 * k ^ 2 + 5 * k + 2 * ℓ * k)
        ⟨4, List.replicate (n - 1) hw ++ L0, hw, hs :: List.replicate ℓ hw⟩
      = ⟨4, List.replicate (n - 1 - k) hw ++ L0, hw,
          List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩
  | 0, _, _, _, _ => by simp [TM.run]
  | k + 1, hk, hn, L0, ℓ => by
    have hsum : (2 * k ^ 2 + 5 * k + 2 * ℓ * k) + (4 * k + 2 * ℓ + 7)
        = 2 * (k + 1) ^ 2 + 5 * (k + 1) + 2 * ℓ * (k + 1) := by ring
    rw [← hsum, TM.run_add, loop_iter_tail n k (by omega) hn L0 ℓ]
    have ha : 1 ≤ n - 1 - k := by omega
    rw [roundStep_tail (n - 1 - k) k ℓ ha L0]
    rw [show n - 1 - k - 1 = n - 1 - (k + 1) from by omega]
    rw [show k + ℓ + 1 = (k + 1) + ℓ from by omega]

/-- **收尾右行（带 `ℓ`）**：成本 `2n + ℓ + 3`，跨过整个副本区停在空白上。 -/
theorem finish_tail (n ℓ : ℕ) (A0 : List ΓH) :
    holdCfgH.run (2 * n + ℓ + 3)
        ⟨4, A0, hs, List.replicate n ctxA ++ (hs :: List.replicate (n + ℓ) hw)⟩
      = ⟨0, List.replicate (n + ℓ) hw ++ (hs :: (List.replicate n hw ++ (hs :: A0))), hz, []⟩ := by
  cases n with
  | zero =>
    rw [show 2 * (0 : ℕ) + ℓ + 3 = 1 + ((ℓ + 1) + 1) from by omega]
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    have h1 : holdCfgH.run 1 ⟨4, A0, hs, hs :: List.replicate ℓ hw⟩
        = ⟨5, hs :: A0, hs, List.replicate ℓ hw⟩ := st_wall4 A0 hs _
    have h2 : holdCfgH.run (ℓ + 1) ⟨5, hs :: A0, hs, List.replicate ℓ hw⟩
        = ⟨5, List.replicate ℓ hw ++ (hs :: hs :: A0), hz, []⟩ := walkZ2_5 ℓ
    have h3 : holdCfgH.run 1 ⟨5, List.replicate ℓ hw ++ (hs :: hs :: A0), hz, []⟩
        = ⟨0, List.replicate ℓ hw ++ (hs :: hs :: A0), hz, []⟩ := st_acc _ _
    rw [TM.run_add, h1, TM.run_add, h2, h3]
  | succ n' =>
    rw [show 2 * (n' + 1) + ℓ + 3 = 1 + ((n' + 1) + (((n' + 1) + ℓ) + 1 + 1)) from by omega]
    rw [List.replicate_succ, List.cons_append]
    rw [TM.run_add, st_wall4]
    rw [TM.run_add, walkR5 n' (d := hs) (R := List.replicate ((n' + 1) + ℓ) hw)]
    rw [TM.run_add, walkZ2_5 ((n' + 1) + ℓ)]
    rw [st_acc]
    simp [rep_cons_append]

/-- **配置搬运机主规格（尾部推广）**：`n ≥ 1`，副本区已有 `ℓ` 个符号，成本
`2n² + 7n + 4 + (2n+1)ℓ`。`ℓ = 0` 时与已绿的 `holdCfgH_spec_replicate` 一致。 -/
theorem holdCfgH_spec_tail (A : List ΓH) (n ℓ : ℕ) (hn : 1 ≤ n) :
    holdCfgH.run (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ)
        ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs, List.replicate ℓ hw⟩
      = ⟨0, List.replicate (n + ℓ) hw ++ (hs :: (List.replicate n hw ++ (hs :: A.reverse))),
          hz, []⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrev : (A ++ hs :: List.replicate (m + 1) hw).reverse
      = List.replicate (m + 1) hw ++ (hs :: A.reverse) := by
    simp [List.reverse_append]
  have hsplit : List.replicate (m + 1) hw ++ (hs :: A.reverse)
      = hw :: (List.replicate m hw ++ (hs :: A.reverse)) := by
    rw [List.replicate_succ]
    rfl
  rw [hrev, hsplit]
  rw [show 2 * (m + 1) ^ 2 + 7 * (m + 1) + 4 + (2 * (m + 1) + 1) * ℓ
      = 1 + ((2 * m ^ 2 + 5 * m + 2 * ℓ * m) + ((4 * m + 2 * ℓ + 7) + (2 * (m + 1) + ℓ + 3)))
      from by ring]
  rw [TM.run_add, st_wall3]
  have hli := loop_iter_tail (m + 1) m (by omega) (by omega) (hs :: A.reverse) ℓ
  rw [show m + 1 - 1 = m from by omega] at hli
  rw [TM.run_add, hli]
  rw [show m - m = 0 from by omega, List.replicate_zero, List.nil_append]
  rw [TM.run_add, roundLast_tail m ℓ A.reverse]
  rw [finish_tail (m + 1) ℓ A.reverse]
  rw [List.replicate_succ, List.cons_append]

/-! ## 3. 尾部推广的全程不停机 -/

/-- **单子轮不停机**。 -/
theorem roundStep_tail_safe (a k ℓ : ℕ) (ha : 1 ≤ a) (L0 : List ΓH) :
    ∀ i < 4 * k + 2 * ℓ + 7,
      (holdCfgH.run i ⟨4, List.replicate a hw ++ L0, hw,
          List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨4, List.replicate a hw ++ L0, hw,
          List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩).state ≠ 1 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [show List.replicate (a' + 1) hw ++ L0 = hw :: (List.replicate a' hw ++ L0) from by
    rw [List.replicate_succ]
    rfl]
  -- 七个相位
  have s1 := one_safe (M := holdCfgH)
    (c := ⟨4, hw :: (List.replicate a' hw ++ L0), hw,
      List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩) (by simp) (by simp)
  have h12 : holdCfgH.run 1 ⟨4, hw :: (List.replicate a' hw ++ L0), hw,
        List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩
      = ⟨2, hw :: (List.replicate a' hw ++ L0), ctxA,
          List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩ :=
    st_mark (hw :: (List.replicate a' hw ++ L0)) _
  have s2 := walkR_safe 2 ctxA k (L := hw :: (List.replicate a' hw ++ L0)) (d := hs)
    (R := List.replicate (k + ℓ) hw) (by simp) (by simp) d2_ctxA
  have h23 : holdCfgH.run (k + 1) ⟨2, hw :: (List.replicate a' hw ++ L0), ctxA,
        List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩
      = ⟨2, List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))), hs,
          List.replicate (k + ℓ) hw⟩ :=
    walkR ctxA k d2_ctxA
  have s3 := walkZ2_safe (k + ℓ)
    (L := List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))))
  have h34 : holdCfgH.run ((k + ℓ) + 1)
        ⟨2, List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))), hs,
          List.replicate (k + ℓ) hw⟩
      = ⟨2, List.replicate (k + ℓ) hw ++
            (hs :: (List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))))),
          hz, []⟩ :=
    walkZ2 (k + ℓ)
  have s4 := one_safe (M := holdCfgH)
    (c := ⟨2, List.replicate (k + ℓ) hw ++
      (hs :: (List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))))),
      hz, []⟩) (by simp) (by simp)
  have h45 : holdCfgH.run 1 ⟨2, List.replicate (k + ℓ) hw ++
        (hs :: (List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))))),
        hz, []⟩
      = ⟨3, List.replicate (k + ℓ) hw ++
            (hs :: (List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))))),
          hw, []⟩ :=
    st_write _ []
  have s5 := walkL_safe 3 hw (k + ℓ)
    (L := List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))))
    (d := hs) (R := []) (by simp) (by simp) d3_ho
  have h56 : holdCfgH.run ((k + ℓ) + 1)
        ⟨3, List.replicate (k + ℓ) hw ++
          (hs :: (List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))))),
          hw, []⟩
      = ⟨3, List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))), hs,
          List.replicate (k + ℓ) hw ++ [hw]⟩ :=
    walkL 3 hw (k + ℓ) (by simp) (by simp) d3_ho
  have s6 := one_safe (M := holdCfgH)
    (c := ⟨3, List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))), hs,
      List.replicate (k + ℓ) hw ++ [hw]⟩) (by simp) (by simp)
  have h67 : holdCfgH.run 1
        ⟨3, List.replicate k ctxA ++ (ctxA :: (hw :: (List.replicate a' hw ++ L0))), hs,
          List.replicate (k + ℓ) hw ++ [hw]⟩
      = ⟨4, List.replicate k ctxA ++ (hw :: (List.replicate a' hw ++ L0)), ctxA,
          hs :: (List.replicate (k + ℓ) hw ++ [hw])⟩ := by
    rw [rep_head k ctxA (hw :: (List.replicate a' hw ++ L0))]
    exact st_wall3 _ ctxA _
  have s7 := walkL_safe 4 ctxA k (L := List.replicate a' hw ++ L0) (d := hw)
    (R := hs :: (List.replicate (k + ℓ) hw ++ [hw])) (by simp) (by simp) d4_ctxA
  -- 串起来
  have c7 := safe_append (M := holdCfgH) h67 s6 s7
  have c6 := safe_append (M := holdCfgH) h56 s5 c7
  have c5 := safe_append (M := holdCfgH) h45 s4 c6
  have c4 := safe_append (M := holdCfgH) h34 s3 c5
  have c3 := safe_append (M := holdCfgH) h23 s2 c4
  have c2 := safe_append (M := holdCfgH) h12 s1 c3
  intro i hi
  exact c2 i (by omega)

/-- **最后一轮不停机**。 -/
theorem roundLast_tail_safe (k ℓ : ℕ) (A0 : List ΓH) :
    ∀ i < 4 * k + 2 * ℓ + 7,
      (holdCfgH.run i ⟨4, hs :: A0, hw,
          List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨4, hs :: A0, hw,
          List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩).state ≠ 1 := by
  have s1 := one_safe (M := holdCfgH)
    (c := ⟨4, hs :: A0, hw, List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩)
    (by simp) (by simp)
  have h12 : holdCfgH.run 1 ⟨4, hs :: A0, hw,
        List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩
      = ⟨2, hs :: A0, ctxA, List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩ :=
    st_mark (hs :: A0) _
  have s2 := walkR_safe 2 ctxA k (L := hs :: A0) (d := hs)
    (R := List.replicate (k + ℓ) hw) (by simp) (by simp) d2_ctxA
  have h23 : holdCfgH.run (k + 1) ⟨2, hs :: A0, ctxA,
        List.replicate k ctxA ++ (hs :: List.replicate (k + ℓ) hw)⟩
      = ⟨2, List.replicate k ctxA ++ (ctxA :: (hs :: A0)), hs,
          List.replicate (k + ℓ) hw⟩ :=
    walkR ctxA k d2_ctxA
  have s3 := walkZ2_safe (k + ℓ) (L := List.replicate k ctxA ++ (ctxA :: (hs :: A0)))
  have h34 : holdCfgH.run ((k + ℓ) + 1)
        ⟨2, List.replicate k ctxA ++ (ctxA :: (hs :: A0)), hs, List.replicate (k + ℓ) hw⟩
      = ⟨2, List.replicate (k + ℓ) hw ++ (hs :: (List.replicate k ctxA ++ (ctxA :: (hs :: A0)))),
          hz, []⟩ :=
    walkZ2 (k + ℓ)
  have s4 := one_safe (M := holdCfgH)
    (c := ⟨2, List.replicate (k + ℓ) hw ++
      (hs :: (List.replicate k ctxA ++ (ctxA :: (hs :: A0)))), hz, []⟩)
    (by simp) (by simp)
  have h45 : holdCfgH.run 1
        ⟨2, List.replicate (k + ℓ) hw ++ (hs :: (List.replicate k ctxA ++ (ctxA :: (hs :: A0)))),
          hz, []⟩
      = ⟨3, List.replicate (k + ℓ) hw ++
            (hs :: (List.replicate k ctxA ++ (ctxA :: (hs :: A0)))), hw, []⟩ :=
    st_write _ []
  have s5 := walkL_safe 3 hw (k + ℓ) (L := List.replicate k ctxA ++ (ctxA :: (hs :: A0)))
    (d := hs) (R := []) (by simp) (by simp) d3_ho
  have h56 : holdCfgH.run ((k + ℓ) + 1)
        ⟨3, List.replicate (k + ℓ) hw ++
          (hs :: (List.replicate k ctxA ++ (ctxA :: (hs :: A0)))), hw, []⟩
      = ⟨3, List.replicate k ctxA ++ (ctxA :: (hs :: A0)), hs,
          List.replicate (k + ℓ) hw ++ [hw]⟩ :=
    walkL 3 hw (k + ℓ) (by simp) (by simp) d3_ho
  have s6 := one_safe (M := holdCfgH)
    (c := ⟨3, List.replicate k ctxA ++ (ctxA :: (hs :: A0)), hs,
      List.replicate (k + ℓ) hw ++ [hw]⟩) (by simp) (by simp)
  have h67 : holdCfgH.run 1
        ⟨3, List.replicate k ctxA ++ (ctxA :: (hs :: A0)), hs,
          List.replicate (k + ℓ) hw ++ [hw]⟩
      = ⟨4, List.replicate k ctxA ++ (hs :: A0), ctxA,
          hs :: (List.replicate (k + ℓ) hw ++ [hw])⟩ := by
    rw [rep_head k ctxA (hs :: A0)]
    exact st_wall3 _ ctxA _
  have s7 := walkL_safe 4 ctxA k (L := A0) (d := hs)
    (R := hs :: (List.replicate (k + ℓ) hw ++ [hw])) (by simp) (by simp) d4_ctxA
  have c7 := safe_append (M := holdCfgH) h67 s6 s7
  have c6 := safe_append (M := holdCfgH) h56 s5 c7
  have c5 := safe_append (M := holdCfgH) h45 s4 c6
  have c4 := safe_append (M := holdCfgH) h34 s3 c5
  have c3 := safe_append (M := holdCfgH) h23 s2 c4
  have c2 := safe_append (M := holdCfgH) h12 s1 c3
  intro i hi
  exact c2 i (by omega)

/-- **循环段不停机**（`k` 轮，副本区初始 `ℓ` 个符号）。 -/
theorem loop_iter_tail_safe (n : ℕ) : ∀ (k : ℕ), k ≤ n - 1 → 0 < n → (L0 : List ΓH) → (ℓ : ℕ) →
    ∀ i < 2 * k ^ 2 + 5 * k + 2 * ℓ * k,
      (holdCfgH.run i ⟨4, List.replicate (n - 1) hw ++ L0, hw, hs :: List.replicate ℓ hw⟩).state
        ≠ 0
      ∧ (holdCfgH.run i ⟨4, List.replicate (n - 1) hw ++ L0, hw, hs :: List.replicate ℓ hw⟩).state
        ≠ 1
  | 0, _, _, _, _ => by
    intro i hi
    omega
  | k + 1, hk, hn, L0, ℓ => by
    intro i hi
    rw [show 2 * (k + 1) ^ 2 + 5 * (k + 1) + 2 * ℓ * (k + 1)
        = (2 * k ^ 2 + 5 * k + 2 * ℓ * k) + (4 * k + 2 * ℓ + 7) from by ring] at hi
    exact safe_append (M := holdCfgH)
      (loop_iter_tail n k (by omega) hn L0 ℓ)
      (loop_iter_tail_safe n k (by omega) hn L0 ℓ)
      (roundStep_tail_safe (n - 1 - k) k ℓ (by omega) L0) i hi

/-- `5` 右行过 `ctxA` 块（顺手写回 `hw`）时的安全：段内状态恒为 `5`。 -/
theorem walkR5_safe (j : ℕ) {L : List ΓH} {d : ΓH} {R : List ΓH} :
    ∀ i < j + 1, (holdCfgH.run i ⟨5, L, ctxA, List.replicate j ctxA ++ (d :: R)⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨5, L, ctxA, List.replicate j ctxA ++ (d :: R)⟩).state ≠ 1 := by
  induction j generalizing L d R with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨by show (5 : Fin 6) ≠ 0; decide, by show (5 : Fin 6) ≠ 1; decide⟩
  | succ k ih =>
    intro i hi
    rcases i with _ | p
    · exact ⟨by show (5 : Fin 6) ≠ 0; decide, by show (5 : Fin 6) ≠ 1; decide⟩
    · have hp : p < k + 1 := by omega
      rw [show p + 1 = 1 + p from by omega, TM.run_add (M := holdCfgH) 1 p]
      have hstep : holdCfgH.run 1 ⟨5, L, ctxA, List.replicate (k + 1) ctxA ++ (d :: R)⟩
          = ⟨5, hw :: L, ctxA, List.replicate k ctxA ++ (d :: R)⟩ := by
        rw [List.replicate_succ, List.cons_append]
        rw [step_run 5 (by simp) (by simp) L ctxA
          (ctxA :: (List.replicate k ctxA ++ (d :: R))) 5 hw Dir.right d5_ctxA]
        simp [TM.move]
      rw [hstep]
      exact ih (L := hw :: L) p hp

/-- **收尾不停机**。 -/
theorem finish_tail_safe (n ℓ : ℕ) (A0 : List ΓH) :
    ∀ i < 2 * n + ℓ + 3,
      (holdCfgH.run i ⟨4, A0, hs,
          List.replicate n ctxA ++ (hs :: List.replicate (n + ℓ) hw)⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨4, A0, hs,
          List.replicate n ctxA ++ (hs :: List.replicate (n + ℓ) hw)⟩).state ≠ 1 := by
  cases n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    have s1 := one_safe (M := holdCfgH) (c := ⟨4, A0, hs, hs :: List.replicate ℓ hw⟩)
      (by simp) (by simp)
    have h12 : holdCfgH.run 1 ⟨4, A0, hs, hs :: List.replicate ℓ hw⟩
        = ⟨5, hs :: A0, hs, List.replicate ℓ hw⟩ := st_wall4 A0 hs _
    have s2 := walkZ2_5_safe ℓ (L := hs :: A0)
    have h2 : holdCfgH.run (ℓ + 1) ⟨5, hs :: A0, hs, List.replicate ℓ hw⟩
        = ⟨5, List.replicate ℓ hw ++ (hs :: hs :: A0), hz, []⟩ := walkZ2_5 ℓ
    have s3 := one_safe (M := holdCfgH)
      (c := ⟨5, List.replicate ℓ hw ++ (hs :: hs :: A0), hz, []⟩) (by simp) (by simp)
    intro i hi
    have hrun2 : holdCfgH.run (1 + (ℓ + 1)) ⟨4, A0, hs, hs :: List.replicate ℓ hw⟩
        = ⟨5, List.replicate ℓ hw ++ (hs :: hs :: A0), hz, []⟩ := by
      rw [TM.run_add (M := holdCfgH) 1 (ℓ + 1), h12, h2]
    exact safe_append (M := holdCfgH) (t₁ := 1 + (ℓ + 1)) (t₂ := 1) hrun2
      (safe_append (M := holdCfgH) (t₁ := 1) (t₂ := ℓ + 1) h12 s1 s2) s3 i (by omega)
  | succ n' =>
    rw [List.replicate_succ, List.cons_append]
    have s1 := one_safe (M := holdCfgH)
      (c := ⟨4, A0, hs, ctxA :: (List.replicate n' ctxA ++
        (hs :: List.replicate ((n' + 1) + ℓ) hw))⟩) (by simp) (by simp)
    have h12 : holdCfgH.run 1
          ⟨4, A0, hs, ctxA :: (List.replicate n' ctxA ++
            (hs :: List.replicate ((n' + 1) + ℓ) hw))⟩
        = ⟨5, hs :: A0, ctxA, List.replicate n' ctxA ++
            (hs :: List.replicate ((n' + 1) + ℓ) hw)⟩ :=
      st_wall4 A0 ctxA _
    have s2 := walkR5_safe n' (L := hs :: A0) (d := hs)
      (R := List.replicate ((n' + 1) + ℓ) hw)
    have h23 : holdCfgH.run (n' + 1) ⟨5, hs :: A0, ctxA, List.replicate n' ctxA ++
          (hs :: List.replicate ((n' + 1) + ℓ) hw)⟩
        = ⟨5, List.replicate n' hw ++ (hw :: (hs :: A0)), hs,
            List.replicate ((n' + 1) + ℓ) hw⟩ :=
      walkR5 n' (d := hs) (R := List.replicate ((n' + 1) + ℓ) hw)
    have s3 := walkZ2_5_safe ((n' + 1) + ℓ)
      (L := List.replicate n' hw ++ (hw :: (hs :: A0)))
    have hZ : holdCfgH.run (((n' + 1) + ℓ) + 1)
        ⟨5, List.replicate n' hw ++ (hw :: (hs :: A0)), hs,
          List.replicate ((n' + 1) + ℓ) hw⟩
        = ⟨5, List.replicate ((n' + 1) + ℓ) hw ++
            (hs :: (List.replicate n' hw ++ (hw :: (hs :: A0)))), hz, []⟩ :=
      walkZ2_5 ((n' + 1) + ℓ) (L := List.replicate n' hw ++ (hw :: (hs :: A0)))
    have s4 := one_safe (M := holdCfgH)
      (c := ⟨5, List.replicate ((n' + 1) + ℓ) hw ++
        (hs :: (List.replicate n' hw ++ (hw :: (hs :: A0)))), hz, []⟩)
      (by simp) (by simp)
    intro i hi
    exact safe_append (M := holdCfgH) (t₁ := 1)
      (t₂ := (n' + 1) + (((n' + 1) + ℓ) + 1 + 1)) h12 s1
      (safe_append (M := holdCfgH) (t₁ := n' + 1) (t₂ := ((n' + 1) + ℓ) + 1 + 1) h23 s2
        (safe_append (M := holdCfgH) (t₁ := ((n' + 1) + ℓ) + 1) (t₂ := 1) hZ s3 s4)) i (by omega)

/-! ## 4. 分隔符写出机 `emitSepTM` -/

/-- 分隔符写出机：读任何符号，在当前位置写 `hz`，原地不动，接受（1 步）。

等价于「把当前格标成空白」——`holdCfgH` 收尾时读头就停在副本右邻的空白上，
所以这一步是幂等的；写成一台独立机器是为了让 `seq` 的交接点落在确定的位置。 -/
def emitSepTM : TM (Fin 3) ΓH where
  start := 1
  accept := 0
  reject := 2
  blank := hz
  inp := fun _ => hw
  δ := fun _ _ => (0, hz, Dir.stay)

theorem es_blank : emitSepTM.blank = hz := rfl

@[simp] theorem es_accept_eq : emitSepTM.accept = 0 := rfl

@[simp] theorem es_reject_eq : emitSepTM.reject = 2 := rfl

/-- 读出任何符号都一步接受（原地写空白）。 -/
theorem es_step (L : List ΓH) (a : ΓH) (R : List ΓH) :
    emitSepTM.run 1 ⟨1, L, a, R⟩ = ⟨0, L, hz, R⟩ := by
  have hh : ¬ emitSepTM.halted ⟨1, L, a, R⟩ := by
    show ¬((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2)
    simp
  rw [show emitSepTM.run 1 ⟨1, L, a, R⟩ = emitSepTM.step ⟨1, L, a, R⟩ from rfl]
  unfold TM.step
  rw [if_neg hh]
  rfl

/-- 分隔符写出机的运行规格。 -/
theorem emitSep_run (L : List ΓH) (a : ΓH) (R : List ΓH) :
    emitSepTM.run 1 ⟨1, L, a, R⟩ = ⟨0, L, hz, R⟩ := es_step L a R

/-- 分隔符写出机不停机（`1` 不是接受也不是拒绝）。 -/
theorem emitSep_safe (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ∀ i < 1, (emitSepTM.run i ⟨1, L, a, R⟩).state ≠ emitSepTM.accept
      ∧ (emitSepTM.run i ⟨1, L, a, R⟩).state ≠ emitSepTM.reject :=
  one_safe (M := emitSepTM) (c := ⟨1, L, a, R⟩) (by simp) (by simp)

/-! ## 5. 回墙机不停机 -/

/-- 回墙机的段内安全：从任意 `hw`/空白格出发，`n+1` 步之内状态恒为 `1`。 -/
theorem tw_safe_aux (n : ℕ) (A : List ΓH) (a : ΓH) (R : List ΓH)
    (ha : a = hz ∨ a = hw) :
    ∀ i < n + 2, (toWallTM.run i ⟨1, List.replicate n hw ++ (hs :: A), a, R⟩).state = 1 := by
  induction n generalizing a R with
  | zero =>
    intro i hi
    simp only [List.replicate_zero, List.nil_append]
    rcases i with _ | _ | i
    · rfl
    · rcases ha with rfl | rfl
      · rw [tw_hz hs A R]
      · rw [tw_hw (hs :: A) R]
        simp [TM.move]
    · exfalso
      omega
  | succ k ih =>
    intro i hi
    rcases i with _ | p
    · rfl
    · have hp : p < k + 2 := by omega
      rw [show p + 1 = 1 + p from by omega, TM.run_add (M := toWallTM) 1 p]
      rw [List.replicate_succ, List.cons_append]
      have hstep : toWallTM.run 1 ⟨1, hw :: (List.replicate k hw ++ (hs :: A)), a, R⟩
          = ⟨1, List.replicate k hw ++ (hs :: A), hw, a :: R⟩ := by
        rcases ha with rfl | rfl
        · rw [tw_hz hw (List.replicate k hw ++ (hs :: A)) R]
        · rw [tw_hw, TM.move]
      rw [hstep]
      exact ih hw (a :: R) (Or.inr rfl) p hp

/-- **回墙机全程不停机**：`n+2` 步之内状态恒为 `1`（既非接受也非拒绝）。 -/
theorem toWall_safe (n : ℕ) (A : List ΓH) (R : List ΓH) :
    ∀ i < n + 2, (toWallTM.run i ⟨1, List.replicate n hw ++ (hs :: A), hz, R⟩).state ≠ 0
      ∧ (toWallTM.run i ⟨1, List.replicate n hw ++ (hs :: A), hz, R⟩).state ≠ 2 := by
  intro i hi
  have h := tw_safe_aux n A hz R (Or.inl rfl) i hi
  rw [h]
  exact ⟨by decide, by decide⟩

/-! ## 6. 一回合机 -/

/-- **一回合机**：复制 ▸ 写分隔 ▸ 回墙。深度固定为 3，与回合数无关。 -/
def roundTM : TM (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ΓH :=
  holdCfgH.seq (emitSepTM.seq toWallTM)

theorem round_blank : roundTM.blank = hz := rfl

/-- 一回合的总步数（闭式）。 -/
theorem roundCost (n ℓ : ℕ) :
    (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ) + 1 + (1 + 1 + ((n + ℓ) + 2))
      = 2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ + (n + ℓ) + 5 := by
  ring

/-- **一回合的完整规格**：从「读头在第二道墙上、墙左是 `hw^n`、副本区有 `ℓ` 个符号」
跑 `cost(n,ℓ) + 1 + (1 + 1 + (n+ℓ+2))` 步，落回「读头在墙上、左边一字未动、
副本区多出 `hw^n hz`」，且**全程不停机**。 -/
theorem round_run_full (A : List ΓH) (n ℓ : ℕ) (hn : 1 ≤ n)
    (hHsafe : ∀ i < 2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ,
      (holdCfgH.run i ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs,
        List.replicate ℓ hw⟩).state ≠ holdCfgH.accept
      ∧ (holdCfgH.run i ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs,
        List.replicate ℓ hw⟩).state ≠ holdCfgH.reject) :
    roundTM.run ((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ) + 1 + (1 + 1 + ((n + ℓ) + 2)))
        ⟨Sum.inl 3, (A ++ hs :: List.replicate n hw).reverse, hs, List.replicate ℓ hw⟩
      = ⟨Sum.inr (Sum.inr (0 : Fin 3)), (A ++ hs :: List.replicate n hw).reverse, hs,
          List.replicate (n + ℓ) hw ++ [hz]⟩
    ∧ ∀ i < (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ) + 1 + (1 + 1 + ((n + ℓ) + 2)),
        (roundTM.run i ⟨Sum.inl 3, (A ++ hs :: List.replicate n hw).reverse, hs,
          List.replicate ℓ hw⟩).state ≠ roundTM.accept
      ∧ (roundTM.run i ⟨Sum.inl 3, (A ++ hs :: List.replicate n hw).reverse, hs,
          List.replicate ℓ hw⟩).state ≠ roundTM.reject := by
  -- 第一段：`holdCfgH`（尾部推广）
  have hHrun := holdCfgH_spec_tail A n ℓ hn
  -- 假设 `hHsafe` 已给：`holdCfgH` 段不停机
  -- 第二段：`emitSep ▸ toWall`
  have hEm : emitSepTM.run 1
      ⟨1, List.replicate (n + ℓ) hw ++ (hs :: (List.replicate n hw ++ (hs :: A.reverse))),
        hz, ([] : List ΓH)⟩
      = ⟨0, List.replicate (n + ℓ) hw ++ (hs :: (List.replicate n hw ++ (hs :: A.reverse))),
        hz, []⟩ :=
    emitSep_run _ hz []
  have hTw : toWallTM.run ((n + ℓ) + 2)
      ⟨1, List.replicate (n + ℓ) hw ++ (hs :: (List.replicate n hw ++ (hs :: A.reverse))), hz, []⟩
      = ⟨0, List.replicate n hw ++ (hs :: A.reverse), hs,
          List.replicate (n + ℓ) hw ++ [hz]⟩ :=
    toWall_run (n + ℓ) (List.replicate n hw ++ (hs :: A.reverse)) []
  have hInner := seq_round_gen emitSepTM toWallTM (rfl : emitSepTM.blank = toWallTM.blank)
    ⟨(1 : Fin 3), List.replicate (n + ℓ) hw ++
        (hs :: (List.replicate n hw ++ (hs :: A.reverse))), hz, ([] : List ΓH)⟩
    1 ⟨0, List.replicate (n + ℓ) hw ++
        (hs :: (List.replicate n hw ++ (hs :: A.reverse))), hz, []⟩ hEm
    (emitSep_safe _ hz []) rfl
    ((n + ℓ) + 2)
    ⟨0, List.replicate n hw ++ (hs :: A.reverse), hs, List.replicate (n + ℓ) hw ++ [hz]⟩ hTw
    (toWall_safe (n + ℓ) (List.replicate n hw ++ (hs :: A.reverse)) [])
  -- 第三段：外层交接
  have hOuter := seq_round_gen holdCfgH (emitSepTM.seq toWallTM)
    (rfl : holdCfgH.blank = (emitSepTM.seq toWallTM).blank)
    ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs, List.replicate ℓ hw⟩
    (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ)
    ⟨0, List.replicate (n + ℓ) hw ++
        (hs :: (List.replicate n hw ++ (hs :: A.reverse))), hz, []⟩ hHrun hHsafe rfl
    (1 + 1 + ((n + ℓ) + 2))
    ⟨Sum.inr (0 : Fin 3), List.replicate n hw ++ (hs :: A.reverse), hs,
      List.replicate (n + ℓ) hw ++ [hz]⟩ hInner.1 hInner.2
  constructor
  · have h1 := hOuter.1
    rw [show List.replicate n hw ++ (hs :: A.reverse)
        = (A ++ hs :: List.replicate n hw).reverse from by simp [List.reverse_append]] at h1
    exact h1
  · intro i hi
    exact hOuter.2 i hi

/-- **一回合的落点**：左边一字未动，副本区多出 `hw^n hz`。 -/
theorem round_run (A : List ΓH) (n ℓ : ℕ) (hn : 1 ≤ n)
    (hHsafe : ∀ i < 2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ,
      (holdCfgH.run i ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs,
        List.replicate ℓ hw⟩).state ≠ holdCfgH.accept
      ∧ (holdCfgH.run i ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs,
        List.replicate ℓ hw⟩).state ≠ holdCfgH.reject) :
    roundTM.run ((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ) + 1 + (1 + 1 + ((n + ℓ) + 2)))
        ⟨Sum.inl 3, (A ++ hs :: List.replicate n hw).reverse, hs, List.replicate ℓ hw⟩
      = ⟨Sum.inr (Sum.inr (0 : Fin 3)), (A ++ hs :: List.replicate n hw).reverse, hs,
          List.replicate (n + ℓ) hw ++ [hz]⟩ :=
  (round_run_full A n ℓ hn hHsafe).1

/-- **一回合全程不停机**（`seq_round` 需要的那两个合取项）。 -/
theorem round_safe (A : List ΓH) (n ℓ : ℕ) (hn : 1 ≤ n)
    (hHsafe : ∀ i < 2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ,
      (holdCfgH.run i ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs,
        List.replicate ℓ hw⟩).state ≠ holdCfgH.accept
      ∧ (holdCfgH.run i ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs,
        List.replicate ℓ hw⟩).state ≠ holdCfgH.reject) :
    ∀ i < (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ℓ) + 1 + (1 + 1 + ((n + ℓ) + 2)),
      (roundTM.run i ⟨Sum.inl 3, (A ++ hs :: List.replicate n hw).reverse, hs,
        List.replicate ℓ hw⟩).state ≠ roundTM.accept
    ∧ (roundTM.run i ⟨Sum.inl 3, (A ++ hs :: List.replicate n hw).reverse, hs,
        List.replicate ℓ hw⟩).state ≠ roundTM.reject :=
  (round_run_full A n ℓ hn hHsafe).2

/-! ## 7. 两条 `decide` 实例（`n = 1`） -/

/-- `n = 1, ℓ = 0`：13 + 1 + (1 + 1 + 3) = 20 步。 -/
example : roundTM.run 20
    ⟨Sum.inl 3, [hw, hs], hs, []⟩
    = ⟨Sum.inr (Sum.inr 0), [hw, hs], hs, [hw, hz]⟩ := by
  decide

/-- `n = 1, ℓ = 1`：16 + 1 + (1 + 1 + 4) = 23 步。 -/
example : roundTM.run 23
    ⟨Sum.inl 3, [hw, hs], hs, [hw]⟩
    = ⟨Sum.inr (Sum.inr 0), [hw, hs], hs, [hw, hw, hz]⟩ := by
  decide

end RoundCopy
end PvsNP

#print axioms PvsNP.RoundCopy.holdCfgH_spec_tail
#print axioms PvsNP.RoundCopy.round_run
#print axioms PvsNP.RoundCopy.round_safe
