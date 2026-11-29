import PvsNP.CandidateZone

/-!
# T12 · 候选区的**接口契约** + `n = 0` 边角 + 严格 `noHalt`

`CandidateZone.zone_run` 已给：`init (1^n) → homeAt (Sum.inl q) (0^(n+2(t+1)))`，
`2n+2tn+2t²+6t+4` 步。三件余账，本文逐条结清：

## 1. 长度控制器：**不做**，改写成接口契约（判断 + 理由）

`zoneTM` 是**一族**机器：轮数 `t+1` 写死在起始状态 `g (t+1)` 里，宽度只加不减，
`n → n + 2(t+1)`。所以「宽度停在恰好 `m`」这件事**在机内做不到**，只有两种出处：

* 路 A：在带上先算 `q.eval n`，再拿它当循环计数 —— 那是把 `HornerPoly` 的求值机
  与 `Count` 的二进制计数器对接，一整条新机器（`CandidateZone` 的 `t` 只是参数，
  没法自己数）；
* 路 B：**契约层**把 `t` 当输入交出来，并声明「宽度对得上」这个前提。

**选 B。** 因为 `zoneTM` 的轮数是常数参数、宽度增长是线性、步数是 `(n+t)` 的多项式，
所以「生产候选区」这件事的正确性与代价**不必**再由机内计数器决定：契约把
「目标宽度 `m`」与「轮数 `t`」绑定成 `m = n + 2(t+1)`（一句话的算术前提），
机外谁算得出 `t`（`q.eval n` 的多项式求值、或本来就是常数轮数的用法）谁就满足契约。
本文交出的契约是 **`zone_contract`（方程）+ `zone_steps_le`（多项式步数上界）**，
两条合起来就是「候选区生产者」的完整 spec：正确落点 + `O((n+t)²)` 代价。

路 A 不是错，只是它属于下一层（求值机接线），不该和「候选区生产」混在一份里；
它剩下的接口就一句话：给 `t`。

## 2. `n = 0`

实测：`init [] = ⟨g (t+1), [], none, []⟩`，而 `zδ` 对 `(g _, none)` 落默认分支
`(rej, _, stay)` —— 空输入**一格都没有**，标记相位无从起步，机器 `1` 步就 `reject`。
本文把这条行为钉成定理 `zone_empty_rejects`（而不是含糊地说「另需引理」），
并在 `NOTES_T12_ZONECTL.md` 写清补法（`g` 添一条空白转移即可，但那是改
`CandidateZone.lean`，本轮不动别人的文件）。

## 3. 严格 `noHalt`

`NH M c n := ∀ k < n, ¬ M.halted (M.run k c)`（`n` = 步数，**不含**终点那步，
终点就是 `homeAt (Sum.inl q)` = 按受态，正是「跑完才停」）。要`∀ k < 步数`全不 halt，
技术上唯一要点是「机械地拆到**倒数一步**」：`round_run` 的终点是 accept，
直接用 `noHaltG_of_run_not_halted` 会卡在终点；所以本文给出「**倒数一步**」的
两条精确格局（`bwd_run_pre` / `round_run_pre`，终点态 `b (j+1)` ≠ accept/reject），
再用 `NH.succ` 补上最后一拍。于是 `round` / `all` / `zone` 三级 `noHalt` 全绿。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace ZoneCtl

open TM
open PvsNP.CandZone

variable {Q : Type} [DecidableEq Q]

/-! ## 1. 严格不停机：`NH` 及其小件（`Option Bool` 带，本文件自带） -/

/-- 「前 `n` 步都不在 `accept`/`reject`」——即严格 `noHalt`（`n` = 步数）。 -/
def NH (M : TM Q (Option Bool)) (c : Cfg Q (Option Bool)) (n : ℕ) : Prop :=
  ∀ k < n, ¬ M.halted (M.run k c)

/-- 停机了就一直停 ⇒ 终点不停机则沿途都不停机。 -/
theorem NH.of_eq_not_halted {M : TM Q (Option Bool)} {c c' : Cfg Q (Option Bool)} {n : ℕ}
    (h : M.run n c = c') (hc' : ¬ M.halted c') : NH M c n := by
  intro i hi hh
  have h1 : M.run n c = M.run i c := by
    rw [show n = i + (n - i) from by omega, TM.run_add, TM.run_of_halted M hh]
  rw [h] at h1
  exact hc' (h1 ▸ hh)

/-- 一步之内不停机。 -/
theorem NH.one {M : TM Q (Option Bool)} {c : Cfg Q (Option Bool)} (h : ¬ M.halted c) :
    NH M c 1 := by
  intro i hi
  have h0 : i = 0 := by omega
  subst h0
  have hr : M.run 0 c = c := rfl
  rw [hr]
  exact h

/-- 分段拼接：`NH c a` + `NH (run a c) b` ⇒ `NH c (a+b)`。 -/
theorem NH.add {M : TM Q (Option Bool)} {c : Cfg Q (Option Bool)} {a b : ℕ}
    (h1 : NH M c a) (h2 : NH M (M.run a c) b) : NH M c (a + b) := by
  intro k hk
  rcases Nat.lt_or_ge k a with h | h
  · exact h1 k h
  · have hk' : k - a < b := by omega
    have hstep : M.run k c = M.run (k - a) (M.run a c) := by
      have h1 : M.run (a + (k - a)) c = M.run (k - a) (M.run a c) := TM.run_add (M := M) a (k - a) c
      have h2 : a + (k - a) = k := by omega
      rwa [h2] at h1
    rw [hstep]
    exact h2 (k - a) hk'

/-- 两段拼接（第二段的入口用运行方程给出）。 -/
theorem NH.cat {M : TM Q (Option Bool)} {c1 c2 : Cfg Q (Option Bool)} {a b : ℕ}
    (h1 : NH M c1 a) (e : M.run a c1 = c2) (h2 : NH M c2 b) : NH M c1 (a + b) :=
  NH.add h1 (e ▸ h2)

/-- 多走一拍（那一拍本身不停机）。 -/
theorem NH.succ {M : TM Q (Option Bool)} {c : Cfg Q (Option Bool)} {n : ℕ}
    (h : NH M c n) (h' : ¬ M.halted (M.run n c)) : NH M c (n + 1) := by
  intro k hk
  rcases Nat.lt_or_ge k n with hlt | hge
  · exact h k hlt
  · have hk' : k = n := by omega
    subst hk'
    exact h'

/-- `Sum.inr x` 状态（`x ≠ rej`）永不是本机停机态。 -/
theorem zone_not_halted_inr (t : ℕ) (q : Q) (x : WS) (hx : x ≠ .rej)
    (P R : List (Option Bool)) (h : Option Bool) :
    ¬ (zoneTM t q).halted ⟨Sum.inr x, P, h, R⟩ := by
  intro hc
  rcases hc with hc | hc
  · exact absurd hc (by simp [zoneTM])
  · exact absurd (Sum.inr.inj hc) hx

/-! ## 2. 倒数一步：回程与一轮的**精确前影** -/

/-- **回程差一步**：`k+1` 步后落在 `b (j+1)`、头在 `-1` 那格空白上（下一步才是进家）。 -/
theorem bwd_run_pre (t : ℕ) (q : Q) (j k : ℕ) (a : Bool) (P₀ : List (Option Bool))
    (hP₀ : P₀ = [] ∨ P₀ = [none]) (r : List (Option Bool)) :
    (zoneTM t q).run (k + 1)
        ⟨Sum.inr (.b (j + 1)), List.replicate k (some true) ++ P₀, some a, r⟩
      = ⟨Sum.inr (.b (j + 1)), [], none, List.replicate (k + 1) (some false) ++ r⟩ := by
  induction k generalizing r a with
  | zero =>
    rcases hP₀ with h | h
    · subst h
      rw [show (0 + 1 : ℕ) = 1 from rfl, run_one, List.replicate_zero, List.nil_append,
        b_step_empty]
      rfl
    · subst h
      rw [show (0 + 1 : ℕ) = 1 from rfl, run_one, List.replicate_zero, List.nil_append,
        b_step_none]
      rfl
  | succ k ih =>
    rw [show (k + 1 + 1 : ℕ) = 1 + (k + 1) from by omega, TM.run_add, run_one,
      List.replicate_succ, List.cons_append, b_step_cons]
    rw [ih (r := some false :: r) (a := true)]
    rw [rep_cons_swap, show 1 + (k + 1) = k + 1 + 1 from by omega]
    simp only [List.replicate_succ, List.cons_append]

/-- **一轮差一步**：`2|cs|+5` 步后停在 `b (j+1)`（头在 `-1` 空白），再一拍才进家。 -/
theorem round_run_pre (t j : ℕ) (q : Q) (b : Bool) (cs : List Bool)
    (P₀ : List (Option Bool)) (hP₀ : P₀ = [] ∨ P₀ = [none]) :
    (zoneTM t q).run (2 * cs.length + 5)
        ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩
      = ⟨Sum.inr (.b (j + 1)), [], none,
          List.replicate (cs.length + 2) (some false) ++ [some false]⟩ := by
  rw [show 2 * cs.length + 5 = (cs.length + 1) + (1 + (1 + (cs.length + 2))) from by omega,
    TM.run_add, TM.run_add, TM.run_add]
  rw [fwd_run]
  simp only [run_one, m_blank_step, w_step]
  rw [bwd_run_pre (t := t) (q := q) (j := j) (k := cs.length + 1) (a := false) (P₀ := P₀) hP₀
        (r := [some false])]

/-- **一轮严格不停机**（`2|cs|+6` 步，终点按受不算在内）。 -/
theorem round_nh (t j : ℕ) (q : Q) (b : Bool) (cs : List Bool)
    (P₀ : List (Option Bool)) (hP₀ : P₀ = [] ∨ P₀ = [none]) :
    NH (zoneTM t q) ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩
      (2 * cs.length + 6) := by
  -- 先算 `2|cs|+5` 步（段段不停机），再补最后一拍
  have h5 : NH (zoneTM t q)
      ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩ (2 * cs.length + 5) := by
    -- 四段：标记相位、填空白、补二格、回程（差一步）
    have eA : (zoneTM t q).run (cs.length + 1)
          ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩
        = ⟨Sum.inr (.m (j + 1)),
            List.replicate (cs.length + 1) (some true) ++ P₀, none, []⟩ :=
      fwd_run t q j P₀ b cs
    have eB : (zoneTM t q).run 1
          ⟨Sum.inr (.m (j + 1)), List.replicate (cs.length + 1) (some true) ++ P₀, none, []⟩
        = ⟨Sum.inr (.w (j + 1)),
            some false :: (List.replicate (cs.length + 1) (some true) ++ P₀), none, []⟩ :=
      m_blank_step t q j (List.replicate (cs.length + 1) (some true) ++ P₀)
    have eC : (zoneTM t q).run 1
          ⟨Sum.inr (.w (j + 1)),
            some false :: (List.replicate (cs.length + 1) (some true) ++ P₀), none, []⟩
        = ⟨Sum.inr (.b (j + 1)), List.replicate (cs.length + 1) (some true) ++ P₀,
            some false, some false :: []⟩ := by
      rw [run_one]
      exact w_step t q j (some false) (List.replicate (cs.length + 1) (some true) ++ P₀)
    have eD : (zoneTM t q).run (cs.length + 1 + 1)
          ⟨Sum.inr (.b (j + 1)), List.replicate (cs.length + 1) (some true) ++ P₀,
            some false, some false :: []⟩
        = ⟨Sum.inr (.b (j + 1)), [], none,
            List.replicate (cs.length + 1 + 1) (some false) ++ (some false :: [])⟩ :=
      bwd_run_pre t q j (cs.length + 1) false P₀ hP₀ [some false]
    have hA : NH (zoneTM t q)
        ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩ (cs.length + 1) :=
      NH.of_eq_not_halted eA (zone_not_halted_inr t q (.m (j + 1)) (by simp) _ _ none)
    have hB : NH (zoneTM t q)
        ⟨Sum.inr (.m (j + 1)), List.replicate (cs.length + 1) (some true) ++ P₀,
          none, []⟩ 1 :=
      NH.one (zone_not_halted_inr t q (.m (j + 1)) (by simp) _ _ none)
    have hC : NH (zoneTM t q)
        ⟨Sum.inr (.w (j + 1)),
          some false :: (List.replicate (cs.length + 1) (some true) ++ P₀), none, []⟩ 1 :=
      NH.one (zone_not_halted_inr t q (.w (j + 1)) (by simp) _ _ none)
    have hD : NH (zoneTM t q)
        ⟨Sum.inr (.b (j + 1)), List.replicate (cs.length + 1) (some true) ++ P₀,
          some false, some false :: []⟩ (cs.length + 1 + 1) :=
      NH.of_eq_not_halted eD (zone_not_halted_inr t q (.b (j + 1)) (by simp) _ _ none)
    -- 累计运行方程
    have eAB : (zoneTM t q).run (cs.length + 1 + 1)
          ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩
        = ⟨Sum.inr (.w (j + 1)),
            some false :: (List.replicate (cs.length + 1) (some true) ++ P₀), none, []⟩ := by
      rw [TM.run_add, eA, eB]
    have eABC : (zoneTM t q).run (cs.length + 1 + 1 + 1)
          ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩
        = ⟨Sum.inr (.b (j + 1)), List.replicate (cs.length + 1) (some true) ++ P₀,
            some false, some false :: []⟩ := by
      rw [show cs.length + 1 + 1 + 1 = (cs.length + 1 + 1) + 1 from by omega, TM.run_add,
        eAB, eC]
    have hAB : NH (zoneTM t q)
        ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩
        (cs.length + 1 + 1) := NH.cat hA eA hB
    have hABC : NH (zoneTM t q)
        ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩
        (cs.length + 1 + 1 + 1) := NH.cat hAB eAB hC
    have hABCD : NH (zoneTM t q)
        ⟨Sum.inr (.g (j + 1)), P₀, some b, PvsNP.Count.pack cs⟩
        (cs.length + 1 + 1 + 1 + (cs.length + 1 + 1)) := NH.cat hABC eABC hD
    rwa [show cs.length + 1 + 1 + 1 + (cs.length + 1 + 1) = 2 * cs.length + 5 from by omega]
      at hABCD
  exact NH.succ h5 (by
    rw [round_run_pre t j q b cs P₀ hP₀]
    exact zone_not_halted_inr t q (.b (j + 1)) (by simp) _ _ none)

/-! ## 3. `j` 轮、整机的严格 `noHalt` -/

/-- **`j` 轮严格不停机**（`j ≥ 1`，步数同 `all_run`）。 -/
theorem all_nh (t : ℕ) (j : ℕ) (hj : 1 ≤ j) (q : Q) (b : Bool) (cs : List Bool)
    (P₀ : List (Option Bool)) (hP₀ : P₀ = [] ∨ P₀ = [none]) :
    NH (zoneTM t q) ⟨Sum.inr (.g j), P₀, some b, PvsNP.Count.pack cs⟩
      (2 * j * (cs.length + 1) + 2 * j * j + 2 * j) := by
  cases j with
  | zero => omega
  | succ k =>
    induction k generalizing b cs P₀ with
    | zero =>
      have hc : 2 * (0 + 1) * (cs.length + 1) + 2 * (0 + 1) * (0 + 1) + 2 * (0 + 1)
          = 2 * cs.length + 6 := by omega
      rw [hc]
      exact round_nh t 0 q b cs P₀ hP₀
    | succ m ih =>
      have harith : 2 * (m + 2) * (cs.length + 1) + 2 * (m + 2) * (m + 2) + 2 * (m + 2)
          = (2 * cs.length + 6) + (2 * (m + 1) * (cs.length + 2 + 1)
              + 2 * (m + 1) * (m + 1) + 2 * (m + 1)) := by nlinarith
      rw [harith]
      refine NH.add (round_nh t (m + 1) q b cs P₀ hP₀) ?_
      rw [round_run t (m + 1) q b cs P₀ hP₀]
      rw [show nx q (m + 1) = Sum.inr (.g (m + 1)) from rfl]
      rw [show List.replicate (cs.length + 3) false
            = false :: List.replicate (cs.length + 2) false from by
          rw [show cs.length + 3 = (cs.length + 2) + 1 from by omega,
            List.replicate_succ]]
      rw [EnumLoop.homeAt_cons]
      have hstep := ih (b := false) (cs := List.replicate (cs.length + 2) false)
        (P₀ := [none]) (Or.inr rfl) (by omega)
      rw [List.length_replicate] at hstep
      exact hstep

/-- **整机严格不停机**：`init (1^n)`（`n ≥ 1`）跑 `2n+2tn+2t²+6t+4` 步，沿途一步不停。 -/
theorem zone_nh (t n : ℕ) (q : Q) (hn : 1 ≤ n) :
    NH (zoneTM t q) ((zoneTM t q).init (List.replicate n true))
      (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4) := by
  cases n with
  | zero => omega
  | succ k =>
    have hinit : (zoneTM t q).init (List.replicate (k + 1) true)
        = ⟨Sum.inr (.g (t + 1)), [], some true, PvsNP.Count.pack (List.replicate k true)⟩ := by
      simp [TM.init, zoneTM, PvsNP.Count.pack, List.replicate_succ]
    rw [hinit]
    have h := all_nh t (t + 1) (by omega) q true (List.replicate k true) [] (Or.inl rfl)
    rw [List.length_replicate] at h
    have hc : 2 * (k + 1) + 2 * t * (k + 1) + 2 * t * t + 6 * t + 4
        = 2 * (t + 1) * (k + 1) + 2 * (t + 1) * (t + 1) + 2 * (t + 1) := by nlinarith
    rw [hc]
    exact h

/-! ## 4. 接口契约：正确落点 + 多项式代价（路 B） -/

/-- **契约（方程）**：目标宽度 `m` 与轮数 `t` 由 `m = n + 2(t+1)` 绑定，则候选区生产机
在 `2n+2tn+2t²+6t+4` 步内把 `1^n` 变成恰好 `0^m` 并落在 `homeAt (Sum.inl q)`。 -/
theorem zone_contract (t n m : ℕ) (q : Q) (hn : 1 ≤ n) (hm : m = n + 2 * (t + 1)) :
    (zoneTM t q).run (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)
        ((zoneTM t q).init (List.replicate n true))
      = EnumLoop.homeAt (Sum.inl q) (List.replicate m false) := by
  rw [hm]
  exact zone_run t n q hn

/-- **契约（代价）**：契约里那条步数对 `(n+t)` 是多项式 —— `≤ 8(n+t+1)²`。
配上 `zone_contract` 就是「候选区生产者：落点对 + `O((n+t)²)`」。 -/
theorem zone_steps_le (t n : ℕ) :
    2 * n + 2 * t * n + 2 * t * t + 6 * t + 4 ≤ 8 * (n + t + 1) * (n + t + 1) := by
  nlinarith

/-- 契约的「轮数可由目标宽度反解」这一半：`m ≥ n+2` 且 `m - n` 为偶数时 `t := (m-n)/2 - 1`
满足 `m = n + 2(t+1)`。这是契约**唯一**的外部义务（也是路 A 要交的东西）。 -/
theorem zone_contract_rounds (n m : ℕ) (hm : n + 2 ≤ m) (he : 2 ∣ (m - n)) :
    m = n + 2 * ((m - n) / 2 - 1 + 1) := by
  obtain ⟨c, hc⟩ := he
  have h1 : m - n = 2 * c := hc
  have h2 : 2 * c / 2 = c := Nat.mul_div_cancel_left c (by norm_num)
  rw [h1, h2]
  omega

/-! ## 5. `n = 0` 边角：空输入在 `1` 步内 `reject`（实测行为，钉成定理） -/

/-- `init []`：头在空白上、状态 `g (t+1)`。 -/
theorem init_nil (t : ℕ) (q : Q) :
    (zoneTM t q).init [] = ⟨Sum.inr (.g (t + 1)), [], none, []⟩ := rfl

/-- `n = 0`：`g` 态碰空白落默认分支 `(rej, _, stay)` —— `1` 步 `reject`，不产区。 -/
theorem zone_empty_rejects (t : ℕ) (q : Q) :
    (zoneTM t q).run 1 ((zoneTM t q).init []) = ⟨Sum.inr (.rej), [], none, []⟩ := by
  rw [init_nil, show (1 : ℕ) = 1 from rfl, run_one]
  simp [TM.step, TM.halted, zoneTM, zδ, TM.move]

/-- 空输入确实是**立即停机且不受**：`run 1` 已 halt，且状态是 `reject`。 -/
theorem zone_empty_halts_reject (t : ℕ) (q : Q) :
    (zoneTM t q).halted ((zoneTM t q).run 1 ((zoneTM t q).init []))
      ∧ ((zoneTM t q).run 1 ((zoneTM t q).init [])).state = (zoneTM t q).reject := by
  rw [zone_empty_rejects]
  exact ⟨Or.inr rfl, rfl⟩

end ZoneCtl
end PvsNP

#print axioms PvsNP.ZoneCtl.round_run_pre
#print axioms PvsNP.ZoneCtl.round_nh
#print axioms PvsNP.ZoneCtl.all_nh
#print axioms PvsNP.ZoneCtl.zone_nh
#print axioms PvsNP.ZoneCtl.zone_contract
#print axioms PvsNP.ZoneCtl.zone_contract_rounds
#print axioms PvsNP.ZoneCtl.zone_empty_rejects
