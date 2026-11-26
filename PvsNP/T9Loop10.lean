import PvsNP.T9Loop9

/-!
# T9 · 第十批：搬段**逆**（收口批）

## 要接的最后一刀

第九批的整轮出口（`loopOut`，`roundOutC` 的带子）：

```
roundMid W m │ 镜像格(k) │ s │ encU k │ B │ R6        （B = seamB W A a k）
```

`oneStepIn` 入口要的是：

```
状态格尾 │ s │ 镜像格(m) │ 格块(A ++ [(a,true),(v,false)]) │ s │ encU k │ R6
```

差别一：格块 `B` 跑到了源段**右边**，要搬回「镜像格与源段之间」。
本文件用现成的 `segSwap`（区 `n = |B| + k + 3` 格）**左旋 `k+3` 次**——正好把
`srcSeg k`（长 `k+3`）转到 `B` 后面：`srcSeg k ++ B ↦ B ++ srcSeg k`。

差别二（**格块末格**）：机器检查见 §3，`#eval` 见 §5。

判据：零 sorry、零 `admit`、零新公理。
-/

namespace PvsNP
namespace T9I

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.T9G (QSW NoY segSwap segSwap_core segSwap_blank segSwap_accept segSwap_reject
  seamB seamN seamSteps seamB_length noY_append noY_encCellsW noY_srcSeg)
open PvsNP.T9H (QSegC QLoop loopTM loopIn loopOut loopSteps loop_run loopTM_blank
  loopOut_right_form loopOut_srcSeg oneStepIn_right_form encU_len)
open PvsNP.T9 (srcSeg srcSeg_length)
open PvsNP.T9C (roundMid)
open PvsNP.StepB (oneStepIn)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-! ## 1. 搬段逆：区左旋 `k+3` 次 -/

/-- **搬段逆机**：区 `seamN W A a k = |B| + k + 3` 格，左旋 `k+3` 次。 -/
def backTM (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : TM QSegC ΓL :=
  segSwap W (seamN W A a k) (k + 3)

/-- 搬段逆的步数：`4W + 6 + (k+3)·(2n-1)`。 -/
def backSteps (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ :=
  4 * W + 6 + (k + 3) * (2 * seamN W A a k - 1)

theorem backTM_blank (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : (backTM W A a k).blank = z := rfl

theorem backTM_accept (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) :
    (backTM W A a k).accept = Sum.inr (Sum.inr (1 : Fin 2)) := rfl

theorem backTM_reject (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) :
    (backTM W A a k).reject = Sum.inr (Sum.inr (0 : Fin 2)) := rfl

/-- 搬段逆的入口 = 整轮出口（`loopOut`）抬进 `segSwap` 的状态类型。 -/
def backIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QSegC ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), (loopOut W q m k a v A L R6).left,
    (loopOut W q m k a v A L R6).head, (loopOut W q m k a v A L R6).right⟩

/-- 搬段逆的出口：格块 `B` 回到「镜像格与源段之间」。 -/
def backOut (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QSegC ΓL :=
  ⟨Sum.inr (Sum.inr (1 : Fin 2)), (loopOut W q m k a v A L R6).left, o,
    (roundMid W m ++ encCellW W k) ++ ((seamB W A a k ++ srcSeg k) ++ R6)⟩

/-! ## 2. 搬段逆真的跑得动（run + 全程不停机） -/

theorem loopOut_left_oh (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (loopOut W q m k a v A L R6).left = s :: L
      ∧ (loopOut W q m k a v A L R6).head = o := ⟨rfl, rfl⟩

/-- **搬段逆跑完**：从整轮出口（`loopOut`）跑 `backSteps` 步，格块回到源段左边。 -/
theorem back_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    (backTM W A a k).run (backSteps W A a k) (backIn W q m k a v A L R6)
      = backOut W q m k a v A L R6
    ∧ ∀ i < backSteps W A a k,
        ((backTM W A a k).run i (backIn W q m k a v A L R6)).state
          ≠ (backTM W A a k).accept
        ∧ ((backTM W A a k).run i (backIn W q m k a v A L R6)).state
          ≠ (backTM W A a k).reject := by
  have hA' : ∀ p ∈ A, p.1 + 2 ≤ W := fun p hp => (hA p hp).2
  have ha : a + 2 ≤ W := by omega
  have hk2 : k + 2 ≤ W := by omega
  have hmW : m + 2 ≤ W := by omega
  have hW : 1 ≤ W := by omega
  have hBl : (seamB W A a k).length = W * (A.length + 2) :=
    seamB_length W A a k hA' ha hk2
  have hnl : seamN W A a k = W * (A.length + 2) + k + 3 := by
    rw [seamN, hBl]
  have hge : 4 ≤ seamN W A a k := by
    have h2 : 2 * W ≤ W * (A.length + 2) := by
      calc 2 * W = W * 2 := Nat.mul_comm 2 W
        _ ≤ W * (A.length + 2) := Nat.mul_le_mul_left W (by omega)
    rw [hnl]; omega
  have hpre : (roundMid W m ++ encCellW W k).length = 2 * W := by
    rw [List.length_append, T9F.roundMid_length W m hmW, encCellW_length W k hk2]
    omega
  have hzl : (Lookup.encU k ++ seamB W A a k).length + 1 = seamN W A a k := by
    rw [List.length_append, encU_len, hnl]; omega
  have hzy : NoY (srcSeg k ++ seamB W A a k) :=
    noY_append (noY_srcSeg k) (noY_encCellsW W _)
  obtain ⟨hcore, hsafe⟩ := segSwap_core W (seamN W A a k) (k + 3) hge (by omega)
    s L o (roundMid W m ++ encCellW W k) hpre
    s (Lookup.encU k ++ seamB W A a k) hzl hzy R6
  have hentry : backIn W q m k a v A L R6
      = ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s :: L, o,
          (roundMid W m ++ encCellW W k) ++ (s :: ((Lookup.encU k
            ++ seamB W A a k) ++ R6))⟩ := by
    rw [backIn, loopOut_srcSeg, T9.srcSeg]
    simp only [List.append_assoc, List.cons_append]
    rfl
  have hrot : (s :: (Lookup.encU k ++ seamB W A a k)).rotate (k + 3)
      = seamB W A a k ++ srcSeg k := by
    have h1 : s :: (Lookup.encU k ++ seamB W A a k) = srcSeg k ++ seamB W A a k := rfl
    rw [h1, ← srcSeg_length k]
    exact List.rotate_append_length_eq _ _
  constructor
  · show (segSwap W (seamN W A a k) (k + 3)).run
        (4 * W + 6 + (k + 3) * (2 * seamN W A a k - 1)) (backIn W q m k a v A L R6)
      = (⟨Sum.inr (Sum.inr (1 : Fin 2)), (loopOut W q m k a v A L R6).left, o,
          (roundMid W m ++ encCellW W k) ++ ((seamB W A a k ++ srcSeg k) ++ R6)⟩
            : Cfg QSegC ΓL)
    rw [hrot] at hcore
    rw [← hentry] at hcore
    exact hcore
  · intro i hi
    have h := hsafe i hi
    rw [← hentry] at h
    exact h

/-- 出口右文（搬完之后）：`pre │ B │ s │ encU k │ R6`。 -/
theorem backOut_right_form (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (backOut W q m k a v A L R6).right
      = (roundMid W m ++ encCellW W k)
        ++ (seamB W A a k ++ (s :: (Lookup.encU k ++ R6))) := by
  unfold backOut PvsNP.T9.srcSeg
  simp only [List.append_assoc, List.cons_append]

/-! ## 3. 搬完还差什么：两条 `#eval` 已经看见的硬账（全参数全称） -/

/-! ### 3.1 格块不通：末格旗标 `(k,true)` vs `(v',false)` -/

/-- 这段带上没有 `s`（分隔符只许出现在段边界）。 -/
def NoS (l : List ΓL) : Prop := ∀ c ∈ l, c ≠ s

theorem noS_append {l₁ l₂ : List ΓL} (h₁ : NoS l₁) (h₂ : NoS l₂) : NoS (l₁ ++ l₂) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h₁ c h
  · exact h₂ c h

theorem noS_encCellW (W v : ℕ) : NoS (encCellW W v) := by
  intro c hc
  unfold encCellW at hc
  rcases List.mem_append.mp hc with h | h
  · rw [List.eq_of_mem_replicate h]; decide
  · rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.eq_of_mem_replicate h]; decide

theorem noS_encHeadW (W v : ℕ) : NoS (encHeadW W v) := by
  intro c hc
  unfold encHeadW at hc
  rcases List.mem_append.mp hc with h | h
  · rw [List.eq_of_mem_replicate h]; decide
  · rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.eq_of_mem_replicate h]; decide

theorem noS_encCellsW (W : ℕ) : ∀ vs : List (ℕ × Bool), NoS (encCellsW W vs)
  | [] => by intro c hc; rw [encCellsW] at hc; simp at hc
  | (v, b) :: t => by
    have hcell : NoS (if b then encHeadW W v else encCellW W v) := by
      cases b
      · exact noS_encCellW W v
      · exact noS_encHeadW W v
    exact noS_append hcell (noS_encCellsW W t)

/-- **`s`-自由前缀消去**：`l`、`l'` 里都没 `s`，则 `l ++ s·u = l' ++ s·u'` ⇒ `l = l'`。 -/
theorem noS_append_s_inj : ∀ (l : List ΓL), NoS l → ∀ (l' : List ΓL), NoS l' →
    ∀ (u u' : List ΓL), l ++ (s :: u) = l' ++ (s :: u') → l = l'
  | [], _, l', _, u, u', heq => by
    rcases l' with _ | ⟨c', t'⟩
    · rfl
    · simp only [List.nil_append, List.cons_append] at heq
      have hhead : s = c' := by
        have := congrArg List.head? heq
        simpa using this
      exact absurd hhead.symm (by
        have h2 := ‹NoS (c' :: t')›
        exact h2 c' (by simp))
  | c :: t, h1, l', h2, u, u', heq => by
    simp only [List.cons_append] at heq
    have hc : c ≠ s := h1 c (by simp)
    rcases l' with _ | ⟨c', t'⟩
    · have hhead : c = s := by
        have := congrArg List.head? heq
        simpa using this
      exact absurd hhead hc
    · have hcc : c = c' := by
        have := congrArg List.head? heq
        simpa using this
      have ht : t ++ (s :: u) = t' ++ (s :: u') := by
        have := congrArg List.tail heq
        simpa using this
      have htt : t = t' := noS_append_s_inj t (fun x hx => h1 x (by simp [hx])) t'
        (fun x hx => h2 x (by simp [hx])) u u' ht
      rw [hcc, htt]

/-- 剥掉公共（等长）前缀。 -/
theorem eq_of_append_eq_append {α : Type} {P P' Z Z' : List α}
    (h : P ++ Z = P' ++ Z') (hlen : P.length = P'.length) : Z = Z' := by
  have key := congrArg (List.drop P.length) h
  have h1 : (P ++ Z).drop P.length = Z := by
    rw [List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append]
  have h2 : (P' ++ Z').drop P.length = Z' := by
    rw [List.drop_append, hlen, List.drop_length, Nat.sub_self, List.drop_zero,
      List.nil_append]
  rwa [h1, h2] at key

/-- 定宽格子串**单射**（带界）。 -/
theorem encCellsW_inj (W : ℕ) (vs vs' : List (ℕ × Bool))
    (hW : 1 ≤ W) (hvs : ∀ p ∈ vs, p.1 + 2 ≤ W) (hvs' : ∀ p ∈ vs', p.1 + 2 ≤ W)
    (heq : encCellsW W vs = encCellsW W vs') : vs = vs' := by
  have hlen : vs.length = vs'.length := by
    have h1 := congrArg List.length heq
    rw [encCellsW_length W vs hvs, encCellsW_length W vs' hvs'] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have key := congrArg (fun l => decCellsAuxW vs.length l) (congrArg (· ++ ([] : List ΓL)) heq)
  rw [decCellsAuxW_encCellsW W vs [] hvs] at key
  rw [hlen, decCellsAuxW_encCellsW W vs' [] hvs'] at key
  simpa [skipW] using key

/-- **镜像格的值可以读回来**：`encCellW W k = encCellW W m ⇒ k = m`（出口装的是源值 `k`，
入口装的是状态 `m`，两者只有 `k = m` 时才一样）。 -/
theorem encCellW_val_inj (W k m : ℕ) (hk : k + 2 ≤ W) (hm : m + 2 ≤ W)
    (h : encCellW W k = encCellW W m) : k = m := by
  have hh := congrArg (fun l => PvsNP.Lookup.CfgCodec.decCell (l ++ ([] : List ΓL))) h
  rw [PvsNP.Lookup.CfgCodec.decCellW_encCellW W k hk,
    PvsNP.Lookup.CfgCodec.decCellW_encCellW W m hm] at hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  exact hh.1

/-- **格块末格永不相容**：出口格块收在「头格 `(k,true)`」，入口格块收在「普通格 `(v',false)`」。 -/
theorem block_tail_ne (A A' : List (ℕ × Bool)) (a k a' v' : ℕ) :
    A ++ [(a, false), (k, true)] ≠ A' ++ [(a', true), (v', false)] := by
  intro h
  have hh := congrArg List.getLast? h
  simp [List.getLast?_append, List.getLast?_cons] at hh

/-- **搬完之后仍≠任何 `oneStepIn`**（全参数全称）：格块末格旗标 `true` vs `false`，无解。 -/
theorem backOut_right_ne_oneStepIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hm : m + 2 ≤ W) (hk : k + 2 ≤ W) (ha : a + 2 ≤ W)
    (hA : ∀ p ∈ A, p.1 + 2 ≤ W) :
    ∀ (q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL),
      q' + 2 ≤ W → m' + 2 ≤ W → 1 ≤ W → (∀ p ∈ A', p.1 + 2 ≤ W) →
        a' + 2 ≤ W → v' + 2 ≤ W →
      (backOut W q m k a v A L R6).right ≠ (oneStepIn W q' m' k' a' v' A' L' R6').right := by
  intro q' m' k' a' v' A' L' R6' hq' hm' hW hA' ha' hv' heq
  have hpreX : (roundMid W m ++ encCellW W k).length = 2 * W := by
    rw [List.length_append, T9F.roundMid_length W m hm, encCellW_length W k hk]
    omega
  have hpreY : ((encCellW W q').tail ++ s :: encCellW W m').length = 2 * W := by
    rw [List.length_append, List.length_cons, List.length_tail,
      encCellW_length W q' hq', encCellW_length W m' hm']
    omega
  have heq' : (roundMid W m ++ encCellW W k)
        ++ (seamB W A a k ++ (s :: (Lookup.encU k ++ R6)))
      = ((encCellW W q').tail ++ s :: encCellW W m')
        ++ (encCellsW W (A' ++ [(a', true), (v', false)])
          ++ (s :: (Lookup.encU k' ++ R6'))) := by
    rw [backOut_right_form] at heq
    rw [oneStepIn_right_form] at heq
    exact heq
  have hstrip : seamB W A a k ++ (s :: (Lookup.encU k ++ R6))
      = encCellsW W (A' ++ [(a', true), (v', false)]) ++ (s :: (Lookup.encU k' ++ R6')) :=
    eq_of_append_eq_append heq' (by rw [hpreX, hpreY])
  have hB : seamB W A a k = encCellsW W (A' ++ [(a', true), (v', false)]) :=
    noS_append_s_inj (seamB W A a k) (noS_encCellsW W _) _ (noS_encCellsW W _) _ _ hstrip
  have hcells : A ++ [(a, false), (k, true)] = A' ++ [(a', true), (v', false)] := by
    refine encCellsW_inj W _ _ hW ?_ ?_ (by simpa [seamB] using hB)
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hA p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ha
        · rw [List.mem_singleton] at hp
          subst hp
          exact hk
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hA' p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ha'
        · rw [List.mem_singleton] at hp
          subst hp
          exact hv'
  exact block_tail_ne A A' a k a' v' hcells

/-! ## 4. 整轮 + 搬段逆：一条机器跑到「格块回位」的出口 -/

/-- 整轮 `loopTM` ▸ 搬段逆 `backTM`。 -/
def loopBackTM (W n m : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : TM (QLoop ⊕ QSegC) ΓL :=
  (loopTM W n m).seq (backTM W A a k)

/-- 步数：`loopSteps + 1 + backSteps`（一次 `seq` 交接）。 -/
def loopBackSteps (W q m k a v : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  loopSteps W q m k a v A + 1 + backSteps W A a k

def loopBackIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (QLoop ⊕ QSegC) ΓL :=
  ⟨Sum.inl (loopIn W q m k a v A L R6).state, (loopIn W q m k a v A L R6).left,
    (loopIn W q m k a v A L R6).head, (loopIn W q m k a v A L R6).right⟩

def loopBackOut (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (QLoop ⊕ QSegC) ΓL :=
  ⟨Sum.inr (backOut W q m k a v A L R6).state, (backOut W q m k a v A L R6).left,
    (backOut W q m k a v A L R6).head, (backOut W q m k a v A L R6).right⟩

/-- **整轮 + 搬段逆跑完**：从 `oneStepIn` 一路到「格块回到源段左边」，全程不停机。 -/
theorem loopBack_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    (loopBackTM W (seamN W A a k) (seamB W A a k).length A a k).run
        (loopBackSteps W q m k a v A) (loopBackIn W q m k a v A L R6)
      = loopBackOut W q m k a v A L R6
    ∧ ∀ i < loopBackSteps W q m k a v A,
        ((loopBackTM W (seamN W A a k) (seamB W A a k).length A a k).run i
          (loopBackIn W q m k a v A L R6)).state
          ≠ (loopBackTM W (seamN W A a k) (seamB W A a k).length A a k).accept
        ∧ ((loopBackTM W (seamN W A a k) (seamB W A a k).length A a k).run i
          (loopBackIn W q m k a v A L R6)).state
          ≠ (loopBackTM W (seamN W A a k) (seamB W A a k).length A a k).reject := by
  obtain ⟨hL, hLs⟩ := loop_run W q m k a v A L R6 hq haW hv hk hm hA
  obtain ⟨hB, hBs⟩ := back_run W q m k a v A L R6 hq haW hv hk hm hA
  have hbl : (loopTM W (seamN W A a k) (seamB W A a k).length).blank
      = (backTM W A a k).blank := by rw [loopTM_blank, backTM_blank]
  have hbstart : (⟨(backTM W A a k).start, (loopOut W q m k a v A L R6).left,
      (loopOut W q m k a v A L R6).head, (loopOut W q m k a v A L R6).right⟩
        : Cfg QSegC ΓL) = backIn W q m k a v A L R6 := rfl
  obtain ⟨hfin, hsaf⟩ := seq_round
    (loopTM W (seamN W A a k) (seamB W A a k).length) (backTM W A a k) hbl
    (loopIn W q m k a v A L R6) (loopSteps W q m k a v A)
    (loopOut W q m k a v A L R6) hL hLs (by rfl)
    (backSteps W A a k) (backOut W q m k a v A L R6)
    (by rw [hbstart]; exact hB) (by rw [hbstart]; exact hBs)
  refine ⟨?_, ?_⟩
  · simpa [loopBackTM, loopBackIn, loopBackOut, loopBackSteps] using hfin
  · intro i hi
    exact hsaf i (by simpa [loopBackSteps] using hi)

/-! ## 5. `#eval`：步数、格块解码、与 `oneStepIn` 逐字比对（先量再写定理） -/

section Eval

-- 搬段逆步数（两组）：`4W + 6 + (k+3)·(2n-1)`
#eval (backSteps 5 [] 3 1, seamN 5 [] 3 1, (seamB 5 [] 3 1).length)
#eval (backSteps 6 [(1, false)] 4 1, seamN 6 [(1, false)] 4 1,
  (seamB 6 [(1, false)] 4 1).length)

-- 出口格块 `B = seamB` 解出来的格子（几格？末格？）
#eval decCellsAuxW 2 (seamB 5 [] 3 1)
#eval decCellsAuxW 3 (seamB 6 [(1, false)] 4 1)
-- 入口格块 `encCellsW W (A ++ [(a,true),(v,false)])` 解出来的格子
#eval decCellsAuxW 2 (encCellsW 5 ([] ++ [(3, true), (2, false)]))
#eval decCellsAuxW 3 (encCellsW 6 ([(1, false)] ++ [(4, true), (2, false)]))
-- 两块的长度（格数 × W）
#eval ((seamB 5 [] 3 1).length, (encCellsW 5 ([] ++ [(3, true), (2, false)])).length)

-- 真跑一次搬段逆，看出口带子
#eval ((backTM 5 [] 3 1).run (backSteps 5 [] 3 1) (backIn 5 1 2 1 3 2 [] [] [])).right
-- 与 `oneStepIn`（自然参数 q'=2, m'=2, k'=1, a'=3, v'=2）逐字比
#eval (((backTM 5 [] 3 1).run (backSteps 5 [] 3 1) (backIn 5 1 2 1 3 2 [] [] [])).right
  == (PvsNP.StepB.oneStepIn 5 2 2 1 3 2 [] [] []).right)
-- 第一个不同的位（在前 2W 里：镜像格 k vs 状态 m）
#eval (((backTM 5 [] 3 1).run (backSteps 5 [] 3 1) (backIn 5 1 2 1 3 2 [] [] [])).right.zip
  (PvsNP.StepB.oneStepIn 5 2 2 1 3 2 [] [] []).right).findIdx? (fun p => p.1 != p.2)

-- 整轮 + 搬段逆：总步数 = loopSteps + 1 + backSteps
#eval (loopBackSteps 5 1 2 1 3 2 [], loopBackSteps 6 3 1 1 4 2 [(1, false)])
#eval (((loopBackTM 5 (seamN 5 [] 3 1) (seamB 5 [] 3 1).length [] 3 1).run
    (loopBackSteps 5 1 2 1 3 2 []) (loopBackIn 5 1 2 1 3 2 [] [] [])).right
  == (backOut 5 1 2 1 3 2 [] [] []).right)
-- 真跑完整条机器，出口仍不是 `oneStepIn`
#eval (((loopBackTM 5 (seamN 5 [] 3 1) (seamB 5 [] 3 1).length [] 3 1).run
    (loopBackSteps 5 1 2 1 3 2 []) (loopBackIn 5 1 2 1 3 2 [] [] [])).right
  == (PvsNP.StepB.oneStepIn 5 2 2 1 3 2 [] [] []).right)

end Eval

end T9I
end PvsNP
