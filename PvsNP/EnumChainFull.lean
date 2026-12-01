import PvsNP.EnumInit

/-!
# D1 第一段：外层候选枚举 —— 前端机接口 + 整链判定（`EnumChainFull.lean`）

## 这一段补什么

`EnumStrip`/`EnumChain`/`EnumInit` 已经把**同一台机**的内部串好了：

```
chainTM B T  =  stripTM T ▸ (padBlankTM ▸ loopTM B)
```

入口从 `TM.init (encInput m tab (0^m))` 算得出来（`EnumChain.chainTM_init_eq`），
判定双向（`EnumInit.stripClose_decides`），步数 `(m+1)+(Σl+|l|)+1+N`，
空间账 `≤ 2·(|x|+1)^1`（`EnumChainTM.chainTM_space_le*`）。

**还差的唯一接口**是外层第一个零件：把**真实实例 `x`** 变成
`encInput (q.eval |x|) tab (0^{q.eval |x|})` 的打印机（`LenPrinter.lenPrinter` 是
`OTM (Fin 4) Γ₃` 的零件，不是 `TM … (Option Bool)` 整机；见 `scratch/diff_D.md`）。
那台机器本体不在本文件（它需要「一元物化 + 多项式取值落带」，见交接卡）。

本文件做它**前后**的胶水，让缺口变成一个精确的单点：

1. `Triple` / `PaddedTape` / `move_padded` / `step_padded` / `run_padded`：
   **只差远端空白**的带子在 `move`/`step`/`run` 三级下不变（`EnumStrip.Padded`
   要求两边状态类型相同，接不了「前端机 → 链」这种跨类型比较；这里只管三元组）。
2. `ChainFront`：**缺的那台机的接口**（机器 + 步数 + 出口带形 + 交接前不停机 + 负责的输入范围）。
3. **`chainFront_accept_iff`**：接口满足 ⇒ `(前端 ▸ 整链)` 从 `TM.init x` 起的
   **判定双向**（接受 ⟺ 存在长度 `mOf x` 的被拒候选）。
4. `chainFront_nonvacuous`：拿「零步直通」机实例化，接口非空。
5. `decide` 实例：`closeTM Bpar` 在 `m = 1` 上 19 步接受（真跑）。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EnumChainFull

open PvsNP.EnumLoop
open PvsNP.Count

set_option autoImplicit false

/-! ## 0. 带子三元组与「只差远端空白」 -/

/-- 带子的三元组（左文、读头符号、右文）。 -/
structure Triple where
  left : List (Option Bool)
  head : Option Bool
  right : List (Option Bool)

/-- 格局的三元组投影。 -/
def tap {Q : Type} (c : Cfg Q (Option Bool)) : Triple :=
  ⟨c.left, c.head, c.right⟩

/-- 三元组 + 状态 → 格局。 -/
def ofTap {Q : Type} (s : Q) (t : Triple) : Cfg Q (Option Bool) :=
  ⟨s, t.left, t.head, t.right⟩

@[simp] theorem ofTap_tap {Q : Type} (c : Cfg Q (Option Bool)) :
    ofTap c.state (tap c) = c := rfl

@[simp] theorem tap_ofTap {Q : Type} (s : Q) (t : Triple) : tap (ofTap s t) = t := rfl

/-- 「只差远端空白」：读头符号一致，左文/右文各只差接在**远端**的一段 `none`。
不比较状态（所以能拿 `QP` 的机器的带子与链的带子比）。 -/
def PaddedTape (t t' : Triple) : Prop :=
  t'.head = t.head ∧ ∃ p q : ℕ, t'.left = t.left ++ List.replicate p none ∧
    t'.right = t.right ++ List.replicate q none

theorem paddedTape_refl (t : Triple) : PaddedTape t t :=
  ⟨rfl, 0, 0, by simp, by simp⟩

/-! ## 1. `move` 保持「只差远端空白」 -/

/-- **`move` 的空白搬运**：远端各多 `p`、`q` 格空白时，走一步之后仍只差远端空白。
六个方向/边界情形，全是列表长度算术。 -/
theorem move_padded {Q : Type} (M : TM Q (Option Bool)) (hbl : M.blank = none)
    (s : Q) (g : Option Bool) (d : Dir) (l : List (Option Bool)) (_a : Option Bool)
    (r : List (Option Bool)) (p q : ℕ) :
    PaddedTape (tap (M.move s l g r d))
      (tap (M.move s (l ++ List.replicate p none) g (r ++ List.replicate q none) d)) := by
  cases d with
  | stay =>
    simp only [TM.move, tap]
    exact ⟨rfl, p, q, rfl, rfl⟩
  | right =>
    cases r with
    | nil =>
      cases q with
      | zero =>
        simp only [TM.move, tap, List.replicate_zero, List.append_nil, List.nil_append]
        exact ⟨rfl, p, 0, rfl, rfl⟩
      | succ q' =>
        simp only [TM.move, tap, List.replicate_succ, List.nil_append]
        exact ⟨hbl.symm, p, q', rfl, rfl⟩
    | cons b r' =>
      simp only [TM.move, tap, List.cons_append]
      exact ⟨rfl, p, q, rfl, rfl⟩
  | left =>
    cases l with
    | nil =>
      cases p with
      | zero =>
        simp only [TM.move, tap, List.replicate_zero, List.append_nil, List.nil_append]
        exact ⟨rfl, 0, q, rfl, rfl⟩
      | succ p' =>
        simp only [TM.move, tap, List.replicate_succ, List.nil_append]
        exact ⟨hbl.symm, p', q, rfl, rfl⟩
    | cons b l' =>
      simp only [TM.move, tap, List.cons_append]
      exact ⟨rfl, p, q, rfl, rfl⟩

/-! ## 2. `step` / `run` 保持 -/

/-- `move` 不改状态。 -/
theorem move_state {Q : Type} (M : TM Q (Option Bool)) (s : Q) (l : List (Option Bool))
    (a : Option Bool) (r : List (Option Bool)) (d : Dir) : (M.move s l a r d).state = s := by
  cases d with
  | stay => rfl
  | right => cases r with
    | nil => rfl
    | cons _ _ => rfl
  | left => cases l with
    | nil => rfl
    | cons _ _ => rfl

/-- **单步**：两块只差远端空白的带子（同状态 `s`），走一步后仍只差远端空白，且状态相同。 -/
theorem step_padded {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) (s s' : Q) (hss : s' = s) {t t' : Triple}
    (h : PaddedTape t t') :
    PaddedTape (tap (M.step (ofTap s t))) (tap (M.step (ofTap s' t'))) ∧
      (M.step (ofTap s t)).state = (M.step (ofTap s' t')).state := by
  rw [hss]
  obtain ⟨hhead, p, q, hleft, hright⟩ := h
  -- 把右格局的读头换成左格局的读头（`δ` 只看状态 + 读头）
  have ht' : ofTap s t' = ofTap s ⟨t'.left, t.head, t'.right⟩ := by
    cases t with
    | mk tl th tr =>
      cases t' with
      | mk tl' th' tr' =>
        simp only [ofTap, PaddedTape] at hhead ⊢
        rw [hhead]
  rw [ht']
  cases t with
  | mk tl th tr =>
    cases t' with
    | mk tl' th' tr' =>
      simp only [ofTap, PaddedTape, tap] at hhead hleft hright ⊢
      by_cases hh : M.halted (⟨s, tl, th, tr⟩ : Cfg Q (Option Bool))
      · have hh' : M.halted (⟨s, tl', th, tr'⟩ : Cfg Q (Option Bool)) := hh
        rw [TM.step_of_halted M hh, TM.step_of_halted M hh']
        refine ⟨?_, rfl⟩
        show PaddedTape ⟨tl, th, tr⟩ ⟨tl', th, tr'⟩
        exact ⟨rfl, p, q, hleft, hright⟩
      · have hh' : ¬M.halted (⟨s, tl', th, tr'⟩ : Cfg Q (Option Bool)) := hh
        rw [step_of_not_halted M hh, step_of_not_halted M hh']
        rcases hδ : M.δ s th with ⟨s', g', d⟩
        refine ⟨?_, ?_⟩
        · show PaddedTape (tap (M.move s' tl g' tr d)) (tap (M.move s' tl' g' tr' d))
          rw [hleft, hright]
          exact move_padded M hbl s' g' d tl th tr p q
        · show (M.move s' tl g' tr d).state = (M.move s' tl' g' tr' d).state
          rw [move_state, move_state]

/-- **跑 `k` 步**：同上（同一状态出发、读头符号一致 ⇒ 状态沿轨迹一致）。 -/
theorem run_padded {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) (k : ℕ) (s : Q) {t t' : Triple} (h : PaddedTape t t') :
    PaddedTape (tap (M.run k (ofTap s t))) (tap (M.run k (ofTap s t'))) ∧
      (M.run k (ofTap s t)).state = (M.run k (ofTap s t')).state := by
  induction k generalizing s t t' with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    rw [TM.run_succ, TM.run_succ]
    obtain ⟨h1, h2⟩ := ih (s := s) h
    exact step_padded M hbl (M.run k (ofTap s t)).state (M.run k (ofTap s t')).state h2.symm h1

/-! ## 3. 前端机接口（缺的那台机的名字） -/

/-- 整链入口的带子三元组：`(chainTM B |l|).init (encInput (m) tab (0^m))`。
`m` 就是「候选长度」——真正实现里它是 `q.eval |x|`。 -/
def entryTape {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (l : List ℕ)
    (m : ℕ) : Triple :=
  tap ((EnumChain.chainTM B l.length).init
    (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))

/-- **前端机接口**：把 `dom` 范围内的输入 `x` 变成整链入口的带子（只差远端空白）。
字段逐条都可用：`blank`（喂 `TM.seq`）、`p`（步数账）、`export`（出口带形 + 交接前不停机）。 -/
def ChainFront {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]
    (B : TM Qb (Option Bool)) (l : List ℕ) (mOf : List Bool → ℕ)
    (dom : List Bool → Prop) (P : TM QP (Option Bool)) (p : List Bool → ℕ) : Prop :=
  P.blank = none ∧
    ∀ x : List Bool, dom x → ∃ L : List (Option Bool), ∃ a : Option Bool,
      ∃ R : List (Option Bool),
        P.run (p x) (P.init x) = ⟨P.accept, L, a, R⟩ ∧
        PaddedTape (entryTape B l (mOf x)) ⟨L, a, R⟩ ∧
        ∀ j < p x, (P.run j (P.init x)).state ≠ P.accept ∧
          (P.run j (P.init x)).state ≠ P.reject

/-! ## 4. 主定理：接口满足 ⇒ 整链判定（双向） -/

set_option maxHeartbeats 1000000 in
/-- **整链判定（接口版）**：设 `ChainFront` 给出前端机 `P`（`p x` 步把 `x` 送到整链入口），
则复合机 `P ▸ chainTM` 从 `TM.init x` 起**能到接受态** ⟺ 存在长度 `mOf x` 的候选被 `B` 拒绝。

步数：`p x + 1 + N`（`N` 由 `stripClose_decides` 供给）。
正向用 `run_padded` 把「前端交出的带子」搬回理想入口；
反向用 `seq_run_inl` + `seq_step_bridge_cfg` + `seq_run_inr_any` 逐段拆开。 -/
theorem chainFront_accept_iff {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]
    {B : TM Qb (Option Bool)} {l : List ℕ} {mOf : List Bool → ℕ}
    {P : TM QP (Option Bool)} {p : List Bool → ℕ} {dom : List Bool → Prop}
    (hfront : ChainFront B l mOf dom P p)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) {x : List Bool} (hx : dom x) (hm : 1 ≤ mOf x)
    {b : ℕ} (hclean : CleanHaltsPTB B (mOf x) b 1) :
    (∃ T : ℕ, ((P.seq (EnumChain.chainTM B l.length)).run T
        ((P.seq (EnumChain.chainTM B l.length)).init x)).state
        = (P.seq (EnumChain.chainTM B l.length)).accept)
      ↔ (∃ (t : ℕ) (s : List Bool), s.length = mOf x ∧
          B.run t (homeBlanks B.start s 1) = homeBlanks B.reject s 1) := by
  obtain ⟨hPblank, hexp⟩ := hfront
  obtain ⟨L, a, R, hrunP, hpad, hsafeP⟩ := hexp x hx
  set C := EnumChain.chainTM B l.length with hC
  have hCblank : C.blank = none := by rw [hC]; exact EnumChain.chainTM_blank B l.length
  have hbl : P.blank = C.blank := by rw [hPblank, hCblank]
  have hpadt : PaddedTape
      (tap (C.init (encInput (mOf x) (l.flatMap CodeBits.unary) (List.replicate (mOf x) false))))
      ⟨L, a, R⟩ := by
    rw [hC]
    exact hpad
  obtain ⟨a0, as, htab0⟩ :=
    List.exists_cons_of_ne_nil (flatMap_unary_ne_nil l hl)
  -- `P` 在 `p x` 步内不停机
  have hPsafe : ∀ j < p x, (P.run j (P.init x)).state ≠ P.accept ∧
      (P.run j (P.init x)).state ≠ P.reject := hsafeP
  -- 左半段：`i ≤ p x` 时状态是 `Sum.inl`
  have hleft : ∀ i ≤ p x, ((P.seq C).run i ((P.seq C).init x)).state
      = Sum.inl ((P.run i (P.init x)).state) := by
    intro i hi
    rw [TM.seq_run_inl P C x i (fun j hj => hPsafe j (by omega))]
  -- 左半段整条带子的逐字形状（`p x` 步后）
  have hhand : (P.seq C).run (p x) ((P.seq C).init x) =
      (⟨Sum.inl P.accept, L, a, R⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) := by
    rw [TM.seq_run_inl P C x (p x) hPsafe, hrunP]
  have hbridge : (P.seq C).step ⟨Sum.inl P.accept, L, a, R⟩ =
      (⟨Sum.inr C.start, L, a, R⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) :=
    TM.seq_step_accept (M := P) (N := C) L a R
  -- 右半段：**任意**步数都是「`C` 从这条带子跑」（不需要不停机）
  have hhand1 : (P.seq C).run (p x + 1) ((P.seq C).init x) =
      (⟨Sum.inr C.start, L, a, R⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) := by
    rw [TM.run_add (m := p x) (n := 1), hhand]
    exact hbridge
  have hright : ∀ n : ℕ, (P.seq C).run (p x + 1 + n) ((P.seq C).init x) =
      (⟨Sum.inr (C.run n ⟨C.start, L, a, R⟩).state,
        (C.run n ⟨C.start, L, a, R⟩).left, (C.run n ⟨C.start, L, a, R⟩).head,
        (C.run n ⟨C.start, L, a, R⟩).right⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) := by
    intro n
    rw [show p x + 1 + n = (p x + 1) + n by omega, TM.run_add, hhand1,
      EnumLoop.seq_run_inr_any P C hbl ⟨C.start, L, a, R⟩ n]
  -- 前端带子 ↔ 理想入口只差远端空白 ⇒ `C` 的状态一致
  have hstate_eq : ∀ n : ℕ, (C.run n ⟨C.start, L, a, R⟩).state
      = (C.run n (C.init (encInput (mOf x) (l.flatMap CodeBits.unary)
          (List.replicate (mOf x) false)))).state := by
    intro n
    let E := encInput (mOf x) (l.flatMap CodeBits.unary) (List.replicate (mOf x) false)
    have hpadt' : PaddedTape (tap (C.init E)) ⟨L, a, R⟩ := hpadt
    have h := (run_padded C hCblank n C.start hpadt').2
    have hs : (C.init E).state = C.start := EnumLoop.init_state C E
    have hof : ofTap C.start (tap (C.init E)) = C.init E := by
      rw [← hs]
      exact ofTap_tap _
    rw [hof] at h
    exact h.symm
  constructor
  · -- 接受 ⇒ 见证
    rintro ⟨T, hT⟩
    have hTge : p x + 1 ≤ T := by
      by_contra hlt
      have hTp : T ≤ p x := by omega
      have hst := hleft T hTp
      rw [hT] at hst
      exact Sum.inl_ne_inr hst.symm
    obtain ⟨n, hn⟩ : ∃ n : ℕ, T = p x + 1 + n := ⟨T - (p x + 1), by omega⟩
    have hCacc : (C.run n (C.init (encInput (mOf x) (l.flatMap CodeBits.unary)
        (List.replicate (mOf x) false)))).state = C.accept := by
      rw [hn, hright n] at hT
      have h1 : (C.run n ⟨C.start, L, a, R⟩).state = C.accept := Sum.inr.inj hT
      rw [hstate_eq n] at h1
      exact h1
    exact (EnumInit.stripClose_decides B hblank hne hsA hsR hm hclean l hl a0 as htab0).mp
      ⟨n, hCacc⟩
  · -- 见证 ⇒ 接受
    rintro ⟨t₀, s, hlen, hbody⟩
    obtain ⟨N, hN⟩ := (EnumInit.stripClose_decides B hblank hne hsA hsR hm hclean l hl a0 as htab0).mpr
      ⟨t₀, s, hlen, hbody⟩
    refine ⟨p x + 1 + N, ?_⟩
    rw [hright N]
    show Sum.inr (C.run N ⟨C.start, L, a, R⟩).state = Sum.inr C.accept
    rw [hstate_eq N]
    exact congrArg Sum.inr hN

/-! ## 5. 接口非空：零步直通机

`p = 0`、`start = accept` 的机器，对「输入已经是编码」的 `x` 满足接口。
这条实例化把主定理还原成 `stripClose_decides` 的形状 —— 说明接口**接得对**（不是空约束）。 -/

/-- 零步直通机：一步不走就接受（`start = accept`）。 -/
def idAccTM : TM Unit (Option Bool) where
  start := ()
  accept := ()
  reject := ()
  blank := none
  inp := some
  δ := fun _ _ => ((), none, Dir.stay)

/-- 两台「`inp := some`」的机在同一个输入上，`TM.init` 的带子逐字相同。 -/
theorem init_tap_eq {Q Q' : Type} (M : TM Q (Option Bool)) (N : TM Q' (Option Bool))
    (hM : M.inp = some) (hN : N.inp = some) (hbl : M.blank = N.blank) (x : List Bool) :
    tap (M.init x) = tap (N.init x) := by
  cases x with
  | nil => simp [TM.init, tap, hbl]
  | cons b bs => simp [TM.init, tap, hM, hN]

theorem chainTM_inp {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (T : ℕ) :
    (EnumChain.chainTM B T).inp = some := rfl

theorem idAccTM_front {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    ChainFront B l (fun _ => m)
      (fun y => y = encInput m (l.flatMap CodeBits.unary) (List.replicate m false))
      idAccTM (fun _ => 0) := by
  refine ⟨rfl, ?_⟩
  intro x hx
  have htap : tap (idAccTM.init x) = entryTape B l m := by
    rw [hx, entryTape]
    exact init_tap_eq idAccTM (EnumChain.chainTM B l.length) rfl (chainTM_inp B l.length)
      (by rw [EnumChain.chainTM_blank] ; rfl) (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))
  refine ⟨(idAccTM.init x).left, (idAccTM.init x).head, (idAccTM.init x).right, rfl, ?_, ?_⟩
  · rw [← htap]
    exact paddedTape_refl _
  · intro j hj
    exact ⟨fun _ => absurd hj (by simp), fun _ => absurd hj (by simp)⟩

/-- **非空性推论**：`x` 取编码本身时，复合机接受 ⟺ 存在被拒候选（与 `stripClose_decides` 同形）。 -/
theorem chainFront_nonvacuous {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (l : List ℕ) (hl : l ≠ []) {m : ℕ} (hm : 1 ≤ m) {b : ℕ}
    (hclean : CleanHaltsPTB B m b 1)
    (a0 : Bool) (as : List Bool) (_htab : l.flatMap CodeBits.unary = a0 :: as) :
    (∃ T : ℕ, ((idAccTM.seq (EnumChain.chainTM B l.length)).run T
        ((idAccTM.seq (EnumChain.chainTM B l.length)).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
        = (idAccTM.seq (EnumChain.chainTM B l.length)).accept)
      ↔ (∃ (t : ℕ) (s : List Bool), s.length = m ∧
          B.run t (homeBlanks B.start s 1) = homeBlanks B.reject s 1) :=
  chainFront_accept_iff (idAccTM_front B l m) hblank hne hsA hsR hl
    (x := encInput m (l.flatMap CodeBits.unary) (List.replicate m false)) rfl hm hclean

/-! ## 6. 真跑：`decide` 实例

`closeTM Bpar` 在 `m = 1`、唯一候选 `[false]` 上，**19 步**落到接受态
（`Bpar` 拒绝空候选 = 找到见证 ⇒ 枚举机接受）。这是 `decide` 真跑，不是 `#eval`。 -/

theorem closeTM_Bpar_one_accept :
    ((closeTM Bpar).run 19 ((closeTM Bpar).init [false])).state = (closeTM Bpar).accept := by
  decide

/-- 枚举循环机在同一个候选上 5 步走到「自增态」（还没交接）。 -/
theorem loopTM_Bpar_one_step5 :
    ((loopTM Bpar).run 5 (homeBlanks (Sum.inl Bpar.start) [false] 1)).state
      = (Sum.inr 1 : Fin 7 ⊕ Fin 6) := by
  decide

/-! ## 7. 公理审计 -/

#print axioms move_padded
#print axioms step_padded
#print axioms run_padded
#print axioms chainFront_accept_iff
#print axioms chainFront_nonvacuous
#print axioms closeTM_Bpar_one_accept
#print axioms loopTM_Bpar_one_step5

end EnumChainFull
end PvsNP
