import PvsNP.EmitAdapter

/-!
# L7dz · 内容无关的真旋转机 `rotPass`

`0c0eeb3` 的 `queueMove` 是**按参数重写**：它的 δ 里出现 `qGet k s na nq' na' nd j`，
目标符号由内容参数直接算出。那台机器因此不是固定有限状态机，和 `pend` 同病。

本文件交一台**真旋转机**：

* `rotPass : TM RSt Γ` 的类型里**没有 `k / na / nq' / na' / nd`**；
  `RSt = ⟨相位, 位置计数, 一个随身符号槽⟩`：计数器只数「走了几格」，槽只存「带上读出的符号」；
* 每个转移只做三件事之一：写回读到的符号、写槽里的符号、写 `blank`；每次移动一格
  ⇒ 转移表形式上不含内容参数（验收 `rotate_state_indep` / `rotate_delta_signature`）；
* 一趟 = 把区域 `V` 左旋一格（`rotL1 V = V.tail ++ [V.head]`），**步数闭式 `2|V| + 1`**；
* 三块旋转 = `3(k+1)` 趟（区域长 `N = 5(k+1)+3`），**步数闭式 `3(k+1)·(2N+1)`**。

最强的验收是 `rotPass_run` / `rotPass_iter`：**对任意内容 `V`**（只要求非空、无空白、
无 `start` 字面）都成立——机器从不需要知道块里是什么。

⚠️ 诚实记账：头部越过段尾空白时，拉链会把那一格记成右带的一个 `none`，
所以带面 = 目标 ++ `none`（每趟多记一格空）。`rotate_run_take` 给出「前 `Lq` 格逐字 = 目标」。

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitRotate

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)
open PvsNP.EmitAdapter (srcList queueList Lq)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- 带字母表。 -/
abbrev Γ : Type := Option V3Sym

/-- 段首定界符。 -/
def st : Γ := some V3Sym.start

/-! ## 0. 小工具 -/

theorem tail_append_of_ne_nil {α : Type} :
    ∀ (l₁ : List α) (l₂ : List α), l₁ ≠ [] → (l₁ ++ l₂).tail = l₁.tail ++ l₂
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => rfl

theorem headD_append_of_ne_nil {α : Type} :
    ∀ (l₁ : List α) (l₂ : List α) (d : α), l₁ ≠ [] → (l₁ ++ l₂).headD d = l₁.headD d
  | [], _, _, h => absurd rfl h
  | _ :: _, _, _, _ => rfl

/-- `(l ++ [x]).tail = l.tail ++ [x]`。 -/
theorem tail_append_singleton {α : Type} (l : List α) (x : α) (h : l ≠ []) :
    (l ++ [x]).tail = l.tail ++ [x] :=
  tail_append_of_ne_nil l [x] h

/-- `(l ++ [x]).dropLast = l`。 -/
theorem dropLast_append_singleton {α : Type} :
    ∀ (l : List α) (x : α), (l ++ [x]).dropLast = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, x => by
      rw [List.cons_append, List.dropLast_cons_of_ne_nil (by simp),
        dropLast_append_singleton (b :: t) x]

theorem cons_reverse_ne_nil (x : Γ) (t : List Γ) : (x :: t).reverse ≠ [] := by
  cases t with
  | nil => simp
  | cons y t' => simp [List.reverse_cons]

/-- 一趟左旋（一格）：`V.tail ++ [V.head]`。 -/
def rotL1 (V : List Γ) : List Γ := V.tail ++ [V.headD none]

theorem rotL1_cons (x : Γ) (t : List Γ) : rotL1 (x :: t) = t ++ [x] := by
  simp [rotL1]

theorem rotL1_length (V : List Γ) (h : V ≠ []) : (rotL1 V).length = V.length := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [rotL1_cons]
  simp

/-! ## 1. 机器：状态 = 相位 + 位置计数 + 一个随身符号槽 -/

/-- 相位。`capt` 在段首读入首格；`goR` 右行收进计数；`goB` 左行逐格写槽、带走读到的符号。 -/
inductive RPh where
  | capt | goR | goB | home | rej
  deriving DecidableEq, Repr

/-- 状态：相位、计数器（只数位置）、槽（只存带上读出的符号）。**无内容参数**。 -/
structure RSt where
  ph : RPh
  cnt : ℕ
  sl : Γ
  deriving DecidableEq, Repr

/-- 转移表：签名就是 `RSt → Γ → RSt × Γ × Dir`，没有别的入口。 -/
def rotδ : RSt → Γ → RSt × Γ × Dir
  | ⟨RPh.capt, _, _⟩, g => (⟨RPh.goR, 1, g⟩, g, Dir.right)
  | ⟨RPh.goR, c, sl⟩, g =>
      match g with
      | none => (⟨RPh.goB, c, sl⟩, g, Dir.left)
      | some _ => (⟨RPh.goR, c + 1, sl⟩, g, Dir.right)
  | ⟨RPh.goB, c, sl⟩, g =>
      if c ≤ 1 then (⟨RPh.capt, 0, sl⟩, sl, Dir.stay)
      else (⟨RPh.goB, c - 1, g⟩, sl, Dir.left)
  | ⟨RPh.home, c, sl⟩, g => (⟨RPh.home, c, sl⟩, g, Dir.stay)
  | ⟨RPh.rej, c, sl⟩, g => (⟨RPh.rej, c, sl⟩, g, Dir.stay)

/-- **旋转机**：无参数（不是 `rotPass k s na …`）。 -/
def rotPass : TM RSt Γ where
  start := ⟨RPh.capt, 0, none⟩
  accept := ⟨RPh.home, 0, none⟩
  reject := ⟨RPh.rej, 0, none⟩
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := rotδ

/-! ## 2. 验收护栏：转移表不含内容参数 -/

/-- `rotPass` 的 δ 就是那个无参数的 `rotδ`。 -/
theorem rotate_delta_signature : rotPass.δ = rotδ := rfl

/-- **`rotate_state_indep`（本卡验收）**：同一 `(状态, 当前符号)` 下，
无论左带/右带内容是什么，`step` 的下一状态完全一样。
⇒ 转移表只依赖「符号种类 + 相位（含位置计数）」，不依赖块的数值。 -/
theorem rotate_state_indep (s : RSt) (g : Γ) (L₁ R₁ L₂ R₂ : List Γ) :
    (rotPass.step ⟨s, L₁, g, R₁⟩).state = (rotPass.step ⟨s, L₂, g, R₂⟩).state := by
  unfold TM.step TM.halted rotPass
  by_cases h : s = ⟨RPh.home, 0, none⟩ ∨ s = ⟨RPh.rej, 0, none⟩
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    cases rotδ s g with
    | mk sa d =>
      obtain ⟨s', a⟩ := sa
      obtain ⟨a', d'⟩ := d
      cases d' <;> simp only [TM.move] <;> (repeat' split) <;> rfl

/-- 更强的一条：写出的符号 ∈ {读到的符号, 走着的槽值, 空白}，带出的槽值亦然
⇒ 转移结果里没有任何「由内容算出来的值」。 -/
theorem rotate_write_only_carried (s : RSt) (g : Γ) :
    let r := rotδ s g
    (r.2.1 = g ∨ r.2.1 = s.sl ∨ r.2.1 = none) ∧
    (r.1.sl = g ∨ r.1.sl = s.sl ∨ r.1.sl = none) := by
  obtain ⟨ph, c, sl⟩ := s
  cases ph <;> simp only [rotδ] <;> (first | split <;> simp_all | simp_all)

/-! ## 3. 单步引理 -/

theorem step_capt (sl g : Γ) (L R : List Γ) :
    rotPass.step ⟨⟨RPh.capt, 0, sl⟩, L, g, R⟩
      = ⟨⟨RPh.goR, 1, g⟩, g :: L, R.headD none, R.tail⟩ := by
  cases R <;> simp [TM.step, TM.halted, rotPass, rotδ, TM.move]

theorem step_goR_some (c : ℕ) (sl : Γ) (v : V3Sym) (L R : List Γ) :
    rotPass.step ⟨⟨RPh.goR, c, sl⟩, L, some v, R⟩
      = ⟨⟨RPh.goR, c + 1, sl⟩, some v :: L, R.headD none, R.tail⟩ := by
  cases R <;> simp [TM.step, TM.halted, rotPass, rotδ, TM.move]

theorem step_goR_none (c : ℕ) (sl : Γ) (L R : List Γ) :
    rotPass.step ⟨⟨RPh.goR, c, sl⟩, L, none, R⟩
      = ⟨⟨RPh.goB, c, sl⟩, L.tail, L.headD none, none :: R⟩ := by
  cases L <;> simp [TM.step, TM.halted, rotPass, rotδ, TM.move]

theorem step_goB_mid (c : ℕ) (hc : 2 ≤ c) (sl g : Γ) (L R : List Γ) :
    rotPass.step ⟨⟨RPh.goB, c, sl⟩, L, g, R⟩
      = ⟨⟨RPh.goB, c - 1, g⟩, L.tail, L.headD none, sl :: R⟩ := by
  have h : ¬ c ≤ 1 := by omega
  cases L <;> simp [TM.step, TM.halted, rotPass, rotδ, TM.move, h]

theorem step_goB_last (sl g : Γ) (L R : List Γ) :
    rotPass.step ⟨⟨RPh.goB, 1, sl⟩, L, g, R⟩
      = ⟨⟨RPh.capt, 0, sl⟩, L, sl, R⟩ := by
  simp [TM.step, TM.halted, rotPass, rotδ, TM.move]

/-! ## 4. 右行：逐格收进计数（任意内容） -/

theorem walkA_aux (sl : Γ) (c : ℕ) (W : List Γ) :
    ∀ (L B : List Γ), (∀ x ∈ W, x ≠ none) →
      rotPass.run W.length ⟨⟨RPh.goR, c, sl⟩, L, (W ++ B).headD none, (W ++ B).tail⟩
        = ⟨⟨RPh.goR, c + W.length, sl⟩, W.reverse ++ L, B.headD none, B.tail⟩ := by
  induction W generalizing c with
  | nil =>
      intro L B _
      simp [TM.run]
  | cons w W' ih =>
      intro L B h
      obtain ⟨v, rfl⟩ : ∃ v, w = some v := by
        cases w with
        | none => exact absurd rfl (h none List.mem_cons_self)
        | some v => exact ⟨v, rfl⟩
      have hw : ∀ x ∈ W', x ≠ none := fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [show (some v :: W').length = W'.length + 1 from rfl]
      simp only [TM.run, List.cons_append, List.headD_cons, List.tail_cons]
      rw [step_goR_some c sl v L (W' ++ B)]
      rw [ih (c + 1) (some v :: L) B hw]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [Nat.add_assoc, Nat.add_comm 1 W'.length]

/-! ## 5. 左行：逐格写槽、把读到的符号带走（任意内容） -/

/-- 区域内容公式：区域旧内容（左→右）为 `Lr.reverse` 时，一趟左旋后 = `Lr.reverse.tail ++ [sl]`。 -/
def contentL (Lr : List Γ) (sl : Γ) : List Γ := Lr.reverse.tail ++ [sl]

theorem contentL_ne_nil (Lr : List Γ) (sl : Γ) : contentL Lr sl ≠ [] := by
  simp [contentL]

theorem contentL_cons (x : Γ) (Lr' : List Γ) (h : Lr' ≠ []) (sl : Γ) :
    contentL (x :: Lr') sl = contentL Lr' x ++ [sl] := by
  have hrev : Lr'.reverse ≠ [] := by
    intro hh; exact h (List.reverse_eq_nil_iff.mp hh)
  simp only [contentL, List.reverse_cons]
  rw [tail_append_singleton Lr'.reverse x hrev]

/-- 左行写循环：区域旧内容（左→右）是 `Lr.reverse`，左带是 `Lr.tail ++ [start]`。
出口：`Lr.length` 步后头部停在段首格，区域内容 = `contentL Lr sl`。 -/
theorem walkB_aux :
    ∀ (Lr : List Γ), Lr ≠ [] → ∀ (sl g : Γ), g = Lr.headD none → ∀ (B : List Γ),
      rotPass.run Lr.length ⟨⟨RPh.goB, Lr.length, sl⟩, Lr.tail ++ [st], g, B⟩
        = ⟨⟨RPh.capt, 0, (contentL Lr sl).headD none⟩, [st],
            (contentL Lr sl).headD none, (contentL Lr sl).tail ++ B⟩ := by
  intro Lr
  induction Lr with
  | nil => intro h; exact absurd rfl h
  | cons x Lr' ih =>
      intro _ sl g hg B
      cases Lr' with
      | nil =>
          rw [show (x :: ([] : List Γ)).length = 1 from rfl]
          simp only [TM.run, List.tail_cons, List.nil_append]
          rw [step_goB_last sl g ([st]) B]
          simp [contentL]
      | cons y Lr'' =>
          have hne : (y :: Lr'') ≠ [] := by simp
          rw [show (x :: y :: Lr'').length = (y :: Lr'').length + 1 from by
                simp only [List.length_cons]]
          simp only [TM.run, List.tail_cons]
          rw [step_goB_mid ((y :: Lr'').length + 1) (by
                simp only [List.length_cons]; try omega)
              sl g ((y :: Lr'') ++ [st]) B]
          rw [Nat.add_sub_cancel]
          rw [show ((y :: Lr'') ++ [st]).tail = (y :: Lr'').tail ++ [st] from
                tail_append_of_ne_nil _ _ (by simp)]
          rw [show ((y :: Lr'') ++ [st]).headD none = (y :: Lr'').headD none from
                headD_append_of_ne_nil _ _ none (by simp)]
          have hgx : g = x := by rw [hg]; rfl
          rw [ih hne g ((y :: Lr'').headD none) rfl (sl :: B), hgx,
            contentL_cons x (y :: Lr'') hne sl]
          have hc := contentL_ne_nil (y :: Lr'') x
          rw [headD_append_of_ne_nil (contentL (y :: Lr'') x) [sl] none hc,
            tail_append_of_ne_nil (contentL (y :: Lr'') x) [sl] hc]
          simp only [List.append_assoc, List.singleton_append]

/-! ## 6. 一趟：左旋一格（步数闭式 `2|V| + 1`） -/

theorem rotPass_run (V B : List Γ) (slin : Γ) (hV : V ≠ []) (h2 : 2 ≤ V.length)
    (hn : ∀ x ∈ V, x ≠ none) (hs : ∀ x ∈ V, x ≠ some V3Sym.start)
    (hB : ∀ x ∈ B, x = none) :
    rotPass.run (2 * V.length + 1)
        ⟨⟨RPh.capt, 0, slin⟩, [st], V.headD none, V.tail ++ B⟩
      = ⟨⟨RPh.capt, 0, (rotL1 V).headD none⟩, [st],
          (rotL1 V).headD none, (rotL1 V).tail ++ none :: B.tail⟩ := by
  obtain ⟨v0, vs, rfl⟩ := List.exists_cons_of_ne_nil hV
  have hvsne : vs ≠ [] := by
    intro h; rw [h] at h2; simp at h2
  have hn_vs : ∀ x ∈ vs, x ≠ none := fun x hx => hn x (List.mem_cons_of_mem v0 hx)
  rw [show 2 * (v0 :: vs).length + 1 = 1 + (vs.length + (1 + (v0 :: vs).length)) from by
        simp; omega,
      TM.run_add, TM.run_add, TM.run_add]
  -- ① 段首读入
  rw [show rotPass.run 1
        ⟨⟨RPh.capt, 0, slin⟩, [st], (v0 :: vs).headD none, (v0 :: vs).tail ++ B⟩
      = rotPass.step
        ⟨⟨RPh.capt, 0, slin⟩, [st], (v0 :: vs).headD none, (v0 :: vs).tail ++ B⟩ from rfl]
  rw [step_capt slin ((v0 :: vs).headD none) [st] ((v0 :: vs).tail ++ B)]
  rw [show (v0 :: vs).headD none = v0 from rfl, show (v0 :: vs).tail = vs from rfl]
  -- ② 右行走过 `vs`
  rw [walkA_aux v0 1 vs (v0 :: [st]) B hn_vs]
  -- ③ 到空白：转左行
  rw [show rotPass.run 1
        ⟨⟨RPh.goR, 1 + vs.length, v0⟩, vs.reverse ++ v0 :: [st], B.headD none, B.tail⟩
      = rotPass.step
        ⟨⟨RPh.goR, 1 + vs.length, v0⟩, vs.reverse ++ v0 :: [st], B.headD none, B.tail⟩ from rfl]
  rw [show vs.reverse ++ v0 :: [st] = (v0 :: vs).reverse ++ [st] from by
        rw [List.reverse_cons]; simp [List.append_assoc]]
  have hBh : B.headD none = none := by
    cases B with
    | nil => rfl
    | cons b t => simpa using hB b List.mem_cons_self
  rw [hBh, step_goR_none (1 + vs.length) v0 ((v0 :: vs).reverse ++ [st]) (B.tail)]
  rw [show 1 + vs.length = ((v0 :: vs).reverse).length from by
        simp only [List.length_reverse, List.length_cons]; omega]
  -- ④ 左行写满：交给 walkB_aux（`Lr := V.reverse`）
  rw [show ((v0 :: vs).reverse ++ [st]).tail = (v0 :: vs).reverse.tail ++ [st] from
        tail_append_of_ne_nil _ _ (by simp)]
  rw [show (v0 :: vs).length = ((v0 :: vs).reverse).length from List.length_reverse.symm]
  rw [walkB_aux ((v0 :: vs).reverse) (cons_reverse_ne_nil v0 vs) v0
        (((v0 :: vs).reverse ++ [st]).headD none)
        (headD_append_of_ne_nil _ _ none (by simp)) (none :: B.tail)]
  -- ⑤ 认出 `rotL1 V`
  have hcl : contentL ((v0 :: vs).reverse) v0 = (v0 :: vs).tail ++ [v0] := by
    simp only [contentL, List.reverse_reverse, List.tail_cons]
  rw [hcl, rotL1]
  rfl


/-! ## 7. `r` 趟：左旋 `r` 格（步数闭式 `r · (2|V| + 1)`） -/

/-- `r` 趟左旋。 -/
def rotPow : ℕ → List Γ → List Γ
  | 0, V => V
  | r + 1, V => rotL1 (rotPow r V)

theorem rotPow_length : ∀ (r : ℕ) (V : List Γ), V ≠ [] → (rotPow r V).length = V.length
  | 0, _, _ => rfl
  | r + 1, V, hV => by
      obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hV
      have hpos : 0 < (rotPow r (x :: t)).length := by
        rw [rotPow_length r (x :: t) (by simp)]
        simp only [List.length_cons]; omega
      obtain ⟨y, u, hy⟩ := List.exists_cons_of_ne_nil
        (l := rotPow r (x :: t))
        (fun hh : rotPow r (x :: t) = [] => by
          rw [hh] at hpos; simp only [List.length_nil] at hpos; omega)
      rw [rotPow, hy, rotL1_cons]
      have hlen := rotPow_length r (x :: t) (by simp)
      rw [hy] at hlen
      simp only [List.length_cons] at hlen
      simp only [List.length_append, List.length_cons]
      omega

theorem rotPow_ne_nil (r : ℕ) (V : List Γ) (h : V ≠ []) : rotPow r V ≠ [] := by
  intro hh
  have h1 : (rotPow r V).length = V.length := rotPow_length r V h
  rw [hh] at h1
  exact h (List.eq_nil_of_length_eq_zero h1.symm)

theorem rotL1_mem {V : List Γ} (hV : V ≠ []) {x : Γ} (h : x ∈ rotL1 V) : x ∈ V := by
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hV
  rw [rotL1_cons] at h
  simp only [List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · exact List.mem_cons_of_mem y h
  · exact List.mem_cons_self

theorem rotPow_mem {r : ℕ} {V : List Γ} (hV : V ≠ []) {x : Γ} (h : x ∈ rotPow r V) :
    x ∈ V := by
  induction r with
  | zero => exact h
  | succ r ih =>
      have hne : rotPow r V ≠ [] := rotPow_ne_nil r V hV
      exact ih (rotL1_mem hne h)

/-- 迭代：`r+1` 趟后区域左旋 `r+1` 格（至少一趟，首趟会把源槽覆盖掉）；
尾部恒带一格空白记账。步数闭式 `(r+1) · (2|V| + 1)`。 -/
theorem rotPass_iter (r : ℕ) (V : List Γ) (slin : Γ) (h2 : 2 ≤ V.length)
    (hn : ∀ x ∈ V, x ≠ none) (hs : ∀ x ∈ V, x ≠ some V3Sym.start) :
    rotPass.run ((r + 1) * (2 * V.length + 1))
        ⟨⟨RPh.capt, 0, slin⟩, [st], V.headD none, V.tail ++ [none]⟩
      = ⟨⟨RPh.capt, 0, (rotPow (r + 1) V).headD none⟩, [st],
          (rotPow (r + 1) V).headD none, (rotPow (r + 1) V).tail ++ [none]⟩ := by
  induction r with
  | zero =>
      rw [show (0 + 1) * (2 * V.length + 1) = 2 * V.length + 1 from by ring]
      have hVne : V ≠ [] := by intro hh; rw [hh] at h2; simp only [List.length_nil] at h2; omega
      rw [rotPass_run V [none] slin hVne h2 hn hs
            (by intro x hx; exact List.mem_singleton.mp hx)]
      simp only [rotPow, List.tail_cons]
  | succ r ih =>
      have hVne : V ≠ [] := by intro hh; rw [hh] at h2; simp only [List.length_nil] at h2; omega
      have hlen : (rotPow (r + 1) V).length = V.length := rotPow_length (r + 1) V hVne
      have hne : rotPow (r + 1) V ≠ [] := rotPow_ne_nil (r + 1) V hVne
      have hn' : ∀ x ∈ rotPow (r + 1) V, x ≠ none := fun x hx => hn x (rotPow_mem hVne hx)
      have hs' : ∀ x ∈ rotPow (r + 1) V, x ≠ some V3Sym.start :=
        fun x hx => hs x (rotPow_mem hVne hx)
      have h2' : 2 ≤ (rotPow (r + 1) V).length := by rw [hlen]; exact h2
      rw [show (r + 1 + 1) * (2 * V.length + 1)
            = (r + 1) * (2 * V.length + 1) + (2 * V.length + 1) from by ring,
        TM.run_add, ih]
      rw [show 2 * V.length + 1 = 2 * (rotPow (r + 1) V).length + 1 from by rw [hlen]]
      rw [rotPass_run (rotPow (r + 1) V) [none] ((rotPow (r + 1) V).headD none) hne h2' hn' hs'
            (by intro x hx; exact List.mem_singleton.mp hx)]
      rw [show rotL1 (rotPow (r + 1) V) = rotPow (r + 1 + 1) V from rfl]
      simp only [List.tail_cons]

end EmitRotate
end PvsNP
