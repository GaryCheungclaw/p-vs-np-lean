import PvsNP.SliceFamilyZero
import PvsNP.SliceFamilyCT

/-!
# L67 · 零预算链的机器层定理（`hchain0`）

`SliceFamilyZero.sliceFamilyCorrect_all_pigeon_zero` 把 `hzero` 拆成
「语言半（已证完，`evalZero_lang_iff`）」+「机器半 `hchain0`（零预算链不接受）」。
本文件把机器半**证到底**，并说明它的真实形状：

> **零预算链（`q.eval |x| = 0`）接受 ⟺ `RejB B []`**（`B` 干净拒绝空串）。

所以 `hchain0`（= `¬∃T0`）**不是恒真命题**：它在 `RejB B []` 为真时**假**。
本文件给出双向（`chain0_accept_of_rejB` / `chain0_no_accept_of_not_rejB`），
于是 `hchain0` 的正确填法是 **`¬RejB B []`**，而这恰好等于语言半
（`hzero_fst_imp_not_rejB_nil`：语言半 ⇒ `¬RejB B []`）。
**语言半与机器半是同一个条件** —— 这就是 L62b 的猜测，本文件坐实。

## 为什么 `m = 0` 单开

`SliceFamilyZero` 的 `hchain0` 缺口来自机器层定理**全部**以 `1 ≤ m` 为前提：
`strip_encInput_run` 要求候选区 `c :: cs` 非空（`chainFront_accept_iff` 里是 `hm`），
而 `m = 0` 时 `ctContent l 0 = [false] ++ tabOf l`，tab 后面**什么都没有**。
本文件的三块新机器层：

| § | 内容 |
|---|---|
| 1 | `strip_seg_nil` / `strip_segs_run_nil` / `strip_zero_run` / `strip_zero_nonhalt`：剥段吃到 tab 末尾、落到空白上 |
| 2 | `loop_zero_decides`：`loopTM` 在唯一候选 `[]` 上 **接受 ⟺ `RejB B []`** |
| 3 | `chain0_*`：整条 `chainTM` 在 `encInput 0 tab []` 上的判定双向 |
| 4 | `chainFront0_*`：前端交接接口（`HandsOff0`）⇒ `P ▸ chainTM` 的判定双向 |
| 5 | `sliceFamilyCorrect_all_pigeon_zero_chain0`：`hchain0` 槽换成 `¬RejB B []` + 前端接口 |

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyChain0

open PvsNP.EnumLoop
open PvsNP.Count
open PvsNP.EnumChain (chainTM chainTM_eq chainTM_accept chainTM_blank)
open PvsNP.EnumChainFull (ChainFront entryTape PaddedTape run_padded tap ofTap ofTap_tap)
open PvsNP.SliceFamilyCT (tabOf)
open PvsNP.SliceFamilyLang (RejB)

/-! ## 1. 剥段机在 `m = 0`：tab 后面没有候选 -/

/-- `stripTM` 右移一格且右文为空：落回空白（`blank = none`）。 -/
theorem strip_scan_step_nil (T : ℕ) (q nxt : Fin (T + 6))
    (hacc : q ≠ (stripTM T).accept) (hrej : q ≠ (stripTM T).reject)
    (hδ : ∀ g : Option Bool,
      (stripTM T).δ q g = if g = some true then (q, none, Dir.right) else (nxt, none, Dir.right))
    (L : List (Option Bool)) (x : Option Bool) :
    (stripTM T).step (⟨q, L, x, []⟩ : Cfg (Fin (T + 6)) (Option Bool)) =
      ⟨(if x = some true then q else nxt), none :: L, none, []⟩ := by
  have hnh : ¬(stripTM T).halted (⟨q, L, x, []⟩ : Cfg (Fin (T + 6)) (Option Bool)) := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [step_of_not_halted _ hnh, hδ x]
  by_cases hx : x = some true <;> simp [hx, TM.move, strip_blank]

/-- 读 `true` 的一步（右文非空）。 -/
theorem strip_scan_step_true (T : ℕ) (q nxt : Fin (T + 6))
    (hacc : q ≠ (stripTM T).accept) (hrej : q ≠ (stripTM T).reject)
    (hδ : ∀ g : Option Bool,
      (stripTM T).δ q g = if g = some true then (q, none, Dir.right) else (nxt, none, Dir.right))
    (L : List (Option Bool)) (y : Option Bool) (R : List (Option Bool)) :
    (stripTM T).step (⟨q, L, some true, y :: R⟩ : Cfg (Fin (T + 6)) (Option Bool)) =
      ⟨q, none :: L, y, R⟩ := by
  have hnh : ¬(stripTM T).halted
      (⟨q, L, some true, y :: R⟩ : Cfg (Fin (T + 6)) (Option Bool)) := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [step_of_not_halted _ hnh, hδ (some true)]
  simp [TM.move]

/-- **一段一元（末尾无后续）**：跳过一个 `1^n 0`，`n + 1` 步后头落在**空白**上。 -/
theorem strip_seg_nil (T : ℕ) (q nxt : Fin (T + 6))
    (hacc : q ≠ (stripTM T).accept) (hrej : q ≠ (stripTM T).reject)
    (hδ : ∀ g : Option Bool,
      (stripTM T).δ q g = if g = some true then (q, none, Dir.right) else (nxt, none, Dir.right)) :
    ∀ (n : ℕ) (L : List (Option Bool)) (a : Bool) (as : List Bool),
      CodeBits.unary n = a :: as →
      (stripTM T).run (n + 1) ⟨q, L, some a, pack as⟩ =
        ⟨nxt, List.replicate (n + 1) none ++ L, none, []⟩ := by
  intro n
  induction n with
  | zero =>
    intro L a as h
    rw [show CodeBits.unary 0 = [false] from rfl] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    have hstep := strip_scan_step_nil T q nxt hacc hrej hδ L (some false)
    simpa [TM.run, List.replicate_succ] using hstep
  | succ n ih =>
    intro L a as h
    have hu : CodeBits.unary (n + 1) = true :: CodeBits.unary n := by
      simp [CodeBits.unary, List.replicate_succ]
    rw [hu] at h
    obtain ⟨a0, as0, h0⟩ := unary_exists_cons n
    rw [h0] at h
    obtain ⟨ha, has⟩ := List.cons.inj h
    subst ha
    subst has
    have hstep : (stripTM T).run 1 (⟨q, L, some true, pack (a0 :: as0)⟩ :
        Cfg (Fin (T + 6)) (Option Bool)) = ⟨q, none :: L, some a0, pack as0⟩ := by
      show (stripTM T).step (⟨q, L, some true, pack (a0 :: as0)⟩ :
        Cfg (Fin (T + 6)) (Option Bool)) = _
      rw [pack_cons]
      rw [strip_scan_step_true T q nxt hacc hrej hδ L (some a0) (pack as0)]
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, TM.run_add, hstep, ih (none :: L) a0 as0 h0]
    rw [PvsNP.EnumLoop.replicate_succ_append (n + 1) none L,
      show (n + 1) + 1 = 1 + (n + 1) by omega]

/-- **跳过整张表（末尾无候选）**：从 `5 + j` 起，`l` 是剩余段，最后落在接受态、头在空白上。 -/
theorem strip_segs_run_nil (T : ℕ) :
    ∀ (l : List ℕ) (j : ℕ), l ≠ [] → j + l.length = T →
      ∀ (L : List (Option Bool)) (a : Bool) (as : List Bool),
        l.flatMap CodeBits.unary = a :: as →
        (stripTM T).run (l.sum + l.length) ⟨fidx T (5 + j), L, some a, pack as⟩ =
          ⟨fidx T 0, List.replicate (l.sum + l.length) none ++ L, none, []⟩ := by
  intro l
  induction l with
  | nil => intro j hl; exact absurd rfl hl
  | cons n l' ih =>
    intro j hl hjL L a as hblk
    rw [List.flatMap_cons] at hblk
    obtain ⟨a0, as0, h0⟩ := unary_exists_cons n
    rw [h0, List.cons_append] at hblk
    obtain ⟨rfl, rfl⟩ := List.cons.inj hblk
    cases l' with
    | nil =>
      have hjT : j + 1 = T := by simpa using hjL
      have hδ := strip_delta_last T hjT
      simp only [List.flatMap_nil, List.append_nil]
      rw [show (n :: ([] : List ℕ)).sum + (n :: ([] : List ℕ)).length = n + 1 by simp]
      rw [strip_seg_nil T (fidx T (5 + j)) (fidx T 0)
        (by rw [strip_accept]; exact fidx_five_ne_zero T j)
        (by rw [strip_reject]; exact fidx_five_ne_one T j) hδ n L a0 as0 h0]
    | cons n2 l2' =>
      have hjT : j + 1 < T := by
        have h1 : (n :: n2 :: l2').length = 2 + l2'.length := by simp; omega
        have := hjL; rw [h1] at this; omega
      have hδ := strip_delta_seg T hjT
      obtain ⟨a1, as1, h1⟩ := unary_exists_cons_flatMap (n2 :: l2') (List.cons_ne_nil n2 l2')
      rw [h1]
      have hstep := strip_seg_cons T (fidx T (5 + j)) (fidx T (5 + j + 1))
        (by rw [strip_accept]; exact fidx_five_ne_zero T j)
        (by rw [strip_reject]; exact fidx_five_ne_one T j) hδ n L a1 as1 a0 as0 h0
      rw [show (n :: n2 :: l2').sum + (n :: n2 :: l2').length
          = (n + 1) + ((n2 :: l2').sum + (n2 :: l2').length) by
        simp only [List.sum_cons, List.length_cons]; ring]
      rw [TM.run_add, hstep]
      rw [show (5 + j + 1 : ℕ) = 5 + (j + 1) by omega]
      rw [ih (j + 1) (List.cons_ne_nil n2 l2')
        (by simp only [List.length_cons] at hjL ⊢; omega) (List.replicate (n + 1) none ++ L)
        a1 as1 h1]
      simp only [List.replicate_add, Nat.add_comm (n + 1) ((n2 :: l2').sum + (n2 :: l2').length),
        List.append_assoc]

/-- **零预算剥段主定理**：从 `[false] ++ tab` 的第一格出发，`1 + (Σl + |l|)` 步后
内容全部抹成空白、头在**空白**上（候选区为空）。 -/
theorem strip_zero_run (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    (stripTM l.length).run (1 + (l.sum + l.length))
      (⟨fidx l.length 2, [], some false, some a :: pack as⟩ :
        Cfg (Fin (l.length + 6)) (Option Bool)) =
      ⟨fidx l.length 0, List.replicate (1 + (l.sum + l.length)) none, none, []⟩ := by
  have h1 : (stripTM l.length).run 1
      (⟨fidx l.length 2, [], some false, some a :: pack as⟩ :
        Cfg (Fin (l.length + 6)) (Option Bool)) =
      ⟨fidx l.length 5, [none], some a, pack as⟩ :=
    strip_step_false (l.length) ([] : List (Option Bool)) (some a) (pack as)
  rw [TM.run_add, h1]
  rw [strip_segs_run_nil (l.length) l 0 hl (by simp) ([none] : List (Option Bool)) a as htab]
  refine congrArg (fun L' => (⟨fidx l.length 0, L', none, []⟩ :
    Cfg (Fin (l.length + 6)) (Option Bool))) ?_
  rw [PvsNP.EnumLoop.replicate_succ_append (l.sum + l.length) none [], List.append_nil,
    show (l.sum + l.length) + 1 = 1 + (l.sum + l.length) by omega]

/-- **剥段机在零预算下不会提前停机**（左文长度 ≤ 步数的老论证，`m` 无关）。 -/
theorem strip_zero_nonhalt (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∀ j < 1 + (l.sum + l.length),
      ¬(stripTM l.length).halted
        ((stripTM l.length).run j
          (⟨fidx l.length 2, [], some false, some a :: pack as⟩ :
            Cfg (Fin (l.length + 6)) (Option Bool))) := by
  intro j hj hhalt
  have hK := strip_zero_run l hl a as htab
  have hcombo : (stripTM l.length).run (1 + (l.sum + l.length))
      (⟨fidx l.length 2, [], some false, some a :: pack as⟩ :
        Cfg (Fin (l.length + 6)) (Option Bool)) =
      (stripTM l.length).run j
        (⟨fidx l.length 2, [], some false, some a :: pack as⟩ :
          Cfg (Fin (l.length + 6)) (Option Bool)) := by
    rw [show 1 + (l.sum + l.length) = j + (1 + (l.sum + l.length) - j) by omega, TM.run_add]
    exact TM.run_of_halted (stripTM l.length) hhalt _
  rw [hK] at hcombo
  have hlen := congrArg (fun c : Cfg (Fin (l.length + 6)) (Option Bool) => c.left.length) hcombo
  have hlenj := run_left_le (stripTM l.length) j
    (⟨fidx l.length 2, [], some false, some a :: pack as⟩ :
      Cfg (Fin (l.length + 6)) (Option Bool))
  simp only [List.length_nil, List.length_replicate] at hlen hlenj
  omega

/-- 剥段机从真实零预算入口的形状（`encInput 0 tab [] = [false] ++ tab`）。 -/
theorem strip_zero_init (l : List ℕ) (a : Bool) (as : List Bool)
    (htab : tabOf l = a :: as) :
    (stripTM l.length).init (encInput 0 (tabOf l) []) =
      (⟨fidx l.length 2, [], some false, some a :: pack as⟩ :
        Cfg (Fin (l.length + 6)) (Option Bool)) := by
  have hlen : encInput 0 (tabOf l) [] = false :: tabOf l := by
    simp [encInput, encM]
  rw [hlen]
  simp [stripTM, TM.init, htab, pack]

/-! ## 2. 枚举相：唯一候选 `[]` -/

variable {Qb : Type} [DecidableEq Qb]

/-- `homeBlanks q [] 0` 的逐字形状（尾随空白 0 格）。 -/
theorem homeBlanks_zero_tuple {Q : Type} (q : Q) :
    homeBlanks q ([] : List Bool) 0 = (⟨q, [none], none, []⟩ : Cfg Q (Option Bool)) := by
  rw [show homeBlanks q ([] : List Bool) 0
      = ⟨q, [none], none, List.replicate 0 none⟩ from by
    simp [homeBlanks, homeAt, homeT]]
  simp

/-- `homeBlanks q [] 1` 的逐字形状（尾随空白 1 格）。 -/
theorem homeBlanks_one_tuple {Q : Type} (q : Q) :
    homeBlanks q ([] : List Bool) 1 = (⟨q, [none], none, [none]⟩ : Cfg Q (Option Bool)) := by
  rw [show homeBlanks q ([] : List Bool) 1
      = ⟨q, [none], none, List.replicate 1 none⟩ from by
    simp [homeBlanks, homeAt, homeT]]
  simp

/-- 零预算枚举的起点：候选区为空（唯一候选 `[]`），尾随空白 0 格。 -/
abbrev loopZero (B : TM Qb (Option Bool)) : Cfg (Qb ⊕ Fin 6) (Option Bool) :=
  ⟨Sum.inl B.start, [none], none, []⟩

/-- 零预算枚举的起点（`tail = 1` 口径，供 `RejB` 对齐用）。 -/
abbrev loopZeroOne (B : TM Qb (Option Bool)) : Cfg (Qb ⊕ Fin 6) (Option Bool) :=
  ⟨Sum.inl B.start, [none], none, [none]⟩

/-- 状态 `1` 读到空白：落本机拒绝态（死）。 -/
theorem loop_step_state1_none (B : TM Qb (Option Bool)) (L R : List (Option Bool)) :
    (loopTM B).step (⟨Sum.inr 1, L, none, R⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) =
      ⟨Sum.inr 2, L, none, R⟩ := by
  simp [TM.step, TM.halted, loopTM, TM.move]

/-- 尾随空白口径 `0 → 1`（内层机，`tail = 1` 是「多的」一侧）。 -/
theorem padded_inner_tail (B : TM Qb (Option Bool)) :
    Padded (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))
      ⟨B.start, [none], none, [none]⟩ :=
  ⟨rfl, rfl, 0, 1, by simp, by simp⟩

/-- **`tail = 1` 的干净停机数据搬到 `tail = 0`**（安全 + 停机状态）。 -/
theorem zero_tail_data (B : TM Qb (Option Bool)) (hblank : B.blank = none) {t : ℕ}
    (hsafe : ∀ i < t,
      (B.run i (homeBlanks B.start ([] : List Bool) 1)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start ([] : List Bool) 1)).state ≠ B.reject)
    (hs : (B.run t (homeBlanks B.start ([] : List Bool) 1)).state = B.accept ∨
      (B.run t (homeBlanks B.start ([] : List Bool) 1)).state = B.reject) :
    (∀ i < t,
      (B.run i (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state ≠ B.accept ∧
      (B.run i (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state ≠ B.reject) ∧
    ((B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state = B.accept ∨
      (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state = B.reject) := by
  rw [homeBlanks_one_tuple] at hsafe hs
  have hp := padded_inner_tail B
  have hsafe0 : ∀ i < t,
      (B.run i (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state ≠ B.accept ∧
      (B.run i (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state ≠ B.reject := by
    intro i hi
    have hst := padded_run_state B hblank hp i
    constructor
    · intro h; exact (hsafe i hi).1 (by rw [hst]; exact h)
    · intro h; exact (hsafe i hi).2 (by rw [hst]; exact h)
  refine ⟨hsafe0, ?_⟩
  have hst := padded_run_state B hblank hp t
  rcases hs with h | h
  · exact Or.inl (by rw [← hst]; exact h)
  · exact Or.inr (by rw [← hst]; exact h)

/-- 枚举相在 `t` 步后 = 内层机在 `[]` 上跑 `t` 步（`tail = 0` 口径）。 -/
theorem loopZero_run (B : TM Qb (Option Bool)) (hblank : B.blank = none) {t : ℕ}
    (hsafe0 : ∀ i < t,
      (B.run i (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state ≠ B.accept ∧
      (B.run i (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state ≠ B.reject) :
    (loopTM B).run t (loopZero B) =
      ⟨Sum.inl (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state,
        (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).left,
        (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).head,
        (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).right⟩ :=
  loop_run_inl B hblank _ t hsafe0

/-- **内层机干净接受 `[]` ⇒ 枚举相永不接受，且 `¬ RejB B []`**。 -/
theorem loopZero_not_of_accept (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) {t : ℕ}
    (hsafe : ∀ i < t,
      (B.run i (homeBlanks B.start ([] : List Bool) 1)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start ([] : List Bool) 1)).state ≠ B.reject)
    (hacc : B.run t (homeBlanks B.start ([] : List Bool) 1) = homeBlanks B.accept [] 1) :
    ¬ RejB B [] ∧
      ∀ K, ((loopTM B).run K (loopZero B)).state ≠ (Sum.inr 4 : Qb ⊕ Fin 6) := by
  obtain ⟨hsafe0, -⟩ := zero_tail_data B hblank hsafe (Or.inl (by rw [hacc]; rfl))
  have hacc0 : (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state = B.accept := by
    have hst := padded_run_state B hblank (padded_inner_tail B) t
    rw [← hst]
    rw [homeBlanks_one_tuple] at hacc
    rw [hacc]; rfl
  have haccst : (B.run t (homeBlanks B.start ([] : List Bool) 1)).state = B.accept := by
    rw [hacc]; rfl
  have hhead0 : (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).head = none := by
    have hh : (B.run t (homeBlanks B.start ([] : List Bool) 1)).head
        = (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).head :=
      (padded_run B hblank (padded_inner_tail B) t).2.1
    rw [← hh, hacc]
    simp [homeBlanks, homeAt, homeT]
  have hloop := loopZero_run B hblank hsafe0
  have hstep1 : (loopTM B).run (t + 1) (loopZero B) =
      ⟨Sum.inr 1, (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).left, none,
        (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).right⟩ := by
    rw [TM.run_add (m := t) (n := 1), hloop, hacc0, hhead0]
    show (loopTM B).step (⟨Sum.inl B.accept, _, none, _⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) = _
    rw [loop_step_accept]
  have hstep2 : (loopTM B).run (t + 2) (loopZero B) =
      ⟨Sum.inr 2, (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).left, none,
        (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).right⟩ := by
    rw [show t + 2 = (t + 1) + 1 by omega, TM.run_add (m := t + 1) (n := 1), hstep1]
    show (loopTM B).step (⟨Sum.inr 1, _, none, _⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) = _
    rw [loop_step_state1_none]
  refine ⟨?_, ?_⟩
  · rintro ⟨t', ht'⟩
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · have hrejst : (B.run t' (homeBlanks B.start ([] : List Bool) 1)).state = B.reject := by
        rw [ht']; rfl
      exact (hsafe t' hlt).2 hrejst
    · have hrejst : (B.run t (homeBlanks B.start ([] : List Bool) 1)).state = B.reject := by
        rw [← heq, ht']; rfl
      exact hne (hrejst.symm.trans haccst)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hgt)
      have hhalt : B.halted (B.run t (homeBlanks B.start ([] : List Bool) 1)) := by
        rw [hacc]; exact Or.inl rfl
      have hfr : B.run t' (homeBlanks B.start ([] : List Bool) 1)
          = B.run t (homeBlanks B.start ([] : List Bool) 1) := by
        rw [hd, TM.run_add (m := t) (n := d)]; exact TM.run_of_halted B hhalt d
      have hrejst : (B.run t' (homeBlanks B.start ([] : List Bool) 1)).state = B.reject := by
        rw [ht']; rfl
      rw [hfr] at hrejst
      exact hne (hrejst.symm.trans haccst)
  · intro K
    rcases lt_or_ge K t with hK | hK
    · rw [loopZero_run B hblank (fun i hi => hsafe0 i (by omega))]
      exact fun hh => Sum.inl_ne_inr hh
    · rcases eq_or_lt_of_le hK with rfl | hK'
      · rw [loopZero_run B hblank hsafe0, hacc0]
        exact fun hh => Sum.inl_ne_inr hh
      · have hcases : K = t + 1 ∨ t + 2 ≤ K := by omega
        rcases hcases with h1 | h2
        · rw [h1, hstep1]
          exact fun hh => by simp at hh
        · obtain ⟨d, hd⟩ : ∃ d, K = (t + 2) + d := ⟨K - (t + 2), by omega⟩
          rw [hd, TM.run_add (m := t + 2) (n := d), hstep2]
          have hhalt : (loopTM B).halted
              (⟨Sum.inr 2, (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).left, none,
                (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).right⟩ :
                Cfg (Qb ⊕ Fin 6) (Option Bool)) := Or.inr rfl
          rw [TM.run_of_halted (loopTM B) hhalt d]
          intro hh
          exact absurd hh (by simp)

/-- **内层机干净拒绝 `[]` ⇒ `RejB B []` 且枚举相在 `t+1` 步接受**。 -/
theorem loopZero_accept_of_reject (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) {t : ℕ}
    (hsafe : ∀ i < t,
      (B.run i (homeBlanks B.start ([] : List Bool) 1)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start ([] : List Bool) 1)).state ≠ B.reject)
    (hrej : B.run t (homeBlanks B.start ([] : List Bool) 1) = homeBlanks B.reject [] 1) :
    RejB B [] ∧
      ∃ K, ((loopTM B).run K (loopZero B)).state = (Sum.inr 4 : Qb ⊕ Fin 6) := by
  refine ⟨⟨t, hrej⟩, ⟨t + 1, ?_⟩⟩
  obtain ⟨hsafe0, -⟩ := zero_tail_data B hblank hsafe (Or.inr (by rw [hrej]; rfl))
  have hrej0 : (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state = B.reject := by
    have hst := padded_run_state B hblank (padded_inner_tail B) t
    rw [← hst]
    rw [homeBlanks_one_tuple] at hrej
    rw [hrej]; rfl
  have hloop := loopZero_run B hblank hsafe0
  rw [TM.run_add (m := t) (n := 1), hloop, hrej0]
  show ((loopTM B).step (⟨Sum.inl B.reject, _, _, _⟩ :
    Cfg (Qb ⊕ Fin 6) (Option Bool))).state = _
  rw [loop_step_reject B hne]

/-- **零预算枚举的判定双向**：唯一候选 `[]` 被 `B` 干净拒绝 ⟺ 枚举相接受。 -/
theorem loop_zero_decides (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {b : ℕ} (h : CleanHaltsPTB B 0 b 1) :
    (∃ K, ((loopTM B).run K (loopZero B)).state = (Sum.inr 4 : Qb ⊕ Fin 6))
      ↔ RejB B [] := by
  obtain ⟨t, -, hdisj, hsafe⟩ := h [] (by simp)
  rcases hdisj with hacc | hrej
  · obtain ⟨hnr, hno⟩ := loopZero_not_of_accept B hblank hne hsafe hacc
    exact ⟨fun ⟨K, hK⟩ => absurd hK (hno K), fun hr => absurd hr hnr⟩
  · obtain ⟨hr, hyes⟩ := loopZero_accept_of_reject B hblank hne hsafe hrej
    exact ⟨fun _ => hr, fun _ => hyes⟩
/-! ## 3. 整条 `chainTM` 在 `encInput 0 tab []` 上的判定 -/

/-- 零预算整链入口的逐字形状（`encInput 0 tab [] = false :: tab`）。 -/
theorem chain0_init (B : TM Qb (Option Bool)) (l : List ℕ) (a : Bool) (as : List Bool)
    (htab : tabOf l = a :: as) :
    (chainTM B l.length).init (encInput 0 (tabOf l) []) =
      (⟨Sum.inl (fidx l.length 2), [], some false, some a :: pack as⟩ :
        Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool)) := by
  rw [chainTM_eq, TM.seq_init (stripTM l.length) (closeTM B) (encInput 0 (tabOf l) []),
    strip_zero_init l a as htab, strip_start]

/-- 剥段相整段打通：`1 + (Σl + |l|)` 步后落在剥段接受态、候选区已抹空。 -/
theorem chain0_strip_run (B : TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (htab : tabOf l = a :: as) :
    (chainTM B l.length).run (1 + (l.sum + l.length))
      ((chainTM B l.length).init (encInput 0 (tabOf l) [])) =
      (⟨Sum.inl (fidx l.length 0), List.replicate (1 + (l.sum + l.length)) none, none, []⟩ :
        Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool)) := by
  have hsafe : ∀ i < 1 + (l.sum + l.length),
      ((stripTM l.length).run i ((stripTM l.length).init (encInput 0 (tabOf l) []))).state
        ≠ (stripTM l.length).accept ∧
      ((stripTM l.length).run i ((stripTM l.length).init (encInput 0 (tabOf l) []))).state
        ≠ (stripTM l.length).reject := by
    intro i hi
    rw [strip_zero_init l a as htab]
    have hw := strip_zero_nonhalt l hl a as htab i hi
    exact ⟨fun h => hw (Or.inl h), fun h => hw (Or.inr h)⟩
  rw [chainTM_eq, TM.seq_run_inl (stripTM l.length) (closeTM B) (encInput 0 (tabOf l) []) _ hsafe,
    strip_zero_init l a as htab, strip_zero_run l hl a as htab]

/-- 剥段接受 → 交棒给 `closeTM`（`Sum.inr (Sum.inl 0)`）。 -/
theorem chain0_handoff (B : TM Qb (Option Bool)) (l : List ℕ)
    (L : List (Option Bool)) (x : Option Bool) (R : List (Option Bool)) :
    (chainTM B l.length).step
      (⟨Sum.inl (fidx l.length 0), L, x, R⟩ :
        Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool)) =
      (⟨Sum.inr (Sum.inl (0 : Fin 4)), L, x, R⟩ :
        Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool)) := by
  rw [chainTM_eq,
    show (Sum.inl (fidx l.length 0) : Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))
      = Sum.inl (stripTM l.length).accept from by rw [strip_accept],
    TM.seq_step_accept]
  rfl

/-- `closeTM` 在补空白相的一步（`padBlankTM` 那半边，包一层 `Sum.inl`）。 -/
theorem closeTM_step_pad (B : TM Qb (Option Bool)) (q : Fin 4)
    (hacc : q ≠ padBlankTM.accept) (hrej : q ≠ padBlankTM.reject)
    (L : List (Option Bool)) (x : Option Bool) (R : List (Option Bool)) :
    (closeTM B).step (⟨Sum.inl q, L, x, R⟩ : Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) =
      ⟨Sum.inl (padBlankTM.step (⟨q, L, x, R⟩ : Cfg (Fin 4) (Option Bool))).state,
        (padBlankTM.step (⟨q, L, x, R⟩ : Cfg (Fin 4) (Option Bool))).left,
        (padBlankTM.step (⟨q, L, x, R⟩ : Cfg (Fin 4) (Option Bool))).head,
        (padBlankTM.step (⟨q, L, x, R⟩ : Cfg (Fin 4) (Option Bool))).right⟩ := by
  rw [show closeTM B = padBlankTM.seq (loopTM B) from rfl]
  exact TM.seq_step_inl (M := padBlankTM) (N := loopTM B) hacc hrej L x R

/-- `closeTM` 在补空白接受后交棒给枚举相。 -/
theorem closeTM_step_pad_accept (B : TM Qb (Option Bool))
    (L : List (Option Bool)) (x : Option Bool) (R : List (Option Bool)) :
    (closeTM B).step
      (⟨Sum.inl (2 : Fin 4), L, x, R⟩ : Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) =
      ⟨Sum.inr (Sum.inl B.start), L, x, R⟩ := by
  show (padBlankTM.seq (loopTM B)).step
    (⟨Sum.inl padBlankTM.accept, L, x, R⟩ : Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) = _
  rw [TM.seq_step_accept]
  rfl

/-- 空候选区上的补空白第一步（往左一格）。 -/
theorem pad_empty_step1 (K' : ℕ) :
    padBlankTM.step (⟨0, List.replicate (K' + 1) none, none, []⟩ :
      Cfg (Fin 4) (Option Bool)) = ⟨1, List.replicate K' none, none, [none]⟩ := by
  simp [padBlankTM, TM.step, TM.halted, TM.move, List.replicate_succ]

/-- 空候选区上的补空白第二步（往右一格，回到原格局）。 -/
theorem pad_empty_step2 (K' : ℕ) :
    padBlankTM.step (⟨1, List.replicate K' none, none, [none]⟩ :
      Cfg (Fin 4) (Option Bool)) = ⟨2, List.replicate (K' + 1) none, none, []⟩ := by
  simp [padBlankTM, TM.step, TM.halted, TM.move, List.replicate_succ]

/-- 补空白相在空候选区上：3 步（走 + 回 + 交棒）后交给枚举相，带子逐字不变。 -/
theorem close0_run (B : TM Qb (Option Bool)) (K : ℕ) (hK : 1 ≤ K) :
    (closeTM B).run 3
      (⟨Sum.inl (0 : Fin 4), List.replicate K none, none, []⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) =
      ⟨Sum.inr (Sum.inl B.start), List.replicate K none, none, []⟩ := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have h1 : (closeTM B).step
      (⟨Sum.inl (0 : Fin 4), List.replicate (K' + 1) none, none, []⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) =
      ⟨Sum.inl (1 : Fin 4), List.replicate K' none, none, [none]⟩ := by
    rw [closeTM_step_pad (B := B) (0 : Fin 4) (by decide) (by decide)]
    exact congrArg (fun c : Cfg (Fin 4) (Option Bool) =>
      (⟨Sum.inl c.state, c.left, c.head, c.right⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))) (pad_empty_step1 K')
  have h2 : (closeTM B).step
      (⟨Sum.inl (1 : Fin 4), List.replicate K' none, none, [none]⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) =
      ⟨Sum.inl (2 : Fin 4), List.replicate (K' + 1) none, none, []⟩ := by
    rw [closeTM_step_pad (B := B) (1 : Fin 4) (by decide) (by decide)]
    exact congrArg (fun c : Cfg (Fin 4) (Option Bool) =>
      (⟨Sum.inl c.state, c.left, c.head, c.right⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))) (pad_empty_step2 K')
  have h3 : (closeTM B).step
      (⟨Sum.inl (2 : Fin 4), List.replicate (K' + 1) none, none, []⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) =
      ⟨Sum.inr (Sum.inl B.start), List.replicate (K' + 1) none, none, []⟩ :=
    closeTM_step_pad_accept B _ _ _
  rw [show (closeTM B).run 3
      (⟨Sum.inl (0 : Fin 4), List.replicate (K' + 1) none, none, []⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) =
      (closeTM B).step ((closeTM B).step ((closeTM B).step
        (⟨Sum.inl (0 : Fin 4), List.replicate (K' + 1) none, none, []⟩ :
          Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)))) from rfl, h1, h2, h3]

/-- **第一段相位账**：`(K + 1) + N` 步后 = `closeTM` 从零预算入口跑 `N` 步。 -/
theorem chain0_phase_close (B : TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (htab : tabOf l = a :: as) (N : ℕ) :
    (chainTM B l.length).run ((1 + (l.sum + l.length)) + 1 + N)
      ((chainTM B l.length).init (encInput 0 (tabOf l) [])) =
      (⟨Sum.inr ((closeTM B).run N (⟨(closeTM B).start,
          List.replicate (1 + (l.sum + l.length)) none, none, []⟩ :
          Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))).state,
        ((closeTM B).run N (⟨(closeTM B).start,
          List.replicate (1 + (l.sum + l.length)) none, none, []⟩ :
          Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))).left,
        ((closeTM B).run N (⟨(closeTM B).start,
          List.replicate (1 + (l.sum + l.length)) none, none, []⟩ :
          Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))).head,
        ((closeTM B).run N (⟨(closeTM B).start,
          List.replicate (1 + (l.sum + l.length)) none, none, []⟩ :
          Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))).right⟩ :
        Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool)) := by
  have hhandoff : (chainTM B l.length).run ((1 + (l.sum + l.length)) + 1)
      ((chainTM B l.length).init (encInput 0 (tabOf l) [])) =
      (⟨Sum.inr (Sum.inl (0 : Fin 4)),
        List.replicate (1 + (l.sum + l.length)) none, none, []⟩ :
        Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool)) := by
    rw [TM.run_succ (M := chainTM B l.length) (1 + (l.sum + l.length)),
      chain0_strip_run B l hl a as htab]
    exact chain0_handoff B l _ _ _
  rw [show (1 + (l.sum + l.length)) + 1 + N
      = ((1 + (l.sum + l.length)) + 1) + N by omega, TM.run_add, hhandoff]
  exact seq_run_inr_any (stripTM l.length) (closeTM B) rfl
    ⟨Sum.inl (0 : Fin 4), List.replicate (1 + (l.sum + l.length)) none, none, []⟩ N

/-- **第二段相位账**：`closeTM` 在空候选区上 `3 + N` 步 = 枚举相跑 `N` 步。 -/
theorem closeTM_phase (B : TM Qb (Option Bool)) (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    (closeTM B).run (3 + N)
      (⟨(closeTM B).start, List.replicate K none, none, []⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) =
      (⟨Sum.inr ((loopTM B).run N (⟨Sum.inl B.start, List.replicate K none,
          none, []⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))).state,
        ((loopTM B).run N (⟨Sum.inl B.start, List.replicate K none,
          none, []⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))).left,
        ((loopTM B).run N (⟨Sum.inl B.start, List.replicate K none,
          none, []⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))).head,
        ((loopTM B).run N (⟨Sum.inl B.start, List.replicate K none,
          none, []⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))).right⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) := by
  simp only [show closeTM B = padBlankTM.seq (loopTM B) from rfl]
  have h3' : (padBlankTM.seq (loopTM B)).run 3
      (⟨Sum.inl (0 : Fin 4), List.replicate K none, none, []⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) =
      ⟨Sum.inr (Sum.inl B.start), List.replicate K none, none, []⟩ :=
    close0_run B K hK
  rw [show 3 + N = 3 + N from rfl, TM.run_add (m := 3) (n := N)]
  rw [show (⟨(padBlankTM.seq (loopTM B)).start, List.replicate K none, none, []⟩ :
      Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))
      = (⟨Sum.inl (0 : Fin 4), List.replicate K none, none, []⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) from rfl, h3']
  exact seq_run_inr_any padBlankTM (loopTM B) rfl
    ⟨Sum.inl B.start, List.replicate K none, none, []⟩ N

/-- **零预算整链的相位账**：`K + 4 + N` 步后状态 = 枚举相跑 `N` 步（`Sum.inr ∘ Sum.inr`）。 -/
theorem chain0_phase (B : TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (htab : tabOf l = a :: as) (N : ℕ) :
    ((chainTM B l.length).run ((1 + (l.sum + l.length)) + 4 + N)
      ((chainTM B l.length).init (encInput 0 (tabOf l) []))).state
      = Sum.inr (Sum.inr ((loopTM B).run N (⟨Sum.inl B.start,
          List.replicate (1 + (l.sum + l.length)) none, none, []⟩ :
          Cfg (Qb ⊕ Fin 6) (Option Bool))).state) := by
  have h1 := chain0_phase_close B l hl a as htab (3 + N)
  rw [show (1 + (l.sum + l.length)) + 4 + N
      = (1 + (l.sum + l.length)) + 1 + (3 + N) by omega, h1,
    closeTM_phase B _ (by omega) N]

/-- 实际枚举入口（候选区空 + `K` 格左文）与标准起点 `loopZero` 状态逐位相同。 -/
theorem loopZero_pad_state (B : TM Qb (Option Bool)) (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    ((loopTM B).run N (⟨Sum.inl B.start, List.replicate K none, none, []⟩ :
        Cfg (Qb ⊕ Fin 6) (Option Bool))).state
      = ((loopTM B).run N (loopZero B)).state := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hp : Padded (loopZero B)
      (⟨Sum.inl B.start, List.replicate (K' + 1) none, none, []⟩ :
        Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
    refine ⟨rfl, rfl, K', 0, ?_, by simp⟩
    simp [loopZero, List.replicate_succ]
  exact padded_run_state (loopTM B) (loopTM_blank B) hp N

/-- **零预算链的接受判据（反向）**：`B` 干净拒绝 `[]` ⇒ 链接受。 -/
theorem chain0_accept_of_rejB (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (l : List ℕ) (hl : l ≠ []) {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1)
    (hr : RejB B []) :
    ∃ T0, ((chainTM B l.length).run T0
      ((chainTM B l.length).init (encInput 0 (tabOf l) []))).state
      = (chainTM B l.length).accept := by
  obtain ⟨a, as, htab⟩ := unary_exists_cons_flatMap l hl
  obtain ⟨N, hN⟩ := (loop_zero_decides B hblank hne hsA hsR hclean).mpr hr
  refine ⟨(1 + (l.sum + l.length)) + 4 + N, ?_⟩
  rw [chain0_phase B l hl a as htab N, loopZero_pad_state B _ (by omega) N, hN, chainTM_accept]

/-- **零预算链的接受判据（正向）**：`¬ RejB B []` ⇒ 链永不接受。 -/
theorem chain0_no_accept_of_not_rejB (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (l : List ℕ) (hl : l ≠ []) {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1)
    (hnr : ¬ RejB B []) :
    ∀ T0, ((chainTM B l.length).run T0
      ((chainTM B l.length).init (encInput 0 (tabOf l) []))).state
      ≠ (chainTM B l.length).accept := by
  obtain ⟨a, as, htab⟩ := unary_exists_cons_flatMap l hl
  have hK4 : ((chainTM B l.length).run ((1 + (l.sum + l.length)) + 4)
      ((chainTM B l.length).init (encInput 0 (tabOf l) []))).state
      = Sum.inr (Sum.inr (Sum.inl B.start)) := by
    rw [chain0_phase B l hl a as htab 0]
    rfl
  intro T0 hT0
  by_cases hle : T0 ≤ (1 + (l.sum + l.length)) + 4
  · have hhalt : (chainTM B l.length).halted ((chainTM B l.length).run T0
        ((chainTM B l.length).init (encInput 0 (tabOf l) []))) := by
      rw [TM.halted]; exact Or.inl hT0
    have heq : (chainTM B l.length).run ((1 + (l.sum + l.length)) + 4)
        ((chainTM B l.length).init (encInput 0 (tabOf l) []))
        = (chainTM B l.length).run T0 ((chainTM B l.length).init (encInput 0 (tabOf l) [])) := by
      rw [show (1 + (l.sum + l.length)) + 4
          = T0 + ((1 + (l.sum + l.length)) + 4 - T0) by omega,
        TM.run_add (m := T0) (n := (1 + (l.sum + l.length)) + 4 - T0)]
      exact TM.run_of_halted _ hhalt _
    have h1 := congrArg Cfg.state heq
    rw [hK4, hT0, chainTM_accept] at h1
    exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj h1))
  · obtain ⟨N, rfl⟩ : ∃ N, T0 = ((1 + (l.sum + l.length)) + 4) + N :=
      ⟨T0 - ((1 + (l.sum + l.length)) + 4), by omega⟩
    rw [chain0_phase B l hl a as htab N] at hT0
    have hloop : ((loopTM B).run N (loopZero B)).state = (Sum.inr 4 : Qb ⊕ Fin 6) := by
      rw [← loopZero_pad_state B _ (Nat.le_add_right 1 (l.sum + l.length)) N]
      exact Sum.inr.inj (Sum.inr.inj hT0)
    exact hnr ((loop_zero_decides B hblank hne hsA hsR hclean).mp ⟨N, hloop⟩)

/-- **零预算链的判定双向**：零预算链接受 ⟺ `RejB B []`。 -/
theorem chain0_decides (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (l : List ℕ) (hl : l ≠ []) {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1) :
    (∃ T0, ((chainTM B l.length).run T0
        ((chainTM B l.length).init (encInput 0 (tabOf l) []))).state
        = (chainTM B l.length).accept)
      ↔ RejB B [] :=
  ⟨fun ⟨T0, hT0⟩ =>
      by_contra (fun hnr =>
        chain0_no_accept_of_not_rejB B hblank hne hsA hsR l hl hclean hnr T0 hT0),
    chain0_accept_of_rejB B hblank hne hsA hsR l hl hclean⟩
/-! ## 4. 前端交接接口（`m = 0`）⇒ 复合机判定 -/

/-- **零预算整链判定（接口版）**：`ChainFront` 在 `mOf ≡ 0` 上给出前端机 `P`，
则 `P ▸ chainTM` 从 `x` 起能到接受态 ⟺ `RejB B []`。

与 `EnumChainFull.chainFront_accept_iff` 逐字同构，只把
`stripClose_decides`（要求 `1 ≤ m`）换成 `chain0_decides`（`m = 0` 版）。 -/
theorem chainFront0_decides {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]
    {B : TM Qb (Option Bool)} {l : List ℕ} {mOf : List Bool → ℕ}
    {P : TM QP (Option Bool)} {p : List Bool → ℕ} {dom : List Bool → Prop}
    (hfront : ChainFront B l mOf dom P p) (hm0 : ∀ y, mOf y = 0)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) {x : List Bool} (hx : dom x) {b : ℕ}
    (hclean : CleanHaltsPTB B 0 b 1) :
    (∃ T : ℕ, ((P.seq (chainTM B l.length)).run T
        ((P.seq (chainTM B l.length)).init x)).state
        = (P.seq (chainTM B l.length)).accept)
      ↔ RejB B [] := by
  obtain ⟨hPblank, hexp⟩ := hfront
  obtain ⟨L, a, R, hrunP, hpad, hsafeP⟩ := hexp x hx
  set C := chainTM B l.length with hC
  have hCblank : C.blank = none := by rw [hC]; exact chainTM_blank B l.length
  have hbl : P.blank = C.blank := by rw [hPblank, hCblank]
  have hpadt : PaddedTape
      (tap (C.init (encInput 0 (l.flatMap CodeBits.unary) (List.replicate 0 false))))
      ⟨L, a, R⟩ := by
    have h : PaddedTape (entryTape B l 0) ⟨L, a, R⟩ := by
      rw [hm0 x] at hpad
      exact hpad
    rwa [show entryTape B l 0 = tap ((chainTM B l.length).init
      (encInput 0 (l.flatMap CodeBits.unary) (List.replicate 0 false))) from rfl] at h
  have hPsafe : ∀ j < p x, (P.run j (P.init x)).state ≠ P.accept ∧
      (P.run j (P.init x)).state ≠ P.reject := hsafeP
  have hleft : ∀ i ≤ p x, ((P.seq C).run i ((P.seq C).init x)).state
      = Sum.inl ((P.run i (P.init x)).state) := by
    intro i hi
    rw [TM.seq_run_inl P C x i (fun j hj => hPsafe j (by omega))]
  have hhand : (P.seq C).run (p x) ((P.seq C).init x) =
      (⟨Sum.inl P.accept, L, a, R⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) := by
    rw [TM.seq_run_inl P C x (p x) hPsafe, hrunP]
  have hbridge : (P.seq C).step ⟨Sum.inl P.accept, L, a, R⟩ =
      (⟨Sum.inr C.start, L, a, R⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) :=
    TM.seq_step_accept (M := P) (N := C) L a R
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
      seq_run_inr_any P C hbl ⟨C.start, L, a, R⟩ n]
  have hstate_eq : ∀ n : ℕ, (C.run n ⟨C.start, L, a, R⟩).state
      = (C.run n (C.init (encInput 0 (l.flatMap CodeBits.unary)
          (List.replicate 0 false)))).state := by
    intro n
    let E := encInput 0 (l.flatMap CodeBits.unary) (List.replicate 0 false)
    have hpadt' : PaddedTape (tap (C.init E)) ⟨L, a, R⟩ := hpadt
    have h := (run_padded C hCblank n C.start hpadt').2
    have hs : (C.init E).state = C.start := init_state C E
    have hof : ofTap C.start (tap (C.init E)) = C.init E := by
      rw [← hs]
      exact ofTap_tap _
    rw [hof] at h
    exact h.symm
  constructor
  · rintro ⟨T, hT⟩
    have hTge : p x + 1 ≤ T := by
      by_contra hlt
      have hTp : T ≤ p x := by omega
      have hst := hleft T hTp
      rw [hT] at hst
      exact Sum.inl_ne_inr hst.symm
    obtain ⟨n, hn⟩ : ∃ n : ℕ, T = p x + 1 + n := ⟨T - (p x + 1), by omega⟩
    have hCacc : (C.run n (C.init (encInput 0 (l.flatMap CodeBits.unary)
        (List.replicate 0 false)))).state = C.accept := by
      rw [hn, hright n] at hT
      have h1 : (C.run n ⟨C.start, L, a, R⟩).state = C.accept := Sum.inr.inj hT
      rw [hstate_eq n] at h1
      exact h1
    exact (chain0_decides B hblank hne hsA hsR l hl hclean).mp ⟨n, hCacc⟩
  · intro hr
    obtain ⟨N, hN⟩ := (chain0_decides B hblank hne hsA hsR l hl hclean).mpr hr
    have hN' : (C.run N ⟨C.start, L, a, R⟩).state = C.accept := by
      rw [hstate_eq N]
      exact hN
    refine ⟨p x + 1 + N, ?_⟩
    rw [hright N, hN']
    rfl

/-- **`hchain0` 槽（接口版）**：`¬ RejB B []` ⇒ `P ▸ chainTM` 永不接受。 -/
theorem chainFront0_no_accept {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]
    {B : TM Qb (Option Bool)} {l : List ℕ} {mOf : List Bool → ℕ}
    {P : TM QP (Option Bool)} {p : List Bool → ℕ} {dom : List Bool → Prop}
    (hfront : ChainFront B l mOf dom P p) (hm0 : ∀ y, mOf y = 0)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) {x : List Bool} (hx : dom x) {b : ℕ}
    (hclean : CleanHaltsPTB B 0 b 1) (hnr : ¬ RejB B []) :
    ∀ T : ℕ, ((P.seq (chainTM B l.length)).run T
      ((P.seq (chainTM B l.length)).init x)).state
      ≠ (P.seq (chainTM B l.length)).accept := by
  intro T hT
  exact hnr ((chainFront0_decides hfront hm0 hblank hne hsA hsR hl hx hclean).mp ⟨T, hT⟩)

/-! ## 5. 接进 `sliceFamilyCorrect_all_pigeon_zero` 的 `hchain0` 槽 -/

section Fill

open Polynomial
open PvsNP.SliceFamilyFront (Station oneEntry frontTM FrontState)
open PvsNP.SliceFamilyCoeffs (coeffsOf sliceMachineForAll sliceMachineForAll_OAccepts_iff)
open PvsNP.EnumChainFull (entryTape)
open PvsNP (OAcceptsInSpace)

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

/-- **`hzero` 槽填好版（`hchain0` 已被机器层定理替代）**。

与 `SliceFamilyZero.sliceFamilyCorrect_all_pigeon_zero` 同结论，
但前提里**没有** `hchain0`：它由 `¬ RejB B []`（`hnil` + `hbr` 给出）
和前端交接接口 `hfront0`（`ChainFront`，`mOf ≡ 0`）**推出来**。 -/
theorem sliceFamilyCorrect_all_pigeon_zero_chain0
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool) {W : Language}
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCTs : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    (hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
        ((chainOf B l (Hof (coeffsOf q)) CT).run t
            ((chainOf B l (Hof (coeffsOf q)) CT).init x)).space
          ≤ (sliceMachineForAll B l Hof CT d q).S x.length)
    (hnil : ([] : List Bool) ∉ W)
    (pq : ℕ[X] → List Bool → ℕ)
    (hfront0 : ∀ (q : ℕ[X]), ChainFront B l (fun _ : List Bool => 0)
      (fun x : List Bool => q.eval x.length = 0) (frontTM (Hof (coeffsOf q)) CT) (pq q)) :
    ∀ (q : ℕ[X]) (x : List Bool),
      (x ∈ sliceOf W q ↔
        OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x
          ((sliceMachineForAll B l Hof CT d q).S x.length)
          ((sliceMachineForAll B l Hof CT d q).T x.length)) := by
  have hnr : ¬ SliceFamilyLang.RejB B [] := fun hr => hnil ((hbr 0 [] rfl).mp hr)
  refine PvsNP.SliceFamilyZero.sliceFamilyCorrect_all_pigeon_zero B l Hof CT d A
    hH hCTs hblank hne hsA hsR hl hbr b hclean hspace hnil (fun q x h0 => ?_)
  rintro ⟨T0, hT0⟩
  exact chainFront0_no_accept (hfront0 q) (fun _ => rfl) hblank hne hsA hsR hl h0
    (hclean 0) hnr T0 hT0

end Fill


end SliceFamilyChain0
end PvsNP

#print axioms PvsNP.SliceFamilyChain0.strip_zero_run
#print axioms PvsNP.SliceFamilyChain0.loop_zero_decides
#print axioms PvsNP.SliceFamilyChain0.chain0_decides
#print axioms PvsNP.SliceFamilyChain0.chainFront0_decides
#print axioms PvsNP.SliceFamilyChain0.chainFront0_no_accept
#print axioms PvsNP.SliceFamilyChain0.sliceFamilyCorrect_all_pigeon_zero_chain0
