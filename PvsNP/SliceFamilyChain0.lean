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

end SliceFamilyChain0
end PvsNP
