import PvsNP.TapeL5g
import PvsNP.SeqTM

set_option autoImplicit false

/-!
# L6b · 有限控制版覆盖机 `owFin`

`OverwriteTM.lean`（L5y）把「剩余待写串」直接塞进状态 `Q = Option (List LSym)`，
状态集无限，`[Fintype Q]` 的空间/时间预算论证用不了。本文件重做同一件事，
但把控制严格做成有限类型：

* 字母表 `Γ = LSym`，空白 `blank = obF = LSym.data 0`；
* 给定 `w : List LSym`，状态集 `Q = Fin (w.length + 2)`：
  - `0, …, w.length - 1`：工作态。状态 `s` 表示「已写 `s` 个符号，下一个写 `w[s]`」；
  - `w.length`：**accept**（写完全部）；
  - `w.length + 1`：**reject**（中途撞空白）。
* 每步：读当前格；
  - 读头格是空白 ⇒ 进 reject（`w.length + 1`），读头不动 ⇒ **部分写**语义：
    已写的格留在左带（`a.reverse ++ L`），读头停在撞空白的那格上，右带原样；
  - 否则把该格改写成 `w[s]`，右移，状态 `s ↦ s + 1`。
    最后一步（`s = w.length - 1`）落进 `accept`，故恰好 `w.length` 步写完。

## 与 L5y 的差异

1. 状态集从 `Option (List LSym)` 换成 `Fin (w.length + 2)`（有限、可 `Fintype`）；
2. accept / reject 拆成两个不同状态（`w.length` 与 `w.length + 1`），
   保证 `halted` 的两个分支可区分；
3. 因为最后一步直接落进 accept，不需要额外的「收尾步」，运行时间仍是 `w.length`；
4. 取符号用 `List.getD`（全函数），避免在 `δ` 里出现 `Fin` 证明项；
5. 所有运行引理统一用 `st w k`（`min k (w.length+1)` 的 `Fin`）陈述，
   避免在不同引理间传递 `Fin` 证明项。

状态类型里不含 `List`；`w` 只是机器的**参数**（构造参数），不在 `Q` 中。
-/

namespace PvsNP

open PvsNP.TapeL5g
open TM

namespace OverwriteFin

/-- 空白符号：载荷编号 0。 -/
def obF : LSym := LSym.data 0

/-- 把自然数索引 `k` 收进状态类型（超出部分被 `min` 截到最后一个状态）。 -/
def st (w : List LSym) (k : ℕ) : Fin (w.length + 2) :=
  ⟨min k (w.length + 1), Nat.lt_succ_of_le (Nat.min_le_right k (w.length + 1))⟩

/-- 界内时 `st` 就是 `k`。 -/
theorem st_val (w : List LSym) (k : ℕ) (h : k ≤ w.length + 1) : (st w k).val = k := by
  simp [st, Nat.min_eq_left h]

/-- **有限控制覆盖机**。状态 `Fin (w.length + 2)`：
`0..w.length-1` 工作、`w.length` accept、`w.length+1` reject。 -/
def owFin (w : List LSym) : TM (Fin (w.length + 2)) LSym where
  start := st w 0
  accept := st w w.length
  reject := st w (w.length + 1)
  blank := obF
  inp := fun b => LSym.data (if b then 1 else 0)
  δ := fun q a =>
    if q.val < w.length then
      if a = obF then (st w (w.length + 1), a, Dir.stay)
      else (st w (q.val + 1), w.getD q.val obF, Dir.right)
    else (q, a, Dir.stay)

/-! ## 检查点：状态类型有限 -/

set_option warn.classDefReducibility false in
/-- 状态集就是 `Fin (w.length + 2)`，因此自动有限。 -/
def owFin_fintype (w : List LSym) : Fintype (Fin (w.length + 2)) := inferInstance

@[simp] theorem accept_val (w : List LSym) : (owFin w).accept.val = w.length := by
  simp [owFin, st]

@[simp] theorem reject_val (w : List LSym) : (owFin w).reject.val = w.length + 1 := by
  simp [owFin, st]

/-! ## 小工具 -/

theorem run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

theorem run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.run n (M.step c) := rfl

/-- `getD` 在界内就是 `getElem`。 -/
theorem getD_eq_get {l : List LSym} {k : ℕ} (h : k < l.length) :
    l.getD k obF = l[k]'h := by
  simp [List.getD, List.getElem?_eq_getElem h, Option.getD_some]

/-! ## `δ` 的三个分支 -/

/-- 工作态、读非空白：写 `w[k]`、右移、进 `k+1`。 -/
theorem δ_work (w : List LSym) (k : ℕ) (hk : k < w.length)
    (hle : k ≤ w.length + 1) (a : LSym) (ha : a ≠ obF) :
    (owFin w).δ (st w k) a = (st w (k + 1), w[k]'hk, Dir.right) := by
  have hv : (st w k).val = k := st_val w k hle
  simp only [owFin]
  rw [hv]
  simp only [hk, ite_true, ha, ite_false, getD_eq_get hk]

/-- 工作态、读空白：进 reject、不动。 -/
theorem δ_blank (w : List LSym) (k : ℕ) (hk : k < w.length) (hle : k ≤ w.length + 1) :
    (owFin w).δ (st w k) obF = (st w (w.length + 1), obF, Dir.stay) := by
  have hv : (st w k).val = k := st_val w k hle
  simp only [owFin]
  rw [hv]
  simp [hk]

/-- 停机态（`val ≥ w.length`）：`stay` 自环。 -/
theorem δ_halt (w : List LSym) (q : Fin (w.length + 2)) (a : LSym)
    (hq : w.length ≤ q.val) :
    (owFin w).δ q a = (q, a, Dir.stay) := by
  have h : ¬ q.val < w.length := by omega
  simp only [owFin]
  rw [ite_eq_right h]

/-! ## 单步化简 -/

/-- 工作步：读非空白 ⇒ 写 `w[k]`、右移、进 `k+1`。 -/
theorem step_work (w : List LSym) (k : ℕ) (hk : k < w.length)
    (hle : k ≤ w.length + 1) (L r : List LSym) (a : LSym) (ha : a ≠ obF) :
    (owFin w).step ⟨st w k, L, a, r⟩
      = ⟨st w (k + 1), w[k]'hk :: L, r.headD obF, r.tail⟩ := by
  have hv : (st w k).val = k := st_val w k hle
  have hnh : ¬ (owFin w).halted ⟨st w k, L, a, r⟩ := by
    intro hh
    rcases hh with h | h
    · have h1 := congrArg Fin.val h
      rw [hv, accept_val] at h1
      omega
    · have h1 := congrArg Fin.val h
      rw [hv, reject_val] at h1
      omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [δ_work w k hk hle a ha]
  cases r with
  | nil => rfl
  | cons b r' => rfl

/-- 撞空白步：进 reject、带子原样。 -/
theorem step_blank (w : List LSym) (k : ℕ) (hk : k < w.length)
    (hle : k ≤ w.length + 1) (L r : List LSym) :
    (owFin w).step ⟨st w k, L, obF, r⟩
      = ⟨st w (w.length + 1), L, obF, r⟩ := by
  have hv : (st w k).val = k := st_val w k hle
  have hnh : ¬ (owFin w).halted ⟨st w k, L, obF, r⟩ := by
    intro hh
    rcases hh with h | h
    · have h1 := congrArg Fin.val h
      rw [hv, accept_val] at h1
      omega
    · have h1 := congrArg Fin.val h
      rw [hv, reject_val] at h1
      omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [δ_blank w k hk hle]
  rfl

/-! ## 主运行引理：从状态索引 `k` 走 `pre.length + 1` 格 -/

/-- 从状态 `st w k`（`k + |pre| + 1 ≤ |w|`）出发，读头格 `x` 与右带 `pre ++ rest` 全非空白，
走 `|pre| + 1` 步：写下 `w[k..k+|pre|]`（即 `(w.drop k).take (|pre|+1)`），
状态进 `st w (k + |pre| + 1)`，读头/右带取自 `rest`。 -/
theorem run_cells (w : List LSym) : ∀ (pre : List LSym) (k : ℕ)
    (_hk : k + pre.length + 1 ≤ w.length)
    (L : List LSym) (x : LSym) (rest : List LSym),
    x ≠ obF → (∀ c ∈ pre, c ≠ obF) →
    (owFin w).run (pre.length + 1) ⟨st w k, L, x, pre ++ rest⟩
      = ⟨st w (k + pre.length + 1),
         ((w.drop k).take (pre.length + 1)).reverse ++ L, rest.headD obF, rest.tail⟩ := by
  intro pre
  induction pre with
  | nil =>
      intro k hk L x rest hx _
      have hk' : k < w.length := by simp at hk; omega
      have hle : k ≤ w.length + 1 := by omega
      simp only [List.length_nil, List.nil_append, Nat.zero_add, Nat.add_zero]
      rw [run_one, step_work w k hk' hle L rest x hx]
      have htake : (w.drop k).take 1 = [w[k]'hk'] := by
        rw [List.drop_eq_getElem_cons hk', show 1 = 0 + 1 from rfl, List.take_succ_cons]
        simp
      simp [htake]
  | cons c cs ih =>
      intro k hk L x rest hx hpre
      have hk' : k < w.length := by simp at hk; omega
      have hle : k ≤ w.length + 1 := by omega
      have hc : c ≠ obF := hpre c (by simp)
      have hcs : ∀ y ∈ cs, y ≠ obF := fun y hy => hpre y (by simp [hy])
      have hk2 : k + 1 + cs.length + 1 ≤ w.length := by simp at hk; omega
      rw [show (c :: cs).length + 1 = cs.length + 1 + 1 from rfl, run_succ]
      rw [step_work w k hk' hle L ((c :: cs) ++ rest) x hx]
      simp only [List.cons_append, List.headD_cons, List.tail_cons]
      rw [ih (k + 1) hk2 (w[k]'hk' :: L) c rest hc hcs]
      have hst : st w ((k + 1) + cs.length + 1) = st w (k + (cs.length + 1) + 1) := by
        rw [show (k + 1) + cs.length + 1 = k + (cs.length + 1) + 1 from by omega]
      have hdk : w.drop k = w[k]'hk' :: w.drop (k + 1) := List.drop_eq_getElem_cons hk'
      have htake : (w.drop k).take (cs.length + 1 + 1)
          = w[k]'hk' :: (w.drop (k + 1)).take (cs.length + 1) := by
        rw [hdk, show cs.length + 1 + 1 = (cs.length + 1) + 1 from rfl, List.take_succ_cons]
      rw [hst, htake, List.reverse_cons, List.append_assoc]
      rfl

/-! ## 定理 1：正常覆盖 -/

/-- **正常覆盖**：右带 `pre`（`|pre| + 1 = |w|`）全非空白、读头 `x` 非空白，
走 `w.length` 步后进 accept，左带 = `w.reverse ++ L`，读头空白，右带清空。 -/
theorem owFin_run (w : List LSym) (L : List LSym) (x : LSym) (pre : List LSym)
    (hlen : pre.length + 1 = w.length) (hx : x ≠ obF)
    (hpre : ∀ c ∈ pre, c ≠ obF) :
    (owFin w).run w.length ⟨st w 0, L, x, pre⟩
      = ⟨st w w.length, w.reverse ++ L, obF, []⟩ := by
  have hk : 0 + pre.length + 1 ≤ w.length := by omega
  have hrun : (owFin w).run w.length ⟨st w 0, L, x, pre⟩
      = (owFin w).run (pre.length + 1) ⟨st w 0, L, x, pre⟩ :=
    congrArg (fun n => (owFin w).run n ⟨st w 0, L, x, pre⟩)
      (show w.length = pre.length + 1 from by omega)
  rw [hrun]
  have hrc := run_cells w pre 0 hk L x [] hx hpre
  have htake : (w.drop 0).take (pre.length + 1) = w := by
    rw [List.drop_zero, hlen, List.take_length]
  have hst : st w (0 + pre.length + 1) = st w w.length := by
    rw [show 0 + pre.length + 1 = w.length from by omega]
  rw [htake, hst] at hrc
  simpa using hrc

/-! ## 定理 2：覆盖区逐格 = `w` -/

/-- 把配置摊平成「整条带子」（左带是近端优先，故先反转）。 -/
def tapeView {Q Γ : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- **内容定理**：覆盖后整条带子 = `L.reverse ++ w ++ [obF]` —— 原区域 `L.reverse ++ x :: pre`
被逐格改写成 `L.reverse ++ w`，一格不多一格不少，其余原样。 -/
theorem owFin_content (w : List LSym) (L : List LSym) (x : LSym) (pre : List LSym)
    (hlen : pre.length + 1 = w.length) (hx : x ≠ obF)
    (hpre : ∀ c ∈ pre, c ≠ obF) :
    tapeView ((owFin w).run w.length ⟨st w 0, L, x, pre⟩)
      = L.reverse ++ w ++ [obF] := by
  rw [owFin_run w L x pre hlen hx hpre]
  simp [tapeView, List.reverse_append, List.append_assoc]

/-! ## 定理 3：撞空白 ⇒ reject（部分写） -/

/-- **撞空白**：`w = a ++ b`，`b ≠ []`，`|a| = |pre| + 1`，前段全非空白，
下一格是空白 ⇒ 走 `|pre| + 2` 步后进 reject（`w.length + 1`）。

部分写：已写的 `a` 留在左带（`a.reverse ++ L`），读头停在撞空白那格上（`head = obF`），
右带 `post` 原样保留 —— 不回滚、不擦除。 -/
theorem owFin_blank (a b : List LSym) (L : List LSym) (x : LSym) (pre post : List LSym)
    (hlen : a.length = pre.length + 1) (hb : b ≠ []) (hx : x ≠ obF)
    (hpre : ∀ c ∈ pre, c ≠ obF) :
    (owFin (a ++ b)).run (pre.length + 2)
        ⟨st (a ++ b) 0, L, x, pre ++ obF :: post⟩
      = ⟨st (a ++ b) ((a ++ b).length + 1), a.reverse ++ L, obF, post⟩ := by
  have hk : 0 + pre.length + 1 ≤ (a ++ b).length := by
    rw [List.length_append]
    omega
  have hbpos : 0 < b.length := List.length_pos_iff.mpr hb
  have hlt : pre.length + 1 < (a ++ b).length := by
    rw [List.length_append, ← hlen]
    omega
  have hle : pre.length + 1 ≤ (a ++ b).length + 1 := by omega
  rw [show pre.length + 2 = (pre.length + 1) + 1 from rfl,
    TM.run_add (m := pre.length + 1) (n := 1)]
  rw [run_cells (a ++ b) pre 0 hk L x (obF :: post) hx hpre]
  rw [run_one]
  have htake : ((a ++ b).drop 0).take (pre.length + 1) = a := by
    rw [List.drop_zero, ← hlen, List.take_left]
  have hst : st (a ++ b) (0 + pre.length + 1) = st (a ++ b) (pre.length + 1) := by
    rw [show 0 + pre.length + 1 = pre.length + 1 from by omega]
  rw [htake, hst]
  simp only [List.headD_cons, List.tail_cons]
  rw [step_blank (a ++ b) (pre.length + 1) hlt hle (a.reverse ++ L) post]

/-! ## 定理 4：良形（停机态是 `stay` 自环） -/

theorem owFin_wf (w : List LSym) : SeqTM.WF (owFin w) := by
  intro q a hq
  rcases hq with rfl | rfl
  · exact δ_halt w _ a (by simp [owFin, st])
  · exact δ_halt w _ a (by simp [owFin, st])

/-! ## 小测（`decide`） -/

/-- 正常覆盖：`[d1,d2]` 覆盖读头格 + 下一格，左带变 `[d2,d1]`，进 accept。 -/
example :
    (owFin [LSym.data 1, LSym.data 2]).run 2
        ⟨st [LSym.data 1, LSym.data 2] 0, [], LSym.data 5, [LSym.data 6]⟩
      = ⟨st [LSym.data 1, LSym.data 2] 2, [LSym.data 2, LSym.data 1], obF, []⟩ := by
  decide

/-- 撞空白（部分写）：写第 2 格时撞空白 ⇒ reject（`w.length+1 = 4`），`d1` 留在左带。 -/
example :
    (owFin [LSym.data 1, LSym.data 2, LSym.data 3]).run 2
        ⟨st [LSym.data 1, LSym.data 2, LSym.data 3] 0, [], LSym.data 7, [obF]⟩
      = ⟨st [LSym.data 1, LSym.data 2, LSym.data 3] 4, [LSym.data 1], obF, []⟩ := by
  decide

end OverwriteFin

end PvsNP
