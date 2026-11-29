import PvsNP.SelfRefSem
import PvsNP.Materialize

/-!
# T9 · `hsem` 缺件 1：编码路线到底能拿到多少（`enumEnc_run` / `hsem_of_encoding`）

## 判断（先说结论）

问题：`hsem` 的枚举初值 —— 即 `EnumLoop.loopTM` 要求的「在家」形
`homeAt (Sum.inl B.start) (0^m)`（`left = [none]`，头在候选最低位）—— 能不能用
「编进输入」路线拿到？

**答：形状能，一步就拿到；但 `hsem` 要的那句话拿不到。** 分两条：

* **正面（新，本条是本轮主要收获）**：`no_free_init` 说 `init x ≠ homeAt q bs`，
  T7 因此判「枚举初值必须另造前置机」。其实前置机**只有 1 步**：
  把位置 0 那格抹成空白再右移（`eraseTM`），就正好是 `homeAt`
  （`eraseTM_run_cons`）。所以「`[none]` 拿不到」这个障碍是**假的** ——
  它只是「`init` 不给」，而**输入多带一个 dummy 符号就给了**。
* **反面（`hsem` 的真实卡点）**：那一步抹掉的正是输入的**第一个符号**。
  `homeAt q bs` 的候选区 `bs` 必须紧贴 `left = [none]` 之后，也就是从**位置 1**
  开始，且它**只能来自输入**（机器从空白长不出来，见 §4）。
  于是「左边是 `[none]`」+「候选区是 `0^m`（`m = q.eval n`）」两条同时要，
  输入就得写成 `false :: 0^m` —— 此时 `x` 本体没了，而 `hsem` 是
  `∀ x, M.run (T x) (M.init x)`：字面吃 `x`。
  唯一合法替代是**把 `0^m` 从右带长出来**（`padTM` 派，`k = m` 变长 ⇒ 仍需
  T8 记的那台外循环机）。编码路线**省不掉**它，只是把「materialize k 份」
  这个任务换成「n 格右移 / 变长追加」。

于是本文件交付：
1. `sliceLang_length_only`：`sliceLang j q` 只依赖 `|x|`（编码路线合法的根据）；
2. `hsem_of_encoding`：编码路线的**准确**形式 —— 设备在 `init (false :: x)` 上跑通
   ⟺ `hsem`，账就是 `List.tail`（一步不改内容）；
3. `block_free_via_encoding`：`0^m` 那块「机器造不出来」的部分，编进输入后是 `T = 1`
   （引 `Materialize.materialize_via_encoding` 的同一台 `idTM`）；
4. `eraseTM` + `enumEnc_run`：编码路线版枚举起点，**1 步**从 `init (false :: 0^m)`
   落到 `loopTM` 的在家形 —— 因此 `loop_decides` 可以原样接上。

判据：零 sorry；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（§5 逐条 `#print axioms`）。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace SelfRefEnum

open TM
open Polynomial
open PvsNP.CollapseFinal

/-! ## 1. `sliceLang` 只依赖长度（编码路线为什么「几乎」合法） -/

/-- **长度决定成员资格**：`x ∈ sliceLang j q` 只看 `|x|`。
证明是抄 `mem_sliceLang_iff_exists_otm` 的显式形式：两边都是
`∃ y, |y| = q.eval |x| ∧ OtmAccept j y`，长度相同则逐字相同。 -/
theorem sliceLang_length_only (j : ℕ) (q : ℕ[X]) {x y : List Bool}
    (h : x.length = y.length) :
    (x ∈ sliceLang j q ↔ y ∈ sliceLang j q) := by
  rw [SelfRefSem.mem_sliceLang_iff_exists_otm j q x,
      SelfRefSem.mem_sliceLang_iff_exists_otm j q y, h]

/-! ## 2. 编码路线的**准确**形式：`init (false :: x)` ⟹ `hsem`

`hsem` 的输入是裸 `x`。编码路线（§3/§4）只能在 `init (dummy :: x)` 上跑。
差的就是 `List.tail`，而且这是**无损**的：不改内容、不改步数，只换喂进去的串。 -/

/-- **编码路线版 `hsem`（真定理，零假设）**：若一台机在 `init (false :: x)` 上跑
`T` 步接受 ⟺ `x.tail ∈ sliceLang j q`（编码机自己知道要减一个 dummy），
那么同一台机、同一个步数函数在 `false :: x` 上就**恰好**决定 `x ∈ sliceLang j q`。
`(false :: x).tail = x` 是 `List.tail_cons`，一字不差。 -/
theorem hsem_of_encoding (j : ℕ) (q : ℕ[X]) {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ)
    (h : ∀ w, w ≠ [] →
      ((M.run (T w) (M.init w)).state = M.accept ↔ w.tail ∈ sliceLang j q)) :
    ∀ x, ((M.run (T (false :: x)) (M.init (false :: x))).state = M.accept)
      ↔ x ∈ sliceLang j q := by
  intro x
  simpa using h (false :: x) (by simp)

/-- 与 `hsem` 的逐字形式对齐：`SelfRefSem.HSem` 只差「输入被编码过一次」。 -/
example (j : ℕ) (q : ℕ[X]) {k K : ℕ} (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    (h : ∀ w, w ≠ [] →
      ((M.run (T w) (M.init w)).state = M.accept ↔ w.tail ∈ sliceLang j q)) :
    ∀ x, ((M.run (T (false :: x)) (M.init (false :: x))).state = M.accept)
      ↔ x ∈ sliceLang j q :=
  hsem_of_encoding j q M T h

/-! ## 3. 那块 `0^m`：编进输入就是 `T = 1`

缺件 1 的一半（`NOTES_T8_MATERIALIZE` §5.1）是「机器把 `1^m` 长成 k 份」。
编进输入的路线下这一半是零成本 —— 同一台恒等机 `idTM`，`T = 1`。 -/

/-- **编码路线把块送上门**：`m ≥ 1` 时存在 `T = 1` 的机器，跑完后带子上
有一整段 `some true ^ m`（`tab`/`rest` 是它左右剩下的任意东西——
`ComputesMLayer` 只要求「以块开头」，本定理给的是更强的「整条带就是这块」）。 -/
theorem block_free_via_encoding (m : ℕ) (hm : 1 ≤ m) :
    ∃ (T : ℕ) (M : TM (Fin 1) (Option Bool)) (tab rest : List (Option Bool)),
      T = 1 ∧
      Materialize.tcont (M.run T (M.init (List.replicate m true)))
        = List.replicate m (some true) ++ tab ++ rest := by
  refine ⟨1, Materialize.idTM, [], [], rfl, ?_⟩
  rw [Materialize.idTM_run_content m hm]
  simp

/-- **一般形**：`idTM` 一步不动就停，内容原样 —— 所以任意非空输入 `x` 都被原样留在带上。
（引 `Materialize.init_content`；`idTM.inp = some`。） -/
theorem idTM_content_any (x : List Bool) (hx : x ≠ []) :
    Materialize.tcont (Materialize.idTM.run 1 (Materialize.idTM.init x)) = x.map some := by
  have hstep : Materialize.idTM.step (Materialize.idTM.init x)
      = Materialize.idTM.init x := TM.step_of_halted _ (Materialize.idTM_halted _)
  rw [show Materialize.idTM.run 1 (Materialize.idTM.init x) = Materialize.idTM.init x
    from hstep]
  exact Materialize.init_content Materialize.idTM x hx

/-- 同上，落到「零」的候选区（`0^m`，枚举起点要的就是这个，`loop_decides` 的初值）。 -/
theorem block_false_via_encoding (m : ℕ) (hm : 1 ≤ m) :
    ∃ (T : ℕ) (M : TM (Fin 1) (Option Bool)) (tab rest : List (Option Bool)),
      T = 1 ∧
      Materialize.tcont (M.run T (M.init (List.replicate m false)))
        = List.replicate m (some false) ++ tab ++ rest := by
  refine ⟨1, Materialize.idTM, [], [], rfl, ?_⟩
  rw [idTM_content_any (List.replicate m false) (by
    intro h; have := List.length_replicate (a := false) (n := m); rw [h] at this; simp at this; omega)]
  simp

/-! ## 4. 枚举起点：1 步就到（`enumEnc_run`）

`loopTM` 要的是 `homeAt (Sum.inl B.start) bs`：`left = [none]`、头在候选最低位。
`init` 给的是 `left = []`。中间只差**一步**：把位置 0 抹成空白、右移。
代价是位置 0 原来那个符号（一个 dummy）被吃掉 —— 这正是编码路线要的那个 dummy。 -/

/-- 一步「抹空白并右移」的机器。状态嵌在 `Q ⊕ Fin 6` 里（与 `loopTM` 同型），
`start = Sum.inl q`，`accept/reject` 取 `Sum.inr 2/4`（`loopTM` 的两个出口，
永不被这 1 步走到）。 -/
def eraseTM {Q : Type} (q : Q) : TM (Q ⊕ Fin 6) (Option Bool) where
  start := Sum.inl q
  accept := Sum.inr 2
  reject := Sum.inr 4
  blank := none
  inp := some
  δ := fun _ _ => (Sum.inl q, none, Dir.right)

namespace Erase

variable {Q : Type} [DecidableEq Q]

/-- `eraseTM` 一步：`⟨q, [], some b, pack bs⟩ ↦ ⟨q, [none], 头, 尾⟩ = homeAt q bs`。 -/
theorem eraseTM_step (q : Q) (b : Bool) (bs : List Bool) :
    (eraseTM q).step ⟨Sum.inl q, [], some b, PvsNP.Count.pack bs⟩
      = EnumLoop.homeAt (Sum.inl q) bs := by
  have hnh : ¬ (eraseTM q).halted ⟨Sum.inl q, [], some b, PvsNP.Count.pack bs⟩ := by
    simp [TM.halted, eraseTM]
  rw [TM.step, if_neg hnh]
  cases bs with
  | nil => rfl
  | cons b' bs' => rfl

/-- **编码路线版枚举起点（1 步）**：输入 `b :: bs`，一步后正好是 `loopTM`
要求的 `homeAt (Sum.inl q) bs`。 -/
theorem eraseTM_run_cons (q : Q) (b : Bool) (bs : List Bool) :
    (eraseTM q).run 1 ((eraseTM q).init (b :: bs))
      = EnumLoop.homeAt (Sum.inl q) bs := by
  have hinit : (eraseTM q).init (b :: bs)
      = ⟨Sum.inl q, [], some b, PvsNP.Count.pack bs⟩ := rfl
  rw [hinit]
  exact eraseTM_step q b bs

end Erase

/-- **`enumEnc_run`（编码路线版枚举起点）**：把 `false :: 0^m` 当输入，
`eraseTM` **1 步**落到 `loopTM` 的在家形 `homeAt (Sum.inl B.start) (0^m)`。
⇒ `EnumLoop.loop_decides` 可以原样接在这条后面（它正是从这个格局出发的）。 -/
theorem enumEnc_run {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (m : ℕ) :
    (eraseTM B.start).run 1 ((eraseTM B.start).init (false :: List.replicate m false))
      = EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false) :=
  Erase.eraseTM_run_cons B.start false (List.replicate m false)

/-! ## 5. 判死的部分：为什么「字面 `hsem`」用不上这条路

`no_free_init`（T7）说 `init` 拿不到在家形。§4 说**补一个 dummy 符号就拿到了**。
但拿到的代价是位置 0 那个符号被抹掉，而 `init (x)` 的位置 0 装的正是 `x` 的第一个符号。
把它抹掉 = 输入变成 `x.tail`；要留住 `x` 就必须先把 `x` 整体右移一格
（`left = [none]` 要求候选区从位置 1 起）。于是：

* 「左边空白」这条：**免费**（1 步，dummy 换空白）；
* 「候选区 `0^(q.eval n)` 落在位置 1」这条：**不免费** —— 它要求
  (i) 把 `x`（n 格）挪到右边去，或 (ii) 直接把 `x` 丢掉只留 `n`；
  两者都不是「编进输入」能给的，因为输入的字母表只有 `Bool`
  （`inp : Bool → some _`，永远写不出 `none`），所以**空白格只能由机器自己写**，
  而机器写得出的位置只有「已经走过的地方」，写的过程就是 T8 记的那台
  变长追加 / 移位机。

下面把「输入字母表写不出空白」与「`init` 左文恒空」两条写成本文件的**引用式**陈述
（不重证，直接引 `Materialize` / `SelfRefSem`），并在 NOTES 里给剩余规格。 -/

/-- 输入字母表：`init` 的头部与右文全是 `some _`（输入符号经 `inp = some` 上来）。 -/
theorem init_head_not_blank (m : ℕ) :
    ((EnumLoop.loopTM (Materialize.idTM)).init (List.replicate (m + 1) false)).head
      = some false := by
  rfl

/-- `init` 左文恒 `[]`（引 `Materialize.init_left_nil`，一行）。 -/
theorem init_left_nil' (m : ℕ) :
    ((EnumLoop.loopTM (Materialize.idTM)).init (List.replicate m false)).left = [] :=
  Materialize.init_left_nil _ _

/-- `init` 不是在家形（引 `SelfRefSem.no_free_init`）：
`[none]` 那条左文只能靠机器自己长出来。 -/
theorem init_ne_home {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (bs : List Bool) :
    (EnumLoop.loopTM B).init (List.replicate m false)
      ≠ EnumLoop.homeAt (Sum.inl B.start) bs :=
  SelfRefSem.no_free_init B _ bs

/-- 收束：`enumEnc_run` 与「字面 `hsem`」之间那一步，就是 `hsem_of_encoding`
里的 `List.tail`；而它要成立，输入必须**已经有** `x` 本体 —— 编码路线给不了。 -/
example (X : List Bool) : (false :: X).tail = X := rfl

end SelfRefEnum
end PvsNP

#print axioms PvsNP.SelfRefEnum.sliceLang_length_only
#print axioms PvsNP.SelfRefEnum.hsem_of_encoding
#print axioms PvsNP.SelfRefEnum.block_free_via_encoding
#print axioms PvsNP.SelfRefEnum.block_false_via_encoding
#print axioms PvsNP.SelfRefEnum.Erase.eraseTM_step
#print axioms PvsNP.SelfRefEnum.Erase.eraseTM_run_cons
#print axioms PvsNP.SelfRefEnum.enumEnc_run
#print axioms PvsNP.SelfRefEnum.init_head_not_blank
#print axioms PvsNP.SelfRefEnum.init_left_nil'
#print axioms PvsNP.SelfRefEnum.init_ne_home
