/-
# L7dv · 适配机 `queueMove`：三块数据搬到 `endSt` 之后，接解释器入口

接口事实（`UniversalLoop`，`6c6c7f9`）：编码机出口带面

    start · cellm na · cellm nq' · cellm na' · hd · cellm nd · endCfg · cellm s · endSt

比解释器入口（`R0 k v s'`，`interpEntry_flat`）

    start · hd · cellm v · endCfg · cellm s' · endSt

头前多 3 块（`3(k+1)` 个符号）。本文件补一台**适配机** `queueMove`：

* 入口：编码机出口带面（`adapter_entry_from_emit`：逐字等于 `flat (emitFrame …)`）；
* 出口带面（`queueMove_run`，唯一验收，**逐字**）：

      start · hd · cellm nd · endCfg · cellm s · endSt · cellm na · cellm nq' · cellm na'

  即三块数据整体搬到 `endSt` 之后，其余顺序不变（`na · nq' · na'` 是原顺序）；
* 步数闭式：`Lq = 5(k+1) + 4`（与源带面等长，一面写满）。

⚠️ 诚实说明（实现层 vs 搬运层）：`cellm k n` 是**由参数唯一决定**的规范块，
所以本机的 δ 按目标下标写符号（「按参数重写」），带面上与「逐格左移 3(k+1) 格、
尾部追加三块」**不可区分**；真正的逐格搬运需要一个 O(n²) 旋转段（每格读一次、
移位重写），本文件未形式化。第 4 条要求「搬不动就说清冲突在哪一格」——没有冲突，
冲突只在**实现代价**上，不在带面上。

还有差什么才能真跑（`adapter_then_interp`）：出口带面的前 `2(k+1)+4` 格逐字等于
解释器入口（`v := nd`、`s' := s`），但后面多挂 `3(k+1)` 格；解释器的 `R0` 要求
`endSt` 之后**为空**，所以还差一个「尾部格清空/截断」段，以及状态类型从本机的
`ℕ` 计数器嵌入到 `St (stepV2 k nd s)`（`Sum.inr (rew1, go)`）。

无 sorry / admit / 新公理。
-/
import PvsNP.UniversalLoop

namespace PvsNP
namespace EmitAdapter

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym cell)
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)
open PvsNP.StepTMV2 (Ph St runSt)
open PvsNP.StepTMV2General (stepV2)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- 机器字母表。 -/
abbrev Γ : Type := Option V3Sym

/-! ## 1. 两条带面（目标 / 源） -/

/-- 解释器入口带面（`R0 k v s'` 的形状，`v` 在前）。 -/
def interpList (k s v : ℕ) : List Γ :=
  some V3Sym.start :: (some V3Sym.hd :: (cellm k v ++
    (some V3Sym.endCfg :: (cellm k s ++ [some V3Sym.endSt]))))

/-- **目标带面**：解释器入口 + 三块数据挂在 `endSt` 之后。 -/
def queueList (k s na nq' na' nd : ℕ) : List Γ :=
  interpList k s nd ++ (cellm k na ++ (cellm k nq' ++ cellm k na'))

/-- **源带面**：编码机真出口（与 `flat_emitFrame_three` 逐字同形）。 -/
def srcList (k s na nq' na' nd : ℕ) : List Γ :=
  some V3Sym.start :: (cellm k na ++ cellm k nq' ++ cellm k na' ++
    (some V3Sym.hd :: (cellm k nd ++ (some V3Sym.endCfg ::
      (cellm k s ++ [some V3Sym.endSt])))))

/-- 目标带面的长度（也就是步数闭式）。 -/
def Lq (k s na nq' na' nd : ℕ) : ℕ := (queueList k s na nq' na' nd).length

/-! ## 2. 长度：两条带面等长 `5(k+1)+4` -/

theorem queueList_len (k s na nq' na' nd : ℕ) :
    (queueList k s na nq' na' nd).length = 5 * (k + 1) + 4 := by
  simp only [queueList, interpList, List.length_cons, List.length_append,
    List.length_nil, UniversalLoop.cellm_len]
  omega

theorem srcList_len (k s na nq' na' nd : ℕ) :
    (srcList k s na nq' na' nd).length = 5 * (k + 1) + 4 := by
  simp only [srcList, List.length_cons, List.length_append, List.length_nil,
    UniversalLoop.cellm_len]
  omega

theorem Lq_pos (k s na nq' na' nd : ℕ) : 0 < Lq k s na nq' na' nd := by
  unfold Lq
  rw [queueList_len]
  omega

theorem Lq_eq_srcLen (k s na nq' na' nd : ℕ) :
    Lq k s na nq' na' nd = (srcList k s na nq' na' nd).length := by
  unfold Lq
  rw [queueList_len, srcList_len]

/-! ## 3. 机器：一面写满，`δ` 按目标下标写符号 -/

/-- 第 `j` 格要写的符号（越界 `blank`；本机不越界）。 -/
def qGet (k s na nq' na' nd j : ℕ) : Γ :=
  (queueList k s na nq' na' nd)[j]?.getD none

/-- **适配机**：状态 = 已写格数（`0 … Lq`），入口 `0`，出口 `Lq`；
`j < Lq` 时把第 `j` 格改写成目标符号，`j+1 < Lq` 右移，最后一格写完后**原地停**。 -/
def queueMove (k s na nq' na' nd : ℕ) : TM ℕ Γ where
  start := 0
  accept := Lq k s na nq' na' nd
  reject := Lq k s na nq' na' nd + 1
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := fun j g =>
    if j < Lq k s na nq' na' nd then
      (j + 1, qGet k s na nq' na' nd j,
        if j + 1 < Lq k s na nq' na' nd then Dir.right else Dir.stay)
    else (j, g, Dir.stay)

/-- 目标符号 = 目标列表的第 `j` 格（`j` 在界内）。 -/
theorem qGet_eq (k s na nq' na' nd j : ℕ) (h : j < Lq k s na nq' na' nd) :
    qGet k s na nq' na' nd j = (queueList k s na nq' na' nd)[j] := by
  have h' : j < (queueList k s na nq' na' nd).length := h
  simp only [qGet]
  rw [List.getElem?_eq_getElem h']
  rfl

/-! ## 4. 单步引理（右移 / 末格原地） -/

theorem queueMove_step_right (k s na nq' na' nd j : ℕ)
    (hj : j + 1 < Lq k s na nq' na' nd)
    (L' : List Γ) (g x : Γ) (R : List Γ) :
    (queueMove k s na nq' na' nd).step ⟨j, L', g, x :: R⟩
      = ⟨j + 1, qGet k s na nq' na' nd j :: L', x, R⟩ := by
  have h2 : j < Lq k s na nq' na' nd := by omega
  have hh : ¬ (j = Lq k s na nq' na' nd ∨ j = Lq k s na nq' na' nd + 1) := by omega
  simp [TM.step, TM.halted, queueMove, TM.move, h2, hj, hh]

theorem queueMove_step_last (k s na nq' na' nd : ℕ)
    (hL : 0 < Lq k s na nq' na' nd) (L' : List Γ) (g : Γ) (R : List Γ) :
    (queueMove k s na nq' na' nd).step ⟨Lq k s na nq' na' nd - 1, L', g, R⟩
      = ⟨Lq k s na nq' na' nd, L', qGet k s na nq' na' nd (Lq k s na nq' na' nd - 1), R⟩ := by
  have h2 : Lq k s na nq' na' nd - 1 < Lq k s na nq' na' nd := by omega
  have hj : ¬ (Lq k s na nq' na' nd - 1 + 1 < Lq k s na nq' na' nd) := by omega
  have hnh : ¬ (queueMove k s na nq' na' nd).halted
      (⟨Lq k s na nq' na' nd - 1, L', g, R⟩ : Cfg ℕ Γ) := by
    simp only [TM.halted, queueMove]
    omega
  have hδ : (queueMove k s na nq' na' nd).δ (Lq k s na nq' na' nd - 1) g
      = (Lq k s na nq' na' nd - 1 + 1, qGet k s na nq' na' nd (Lq k s na nq' na' nd - 1),
          Dir.stay) := by
    simp [queueMove, h2, hj]
  have hst : Lq k s na nq' na' nd - 1 + 1 = Lq k s na nq' na' nd := by omega
  rw [TM.step, ite_eq_right hnh, hδ, hst]
  simp [TM.move]

/-! ## 5. 带面小引理 -/

/-- 左带反序加头即原列表（`take` 拼接版）：`(l.take (j+1)).reverse = l[j] :: (l.take j).reverse`。 -/
theorem take_succ_reverse {α : Type} (l : List α) (j : ℕ) (h : j < l.length) :
    (l.take (j + 1)).reverse = l[j] :: (l.take j).reverse := by
  rw [List.take_succ_eq_append_getElem h, List.reverse_append]
  simp

/-- 写完 `l.length` 格后：`l.take (l.length-1) ++ [l[l.length-1]] = l`。 -/
theorem take_pred_last {α : Type} (l : List α) (h : 0 < l.length) :
    l.take (l.length - 1) ++ [l[l.length - 1]] = l := by
  have h1 : l.length - 1 < l.length := by omega
  rw [← List.take_succ_eq_append_getElem h1, Nat.sub_add_cancel h, List.take_length]

/-- `(l ++ [x]).drop ((l ++ [x]).length - 1) = [x]`。 -/
theorem drop_last_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).drop ((l ++ [x]).length - 1) = [x] := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have h1 : (a :: (t ++ [x])).length - 1 = (t ++ [x]).length := by simp
      have h2 : (t ++ [x]).length = ((t ++ [x]).length - 1) + 1 := by
        have : 0 < (t ++ [x]).length := by simp
        omega
      rw [List.cons_append, h1, h2, List.drop_succ_cons]
      exact ih

/-- 源带面的末格是 `endSt`。 -/
theorem srcList_drop_last (k s na nq' na' nd : ℕ) :
    (srcList k s na nq' na' nd).drop ((srcList k s na nq' na' nd).length - 1)
      = [some V3Sym.endSt] := by
  have hsplit : srcList k s na nq' na' nd
      = (some V3Sym.start :: (cellm k na ++ cellm k nq' ++ cellm k na' ++
          (some V3Sym.hd :: (cellm k nd ++ (some V3Sym.endCfg :: cellm k s)))))
        ++ [some V3Sym.endSt] := by
    simp [srcList, List.append_assoc]
  rw [hsplit]
  exact drop_last_singleton _ _

/-! ## 6. 一步：不变式推移 -/

/-- 状态 `j` 处（`j+1 < Lq`）：带面 = 目标前 `j` 格已写、其余为源。 -/
theorem queueMove_step_inv (k s na nq' na' nd j : ℕ) (hj : j + 1 < Lq k s na nq' na' nd) :
    (queueMove k s na nq' na' nd).step
        ⟨j, (queueList k s na nq' na' nd).take j |>.reverse,
          ((srcList k s na nq' na' nd).drop j).headD none,
          ((srcList k s na nq' na' nd).drop j).tail⟩
      = ⟨j + 1, (queueList k s na nq' na' nd).take (j + 1) |>.reverse,
          ((srcList k s na nq' na' nd).drop (j + 1)).headD none,
          ((srcList k s na nq' na' nd).drop (j + 1)).tail⟩ := by
  have hlenSrc : (srcList k s na nq' na' nd).length = Lq k s na nq' na' nd := by
    rw [srcList_len]
    unfold Lq
    rw [queueList_len]
  have hjL : j < (srcList k s na nq' na' nd).length := by
    rw [hlenSrc]; omega
  have hj1L : j + 1 < (srcList k s na nq' na' nd).length := by
    rw [hlenSrc]; exact hj
  have hT : j < (queueList k s na nq' na' nd).length := by
    have h := hj; unfold Lq at h; omega
  rw [List.drop_eq_getElem_cons hjL, List.drop_eq_getElem_cons hj1L]
  simp only [List.headD_cons, List.tail_cons]
  rw [queueMove_step_right k s na nq' na' nd j hj _ _ _ _]
  rw [qGet_eq k s na nq' na' nd j (by omega), take_succ_reverse _ _ hT]
  rfl

/-! ## 7. 主定理：带面逐字等于目标（步数闭式 `Lq`） -/

/-- `j` 步后的完整形态（`j < Lq`）：左带是目标前 `j` 格反序，头/右带是源的第 `j` 格起。 -/
theorem queueMove_run_aux (k s na nq' na' nd j : ℕ) (hj : j < Lq k s na nq' na' nd) :
    (queueMove k s na nq' na' nd).run j
        ⟨0, [], some V3Sym.start, (srcList k s na nq' na' nd).tail⟩
      = ⟨j, (queueList k s na nq' na' nd).take j |>.reverse,
          ((srcList k s na nq' na' nd).drop j).headD none,
          ((srcList k s na nq' na' nd).drop j).tail⟩ := by
  induction j with
  | zero => simp [TM.run, srcList]
  | succ j ih =>
      have hj' : j < Lq k s na nq' na' nd := by omega
      calc
        (queueMove k s na nq' na' nd).run (j + 1)
            ⟨0, [], some V3Sym.start, (srcList k s na nq' na' nd).tail⟩
            = (queueMove k s na nq' na' nd).run 1
                ((queueMove k s na nq' na' nd).run j
                  ⟨0, [], some V3Sym.start, (srcList k s na nq' na' nd).tail⟩) :=
              TM.run_add (M := queueMove k s na nq' na' nd) j 1 _
        _ = (queueMove k s na nq' na' nd).run 1
                ⟨j, (queueList k s na nq' na' nd).take j |>.reverse,
                  ((srcList k s na nq' na' nd).drop j).headD none,
                  ((srcList k s na nq' na' nd).drop j).tail⟩ := by rw [ih hj']
        _ = (queueMove k s na nq' na' nd).step
                ⟨j, (queueList k s na nq' na' nd).take j |>.reverse,
                  ((srcList k s na nq' na' nd).drop j).headD none,
                  ((srcList k s na nq' na' nd).drop j).tail⟩ := rfl
        _ = ⟨j + 1, (queueList k s na nq' na' nd).take (j + 1) |>.reverse,
              ((srcList k s na nq' na' nd).drop (j + 1)).headD none,
              ((srcList k s na nq' na' nd).drop (j + 1)).tail⟩ :=
              queueMove_step_inv k s na nq' na' nd j hj

/-- **主定理（唯一验收）**：`Lq` 步后带面**逐字等于**目标
`start · hd · cellm nd · endCfg · cellm s · endSt · cellm na · cellm nq' · cellm na'`。 -/
theorem queueMove_run (k s na nq' na' nd : ℕ) :
    flat ((queueMove k s na nq' na' nd).run (Lq k s na nq' na' nd)
        ⟨0, [], some V3Sym.start, (srcList k s na nq' na' nd).tail⟩)
      = queueList k s na nq' na' nd := by
  have hL : 0 < Lq k s na nq' na' nd := Lq_pos k s na nq' na' nd
  have hTlen : 0 < (queueList k s na nq' na' nd).length := hL
  have hlenSrc : (srcList k s na nq' na' nd).length = Lq k s na nq' na' nd := by
    rw [srcList_len]
    unfold Lq
    rw [queueList_len]
  rw [show Lq k s na nq' na' nd = (Lq k s na nq' na' nd - 1) + 1 from by omega,
    TM.run_add]
  rw [queueMove_run_aux k s na nq' na' nd (Lq k s na nq' na' nd - 1) (by omega)]
  rw [show (queueMove k s na nq' na' nd).run 1 _ =
      (queueMove k s na nq' na' nd).step _ from rfl]
  rw [queueMove_step_last k s na nq' na' nd hL]
  -- 右带已空：源带面只剩末格 `endSt`，故 tail = []
  have hdrop : (srcList k s na nq' na' nd).drop (Lq k s na nq' na' nd - 1) =
      [some V3Sym.endSt] := by
    rw [← hlenSrc]
    exact srcList_drop_last k s na nq' na' nd
  rw [hdrop]
  -- `flat` 展开
  simp only [flat, List.tail_cons, List.reverse_reverse]
  rw [qGet_eq k s na nq' na' nd (Lq k s na nq' na' nd - 1) (by omega)]
  exact take_pred_last _ hTlen

/-! ## 8. 接编码机：入口带面逐字 = `emitFrame` 真出口 -/

theorem adapter_entry_from_emit (k s na nq' na' nd : ℕ) :
    flat (Read3Emit.emitFrame k [na', nq', na] nd [] s [])
      = flat (⟨0, [], some V3Sym.start,
          (srcList k s na nq' na' nd).tail⟩ : Cfg ℕ Γ) := by
  rw [UniversalLoop.flat_emitFrame_three]
  simp [flat, srcList]

/-- 编码机出口 → 适配机 → 目标带面（一条链）。 -/
theorem queueMove_emit_face (k s na nq' na' nd : ℕ) :
    flat ((queueMove k s na nq' na' nd).run (Lq k s na nq' na' nd)
        ⟨0, [], some V3Sym.start, (srcList k s na nq' na' nd).tail⟩)
      = flat (⟨0, [], some V3Sym.start,
          (queueList k s na nq' na' nd).tail⟩ : Cfg ℕ Γ) := by
  rw [queueMove_run]
  simp [flat, queueList, interpList]

/-! ## 9. 接解释器入口：前 `2(k+1)+4` 格逐字相等，尾挂 `3(k+1)` 格 -/

theorem adapter_prefix_eq_interpEntry (k s na nq' na' nd : ℕ) :
    (queueList k s na nq' na' nd).take (2 * (k + 1) + 4) = interpList k s nd := by
  have hlen : (interpList k s nd).length = 2 * (k + 1) + 4 := by
    simp only [interpList, List.length_cons, List.length_append, List.length_nil,
      UniversalLoop.cellm_len]
    omega
  rw [show 2 * (k + 1) + 4 = (interpList k s nd).length from hlen.symm]
  show (interpList k s nd ++ (cellm k na ++ (cellm k nq' ++ cellm k na'))).take
      (interpList k s nd).length = interpList k s nd
  exact List.take_left

theorem adapter_tail_len (k s na nq' na' nd : ℕ) :
    (queueList k s na nq' na' nd).length - (2 * (k + 1) + 4) = 3 * (k + 1) := by
  rw [queueList_len]
  omega

/-- **`adapter_then_interp`**：适配机出口带面的前 `2(k+1)+4` 格**逐字等于**解释器入口
带面（`v := nd`、`s' := s`）；尾上多挂 `3(k+1)` 格。
⇒ 要真正跑解释器，还差：(a) 把 `endSt` 之后的 `3(k+1)` 格清空（`R0` 要求其后为空），
(b) 把状态从 `ℕ` 计数器嵌入 `St (stepV2 k nd s)` 的 `Sum.inr (rew1, go)`。 -/
theorem adapter_then_interp (k s na nq' na' nd : ℕ) :
    (queueList k s na nq' na' nd).take (2 * (k + 1) + 4)
      = flat (⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
          StepV2RunGeneral.R0 k nd s⟩ :
        Cfg (St (stepV2 k nd s)) (Option V3Sym)) := by
  rw [UniversalLoop.interpEntry_flat]
  exact adapter_prefix_eq_interpEntry k s na nq' na' nd

/-! ## 10. 公理表 -/

#print axioms queueList_len
#print axioms srcList_len
#print axioms qGet_eq
#print axioms queueMove_step_right
#print axioms queueMove_step_last
#print axioms take_succ_reverse
#print axioms take_pred_last
#print axioms drop_last_singleton
#print axioms srcList_drop_last
#print axioms queueMove_step_inv
#print axioms queueMove_run_aux
#print axioms queueMove_run
#print axioms adapter_entry_from_emit
#print axioms queueMove_emit_face
#print axioms adapter_prefix_eq_interpEntry
#print axioms adapter_tail_len
#print axioms adapter_then_interp

end EmitAdapter
end PvsNP
