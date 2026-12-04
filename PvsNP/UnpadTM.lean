import PvsNP.PadTM

/-!
# E1'-5 · 定长删除机 `unpadTMConst c`：把 `x ++ 1^c` 变回 `x`

本文件只做一件事：造一台**真的单带 TM**，接收 `padTMConst` 的出口格局
（带内容 `x ++ 1^c`、头在第一格、左文为空），把它变回 `x`：右移到尾部、
删掉 `c` 个 `one`、再回到第一格。步数对称地写成
`2 * |x| + 2 * c`（`c ≥ 2`）。

## 机器怎么走（同款五相，状态数 `c+5`）

字母表沿用 `PadΓ` 六格，输入嵌入沿用 `inp`。状态：
`0` 标记 / `1` 右扫 / `2..c-1` 继续删（写 `z` 右移）/ `c` 删最后一个（写 `z` 停）/
`c+2` 回扫 / `c+3` 接受 / `c+4` 拒绝。

1. **标相**（状态 `0`）：第一格打标记 `m0`/`m1`，右移。
2. **右扫相**（状态 `1`）：见 `i0`/`i1` 右移；见第一个 `one` 就转入删除。
3. **删除相**：每个 `one` 改写为空白 `z`；前 `c-1` 个写右、最后一个**原地**写停，
   这样**不会**多造一格空白（`z` 的数量恰好 `c`）。
4. **回扫相**（状态 `c+2`）：见非标记（`z`/`i0`/`i1`）就左移；见 `m0`/`m1` 就还原并接受。
5. **还原相**（状态 `c+3`）：`m0 ↦ i0`、`m1 ↦ i1`，头停在第一格。

出口格局：`⟨accept, [], inp b, t.map inp ++ replicate c z⟩`，
带内容 `inp b :: (t.map inp ++ z^c)`。物理带上仍留着 `c` 个空白格——单带 zipper
模型里，「走到过右边再回位」的格子必然留在 `right` 里，无法真正缩短表；
所以下面用 `toBools`（把 `z` 丢掉、`i0/i1` 还原成位）度量真正的信息内容：
`toBools 出口内容 = b :: t`，长度 `|x|`。

## 关于任务书里的「出口带长 = `|x|`」（物理带）

做不到，本文件不假装做到：单带 TM 的 zipper 表示里，只要头曾走到第 `|x|+c` 格
再回到第一格，那 `c` 个格子就会以空白 `z` 的形式留在 `right` 里，`content` 的
物理长度必然是 `|x| + c`。因此把「带长 = |x|」落成**解码后**的长度
（`unpadTMConst_decoded_length`），并在文档里写明物理长度是 `|x| + c`。
这与 `PadTM.lean` 里拒绝「`|x|+c+3` 步」是同一种诚实：模型能证的才写。

判据：零 sorry / 零 admit / 零新增 axiom；只新建本文件，不改其它文件。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

namespace PvsNP
namespace UnpadTM

open PadTM

/-! ## §1 状态推进辅助 -/

/-- 「下一个删相状态」`q.val + 1`（溢出取 0，只为定义全；可达分支不会溢出）。 -/
def unxt (c : ℕ) (q : Fin (c + 5)) : Fin (c + 5) :=
  ⟨if q.val + 1 < c + 5 then q.val + 1 else 0, by split <;> omega⟩

/-- 转移表。状态：`0` 标记 / `1` 右扫 / `2..c-1` 删右 / `c` 删停 / `c+2` 回扫 / `c+3` 接受 / `c+4` 拒绝。 -/
def udelta (c : ℕ) (q : Fin (c + 5)) (a : PadΓ) : Fin (c + 5) × PadΓ × Dir :=
  if q.val = 0 then (⟨1, by omega⟩, mark a, Dir.right)
  else if q.val = 1 then
    (if isInput a then (⟨1, by omega⟩, a, Dir.right)
     else if c = 1 then (⟨c + 2, by omega⟩, PadΓ.z, Dir.stay)
     else (⟨2, by omega⟩, PadΓ.z, Dir.right))
  else if q.val = c + 2 then
    (if a = PadΓ.m0 then (⟨c + 3, by omega⟩, PadΓ.i0, Dir.stay)
     else if a = PadΓ.m1 then (⟨c + 3, by omega⟩, PadΓ.i1, Dir.stay)
     else (⟨c + 2, by omega⟩, a, Dir.left))
  else if q.val = c then (⟨c + 2, by omega⟩, PadΓ.z, Dir.stay)
  else if q.val = c + 3 then (q, a, Dir.stay)
  else if q.val = c + 4 then (q, a, Dir.stay)
  else (unxt c q, PadΓ.z, Dir.right)

/-- 定长删除机：`x ++ 1^c ↦ x`，头回第一格。 -/
def unpadTMConst (c : ℕ) : TM (Fin (c + 5)) PadΓ where
  start := ⟨0, by omega⟩
  accept := ⟨c + 3, by omega⟩
  reject := ⟨c + 4, by omega⟩
  blank := PadΓ.z
  inp := inp
  δ := udelta c

/-- 反相机的入口格局（正是 `padTMConst` 的出口带内容，只是换了状态）。 -/
def unpadInit (c : ℕ) (b : Bool) (t : List Bool) : Cfg (Fin (c + 5)) PadΓ :=
  ⟨⟨0, by omega⟩, [], inp b, t.map inp ++ List.replicate c PadΓ.one⟩

/-! ## §2 单步引擎 -/

/-- 状态指标 `< c+3` 的格局一定没停机（接受是 `c+3`、拒绝是 `c+4`）。 -/
theorem not_halted (c : ℕ) (q : Fin (c + 5)) (h : q.val < c + 3)
    (l : List PadΓ) (a : PadΓ) (r : List PadΓ) :
    ¬ (unpadTMConst c).halted ⟨q, l, a, r⟩ := by
  simp only [TM.halted, unpadTMConst]
  rintro (h' | h')
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega
  · have hv := congrArg Fin.val h'
    simp only [Fin.val_mk] at hv
    omega

/-! ### 2.1 `udelta` 逐分支的值 -/

theorem u_δ_zero (c : ℕ) (a : PadΓ) :
    (unpadTMConst c).δ ⟨0, by omega⟩ a = (⟨1, by omega⟩, mark a, Dir.right) := by
  simp [unpadTMConst, udelta]

theorem u_δ_scan (c : ℕ) {a : PadΓ} (ha : isInput a = true) :
    (unpadTMConst c).δ ⟨1, by omega⟩ a = (⟨1, by omega⟩, a, Dir.right) := by
  simp [unpadTMConst, udelta, ha]

theorem isInput_one : isInput PadΓ.one = false := rfl

theorem u_δ_firstdel (c : ℕ) (hc : 2 ≤ c) :
    (unpadTMConst c).δ ⟨1, by omega⟩ PadΓ.one = (⟨2, by omega⟩, PadΓ.z, Dir.right) := by
  have hc1 : ¬ (c = 1) := by omega
  simp [unpadTMConst, udelta, isInput_one, hc1]

theorem u_δ_delmore (c j : ℕ) (h2 : 2 ≤ j) (hlt : j < c) (a : PadΓ) :
    (unpadTMConst c).δ ⟨j, by omega⟩ a = (⟨j + 1, by omega⟩, PadΓ.z, Dir.right) := by
  have h0 : ¬ (j = 0) := by omega
  have h1 : ¬ (j = 1) := by omega
  have hq2 : ¬ (j = c + 2) := by omega
  have hq : ¬ (j = c) := by omega
  have hq3 : ¬ (j = c + 3) := by omega
  have hq4 : ¬ (j = c + 4) := by omega
  have hn : unxt c ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
    simp [unxt, show j + 1 < c + 5 by omega]
  simp [unpadTMConst, udelta, h0, h1, hq2, hq, hq3, hq4, hn]

theorem u_δ_dellast (c : ℕ) (hc : 2 ≤ c) (a : PadΓ) :
    (unpadTMConst c).δ ⟨c, by omega⟩ a = (⟨c + 2, by omega⟩, PadΓ.z, Dir.stay) := by
  have h0 : ¬ (c = 0) := by omega
  have h1 : ¬ (c = 1) := by omega
  have hq2 : ¬ (c = c + 2) := by omega
  simp only [unpadTMConst, udelta, Fin.val_mk]
  rw [if_neg h0, if_neg h1, if_neg hq2, if_pos trivial]

theorem u_δ_ret (c : ℕ) {a : PadΓ} (h : NonMark a) :
    (unpadTMConst c).δ ⟨c + 2, by omega⟩ a = (⟨c + 2, by omega⟩, a, Dir.left) := by
  obtain ⟨h0, h1⟩ := h
  have hq0 : ¬ (c + 2 = 0) := by omega
  have hq1 : ¬ (c + 2 = 1) := by omega
  simp [unpadTMConst, udelta, hq0, hq1, h0, h1]

theorem u_δ_restore_m0 (c : ℕ) :
    (unpadTMConst c).δ ⟨c + 2, by omega⟩ PadΓ.m0 = (⟨c + 3, by omega⟩, PadΓ.i0, Dir.stay) := by
  have hq0 : ¬ (c + 2 = 0) := by omega
  have hq1 : ¬ (c + 2 = 1) := by omega
  simp [unpadTMConst, udelta, hq0, hq1]

theorem u_δ_restore_m1 (c : ℕ) :
    (unpadTMConst c).δ ⟨c + 2, by omega⟩ PadΓ.m1 = (⟨c + 3, by omega⟩, PadΓ.i1, Dir.stay) := by
  have hq0 : ¬ (c + 2 = 0) := by omega
  have hq1 : ¬ (c + 2 = 1) := by omega
  simp [unpadTMConst, udelta, hq0, hq1]

/-! ### 2.2 单步引理 -/

theorem u_step_mark (c : ℕ) (l : List PadΓ) (a : PadΓ) (r : List PadΓ) :
    (unpadTMConst c).step ⟨⟨0, by omega⟩, l, a, r⟩
      = ⟨⟨1, by omega⟩, mark a :: l, r.headD PadΓ.z, r.tail⟩ := by
  have hnh : ¬ (unpadTMConst c).halted ⟨⟨0, by omega⟩, l, a, r⟩ :=
    not_halted c ⟨0, by omega⟩ (by simp only [Fin.val_mk]; omega) l a r
  rw [TM.step, if_neg hnh]
  simp only [u_δ_zero c a]
  cases r <;> simp [TM.move, unpadTMConst]

theorem u_step_scan (c : ℕ) (l : List PadΓ) {a : PadΓ} (ha : isInput a = true)
    (r : List PadΓ) :
    (unpadTMConst c).step ⟨⟨1, by omega⟩, l, a, r⟩
      = ⟨⟨1, by omega⟩, a :: l, r.headD PadΓ.z, r.tail⟩ := by
  have hnh : ¬ (unpadTMConst c).halted ⟨⟨1, by omega⟩, l, a, r⟩ :=
    not_halted c ⟨1, by omega⟩ (by simp only [Fin.val_mk]; omega) l a r
  rw [TM.step, if_neg hnh]
  simp only [u_δ_scan c ha]
  cases r <;> simp [TM.move, unpadTMConst]

theorem u_step_firstdel (c : ℕ) (hc : 2 ≤ c) (l : List PadΓ) (r : List PadΓ) :
    (unpadTMConst c).step ⟨⟨1, by omega⟩, l, PadΓ.one, r⟩
      = ⟨⟨2, by omega⟩, PadΓ.z :: l, r.headD PadΓ.z, r.tail⟩ := by
  have hnh : ¬ (unpadTMConst c).halted ⟨⟨1, by omega⟩, l, PadΓ.one, r⟩ :=
    not_halted c ⟨1, by omega⟩ (by simp only [Fin.val_mk]; omega) l PadΓ.one r
  rw [TM.step, if_neg hnh]
  simp only [u_δ_firstdel c hc]
  cases r <;> simp [TM.move, unpadTMConst]

theorem u_step_delmore (c j : ℕ) (h2 : 2 ≤ j) (hlt : j < c)
    (l : List PadΓ) (a : PadΓ) (r : List PadΓ) :
    (unpadTMConst c).step ⟨⟨j, by omega⟩, l, a, r⟩
      = ⟨⟨j + 1, by omega⟩, PadΓ.z :: l, r.headD PadΓ.z, r.tail⟩ := by
  have hnh : ¬ (unpadTMConst c).halted ⟨⟨j, by omega⟩, l, a, r⟩ :=
    not_halted c ⟨j, by omega⟩ (by simp only [Fin.val_mk]; omega) l a r
  rw [TM.step, if_neg hnh]
  simp only [u_δ_delmore c j h2 hlt a]
  cases r <;> simp [TM.move, unpadTMConst]

theorem u_step_dellast (c : ℕ) (hc : 2 ≤ c) (l : List PadΓ) (a : PadΓ) (r : List PadΓ) :
    (unpadTMConst c).step ⟨⟨c, by omega⟩, l, a, r⟩
      = ⟨⟨c + 2, by omega⟩, l, PadΓ.z, r⟩ := by
  have hlt : c < c + 3 := Nat.lt_add_of_pos_right (by decide : (0 : ℕ) < 3)
  have hnh : ¬ (unpadTMConst c).halted ⟨⟨c, by omega⟩, l, a, r⟩ :=
    not_halted c ⟨c, by omega⟩ (by simpa using hlt) l a r
  rw [TM.step, if_neg hnh]
  simp only [u_δ_dellast c hc a]
  simp [TM.move, unpadTMConst]

theorem u_step_ret (c : ℕ) (l : List PadΓ) {a : PadΓ} (h : NonMark a) (r : List PadΓ) :
    (unpadTMConst c).step ⟨⟨c + 2, by omega⟩, l, a, r⟩
      = ⟨⟨c + 2, by omega⟩, l.tail, l.headD PadΓ.z, a :: r⟩ := by
  have hnh : ¬ (unpadTMConst c).halted ⟨⟨c + 2, by omega⟩, l, a, r⟩ :=
    not_halted c ⟨c + 2, by omega⟩ (by simp only [Fin.val_mk]; omega) l a r
  rw [TM.step, if_neg hnh]
  simp only [u_δ_ret c (a := a) h]
  cases l <;> simp [TM.move, unpadTMConst]

theorem u_step_restore_m0 (c : ℕ) (r : List PadΓ) :
    (unpadTMConst c).step ⟨⟨c + 2, by omega⟩, [], PadΓ.m0, r⟩
      = ⟨⟨c + 3, by omega⟩, [], PadΓ.i0, r⟩ := by
  have hnh : ¬ (unpadTMConst c).halted ⟨⟨c + 2, by omega⟩, [], PadΓ.m0, r⟩ :=
    not_halted c ⟨c + 2, by omega⟩ (by simp only [Fin.val_mk]; omega) [] PadΓ.m0 r
  rw [TM.step, if_neg hnh]
  simp only [u_δ_restore_m0 c]
  simp [TM.move, unpadTMConst]

theorem u_step_restore_m1 (c : ℕ) (r : List PadΓ) :
    (unpadTMConst c).step ⟨⟨c + 2, by omega⟩, [], PadΓ.m1, r⟩
      = ⟨⟨c + 3, by omega⟩, [], PadΓ.i1, r⟩ := by
  have hnh : ¬ (unpadTMConst c).halted ⟨⟨c + 2, by omega⟩, [], PadΓ.m1, r⟩ :=
    not_halted c ⟨c + 2, by omega⟩ (by simp only [Fin.val_mk]; omega) [] PadΓ.m1 r
  rw [TM.step, if_neg hnh]
  simp only [u_δ_restore_m1 c]
  simp [TM.move, unpadTMConst]

/-! ## §3 右扫相（扫过输入位、停在第一个 `one`） -/

theorem u_nonMark_z : NonMark PadΓ.z := ⟨by decide, by decide⟩

theorem u_nonMark_replicate_z (k : ℕ) :
    ∀ x ∈ List.replicate k PadΓ.z, NonMark x := by
  induction k with
  | zero => intro x hx; simp at hx
  | succ k ih =>
      intro x hx
      rw [List.replicate_succ] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact u_nonMark_z
      · exact ih x hx

/-- 把 `replicate (k+1) a` 拆成 `a :: replicate k a`（正向下标）。 -/
theorem u_rep_succ (k : ℕ) (a : PadΓ) :
    List.replicate (k + 1) a = a :: List.replicate k a := List.replicate_succ

/-- 右扫辅助：`⟨L, a, w ++ 1^c⟩`（`a` 与 `w` 都是输入位）跑 `|w| + 1` 步，
头落在第一个 `one` 上，右余 `c-1` 个 `one`。 -/
theorem u_scanU (c : ℕ) (hc1 : 1 ≤ c) (L : List PadΓ) :
    ∀ (w : List PadΓ) (a : PadΓ), isInput a = true →
      (∀ y ∈ w, isInput y = true) →
      (unpadTMConst c).run (w.length + 1)
          ⟨⟨1, by omega⟩, L, a, w ++ List.replicate c PadΓ.one⟩
        = ⟨⟨1, by omega⟩, w.reverse ++ a :: L, PadΓ.one, List.replicate (c - 1) PadΓ.one⟩
  | [], a, ha, _ => by
      rw [show ([].length + 1) = 1 from rfl, PadTM.run_one]
      rw [show ([] : List PadΓ) ++ List.replicate c PadΓ.one = List.replicate c PadΓ.one from rfl]
      rw [show List.replicate c PadΓ.one = PadΓ.one :: List.replicate (c - 1) PadΓ.one from by
            obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
            rw [show k + 1 - 1 = k by omega, List.replicate_succ]]
      rw [u_step_scan c L ha (PadΓ.one :: List.replicate (c - 1) PadΓ.one)]
      simp only [List.headD_cons, List.tail_cons, List.reverse_nil, List.nil_append]
  | x :: w', a, ha, hw => by
      have hx : isInput x = true := hw x (by simp)
      have hw' : ∀ y ∈ w', isInput y = true := fun y hy => hw y (by simp [hy])
      rw [show (x :: w').length + 1 = 1 + (w'.length + 1) by
            simp only [List.length_cons]; omega,
          TM.run_add (m := 1) (n := w'.length + 1), PadTM.run_one,
          show (x :: w') ++ List.replicate c PadΓ.one
              = x :: (w' ++ List.replicate c PadΓ.one) from rfl,
          u_step_scan c L ha (x :: (w' ++ List.replicate c PadΓ.one))]
      simp only [List.headD_cons, List.tail_cons]
      rw [u_scanU c hc1 (a :: L) w' x hx hw']
      simp [List.reverse_cons, List.append_assoc]

/-- **标相 + 右扫相**：从 `unpadInit` 跑 `|t| + 1` 步到「头在第一个 `one`」。 -/
theorem u_scan_phase (c : ℕ) (hc1 : 1 ≤ c) (b : Bool) (t : List Bool) :
    (unpadTMConst c).run (t.length + 1) (unpadInit c b t)
      = ⟨⟨1, by omega⟩, (t.map inp).reverse ++ [mOf b], PadΓ.one,
          List.replicate (c - 1) PadΓ.one⟩ := by
  cases t with
  | nil =>
      rw [show ([].length + 1) = 1 from rfl, PadTM.run_one]
      simp only [unpadInit, List.map_nil, List.nil_append]
      rw [show List.replicate c PadΓ.one = PadΓ.one :: List.replicate (c - 1) PadΓ.one from by
            obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
            rw [show k + 1 - 1 = k by omega, List.replicate_succ]]
      rw [u_step_mark c [] (inp b) (PadΓ.one :: List.replicate (c - 1) PadΓ.one)]
      simp only [mark_inp, List.headD_cons, List.tail_cons, List.reverse_nil, List.nil_append]
  | cons x t' =>
      rw [show (x :: t').length + 1 = 1 + (t'.length + 1) by
            simp only [List.length_cons]; omega,
          TM.run_add (m := 1) (n := t'.length + 1), PadTM.run_one]
      simp only [unpadInit, List.map_cons]
      rw [List.cons_append]
      rw [u_step_mark c [] (inp b) (inp x :: (t'.map inp ++ List.replicate c PadΓ.one))]
      simp only [List.headD_cons, List.tail_cons]
      rw [show mark (inp b) = mOf b from mark_inp b]
      rw [show t'.length + 1 = (t'.map inp).length + 1 by simp]
      rw [u_scanU c hc1 [mOf b] (t'.map inp) (inp x) (isInput_inp x)
            (fun y hy => by
              simp only [List.mem_map] at hy
              obtain ⟨b', _, rfl⟩ := hy
              exact isInput_inp b')]
      simp [List.append_assoc]

/-! ## §4 删除相（把 `c` 个 `one` 改写成 `z`） -/

theorem u_cons_replicate_z (j : ℕ) (hj : 1 ≤ j) :
    PadΓ.z :: List.replicate (j - 1) PadΓ.z = List.replicate j PadΓ.z := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [show j' + 1 - 1 = j' by omega, List.replicate_succ]

/-- 删相辅助：从状态 `j` 起 `k+1` 步（`j + k = c`, `2 ≤ j`）把 `c-j+1` 个 `one` 删净。 -/
theorem u_del_run (c : ℕ) (hc : 2 ≤ c) (L₀ : List PadΓ) (k j : ℕ)
    (h2 : 2 ≤ j) (hk : j + k = c) :
    (unpadTMConst c).run (k + 1)
        ⟨⟨j, by omega⟩, List.replicate (j - 1) PadΓ.z ++ L₀, PadΓ.one,
          List.replicate k PadΓ.one⟩
      = ⟨⟨c + 2, by omega⟩, List.replicate (c - 1) PadΓ.z ++ L₀, PadΓ.z, []⟩ := by
  induction k generalizing j with
  | zero =>
      have hjc : j = c := by omega
      subst j
      rw [show (0 + 1) = 1 from rfl, PadTM.run_one]
      rw [show List.replicate 0 PadΓ.one = ([] : List PadΓ) from rfl]
      rw [u_step_dellast c hc (List.replicate (c - 1) PadΓ.z ++ L₀) PadΓ.one []]
  | succ k ih =>
      have hlt : j < c := by omega
      rw [show (k + 1) + 1 = 1 + (k + 1) by omega,
          TM.run_add (m := 1) (n := k + 1), PadTM.run_one]
      rw [show List.replicate (k + 1) PadΓ.one
            = PadΓ.one :: List.replicate k PadΓ.one from List.replicate_succ]
      rw [u_step_delmore c j h2 hlt (List.replicate (j - 1) PadΓ.z ++ L₀) PadΓ.one
            (PadΓ.one :: List.replicate k PadΓ.one)]
      simp only [List.headD_cons, List.tail_cons]
      rw [show PadΓ.z :: (List.replicate (j - 1) PadΓ.z ++ L₀)
            = List.replicate ((j + 1) - 1) PadΓ.z ++ L₀ from by
            rw [show (j + 1) - 1 = j by omega, ← List.cons_append, u_cons_replicate_z j (by omega)]]
      exact ih (j + 1) (by omega) (by omega)

/-- **删除相**（从状态 `1`、头在第一个 `one` 起，共 `c` 步）。 -/
theorem u_del_total (c : ℕ) (hc : 2 ≤ c) (L₀ : List PadΓ) :
    (unpadTMConst c).run (1 + (c - 2 + 1))
        ⟨⟨1, by omega⟩, L₀, PadΓ.one, List.replicate (c - 1) PadΓ.one⟩
      = ⟨⟨c + 2, by omega⟩, List.replicate (c - 1) PadΓ.z ++ L₀, PadΓ.z, []⟩ := by
  rw [TM.run_add (m := 1) (n := c - 2 + 1), PadTM.run_one]
  rw [show List.replicate (c - 1) PadΓ.one
        = PadΓ.one :: List.replicate (c - 2) PadΓ.one from by
        rw [show c - 1 = (c - 2) + 1 by omega, List.replicate_succ]]
  rw [u_step_firstdel c hc L₀ (PadΓ.one :: List.replicate (c - 2) PadΓ.one)]
  simp only [List.headD_cons, List.tail_cons]
  rw [show PadΓ.z :: L₀ = List.replicate (2 - 1) PadΓ.z ++ L₀ from by simp]
  exact u_del_run c hc L₀ (c - 2) 2 (by omega) (by omega)

/-! ## §5 回扫相 -/

theorem u_walk_run (c : ℕ) (U : List PadΓ) (a : PadΓ) (ha : NonMark a) (R : List PadΓ)
    (M : PadΓ) (hU : ∀ x ∈ U, NonMark x) :
    (unpadTMConst c).run (U.length + 1) ⟨⟨c + 2, by omega⟩, U ++ [M], a, R⟩
      = ⟨⟨c + 2, by omega⟩, [], M, U.reverse ++ a :: R⟩ := by
  induction U generalizing a R with
  | nil =>
      rw [show ([].length + 1) = 1 from rfl, show ([] : List PadΓ) ++ [M] = [M] from rfl,
        PadTM.run_one, u_step_ret c [M] ha R]
      simp
  | cons x U' ih =>
      have hx : NonMark x := hU x (by simp)
      rw [show (x :: U').length + 1 = 1 + (U'.length + 1) by
            simp only [List.length_cons]; omega,
          List.cons_append,
          TM.run_add (m := 1) (n := U'.length + 1), PadTM.run_one,
          u_step_ret c (x :: (U' ++ [M])) ha R]
      simp only [List.tail_cons, List.headD_cons]
      rw [ih x hx (a :: R) (fun y hy => hU y (by simp [hy]))]
      simp [List.append_assoc]

/-! ## §6 解码：把 `PadΓ` 带回成 `Bool`（丢掉空白与填充） -/

/-- 单格解码：`i/m` 带位、`z`/`one` 无信息。 -/
def dec : PadΓ → Option Bool
  | PadΓ.i0 => some false
  | PadΓ.i1 => some true
  | PadΓ.m0 => some false
  | PadΓ.m1 => some true
  | _ => none

/-- 整条带的「信息内容」。 -/
def toBools : List PadΓ → List Bool
  | [] => []
  | a :: l =>
      match dec a with
      | some b => b :: toBools l
      | none => toBools l

@[simp] theorem u_dec_inp (b : Bool) : dec (inp b) = some b := by cases b <;> rfl
@[simp] theorem u_dec_z : dec PadΓ.z = none := rfl

theorem u_toBools_map_inp : ∀ l : List Bool, toBools (l.map inp) = l
  | [] => rfl
  | b :: l => by simp [toBools, u_dec_inp, u_toBools_map_inp l]

theorem u_toBools_replicate_z (k : ℕ) :
    toBools (List.replicate k PadΓ.z) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [toBools, u_dec_z, ih]

theorem u_toBools_append : ∀ (l₁ l₂ : List PadΓ),
    toBools (l₁ ++ l₂) = toBools l₁ ++ toBools l₂
  | [], l₂ => rfl
  | a :: l₁, l₂ => by
      cases h : dec a with
      | none => simp [toBools, h, u_toBools_append l₁ l₂]
      | some b => simp [toBools, h, u_toBools_append l₁ l₂]

/-! ## §7 主定理（`c ≥ 2`）与往返 -/

/-- 走带步数记账：`2(n+1) + 2c = (n+1) + (c + ((n+c) + 1))`。 -/
theorem arithU2 (n k : ℕ) :
    2 * (n + 1) + 2 * (k + 2)
      = (n + 1) + ((1 + ((k + 2) - 2 + 1)) + ((n + (k + 2)) + 1)) := by omega

/-- `replicate k a ++ [a] = replicate (k+1) a`。 -/
theorem u_replicate_append_one (k : ℕ) (a : PadΓ) :
    List.replicate k a ++ [a] = List.replicate (k + 1) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ (n := k), List.cons_append, ih, List.replicate_succ (n := k + 1)]

/-- **主定理**：`unpadInit` 跑 `2 * |x| + 2 * c` 步，`x ++ 1^c ↦ x`（`c` 个 `one` 变 `z`）。 -/
theorem unpadTMConst_run (c : ℕ) (hc : 2 ≤ c) (b : Bool) (t : List Bool) :
    (unpadTMConst c).run (2 * (t.length + 1) + 2 * c) (unpadInit c b t)
      = ⟨⟨c + 3, by omega⟩, [], inp b, t.map inp ++ List.replicate c PadΓ.z⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  rw [arithU2 t.length k]
  rw [TM.run_add (m := t.length + 1)
        (n := (1 + ((k + 2) - 2 + 1)) + ((t.length + (k + 2)) + 1)),
      u_scan_phase (k + 2) (by omega) b t]
  rw [TM.run_add (m := 1 + ((k + 2) - 2 + 1)) (n := (t.length + (k + 2)) + 1)]
  rw [u_del_total (k + 2) (by omega) ((t.map inp).reverse ++ [mOf b])]
  rw [TM.run_add (m := t.length + (k + 2)) (n := 1)]
  rw [show List.replicate ((k + 2) - 1) PadΓ.z ++ ((t.map inp).reverse ++ [mOf b])
        = (List.replicate ((k + 2) - 1) PadΓ.z ++ (t.map inp).reverse) ++ [mOf b] from by
        simp [List.append_assoc]]
  rw [show (t.length + (k + 2))
        = (List.replicate ((k + 2) - 1) PadΓ.z ++ (t.map inp).reverse).length + 1 from by
        rw [List.length_append, List.length_replicate, List.length_reverse, List.length_map]
        omega]
  rw [u_walk_run (k + 2) (List.replicate ((k + 2) - 1) PadΓ.z ++ (t.map inp).reverse) PadΓ.z
        u_nonMark_z [] (mOf b)
        (nonMark_append (u_nonMark_replicate_z ((k + 2) - 1)) nonMark_reverse_map)]
  rw [PadTM.run_one]
  cases b with
  | true =>
      rw [show mOf true = PadΓ.m1 from rfl, u_step_restore_m1]
      simp only [inp, List.reverse_append, List.reverse_reverse, List.reverse_replicate]
      rw [List.append_assoc]
      rw [show List.replicate ((k + 2) - 1) PadΓ.z ++ [PadΓ.z]
            = List.replicate (k + 2) PadΓ.z from by
            rw [u_replicate_append_one, show (k + 2) - 1 + 1 = k + 2 by omega]]
  | false =>
      rw [show mOf false = PadΓ.m0 from rfl, u_step_restore_m0]
      simp only [inp, List.reverse_append, List.reverse_reverse, List.reverse_replicate]
      rw [List.append_assoc]
      rw [show List.replicate ((k + 2) - 1) PadΓ.z ++ [PadΓ.z]
            = List.replicate (k + 2) PadΓ.z from by
            rw [u_replicate_append_one, show (k + 2) - 1 + 1 = k + 2 by omega]]

/-- **物理带长**：`|x| + c`（`c` 个空白格留在尾部，见文件头说明）。 -/
theorem unpadTMConst_run_length (c : ℕ) (hc : 2 ≤ c) (b : Bool) (t : List Bool) :
    (content ((unpadTMConst c).run (2 * (t.length + 1) + 2 * c) (unpadInit c b t))).length
      = (b :: t).length + c := by
  rw [unpadTMConst_run c hc b t]
  simp [content, List.length_append, List.length_replicate]
  omega

/-- **信息内容 = `x`**（解码后完全还原，含顺序）。 -/
theorem unpadTMConst_decoded (c : ℕ) (hc : 2 ≤ c) (b : Bool) (t : List Bool) :
    toBools (content ((unpadTMConst c).run (2 * (t.length + 1) + 2 * c) (unpadInit c b t)))
      = b :: t := by
  rw [unpadTMConst_run c hc b t]
  simp [content, toBools, u_toBools_append, u_toBools_replicate_z, u_toBools_map_inp]

/-- **解码后带长 = `|x|`**（任务书要的「带长」在信息层面的正确表述）。 -/
theorem unpadTMConst_decoded_length (c : ℕ) (hc : 2 ≤ c) (b : Bool) (t : List Bool) :
    (toBools (content
      ((unpadTMConst c).run (2 * (t.length + 1) + 2 * c) (unpadInit c b t)))).length
      = (b :: t).length := by
  rw [unpadTMConst_decoded c hc b t]

/-- **往返**：`pad` 的出口带喂给 `unpad`，跑回 `x`（解码后）。 -/
theorem roundtrip_pad_unpad (c : ℕ) (hc : 2 ≤ c) (b : Bool) (t : List Bool) :
    toBools (content ((unpadTMConst c).run (2 * (t.length + 1) + 2 * c)
      (⟨(unpadTMConst c).start,
        ((padTMConst c).run (2 * (t.length + 1) + 2 * c) (TM.init (padTMConst c) (b :: t))).left,
        ((padTMConst c).run (2 * (t.length + 1) + 2 * c) (TM.init (padTMConst c) (b :: t))).head,
        ((padTMConst c).run (2 * (t.length + 1) + 2 * c) (TM.init (padTMConst c) (b :: t))).right⟩)))
      = b :: t := by
  rw [padTMConst_run c hc b t]
  show toBools (content ((unpadTMConst c).run (2 * (t.length + 1) + 2 * c) (unpadInit c b t)))
      = b :: t
  exact unpadTMConst_decoded c hc b t

/-! ## §8 `#eval` 实测（`x = [true, false]`、`c = 3`，应为 `10` 步） -/

#eval ((unpadTMConst 3).run 10 (unpadInit 3 true [false])).state
#eval ((unpadTMConst 3).run 10 (unpadInit 3 true [false])).left
#eval ((unpadTMConst 3).run 10 (unpadInit 3 true [false])).head
#eval ((unpadTMConst 3).run 10 (unpadInit 3 true [false])).right
-- 解码后内容应为 `[true, false]`，长度 2
#eval toBools (content ((unpadTMConst 3).run 10 (unpadInit 3 true [false])))
#eval (toBools (content ((unpadTMConst 3).run 10 (unpadInit 3 true [false])))).length
-- 物理带长应为 `|x| + c = 2 + 3 = 5`
#eval (content ((unpadTMConst 3).run 10 (unpadInit 3 true [false]))).length

-- `pad` 的出口带长 `|x| + c = 2 + 3 = 5`（`PadTM.lean` 已证，这里再实测一次）
#eval (content ((padTMConst 3).run 10 (TM.init (padTMConst 3) [true, false]))).length
-- 直接把 `pad` 的出口带喂给 `unpad`：往返应回到 `[true, false]`
#eval toBools (content ((unpadTMConst 3).run 10
  ⟨(unpadTMConst 3).start,
   ((padTMConst 3).run 10 (TM.init (padTMConst 3) [true, false])).left,
   ((padTMConst 3).run 10 (TM.init (padTMConst 3) [true, false])).head,
   ((padTMConst 3).run 10 (TM.init (padTMConst 3) [true, false])).right⟩))

/-- 同一实例的等式形式（`#eval` 的数字由这条定理钉死）。 -/
theorem unpadTMConst_example :
    (unpadTMConst 3).run 10 (unpadInit 3 true [false])
      = ⟨⟨6, by omega⟩, [], PadΓ.i1, [PadΓ.i0, PadΓ.z, PadΓ.z, PadΓ.z]⟩ := by
  decide

end UnpadTM
end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.UnpadTM.unpadTMConst_run
#print axioms PvsNP.UnpadTM.unpadTMConst_run_length
#print axioms PvsNP.UnpadTM.unpadTMConst_decoded
#print axioms PvsNP.UnpadTM.unpadTMConst_decoded_length
#print axioms PvsNP.UnpadTM.roundtrip_pad_unpad
#print axioms PvsNP.UnpadTM.unpadTMConst_example
#print axioms PvsNP.UnpadTM.u_walk_run
#print axioms PvsNP.UnpadTM.u_del_total
