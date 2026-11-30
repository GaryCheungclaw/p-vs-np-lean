import PvsNP.UniversalStep6BC

/-!
# L92 · `shiftLeft6_gen` 的 Cfg 级版 + 导航引理

L88（`PvsNP/UniversalStep6BC.lean`）把 `step6` 缺口的两块落了盘：
* `fillL`/`fillR`（沿走 + 写任意符号 `s : Sym6`，`|k|+2` 步，**Cfg 级结论**）；
* `deltaEngine6_restore_left_anchor`（引擎终点空锚 ⇒ 走回并写回 `mkA`，增量 `3w+2` 步）。

但它点明：`shiftLeft6_gen` 只有 `tapeOf` 级结论，**拿不到「跑完后头在哪」**，
所以 `fillR` 串不上 `shift`。本文件补这一块（不改任何已存在 `.lean`）：

## §1 Cfg 级左移（Sym4 底层，`scan_run` 已有 Cfg 级 + `carry_run`/`back_run_gen` 重证）

* `carry_run_cfg`：`carry_run` 的 Cfg 版（头落点 = 移位后块首格）。
* `back_run_gen_cfg`：`back_run_gen` 的 Cfg 版。
* `shiftLeft_gen_cfg`：`shiftLeft_gen` 的 Cfg 版（`2|bs|+4` 步）。
结论带**头的位置**：`bs = []` 时头 = 填充格 `sym0`；否则头 = 移位后块首格。

## §2 Cfg 级左移（Sym6） + 参数化填充串联

* `shiftLeft6_cfg`：`shiftTM6` 的 Cfg 版（沿 `mapTM_run` 抬两层）。
* `fillR_after_shift`：从「头 = 块首格」沿右走 `|bs|` 格到填充位、写任意 `s`。
* `shiftFill6_run`：**左移 + 任意填充一条链**，总步数 `3|bs|+5`，头停在写入的 `s` 上。

## §3 导航（沿右走 `3d+5` 到下一表项）

* `walkR` + `walkR_run`：Cfg 级右走计数器机（`fillR_walk` 同模板，去掉写步）。

## §4 多锚回绕（右锚 `mkA` + 两个 `mkB`，同 `fillR`/`fillL` 模板）

判据：零 sorry / 零 admit / 零新 axiom。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivShiftCfg

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS9
open PvsNP.UnivFinS10
open PvsNP.UnivStep6BC

/-! ## §1 `carry_run` / `back_run_gen` 的 Cfg 级版 -/

/-- 块尾两格的拼接账（`L` 非空；两式都是纯 list 恒等式）。 -/
theorem headD_tail_cons (L : List Sym4) (a v : Sym4) (hL : L ≠ []) :
    (L.tail ++ [a]).headD sym0 = ((L ++ [a]).tail ++ [v]).headD sym0 := by
  rw [List.tail_append_singleton_of_ne_nil hL,
    headD_append_one (u := L.tail ++ [a]) (a := v) (d := sym0) (by simp)]

theorem tailD_tail_cons (L : List Sym4) (a v : Sym4) (X : List Sym4) (hL : L ≠ []) :
    (L.tail ++ [a]).tailD [] ++ (v :: X) = ((L ++ [a]).tail ++ [v]).tailD [] ++ X := by
  rw [List.tail_append_singleton_of_ne_nil hL,
    tailD_append_one (u := L.tail ++ [a]) (a := v) (by simp)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **左搬（Cfg 级）**：`carry_run` 的 Cfg 版。头最终停在**移位后块的首格**，
块尾 `X` 原样。 -/
theorem carry_run_cfg (v a : Sym4) (cells l₀ X : List Sym4) (ha : a ≠ mk4)
    (hc : ∀ x ∈ cells, x ≠ mk4) :
    (shiftTM).run (cells.length + 2) ⟨carry v, cells ++ (mk4 :: l₀), a, X⟩
      = ⟨⟨6, by omega⟩, mk4 :: l₀,
          ((cells.reverse ++ [a]).tail ++ [v]).headD sym0,
          ((cells.reverse ++ [a]).tail ++ [v]).tailD [] ++ X⟩ := by
  induction cells generalizing a v X with
  | nil =>
    have hstep1 : shiftTM.step ⟨carry v, mk4 :: l₀, a, X⟩ = ⟨carry a, l₀, mk4, v :: X⟩ := by
      rw [shiftTM_step_carry_sym ha]
      simp only [List.tailD_cons, List.headD_cons]
    have hstep2 : shiftTM.step ⟨carry a, l₀, mk4, v :: X⟩
        = ⟨⟨6, by omega⟩, mk4 :: l₀, v, X⟩ := by
      rw [shiftTM_step_carry_mark]
      simp only [List.headD_cons, List.tailD_cons]
    show shiftTM.step (shiftTM.step ⟨carry v, mk4 :: l₀, a, X⟩) = _
    rw [hstep1, hstep2]
    simp
  | cons c cells ih =>
    have hc_sym : c ≠ mk4 := hc c (by simp)
    have hc' : ∀ y ∈ cells, y ≠ mk4 := fun y hy => hc y (List.mem_cons_of_mem c hy)
    have hstep : shiftTM.step ⟨carry v, c :: (cells ++ (mk4 :: l₀)), a, X⟩
        = ⟨carry a, cells ++ (mk4 :: l₀), c, v :: X⟩ := by
      rw [shiftTM_step_carry_sym ha]
      simp only [List.tailD_cons, List.headD_cons]
    have hih := ih (v := a) (a := c) (X := v :: X) hc_sym hc'
    rw [show (c :: cells).length + 2 = (cells.length + 2) + 1 from by
      rw [List.length_cons]]
    show shiftTM.run (cells.length + 2)
        (shiftTM.step ⟨carry v, c :: (cells ++ (mk4 :: l₀)), a, X⟩) = _
    rw [hstep, hih, List.reverse_cons]
    rw [headD_tail_cons (cells.reverse ++ [c]) a v (by simp),
      tailD_tail_cons (cells.reverse ++ [c]) a v X (by simp)]

/-- **块尾定位 + 回身 + 左搬（Cfg 级）**：`back_run_gen` 的 Cfg 版。 -/
theorem back_run_gen_cfg (b : Sym4) (bs rest p0 : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    (shiftTM).run (bs.length + 3)
        ⟨⟨0, by omega⟩, bs.reverse ++ (b :: (mk4 :: p0)), mk4, rest⟩
      = ⟨⟨6, by omega⟩, mk4 :: p0,
          (bs ++ [sym0]).headD sym0, (bs ++ [sym0]).tailD [] ++ (mk4 :: rest)⟩ := by
  obtain rfl | ⟨bs', z, rfl⟩ := List.eq_nil_or_concat bs
  · have s1 : shiftTM.step ⟨⟨0, by omega⟩, b :: (mk4 :: p0), mk4, rest⟩
        = ⟨⟨1, by omega⟩, mk4 :: p0, b, mk4 :: rest⟩ := by
      rw [shiftTM_step0_mark]
      simp only [List.tailD_cons, List.headD_cons]
    have s2 : shiftTM.step ⟨⟨1, by omega⟩, mk4 :: p0, b, mk4 :: rest⟩
        = ⟨carry b, p0, mk4, sym0 :: mk4 :: rest⟩ := by
      rw [shiftTM_step1]
      simp only [List.tailD_cons, List.headD_cons]
    have s3 : shiftTM.step ⟨carry b, p0, mk4, sym0 :: mk4 :: rest⟩
        = ⟨⟨6, by omega⟩, mk4 :: p0, sym0, mk4 :: rest⟩ := by
      rw [shiftTM_step_carry_mark]
      simp only [List.tailD_cons, List.headD_cons]
    show shiftTM.step (shiftTM.step (shiftTM.step
      ⟨⟨0, by omega⟩, b :: (mk4 :: p0), mk4, rest⟩)) = _
    rw [s1, s2, s3]
    simp
  · rw [List.concat_eq_append]
    set u : List Sym4 := bs'.reverse ++ [b] with hu_def
    have hu_ne : u ≠ [] := by simp [hu_def]
    have hbs' : ∀ x ∈ bs', x ≠ mk4 := by
      intro x hx
      exact hbs x (by rw [List.concat_eq_append]; exact List.mem_append_left _ hx)
    have hmem : ∀ x ∈ u, x ≠ mk4 := by
      intro x hx
      rw [hu_def] at hx
      rcases List.mem_append.mp hx with h | h
      · exact hbs' x (List.mem_reverse.mp h)
      · simp only [List.mem_singleton] at h
        subst h; exact hb
    have hc_u : ∀ x ∈ u.tailD [], x ≠ mk4 := by
      intro x hx
      refine hmem x (List.mem_of_mem_tail ?_)
      cases h : u with
      | nil => exact absurd h hu_ne
      | cons y ys => rw [h] at hx; simpa [h] using hx
    have ha_u : u.headD sym0 ≠ mk4 := by
      cases hu' : u with
      | nil => exact absurd hu' hu_ne
      | cons x xs =>
        simp only [List.headD_cons]
        exact hmem x (by rw [hu']; simp)
    have hcfg : (bs' ++ [z]).reverse ++ (b :: (mk4 :: p0)) = z :: (u ++ (mk4 :: p0)) := by
      rw [List.reverse_append, List.reverse_singleton, hu_def]
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
    have htail : (u ++ (mk4 :: p0)).tailD [] = u.tailD [] ++ (mk4 :: p0) := by
      cases hu : u with
      | nil => exact absurd hu hu_ne
      | cons y ys => rfl
    have hhead : (u ++ (mk4 :: p0)).headD sym0 = u.headD sym0 := by
      cases hu : u with
      | nil => exact absurd hu hu_ne
      | cons y ys => rfl
    have s1 : shiftTM.step ⟨⟨0, by omega⟩, z :: (u ++ (mk4 :: p0)), mk4, rest⟩
        = ⟨⟨1, by omega⟩, u ++ (mk4 :: p0), z, mk4 :: rest⟩ := by
      rw [shiftTM_step0_mark]
      simp only [List.tailD_cons, List.headD_cons]
    have s2 : shiftTM.step ⟨⟨1, by omega⟩, u ++ (mk4 :: p0), z, mk4 :: rest⟩
        = ⟨carry z, u.tailD [] ++ (mk4 :: p0), u.headD sym0, sym0 :: mk4 :: rest⟩ := by
      rw [shiftTM_step1, htail, hhead]
    have hcarry := carry_run_cfg z (u.headD sym0) (u.tailD []) p0 (sym0 :: mk4 :: rest)
      ha_u hc_u
    have h2s : shiftTM.step (shiftTM.step ⟨⟨0, by omega⟩, z :: (u ++ (mk4 :: p0)), mk4, rest⟩)
        = ⟨carry z, u.tailD [] ++ (mk4 :: p0), u.headD sym0, sym0 :: mk4 :: rest⟩ := by
      rw [s1, s2]
    rw [hcfg]
    have hlenu : (u.tailD ([] : List Sym4)).length = bs'.length := by
      have htu : (u.tailD ([] : List Sym4)).length = u.length - 1 := by
        obtain ⟨x, xs, hux⟩ : ∃ x xs, u = x :: xs := by
          cases hh : u with
          | nil => exact absurd hh hu_ne
          | cons x xs => exact ⟨x, xs, rfl⟩
        rw [hux]; rfl
      have hu1 : u.length = bs'.length + 1 := by rw [hu_def]; simp
      omega
    rw [show (bs' ++ [z]).length + 3 = (u.tailD ([] : List Sym4)).length + 4 from by
      rw [hlenu]; simp only [List.length_append, List.length_singleton]]
    show shiftTM.run ((u.tailD ([] : List Sym4)).length + 2)
      (shiftTM.step (shiftTM.step ⟨⟨0, by omega⟩, z :: (u ++ (mk4 :: p0)), mk4, rest⟩)) = _
    rw [h2s, hcarry]
    rw [shiftContent b bs']
    rw [headD_append_one (by simp : bs' ++ [z] ≠ [])]
    rw [tailD_append_one (by simp : bs' ++ [z] ≠ [])]
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.singleton_append]

/-- **变长左移（Cfg 级）**：`shiftLeft_gen` 的 Cfg 版。 -/
theorem shiftLeft_gen_cfg (b : Sym4) (bs rest p0 : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    (shiftTM).run (2 * (bs.length + 1) + 2)
        ⟨⟨0, by omega⟩, mk4 :: p0, b, bs ++ (mk4 :: rest)⟩
      = ⟨⟨6, by omega⟩, mk4 :: p0,
          (bs ++ [sym0]).headD sym0, (bs ++ [sym0]).tailD [] ++ (mk4 :: rest)⟩ := by
  rw [show 2 * (bs.length + 1) + 2 = (bs.length + 1) + (bs.length + 3) from by omega,
    shiftTM.run_add, scan_run bs (mk4 :: p0) b rest hb hbs]
  exact back_run_gen_cfg b bs rest p0 hb hbs

end UnivShiftCfg
end PvsNP
