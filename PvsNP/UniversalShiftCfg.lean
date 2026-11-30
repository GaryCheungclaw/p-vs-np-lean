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
open PvsNP.UnivFinS8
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

/-! ## §2 Sym6 Cfg 级左移 + 参数化填充串联 -/

/-- `f6' = emb5 ∘ emb4`（`Sym4` 的符号沿两层像进 `Sym6`）的 `headD` 账。 -/
theorem map_headD_pad (bs : List Sym4) :
    emb5 (emb4 ((bs ++ [sym0]).headD sym0))
      = ((bs.map (fun s => emb5 (emb4 s))) ++ [emb5 (emb4 sym0)]).headD (emb5 (emb4 sym0)) := by
  cases bs with
  | nil => simp
  | cons z zs => rfl

/-- 同上的 `tailD` 账。 -/
theorem map_tailD_pad (bs : List Sym4) :
    ((bs ++ [sym0]).tailD []).map (fun s => emb5 (emb4 s))
      = ((bs.map (fun s => emb5 (emb4 s))) ++ [emb5 (emb4 sym0)]).tailD [] := by
  cases bs with
  | nil => simp
  | cons z zs => simp

/-- **`shiftLeft6_gen` 的 Cfg 级版**：`shiftTM6` 跑 `2|bs|+4` 步后的**完整配置**。
`bs = []` ⇒ 头 = 填充格（旧 `sym0` 的 `f6'` 像）；否则头 = 移位后块首格。 -/
theorem shiftLeft6_cfg (b : Sym4) (bs rest p0 : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    (shiftTM6).run (2 * (bs.length + 1) + 2)
        (cfgSym (fun s => emb5 (emb4 s))
          (⟨⟨0, by omega⟩, mk4 :: p0, b, bs ++ (mk4 :: rest)⟩ : Cfg (Fin 8) Sym4))
      = ⟨⟨6, by omega⟩, mkA :: p0.map (fun s => emb5 (emb4 s)),
          (bs.map (fun s => emb5 (emb4 s)) ++ [emb5 (emb4 sym0)]).headD (emb5 (emb4 sym0)),
          (bs.map (fun s => emb5 (emb4 s)) ++ [emb5 (emb4 sym0)]).tailD []
            ++ (mkA :: rest.map (fun s => emb5 (emb4 s)))⟩ := by
  unfold shiftTM6 PvsNP.UnivFinS8.shiftTM5
  rw [← cfgSym_comp emb4 emb5
    (⟨⟨0, by omega⟩, mk4 :: p0, b, bs ++ (mk4 :: rest)⟩ : Cfg (Fin 8) Sym4)]
  rw [← PvsNP.UnivFinS6.mapTM_run emb5 dec65 (PvsNP.UnivFinS6.mapTM emb4 dec54 shiftTM)
    dec65_emb5]
  rw [← PvsNP.UnivFinS6.mapTM_run emb4 dec54 shiftTM dec54_emb4]
  rw [shiftLeft_gen_cfg b bs rest p0 hb hbs, cfgSym_comp emb4 emb5]
  simp only [cfgSym, List.map_cons, List.map_append, List.map_nil, List.nil_append,
    List.cons_append]
  rw [show emb5 (emb4 mk4) = mkA from by rw [emb4_mk4, emb5_mk5], map_headD_pad bs,
    map_tailD_pad bs]

/-- **从「头 = 移位后块首格」沿右走 `|bs|` 格到填充位、写任意 `s`**（Cfg 级，`fillR`）。
`bs = []` 时头本身就在填充格（1 步写）；否则沿走 `|bs|` 格再写。 -/
theorem fillR_after_shift (s A F : Sym6) (bs rest p0 : List Sym6) :
    (fillR s).run (bs.length + 1)
        ⟨bs.length + 1, A :: p0, (bs ++ [F]).headD F, (bs ++ [F]).tailD [] ++ (A :: rest)⟩
      = ⟨0, bs.reverse ++ A :: p0, s, A :: rest⟩ := by
  induction bs with
  | nil =>
    show (fillR s).step ⟨1, A :: p0, F, A :: rest⟩ = _
    rw [fillR_step_write]
    simp
  | cons z zs _ =>
    rw [show (z :: zs).length + 1 = (zs.length + 1) + 1 from by rw [List.length_cons], TM.run_add]
    simp only [List.headD_cons, List.tailD_cons, List.cons_append, List.append_assoc]
    show (fillR s).run 1 ((fillR s).run (zs.length + 1)
      ⟨zs.length + 2, A :: p0, z, zs ++ (F :: A :: rest)⟩) = _
    rw [fillR_walk s zs F z (A :: p0) (A :: rest)]
    show (fillR s).step ⟨1, zs.reverse ++ z :: (A :: p0), F, A :: rest⟩ = _
    rw [fillR_step_write, List.reverse_cons]
    simp

/-- **`shiftLeft6` + 任意填充一条链**：`3|bs|+5` 步后头停在写入的任意 `s` 上。 -/
theorem shiftFill6_run (s : Sym6) (b : Sym4) (bs rest p0 : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    (fillR s).run (bs.length + 1)
        (recast (bs.length + 1)
          ((shiftTM6).run (2 * (bs.length + 1) + 2)
            (cfgSym (fun s => emb5 (emb4 s))
              (⟨⟨0, by omega⟩, mk4 :: p0, b, bs ++ (mk4 :: rest)⟩ : Cfg (Fin 8) Sym4))))
      = ⟨0, (bs.map (fun s => emb5 (emb4 s))).reverse
            ++ mkA :: p0.map (fun s => emb5 (emb4 s)),
          s, mkA :: rest.map (fun s => emb5 (emb4 s))⟩ := by
  rw [shiftLeft6_cfg b bs rest p0 hb hbs]
  show (fillR s).run (bs.length + 1)
      ⟨bs.length + 1, mkA :: p0.map (fun s => emb5 (emb4 s)),
        (bs.map (fun s => emb5 (emb4 s)) ++ [emb5 (emb4 sym0)]).headD (emb5 (emb4 sym0)),
        (bs.map (fun s => emb5 (emb4 s)) ++ [emb5 (emb4 sym0)]).tailD []
          ++ (mkA :: rest.map (fun s => emb5 (emb4 s)))⟩ = _
  rw [show bs.length + 1 = (bs.map (fun s => emb5 (emb4 s))).length + 1 from by rw [List.length_map]]
  exact fillR_after_shift s mkA (emb5 (emb4 sym0)) (bs.map (fun s => emb5 (emb4 s)))
    (rest.map (fun s => emb5 (emb4 s))) (p0.map (fun s => emb5 (emb4 s)))

/-- 步数账：`2|bs|+4`（shift）+ `|bs|+1`（走到填充位 + 写）= `3|bs|+5`。 -/
theorem shiftFill6_steps (n : ℕ) : 2 * (n + 1) + 2 + (n + 1) = 3 * n + 5 := by omega

/-- 落点 `tapeOf` 版（给「落点 = 布局」接口用）：移位后块 + 尾填任意 `s`。 -/
theorem shiftFill6_tape (s : Sym6) (b : Sym4) (bs rest p0 : List Sym4) (hb : b ≠ mk4)
    (hbs : ∀ x ∈ bs, x ≠ mk4) :
    PvsNP.UnivFinS4.tapeOf
        ((fillR s).run (bs.length + 1)
          (recast (bs.length + 1)
            ((shiftTM6).run (2 * (bs.length + 1) + 2)
              (cfgSym (fun s => emb5 (emb4 s))
                (⟨⟨0, by omega⟩, mk4 :: p0, b, bs ++ (mk4 :: rest)⟩ : Cfg (Fin 8) Sym4)))))
      = (p0.map (fun s => emb5 (emb4 s))).reverse ++ mkA ::
          ((bs.map (fun s => emb5 (emb4 s))) ++ s
            :: (mkA :: rest.map (fun s => emb5 (emb4 s)))) := by
  rw [shiftFill6_run s b bs rest p0 hb hbs]
  simp [PvsNP.UnivFinS4.tapeOf]

/-! ## §3 导航：沿右走 `3d+5` 步到下一表项（Cfg 级） -/

/-- 纯右走计数器机（`fillR` 去掉写步）：状态 = 剩余步数，`q = 0` 停机。 -/
def walkR : TM ℕ Sym6 where
  start := 1
  accept := 0
  reject := 0
  blank := f6 (none : Option Bool)
  inp := fun _ => f6 (none : Option Bool)
  δ := fun q a => (q - 1, a, Dir.right)

theorem walkR_step (q : ℕ) (h0 : q ≠ 0) (l : List Sym6) (h : Sym6) (r : List Sym6) :
    walkR.step ⟨q, l, h, r⟩
      = ⟨q - 1, h :: l, r.headD (f6 (none : Option Bool)), r.tailD []⟩ := by
  have hnh : ¬ walkR.halted ⟨q, l, h, r⟩ := by
    simp [TM.halted, walkR, h0]
  simp only [TM.step, if_neg hnh]
  cases r with
  | nil => simp [TM.move, walkR]
  | cons c r' => simp [TM.move, walkR, List.headD_cons, List.tailD_cons]

/-- **右走 `|k|+1` 格**：头落在 `k` 之后的 `x` 上，`k` 全进左上下文。 -/
theorem walkR_walk (k : List Sym6) (x h : Sym6) (l rest : List Sym6) :
    walkR.run (k.length + 1) ⟨k.length + 1, l, h, k ++ (x :: rest)⟩
      = ⟨0, k.reverse ++ h :: l, x, rest⟩ := by
  induction k generalizing l h with
  | nil =>
    show walkR.step ⟨1, l, h, x :: rest⟩ = _
    rw [walkR_step 1 (by omega) l h (x :: rest)]
    simp
  | cons c ks ih =>
    rw [show (c :: ks).length + 1 = (ks.length + 1) + 1 from by rw [List.length_cons]]
    show walkR.run (ks.length + 1)
        (walkR.step ⟨ks.length + 2, l, h, c :: (ks ++ (x :: rest))⟩) = _
    rw [walkR_step (ks.length + 2) (by omega) l h (c :: (ks ++ (x :: rest)))]
    simp only [List.tailD_cons, List.headD_cons]
    rw [show ks.length + 2 - 1 = ks.length + 1 from by omega]
    rw [ih (l := h :: l) (h := c)]
    simp [List.reverse_cons]

/-- **导航入口账（`3d+5` 步）**：从 `3d+4` 格填充区左端起，`3d+5` 步落在下一表项首格 `x`。 -/
theorem walkR_three_d_five (d : ℕ) (x h : Sym6) (l rest : List Sym6) :
    walkR.run (3 * d + 5)
        ⟨3 * d + 5, l, h,
          List.replicate (3 * d + 4) (f6 (none : Option Bool)) ++ (x :: rest)⟩
      = ⟨0, (List.replicate (3 * d + 4) (f6 (none : Option Bool))).reverse ++ h :: l,
          x, rest⟩ := by
  rw [show 3 * d + 5 = (List.replicate (3 * d + 4) (f6 (none : Option Bool))).length + 1 from by
    rw [List.length_replicate]]
  exact walkR_walk _ x h l rest

/-! ## §4 多锚回绕（右锚 `mkA` + 两个 `mkB`，与 `fillR`/`fillL` 同模板）

左锚回绕 = L88 的 `deltaEngine6_restore_left_anchor`（`fillL mkA`，增量 `3w+2`）。
其余三处（右锚 `mkA`、`R` 前 `mkB`、`L` 后 `mkB`）**同模板**：沿走到目标格、写锚符号、
头停在锚上。下述三定理是 `fillR_run`/`fillL_run` 的**直接实例化**（零新机、零新证）：
布局组装时把 `k` 换成对应段长即可。 -/

/-- **右锚 `mkA`**：沿右走 `|k|` 格、写回 `mkA`。 -/
theorem restore_right_mkA (k : List Sym6) (x h : Sym6) (l rest : List Sym6) :
    (fillR mkA).run (k.length + 2) ⟨k.length + 2, l, h, k ++ (x :: rest)⟩
      = ⟨0, k.reverse ++ h :: l, mkA, rest⟩ :=
  fillR_run mkA k x h l rest

/-- **右锚 `mkA`（`tapeOf` 版）**：落点 = `l.reverse ++ h :: k ++ mkA :: rest`。 -/
theorem restore_right_mkA_tape (k : List Sym6) (x h : Sym6) (l rest : List Sym6) :
    PvsNP.UnivFinS4.tapeOf
        ((fillR mkA).run (k.length + 2) ⟨k.length + 2, l, h, k ++ (x :: rest)⟩)
      = l.reverse ++ h :: (k ++ mkA :: rest) := by
  rw [restore_right_mkA]
  simp [PvsNP.UnivFinS4.tapeOf]

/-- **`R` 前 `mkB`**：沿右走 `|k|` 格、写回 `mkB`。 -/
theorem restore_right_mkB (k : List Sym6) (x h : Sym6) (l rest : List Sym6) :
    (fillR mkB).run (k.length + 2) ⟨k.length + 2, l, h, k ++ (x :: rest)⟩
      = ⟨0, k.reverse ++ h :: l, mkB, rest⟩ :=
  fillR_run mkB k x h l rest

/-- **`L` 后 `mkB`**：沿左走 `|k|` 格、写回 `mkB`（`fillL`，与 L88 左锚同模板）。 -/
theorem restore_left_mkB (k : List Sym6) (x h : Sym6) (pre' r : List Sym6) :
    (fillL mkB).run (k.length + 2) ⟨k.length + 2, k ++ (x :: pre'), h, r⟩
      = ⟨0, pre', mkB, k.reverse ++ h :: r⟩ :=
  fillL_run mkB k x h pre' r

/-- **左锚 `mkA`**：同样模板（L88 的 `deltaEngine6_restore_left_anchor` 的抽象形态）。 -/
theorem restore_left_mkA (k : List Sym6) (x h : Sym6) (pre' r : List Sym6) :
    (fillL mkA).run (k.length + 2) ⟨k.length + 2, k ++ (x :: pre'), h, r⟩
      = ⟨0, pre', mkA, k.reverse ++ h :: r⟩ :=
  fillL_run mkA k x h pre' r

end UnivShiftCfg
end PvsNP
