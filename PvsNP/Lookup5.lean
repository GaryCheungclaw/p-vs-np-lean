import PvsNP.SkipK

/-!
# T3 · 8c：五段表的线性检索（带「缝」的表 + 推进/落点微码）

设计见 `NOTES_T3_8c_design.md`。本文件只做**不依赖 `cmpU`（8b）**的那一半：

1. **带缝的表编码** `tabGap`：每项 `w^G seg0 w^G seg1 seg2 seg3 seg4`，
   缝 `w^G` 就是「把查询的副本抄到目标段左边」用的 scratch；
2. **`toGap`**：从缝往右扫 `w` 到 `o`；撞到哨兵 `s`（表尾）就进**拒绝**（兜底态）；
3. **落点**：命中后从 `g` 的副本头上 `skip3` 落到 `q'` 段第一个 `o`，再 `skip1` 落到 `g'` 段第一个 `o`；
   **推进**：`q` 不等后 `skip5` 落到下一项的缝（`seg1` 不等后 `skip4`）；
4. **循环骨架** `advance_loop`：每项「吃一项、回到起始态」跑 `P` 步 ⇒ 跑 `P * k` 步吃掉 `k` 项。

`cmpU` 的交货契约（`cmpU` 结束后头回左段第一个 `o`、`y`/`t` 写回 `o`）写在设计 note 的 §2.0；
接上它之后 `fillQ`/`fillG`/`clearGap` 是最后三块。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Lookup5

open PvsNP Lookup SplitTable SkipK

set_option maxHeartbeats 2000000

/-! ## 1. 带缝的表 -/

/-- 一项的表体：`seg0 w^G seg1 seg2 seg3 seg4`（前面那个缝在 `tabGap` 里给）。 -/
def entGap (G : ℕ) (e : Ent5) : List ΓL :=
  encU e.1 ++ (List.replicate G w ++
    (encU e.2.1 ++ (encU e.2.2.1 ++ (encU e.2.2.2.1 ++ encU e.2.2.2.2))))

/-- 带缝的表：每项前一个 `w^G`（比较缝），项内 `seg0`/`seg1` 之间再一个 `w^G`（符号比较缝）。 -/
def tabGap (G : ℕ) : List Ent5 → List ΓL
  | [] => []
  | e :: l => List.replicate G w ++ entGap G e ++ tabGap G l

theorem tabGap_nil (G : ℕ) : tabGap G [] = [] := rfl

theorem tabGap_cons (G : ℕ) (e : Ent5) (l : List Ent5) :
    tabGap G (e :: l) = List.replicate G w ++ entGap G e ++ tabGap G l := rfl

theorem tabGap_append (G : ℕ) (l l' : List Ent5) :
    tabGap G (l ++ l') = tabGap G l ++ tabGap G l' := by
  induction l with
  | nil => simp [tabGap]
  | cons e t ih => simp [tabGap_cons, ih, List.append_assoc]

/-- 展开到「五段 + 两个缝」的全显式形状（装配时直接 `rw` 这个）。 -/
theorem entGap_eq (G : ℕ) (e : Ent5) :
    entGap G e = encU e.1 ++ (List.replicate G w ++
      (encU e.2.1 ++ (encU e.2.2.1 ++ (encU e.2.2.2.1 ++ encU e.2.2.2.2)))) := rfl

/-- 一整项（含它前面那个缝）的全显式形状。 -/
theorem tabGap_cons_eq (G : ℕ) (e : Ent5) (l : List Ent5) :
    tabGap G (e :: l)
      = List.replicate G w ++ (encU e.1 ++ (List.replicate G w ++
          (encU e.2.1 ++ (encU e.2.2.1 ++ (encU e.2.2.2.1 ++ encU e.2.2.2.2)))))
        ++ tabGap G l := by
  rw [tabGap_cons, entGap_eq]

/-- 每项占 `3G + 五段 + 10` 格（前面一个缝 + 项内一个缝）。 -/
theorem tabGap_length (G : ℕ) (l : List Ent5) :
    (tabGap G l).length
      = (l.map (fun e => e.1 + e.2.1 + e.2.2.1 + e.2.2.2.1 + e.2.2.2.2 + 10)).sum
        + l.length * (2 * G) := by
  induction l with
  | nil => simp [tabGap]
  | cons e t ih =>
    rw [tabGap_cons, List.length_append, List.length_append, ih, List.length_replicate,
      List.length_cons, List.map_cons, List.sum_cons]
    have h : (entGap G e).length = e.1 + e.2.1 + e.2.2.1 + e.2.2.2.1 + e.2.2.2.2 + 10 + G := by
      simp [entGap, encU, List.length_append, List.length_replicate, List.length_cons]
      omega
    rw [h]
    ring

/-! ## 2. 忠实性：把缝「擦掉」就是 `SplitTable.tabU5`

缝全是 `w`，而五段一元段里**没有 `w`**（`encU` 只有 `o`/`z`）。所以「去掉所有 `w`」应当
正好还原 `SplitTable.tabU5` —— 这是「缝没改变表内容」的那条事实。
（不证 decode 往返：`SplitTable` 已经证过 `entU5_inj` / `decEnt5_entU5`，
缝的定位就是「数 `G` 个 `w`」，不需要新的算术。） -/

/-- 去掉所有填充 `w`。 -/
def stripW : List ΓL → List ΓL
  | [] => []
  | c :: r => if c = w then stripW r else c :: stripW r

theorem stripW_w_cons (Y : List ΓL) : stripW (w :: Y) = stripW Y := by
  show (if w = w then stripW Y else w :: stripW Y) = stripW Y
  rw [if_pos rfl]

theorem stripW_cons_ne {c : ΓL} (hc : c ≠ w) (Y : List ΓL) :
    stripW (c :: Y) = c :: stripW Y := by
  show (if c = w then stripW Y else c :: stripW Y) = c :: stripW Y
  rw [if_neg hc]

theorem stripW_append (A B : List ΓL) : stripW (A ++ B) = stripW A ++ stripW B := by
  induction A with
  | nil => rfl
  | cons c r ih =>
    by_cases hc : c = w
    · rw [List.cons_append, hc, stripW_w_cons, stripW_w_cons, ih]
    · rw [List.cons_append, stripW_cons_ne hc, stripW_cons_ne hc, ih, List.cons_append]

theorem stripW_rep (n : ℕ) (X : List ΓL) :
    stripW (List.replicate n w ++ X) = stripW X := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [show List.replicate (k + 1) w ++ X = w :: (List.replicate k w ++ X) from by
      rw [List.replicate_succ, List.cons_append], stripW_w_cons, ih]

theorem stripW_rep_nil (n : ℕ) : stripW (List.replicate n w) = [] := by
  have h := stripW_rep n ([] : List ΓL)
  rwa [List.append_nil] at h

theorem stripW_encU (n : ℕ) : stripW (encU n) = encU n := by
  induction n with
  | zero =>
    rw [show encU 0 = o :: z :: [] from rfl, stripW_cons_ne (by decide),
      stripW_cons_ne (by decide)]
    rfl
  | succ k ih =>
    rw [show encU (k + 1) = o :: encU k from by
      rw [encU_eq, encU_eq, List.replicate_succ, List.cons_append],
      stripW_cons_ne (by decide), ih]

theorem stripW_entGap (G : ℕ) (e : Ent5) : stripW (entGap G e) = entU5 e := by
  obtain ⟨q, g, q', g', d⟩ := e
  simp only [entGap, entU5, stripW_append, stripW_encU, stripW_rep_nil, List.nil_append]

/-- **缝不改内容**：擦掉 `w` 之后就是原五段表。 -/
theorem stripW_tabGap (G : ℕ) : ∀ (l : List Ent5), stripW (tabGap G l) = tabU5 l
  | [] => rfl
  | e :: t => by
    rw [tabGap_cons, stripW_append, stripW_append, stripW_rep_nil, stripW_entGap,
      stripW_tabGap G t, tabU5_cons]
    rfl

/-! ## 3. `toGap`：缝里往右扫到 `o`（表尾 `s` → 拒绝 = 兜底态） -/

/-- 扫缝：`0` 在 `w` 上右行；见 `o` 接受；见别的（含哨兵 `s`）拒绝。 -/
def toGap : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = w then (0, w, Dir.right)
       else if g = o then (1, o, Dir.stay)
       else (2, g, Dir.stay))
    else (q, g, Dir.stay)

theorem toGap_step_w (L : List ΓL) (c : ΓL) (R : List ΓL) :
    toGap.run 1 ⟨0, L, w, c :: R⟩ = ⟨0, w :: L, c, R⟩ := by
  simp [TM.run, TM.step, TM.halted, toGap, TM.move, w, o, z]

theorem toGap_step_o (L : List ΓL) (R : List ΓL) :
    toGap.run 1 ⟨0, L, o, R⟩ = ⟨1, L, o, R⟩ := by
  simp [TM.run, TM.step, TM.halted, toGap, TM.move, w, o, z]

theorem toGap_step_bad (L : List ΓL) (g : ΓL) (R : List ΓL) (hw : g ≠ w) (ho : g ≠ o) :
    toGap.run 1 ⟨0, L, g, R⟩ = ⟨2, L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, toGap, TM.move, hw, ho]

/-- `w^n ++ w :: L = w^(n+1) ++ L`。 -/
theorem rep_w (n : ℕ) (L : List ΓL) :
    List.replicate n w ++ w :: L = List.replicate (n + 1) w ++ L := by
  conv_rhs => rw [List.replicate_succ']
  simp

/-- **扫过 `n+1` 个 `w` 停在 `o` 上**（`n+2` 步：`n+1` 步走 `w`，1 步在 `o` 上接受）。 -/
theorem toGap_run (n : ℕ) (L : List ΓL) (R : List ΓL) :
    toGap.run (n + 2) ⟨0, L, w, List.replicate n w ++ o :: R⟩
      = ⟨1, List.replicate (n + 1) w ++ L, o, R⟩ := by
  induction n generalizing L with
  | zero =>
    have h0 : List.replicate 0 w ++ o :: R = o :: R := rfl
    rw [h0, show 0 + 2 = 1 + 1 by omega, TM.run_add, toGap_step_w L o R,
      toGap_step_o (w :: L) R]
    rfl
  | succ n ih =>
    rw [show n + 2 + 1 = 1 + (n + 2) by omega]
    rw [show List.replicate (n + 1) w ++ o :: R = w :: (List.replicate n w ++ o :: R) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [TM.run_add, toGap_step_w L w (List.replicate n w ++ o :: R), ih (w :: L),
      rep_w (n + 1) L]

/-- **扫到哨兵 `s` 进拒绝**（表尾兜底）。 -/
theorem toGap_run_s (n : ℕ) (L : List ΓL) (R : List ΓL) :
    toGap.run (n + 2) ⟨0, L, w, List.replicate n w ++ s :: R⟩
      = ⟨2, List.replicate (n + 1) w ++ L, s, R⟩ := by
  induction n generalizing L with
  | zero =>
    have h0 : List.replicate 0 w ++ s :: R = s :: R := rfl
    rw [h0, show 0 + 2 = 1 + 1 by omega, TM.run_add,
      toGap_step_w L s R, toGap_step_bad (w :: L) s R (by decide) (by decide)]
    rfl
  | succ n ih =>
    rw [show n + 2 + 1 = 1 + (n + 2) by omega]
    rw [show List.replicate (n + 1) w ++ s :: R = w :: (List.replicate n w ++ s :: R) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [TM.run_add, toGap_step_w L w (List.replicate n w ++ s :: R), ih (w :: L),
      rep_w (n + 1) L]

/-! ## 4. 落点与推进（`skipK` 的具体形状）

记号：一项的五段值 = `q0 g0 q1 g1 d1`（`q0` = 当前状态、`g0` = 读到的符号、
`q1` = 新状态、`g1` = 新符号、`d1` = 方向）。

### 4.1 命中落点（按 `CmpUnary` 的**真实**收尾格局）

`CmpUnary.cmpU_eq a L R` 的收尾（`a` = 两侧段值 = 副本值 `γ`）：

```
⟨11, o^(γ+1) z :: (o^(γ+1) ++ L), z, R⟩
```

读头停在第 **2** 段（= 表项那一段）的**终止符 `z`** 上，`R` 是从它后面开始的一切。
所以命中之后：

* **右移一格** → 落在 `q'` 段（表项第 3 段）第一个 `o` 上 —— 写状态阶段的入口；
* 再 **跳一段** → 落在 `g'` 段（表项第 4 段）第一个 `o` 上 —— 写格阶段的入口。

（注意 `compare` 的两段是：第 1 段 = `g` 的副本（在缝里），第 2 段 = 表项的 `seg1`；
所以「第 3 段 = `q'`、第 4 段 = `g'`」正好对上。） -/

/-- 右移一格（带子其余不动；`1` 接受、`2` 拒绝）。 -/
def stepRight : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g => if q = 0 then (1, g, Dir.right) else (q, g, Dir.stay)

theorem stepRight_run (L : List ΓL) (b c : ΓL) (R : List ΓL) :
    stepRight.run 1 ⟨0, L, b, c :: R⟩ = ⟨1, b :: L, c, R⟩ := by
  simp [TM.run, TM.step, TM.halted, stepRight, TM.move]

theorem stepRight_run_nil (L : List ΓL) (b : ΓL) :
    stepRight.run 1 ⟨0, L, b, []⟩ = ⟨1, b :: L, z, []⟩ := by
  simp [TM.run, TM.step, TM.halted, stepRight, TM.move, z]

/-- **命中 · 到 `q'` 段**：`cmpU` 相等收尾之后右移一格。 -/
theorem hit_to_q' (γ q1 : ℕ) (L Rest : List ΓL) :
    stepRight.run 1
      ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: Rest⟩
      = ⟨1, z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
          List.replicate q1 o ++ z :: Rest⟩ := by
  rw [show List.replicate (q1 + 1) o ++ z :: Rest
      = o :: (List.replicate q1 o ++ z :: Rest) from by
    rw [List.replicate_succ, List.cons_append]]
  exact stepRight_run _ z o _

/-- **命中 · 到 `g'` 段**：从 `q'` 段第一个 `o` 再跳一段（写格阶段的入口）。 -/
theorem hit_to_g' (q1 : ℕ) (L : List ΓL) (Rest : List ΓL) :
    (skipZ 1).run (q1 + 2) ⟨0, L, o, List.replicate q1 o ++ z :: o :: Rest⟩
      = ⟨1, z :: (List.replicate (q1 + 1) o ++ L), o, Rest⟩ :=
  SkipK.skip1_run q1 L o Rest

/-- 两个落点串起来（`q'` 入口格局 → `g'` 入口格局）：`hit_to_q'` 之后接着 `skipZ 1`。 -/
theorem hit_to_g'_from_q' (γ q1 : ℕ) (L Rest : List ΓL) :
    (skipZ 1).run (q1 + 2)
      ⟨0, z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
        List.replicate q1 o ++ z :: o :: Rest⟩
      = ⟨1, z :: (List.replicate (q1 + 1) o ++
            (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩ :=
  hit_to_g' q1 (z :: (List.replicate (γ + 1) o ++ z ::
    (List.replicate (γ + 1) o ++ L))) Rest

/-! ### 4.2 推进（`seg0` / `seg1` 第一格 → 下一条缝）

`q` 比较**不等**之后，`CmpUnary.cmpU_ne_lt` / `cmpU_ne_gt` 把读头留在两段之间的地带
（形状按哪边更长而不同）。本文件不管那一段（见设计 note §4 的 `backToSeg` + `clearGap`），
只把「从某一项的第 k 段第一格走到下一条缝」证好 —— 这是推进的主干。 -/

/-- 段串接上尾巴时的显式形状（`groups (a::t) ++ X` 的第一个 `o` 就是读头位）。 -/
theorem groups_cons_right (a : ℕ) (t : List ℕ) (X : List ΓL) :
    groups (a :: t) ++ X = o :: (List.replicate a o ++ z :: (groups t ++ X)) := by
  rw [groups_cons_eq]
  simp [List.append_assoc]

/-- **`q` 不等之后**：从 `seg0` 第一个 `o` 走完五项，停在下一条缝的第一个 `w` 上
（`G` 个 `w` 在 `o` 前面等着）。 -/
theorem advance_q (q0 g0 q1 g1 d1 G : ℕ) (L : List ΓL) (R : List ΓL) :
    (skipZ 5).run ((q0 :: [g0, q1, g1, d1]).sum + 2 * 5)
      ⟨0, L, o, List.replicate q0 o ++ z ::
          (groups [g0, q1, g1, d1] ++ w :: (List.replicate G w ++ o :: R))⟩
      = ⟨5, (groups (q0 :: [g0, q1, g1, d1])).reverse ++ L, w, List.replicate G w ++ o :: R⟩ :=
  SkipK.skipZ_run 5 q0 [g0, q1, g1, d1] (by simp) L w (List.replicate G w ++ o :: R)

/-- **`g` 不等之后**：从 `seg1` 第一个 `o` 走完四项（`seg1..seg4`），停在下一条缝的第一个 `w` 上。 -/
theorem advance_g (g0 q1 g1 d1 G : ℕ) (L : List ΓL) (R : List ΓL) :
    (skipZ 4).run ((g0 :: [q1, g1, d1]).sum + 2 * 4)
      ⟨0, L, o, List.replicate g0 o ++ z ::
          (groups [q1, g1, d1] ++ w :: (List.replicate G w ++ o :: R))⟩
      = ⟨4, (groups (g0 :: [q1, g1, d1])).reverse ++ L, w, List.replicate G w ++ o :: R⟩ :=
  SkipK.skipZ_run 4 g0 [q1, g1, d1] (by simp) L w (List.replicate G w ++ o :: R)

/-- 推进之后接 `toGap`：从缝的第一个 `w` 扫到下一项 `seg0` 第一个 `o`。 -/
theorem toGap_after_gap (G : ℕ) (L : List ΓL) (R : List ΓL) :
    toGap.run (G + 2) ⟨0, L, w, List.replicate G w ++ o :: R⟩
      = ⟨1, List.replicate (G + 1) w ++ L, o, R⟩ :=
  toGap_run G L R

/-! ## 5. 循环骨架：吃一项 = 回起始态「推进」一步 -/

/-- **推进循环**：`M` 每跑 `P` 步把「一项 + 余表」的形状吃掉一项、并回到 `M.start`。
于是 `M` 跑 `P * k` 步可以吃掉任意 `k` 项（表原样；左边多出走过的那段，形状交给调用方）。 -/
theorem advance_loop (M : TM Q ΓL) [DecidableEq Q] (G P : ℕ)
    (hstep : ∀ (L : List ΓL) (e : Ent5) (rest : List Ent5) (R : List ΓL),
      ∃ L', M.run P ⟨M.start, L, o, List.replicate G w ++ entGap G e ++ tabGap G rest ++ R⟩
        = ⟨M.start, L', o, tabGap G rest ++ R⟩) :
    ∀ (pre rest : List Ent5) (L R : List ΓL),
      ∃ L', M.run (P * pre.length) ⟨M.start, L, o, tabGap G pre ++ tabGap G rest ++ R⟩
        = ⟨M.start, L', o, tabGap G rest ++ R⟩ := by
  intro pre
  induction pre with
  | nil =>
    intro rest L R
    refine ⟨L, ?_⟩
    rw [tabGap_nil]
    rfl
  | cons e t ih =>
    intro rest L R
    obtain ⟨L1, h1⟩ := hstep L e (t ++ rest) R
    obtain ⟨L2, h2⟩ := ih rest L1 R
    refine ⟨L2, ?_⟩
    have hshape : tabGap G (e :: t) ++ tabGap G rest ++ R
        = List.replicate G w ++ entGap G e ++ tabGap G (t ++ rest) ++ R := by
      rw [tabGap_cons, tabGap_append]
      simp [List.append_assoc]
    rw [show P * (e :: t).length = P + P * t.length by
      simp [List.length_cons]; ring]
    rw [TM.run_add, hshape, h1]
    rw [show tabGap G (t ++ rest) ++ R = tabGap G t ++ tabGap G rest ++ R from by
      rw [tabGap_append, List.append_assoc]]
    exact h2

/-! ## 6. 具体验算 -/

-- 缝里扫 3 个 `w` 停在 `o` 上（3 步走 `w` + 1 步接受 = 4 步）
example : toGap.run 4 ⟨0, [], w, [w, w, o, z]⟩ = ⟨1, [w, w, w], o, [z]⟩ := by decide

-- 表尾哨兵（缝里两个 `w` 然后是 `s`）：拒绝
example : toGap.run 3 ⟨0, [], w, [w, s]⟩ = ⟨2, [w, w], s, []⟩ := by decide

-- 命中落点：副本值 1、seg1 值 0、seg2 值 2 → 走 3 组（1+0+2+6 = 9 步）停在 `q'` 段第一个 `o`
example : (skipZ 3).run 9 ⟨0, [], o, [o, z, o, z, o, o, o, z, o, z]⟩
    = ⟨3, [z, o, o, o, z, o, z, o, o], o, [z]⟩ := by decide

-- 提示：`[o, z, o, z, o, o, o, z, o, z]` = 副本 `o z`(值0) | seg1 `o z`(0) | seg2 `o o o z`(2) | `o z`
-- 最后停在 seg3 的第一个 `o` 上，右边剩 `[z]`（seg3 的终止符）

end Lookup5
end PvsNP
