import PvsNP.Step1Dir
import PvsNP.Carry
import PvsNP.GapAdapt
import PvsNP.RunSafe

/-!
# T3 · 布局桥：命中之后把三段抄进格区（`pullSeg` / `mark3` / `bridge3`）

## 为什么不用「先把整表重排成带缝表」（方案 1）

`entP` 的项内四段是紧贴的（`encU q ++ encU g ++ encU q' ++ encU g'`，段间没有 `w`），而
`copyRun`/`carry3` 的入口要 `x | w^pad | s | 源段` —— 源段左邻必须有一块 `w^pad`。
把 `w^pad` 摆到源段左边**只能是插入**（把右边整块搬走）。全仓没有任何「右移 `d` 格」的
原语（现有机器全是「就地改写」或「往空格里追加」），新增一台插入机要 `O(带长)` 的搬移
证明，代价远大于本文件的做法。

## 本文件的做法（方案 2 的加强版：不动已有定理，另起一台）

**远距离抄**：命中后读头就在源段（`q'`/`g'`/`dir`）上，格区在左边很远处。新机器 `pullSeg`
一次把**一个**源段 `o^(k+1) E`（`E = z` 或 `t`）抄进格区右侧的空白 `w^P`，抄成
`o^(k+1) s`（`s` 当段终止符），源段原样还回。三种符号的分工：

* `t`（6）：源段**起点前的标记**（`mark3` 把源段左边那个 `z` 就地改写成 `t`）；
* `x`（3）：格区游标（抄的时候向右漂 `k+2` 格：`k+1` 个值 + 一个 `s` + 下一个游标）；
* `y`（5）：抄过的 `o` 记账，收尾那一趟左扫顺手还原成 `o`（表只读）。

`pullSeg` 的入口/出口（逐字）：

```
入口 ⟨0, L, x, w^P ++ A ++ t :: (o^(k+1) E :: Rest)⟩
出口 ⟨8, s :: (o^(k+1) ++ L), x, w^(P-k-2) ++ A ++ z :: (o^(k+1) E :: Rest)⟩
```

（出口剩余空格以定理 `ps_run` 为准：`List.replicate (P - (k + 1) - 1) w`。）

（`A` = 格区与标记之间的材料，只要求 `OZW A`：全是 `o`/`z`/`w`。步数
`(k+1)*(2P+2|A|+8) + (2P+2|A|+7)` = 每轮 `2P+2|A|+8`，收尾一趟 `2P+2|A|+7`。
出口剩余空格 `P-k-2`：每轮吃 1 个 `w`（`k+1` 轮），收尾 `6→7` 再吃 1 个。）

三连 `bridge3 = pullSeg ▸ markN 1 ▸ pullSeg ▸ markN 2 ▸ pullSeg`（见 `PvsNP/GapBridge3.lean`）：
命中（`step1Lt_run_hit` 的出口）后右边是 `t ++ o^(k1+1) z o^(k2+1) z o^(k3+1) z`，第一趟 `pullSeg`
只需源段前有一个 `t`；此后每一趟之前用 `markN i` 把下一段的左边界 `z` 就地改成 `t`。

⚠️ 中间那两台是 **`markN 1` / `markN 2`**，不是 `markN 0` / `markN 1`：`ps_run` 的出口把
源段左边界那个 `t` 还原成 `z`，于是第 2 次进入 `pullSeg` 时游标右边已经是
`w^(P1-k1-2) ++ A ++ z₁ ++ seg₁ ++ z₂ ++ …`——第一个 `z`（`z₁`）不是该标的那个，
要「跳过 1 组 `z`+`o`-串」才到 `z₂`（第 3 次要跳过 2 组）。三趟抄完格区里是

```
s :: seg₃ ++ (s :: seg₂ ++ (s :: seg₁ ++ L))      （从左到右，正好 q'/g'/dir 的值）
```

表三段逐字还原（`Carry.decSlotV` 直接读得回 `k1`/`k2`/`k3`）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace GapBridge

open PvsNP Lookup

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ## 0. 小工具：`unmark` 与 `OZW`（材料里只有 `o`/`z`/`w`） -/

/-- `y`/`t` 还原成 `o`/`z`，其余符号原样。 -/
def unmark (c : ΓL) : ΓL := if c = y then o else if c = t then z else c

theorem unmark_y : unmark y = o := by
  show (if y = y then o else if y = t then z else y) = o
  rw [if_pos rfl]

theorem unmark_t : unmark t = z := by
  show (if t = y then o else if t = t then z else t) = z
  rw [if_neg (show ¬ (t = y) from by decide), if_pos rfl]

theorem unmark_o : unmark o = o := by
  show (if o = y then o else if o = t then z else o) = o
  rw [if_neg (show ¬ (o = y) from by decide), if_neg (show ¬ (o = t) from by decide)]

theorem unmark_z : unmark z = z := by
  show (if z = y then o else if z = t then z else z) = z
  rw [if_neg (show ¬ (z = y) from by decide), if_neg (show ¬ (z = t) from by decide)]

theorem unmark_w : unmark w = w := by
  show (if w = y then o else if w = t then z else w) = w
  rw [if_neg (show ¬ (w = y) from by decide), if_neg (show ¬ (w = t) from by decide)]

theorem unmark_s : unmark s = s := by
  show (if s = y then o else if s = t then z else s) = s
  rw [if_neg (show ¬ (s = y) from by decide), if_neg (show ¬ (s = t) from by decide)]

theorem unmark_x : unmark x = x := by
  show (if x = y then o else if x = t then z else x) = x
  rw [if_neg (show ¬ (x = y) from by decide), if_neg (show ¬ (x = t) from by decide)]

/-- 「材料里只有一元记号/段终止符/填充」。 -/
def OZW (A : List ΓL) : Prop := ∀ c ∈ A, c = o ∨ c = z ∨ c = w

theorem OZW_nil : OZW [] := by intro c hc; simp at hc

theorem OZW_rep_o (n : ℕ) : OZW (List.replicate n o) := by
  intro c hc
  simp only [List.mem_replicate] at hc
  exact Or.inl hc.2

theorem OZW_rep_w (n : ℕ) : OZW (List.replicate n w) := by
  intro c hc
  simp only [List.mem_replicate] at hc
  exact Or.inr (Or.inr hc.2)

theorem OZW_single_z : OZW [z] := by
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  exact Or.inr (Or.inl rfl)

theorem OZW_append {A B : List ΓL} (h1 : OZW A) (h2 : OZW B) : OZW (A ++ B) := by
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with h | h
  · exact h1 c h
  · exact h2 c h

theorem OZW_ne_t {A : List ΓL} (h : OZW A) : ∀ c ∈ A, c ≠ t := by
  intro c hc hct
  rcases h c hc with rfl | rfl | rfl
  · exact absurd hct (by decide)
  · exact absurd hct (by decide)
  · exact absurd hct (by decide)

theorem OZW_ne_x {A : List ΓL} (h : OZW A) : ∀ c ∈ A, c ≠ x := by
  intro c hc hcx
  rcases h c hc with rfl | rfl | rfl
  · exact absurd hcx (by decide)
  · exact absurd hcx (by decide)
  · exact absurd hcx (by decide)

theorem OZW_unmark {A : List ΓL} (h : OZW A) : A.map unmark = A := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    have hc : c = o ∨ c = z ∨ c = w := h c (by simp)
    have hA : OZW A := fun d hd => h d (by simp [hd])
    rw [List.map_cons, ih hA]
    rcases hc with rfl | rfl | rfl
    · rw [unmark_o]
    · rw [unmark_z]
    · rw [unmark_w]

/-- 「左文里没有游标 `x`」。 -/
def NoX (A : List ΓL) : Prop := ∀ c ∈ A, c ≠ x

theorem NoX_nil : NoX [] := by intro c hc; simp at hc

theorem NoX_rep_y (n : ℕ) : NoX (List.replicate n y) := by
  intro c hc
  simp only [List.mem_replicate] at hc
  rw [hc.2]; decide

theorem NoX_cons {A : List ΓL} (c : ΓL) (hc : c ≠ x) (h : NoX A) : NoX (c :: A) := by
  intro d hd
  rw [List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact hc
  · exact h d hd

theorem NoX_append {A B : List ΓL} (h1 : NoX A) (h2 : NoX B) : NoX (A ++ B) := by
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with h | h
  · exact h1 c h
  · exact h2 c h

theorem NoX_reverse {A : List ΓL} (h : NoX A) : NoX A.reverse := by
  intro c hc
  rw [List.mem_reverse] at hc
  exact h c hc

theorem NoX_of_OZW {A : List ΓL} (h : OZW A) : NoX A := OZW_ne_x h

theorem map_unmark_o_rep (n : ℕ) : (List.replicate n o).map unmark = List.replicate n o :=
  OZW_unmark (OZW_rep_o n)

theorem map_unmark_y_rep (n : ℕ) : (List.replicate n y).map unmark = List.replicate n o := by
  induction n with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.map_cons, unmark_y, ih, List.replicate_succ]

/-! ## 1. 机器 `pullSeg`（远距离抄一段进格区） -/

/-- 0：右扫找 `t`；1：源段（跳 `y`、吃一个 `o` 记 `y`、见 `z`/`t` 转 5）；
2：左扫回 `x`；3+4：写一个 `o` 并把 `x` 右推一格；5：左扫还原（`y→o`、`t→z`）见 `x` 转 6；
6：把 `x` 改写成段终止符 `s` 右移；7：在 `w` 上写新游标 `x` 接受（8）；9：拒绝。 -/
def pullSeg : TM (Fin 10) ΓL where
  start := 0
  accept := 8
  reject := 9
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = t then (1, t, Dir.right) else (0, g, Dir.right))
    else if q = 1 then
      (if g = y then (1, y, Dir.right)
       else if g = o then (2, y, Dir.stay)
       else if g = z then (5, z, Dir.left)
       else if g = t then (5, t, Dir.left) else (9, g, Dir.stay))
    else if q = 2 then
      (if g = x then (3, x, Dir.stay) else (2, g, Dir.left))
    else if q = 3 then
      (if g = x then (4, o, Dir.right) else (9, g, Dir.stay))
    else if q = 4 then
      (if g = w then (0, x, Dir.stay) else (9, g, Dir.stay))
    else if q = 5 then
      (if g = y then (5, o, Dir.left)
       else if g = t then (5, z, Dir.left)
       else if g = x then (6, x, Dir.stay) else (5, g, Dir.left))
    else if q = 6 then
      (if g = x then (7, s, Dir.right) else (9, g, Dir.stay))
    else if q = 7 then
      (if g = w then (8, x, Dir.stay) else (9, g, Dir.stay))
    else (q, g, Dir.stay)

theorem ps_start : pullSeg.start = (0 : Fin 10) := rfl
theorem ps_accept : pullSeg.accept = (8 : Fin 10) := rfl
theorem ps_reject : pullSeg.reject = (9 : Fin 10) := rfl

/-! ### 单步 -/

/-- `0`：脚下不是 `t` 就右移（就地写回）。 -/
theorem ps0_pass (L : List ΓL) (b : ΓL) (c : ΓL) (S : List ΓL) (hb : b ≠ t) :
    pullSeg.run 1 ⟨0, L, b, c :: S⟩ = ⟨0, b :: L, c, S⟩ := by
  show pullSeg.step ⟨0, L, b, c :: S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, hb, show (0 : Fin 10) ≠ 8 from by decide,
    show (0 : Fin 10) ≠ 9 from by decide]

/-- `0`：撞到 `t`，写回右移，进 `1`（站到源段第一个符号上）。 -/
theorem ps0_t (L : List ΓL) (b : ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨0, L, t, b :: S⟩ = ⟨1, t :: L, b, S⟩ := by
  show pullSeg.step ⟨0, L, t, b :: S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (0 : Fin 10) ≠ 8 from by decide,
    show (0 : Fin 10) ≠ 9 from by decide]

/-- `1`：脚下是 `y` 就右移。 -/
theorem ps1_y (A : List ΓL) (b : ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨1, A, y, b :: S⟩ = ⟨1, y :: A, b, S⟩ := by
  show pullSeg.step ⟨1, A, y, b :: S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (1 : Fin 10) ≠ 8 from by decide,
    show (1 : Fin 10) ≠ 9 from by decide]

/-- `1`：脚下是 `o`，涂成 `y`（吃一个），进 `2`。 -/
theorem ps1_o (A : List ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨1, A, o, S⟩ = ⟨2, A, y, S⟩ := by
  show pullSeg.step ⟨1, A, o, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (1 : Fin 10) ≠ 8 from by decide,
    show (1 : Fin 10) ≠ 9 from by decide, show o ≠ y from by decide]

/-- `1`：脚下是 `z`（源段空了），进 `5` 左移。 -/
theorem ps1_z (b : ΓL) (A' : List ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨1, b :: A', z, S⟩ = ⟨5, A', b, z :: S⟩ := by
  show pullSeg.step ⟨1, b :: A', z, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (1 : Fin 10) ≠ 8 from by decide,
    show (1 : Fin 10) ≠ 9 from by decide, show z ≠ y from by decide,
    show z ≠ o from by decide]

/-- `1`：脚下是 `t`（源段空了，且终止符是下一个源段的标记），进 `5` 左移。 -/
theorem ps1_t (b : ΓL) (A' : List ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨1, b :: A', t, S⟩ = ⟨5, A', b, t :: S⟩ := by
  show pullSeg.step ⟨1, b :: A', t, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (1 : Fin 10) ≠ 8 from by decide,
    show (1 : Fin 10) ≠ 9 from by decide, show t ≠ y from by decide,
    show t ≠ o from by decide, show t ≠ z from by decide]

/-- `2`：脚下不是 `x` 就左移（脚下原文非空）。 -/
theorem ps2_left (c : ΓL) (A' : List ΓL) (g : ΓL) (S : List ΓL) (hg : g ≠ x) :
    pullSeg.run 1 ⟨2, c :: A', g, S⟩ = ⟨2, A', c, g :: S⟩ := by
  show pullSeg.step ⟨2, c :: A', g, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (2 : Fin 10) ≠ 8 from by decide,
    show (2 : Fin 10) ≠ 9 from by decide, hg]

/-- `2`：站到 `x` 上，进 `3`（不动）。 -/
theorem ps2_x (A : List ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨2, A, x, S⟩ = ⟨3, A, x, S⟩ := by
  show pullSeg.step ⟨2, A, x, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (2 : Fin 10) ≠ 8 from by decide,
    show (2 : Fin 10) ≠ 9 from by decide]

/-- `3`+`4`：在 `x` 位写 `o`，把 `x` 写到右边那个 `w` 上（`x` 右推一格）。 -/
theorem ps_write (A : List ΓL) (S : List ΓL) :
    pullSeg.run 2 ⟨3, A, x, w :: S⟩ = ⟨0, o :: A, x, S⟩ := by
  show pullSeg.run 1 (pullSeg.run 1 ⟨3, A, x, w :: S⟩) = ⟨0, o :: A, x, S⟩
  simp [TM.run, TM.step, TM.halted, TM.move, pullSeg, show (3 : Fin 10) ≠ 8 from by decide,
    show (3 : Fin 10) ≠ 9 from by decide, show (4 : Fin 10) ≠ 8 from by decide,
    show (4 : Fin 10) ≠ 9 from by decide]

/-- `5`：脚下是 `y`，还原成 `o` 左移。 -/
theorem ps5_y (c : ΓL) (A' : List ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨5, c :: A', y, S⟩ = ⟨5, A', c, o :: S⟩ := by
  show pullSeg.step ⟨5, c :: A', y, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (5 : Fin 10) ≠ 8 from by decide,
    show (5 : Fin 10) ≠ 9 from by decide]

/-- `5`：脚下是 `t`，还原成 `z`（标记收工）左移。 -/
theorem ps5_t (c : ΓL) (A' : List ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨5, c :: A', t, S⟩ = ⟨5, A', c, z :: S⟩ := by
  show pullSeg.step ⟨5, c :: A', t, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (5 : Fin 10) ≠ 8 from by decide,
    show (5 : Fin 10) ≠ 9 from by decide, show t ≠ y from by decide]

/-- `5`：脚下是 `o`/`z`/`w`/`s`，原样左移。 -/
theorem ps5_pass (c : ΓL) (A' : List ΓL) (g : ΓL) (S : List ΓL)
    (h1 : g ≠ y) (h2 : g ≠ t) (h3 : g ≠ x) :
    pullSeg.run 1 ⟨5, c :: A', g, S⟩ = ⟨5, A', c, g :: S⟩ := by
  show pullSeg.step ⟨5, c :: A', g, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (5 : Fin 10) ≠ 8 from by decide,
    show (5 : Fin 10) ≠ 9 from by decide, h1, h2, h3]

/-- `5`：任意非 `x` 符号，一步左移并把 `y`/`t` 还原（`unmark`）。 -/
theorem ps5_step (c : ΓL) (A' : List ΓL) (g : ΓL) (S : List ΓL) (hg : g ≠ x) :
    pullSeg.run 1 ⟨5, c :: A', g, S⟩ = ⟨5, A', c, unmark g :: S⟩ := by
  by_cases h1 : g = y
  · subst h1; rw [unmark_y]; exact ps5_y c A' S
  by_cases h2 : g = t
  · subst h2; rw [unmark_t]; exact ps5_t c A' S
  · rw [show unmark g = g from by unfold unmark; rw [if_neg h1, if_neg h2]]
    exact ps5_pass c A' g S h1 h2 hg

/-- `5`：站在 `x` 上，进 `6`。 -/
theorem ps5_x (A : List ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨5, A, x, S⟩ = ⟨6, A, x, S⟩ := by
  show pullSeg.step ⟨5, A, x, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (5 : Fin 10) ≠ 8 from by decide,
    show (5 : Fin 10) ≠ 9 from by decide, show x ≠ y from by decide,
    show x ≠ t from by decide]

/-- `6`：把 `x` 改写成段终止符 `s`，右移进 `7`。 -/
theorem ps6 (A : List ΓL) (b : ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨6, A, x, b :: S⟩ = ⟨7, s :: A, b, S⟩ := by
  show pullSeg.step ⟨6, A, x, b :: S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (6 : Fin 10) ≠ 8 from by decide,
    show (6 : Fin 10) ≠ 9 from by decide]

/-- `7`：在 `w` 上写新游标 `x`，接受。 -/
theorem ps7 (A : List ΓL) (S : List ΓL) :
    pullSeg.run 1 ⟨7, A, w, S⟩ = ⟨8, A, x, S⟩ := by
  show pullSeg.step ⟨7, A, w, S⟩ = _
  simp [TM.step, TM.halted, TM.move, pullSeg, show (7 : Fin 10) ≠ 8 from by decide,
    show (7 : Fin 10) ≠ 9 from by decide]

/-! ### 右扫（`0`）走任意材料 -/

theorem ps_go_aux : ∀ (A : List ΓL) (hA : ∀ c ∈ A, c ≠ t) (L : List ΓL) (h : ΓL) (hh : h ≠ t)
    (b : ΓL) (Y : List ΓL),
    pullSeg.run (A.length + 1) ⟨0, L, h, A ++ b :: Y⟩
      = ⟨0, A.reverse ++ h :: L, b, Y⟩ := by
  intro A
  induction A with
  | nil =>
    intro _hA L h _hh b Y
    show pullSeg.run 1 ⟨0, L, h, b :: Y⟩ = _
    rw [ps0_pass L h b Y _hh]
    simp
  | cons c A ih =>
    intro hA L h hh b Y
    have hc : c ≠ t := hA c (by simp)
    have hA' : ∀ d ∈ A, d ≠ t := fun d hd => hA d (by simp [hd])
    rw [List.cons_append, show (c :: A).length + 1 = 1 + (A.length + 1) by simp; omega,
      TM.run_add, ps0_pass L h c (A ++ b :: Y) hh]
    rw [ih hA' (h :: L) c hc b Y]
    rw [List.reverse_cons, List.append_assoc]
    rfl

/-- **右扫到 `t` 上**：走 `|A|+1` 步，头停在 `t` 上（状态仍 `0`）。 -/
theorem ps_go (A : List ΓL) (hA : ∀ c ∈ A, c ≠ t) (L : List ΓL) (h : ΓL) (hh : h ≠ t)
    (Y : List ΓL) :
    pullSeg.run (A.length + 1) ⟨0, L, h, A ++ t :: Y⟩
      = ⟨0, A.reverse ++ h :: L, t, Y⟩ :=
  ps_go_aux A hA L h hh t Y

/-! ### 左扫（`2`）走任意材料回 `x` -/

theorem ps_back : ∀ (A : List ΓL) (B : List ΓL) (g : ΓL) (S : List ΓL),
    (∀ c ∈ A, c ≠ x) → g ≠ x →
    pullSeg.run (A.length + 2) ⟨2, A ++ x :: B, g, S⟩
      = ⟨3, B, x, A.reverse ++ g :: S⟩ := by
  intro A
  induction A with
  | nil =>
    intro B g S hA hg
    show pullSeg.run 2 ⟨2, x :: B, g, S⟩ = _
    rw [show 2 = 1 + 1 from rfl, TM.run_add, ps2_left x B g S hg, ps2_x B (g :: S)]
    rfl
  | cons c A' ih =>
    intro B g S hA hg
    have hc : c ≠ x := hA c (by simp)
    have hA' : ∀ d ∈ A', d ≠ x := fun d hd => hA d (by simp [hd])
    rw [show (c :: A').length + 2 = 1 + (A'.length + 2) by simp; omega, TM.run_add]
    rw [show List.cons c A' ++ x :: B = c :: (A' ++ x :: B) from rfl]
    rw [ps2_left c (A' ++ x :: B) g S hg]
    rw [ih B c (g :: S) hA' hc]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ### 左扫（`5`）还原 `y→o`、`t→z` 回 `x` -/

/-- 从状态 `5` 起，左扫左文 `g :: K'`（`g` 是刚吃过的 `y`），`y` 写回 `o`、`t` 写回 `z`，
其余原样，撞到 `x` 进 `6`。步数 `|K'|+2`。 -/
theorem ps_sweep : ∀ (K' : List ΓL) (g : ΓL) (C : List ΓL) (R : List ΓL),
    (∀ c ∈ g :: K', c ≠ x) →
    pullSeg.run (K'.length + 2) ⟨5, K' ++ x :: C, g, R⟩
      = ⟨6, C, x, ((g :: K').map unmark).reverse ++ R⟩ := by
  intro K'
  induction K' with
  | nil =>
    intro g C R hx
    show pullSeg.run 2 ⟨5, x :: C, g, R⟩ = _
    rw [show 2 = 1 + 1 from rfl, TM.run_add, ps5_step x C g R (hx g (by simp)),
      ps5_x C (unmark g :: R)]
    simp
  | cons k' K'' ih =>
    intro g C R hx
    rw [show (k' :: K'').length + 2 = 1 + (K''.length + 2) by
      simp only [List.length_cons]; omega, TM.run_add]
    have hst : pullSeg.run 1 ⟨5, (k' :: K'') ++ (x :: C), g, R⟩
        = ⟨5, K'' ++ x :: C, k', unmark g :: R⟩ := by
      rw [List.cons_append]
      exact ps5_step k' (K'' ++ x :: C) g R (hx g (by simp))
    rw [hst]
    rw [ih k' C (unmark g :: R) (fun c hc => hx c (by simp [hc]))]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]


/-! ## 2. 小工具：`replicate` 拆头、`append` 结合 -/

theorem rep_succ_cons (c : ΓL) (n : ℕ) (X : List ΓL) :
    List.replicate (n + 1) c ++ X = c :: (List.replicate n c ++ X) := by
  rw [List.replicate_succ, List.cons_append]

theorem rep_pos_cons (c : ΓL) (n : ℕ) (hn : 1 ≤ n) (X : List ΓL) :
    List.replicate n c ++ X = c :: (List.replicate (n - 1) c ++ X) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [rep_succ_cons, Nat.add_sub_cancel]

theorem assoc_sym {K1 K2 K3 : List ΓL} : (K1 ++ K2) ++ K3 = K1 ++ (K2 ++ K3) :=
  List.append_assoc K1 K2 K3

theorem push_through {X K1 M : List ΓL} (c : ΓL) :
    (X ++ (c :: K1)) ++ M = X ++ (c :: (K1 ++ M)) := by
  rw [assoc_sym, ← List.cons_append]

theorem rev_concat (K R1 : List ΓL) :
    (K ++ t :: R1).reverse = R1.reverse ++ (t :: K.reverse) := by
  rw [List.reverse_append, List.reverse_cons, assoc_sym, List.singleton_append]

theorem rev_rep (n : ℕ) (c : ΓL) : (List.replicate n c).reverse = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.reverse_cons, ih, ← List.replicate_succ']
    exact List.replicate_succ

theorem pad_cons (P' : ℕ) (A M : List ΓL) (hP' : 1 ≤ P') :
    (List.replicate P' w ++ A) ++ t :: M
      = w :: ((List.replicate (P' - 1) w ++ A) ++ t :: M) := by
  conv_lhs => rw [assoc_sym]
  rw [rep_pos_cons w P' hP' (A ++ t :: M)]
  conv_rhs => rw [assoc_sym]

/-! ## 3. 单趟：`k+1` 轮 + 收尾一趟 -/

/-- 轮不变式：状态 `0`、游标在 `x`，右边 `w^(P-j) ++ A ++ t` 接着源段（已吃 `j` 个）。 -/
def pInv (P k j : ℕ) (A L R : List ΓL) : Cfg (Fin 10) ΓL :=
  ⟨0, List.replicate j o ++ L, x,
    List.replicate (P - j) w ++ A ++ t ::
      (List.replicate j y ++ (List.replicate (k + 1 - j) o ++ z :: R))⟩

/-- `1`：跳 `jj` 个 `y` 再吃一个 `o`（记 `y`），进 `2`。步数 `jj+2`。 -/
theorem ps_skip (jj : ℕ) (A : List ΓL) (S : List ΓL) :
    pullSeg.run (jj + 2) ⟨1, A, y, List.replicate jj y ++ o :: S⟩
      = ⟨2, List.replicate (jj + 1) y ++ A, y, S⟩ := by
  induction jj generalizing A with
  | zero =>
    show pullSeg.run 2 ⟨1, A, y, o :: S⟩ = _
    rw [show 2 = 1 + 1 from rfl, TM.run_add, ps1_y A o S, ps1_o (y :: A) S]
    simp
  | succ m ih =>
    rw [rep_succ_cons, show m + 1 + 2 = 1 + (m + 2) by omega, TM.run_add,
      ps1_y A y (List.replicate m y ++ o :: S)]
    rw [ih (y :: A)]
    rw [show List.replicate (m + 1 + 1) y ++ A = List.replicate (m + 1) y ++ y :: A from by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]]

/-- `1`：跳 `jj` 个 `y`，见终止符 `E`（`z` 或 `t`）转 `5` 左移一格。步数 `jj+2`。 -/
theorem ps_skipToE (jj : ℕ) (A : List ΓL) (E : ΓL) (hE : E = z ∨ E = t) (S : List ΓL) :
    pullSeg.run (jj + 2) ⟨1, A, y, List.replicate jj y ++ E :: S⟩
      = ⟨5, List.replicate jj y ++ A, y, E :: S⟩ := by
  induction jj generalizing A with
  | zero =>
    have h2 : pullSeg.run 2 ⟨1, A, y, E :: S⟩ = ⟨5, A, y, E :: S⟩ := by
      rcases hE with rfl | rfl
      · rw [show 2 = 1 + 1 from rfl, TM.run_add, ps1_y A z S, ps1_z y A S]
      · rw [show 2 = 1 + 1 from rfl, TM.run_add, ps1_y A t S, ps1_t y A S]
    simpa using h2
  | succ m ih =>
    rw [rep_succ_cons, show m + 1 + 2 = 1 + (m + 2) from by omega, TM.run_add,
      ps1_y A y (List.replicate m y ++ E :: S)]
    rw [ih (y :: A)]
    rw [show List.replicate m y ++ y :: A = List.replicate (m + 1) y ++ A from by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]]

/-- **一轮（`j = 0`）**：吃第一个 `o` 并把它抄进格区，回到同形（`j = 1`）。 -/
theorem ps_round_zero (P k : ℕ) (A L R : List ΓL) (hA : OZW A) (hP : 2 ≤ P) :
    pullSeg.run (2 * P + 2 * A.length + 8) (pInv P k 0 A L R) = pInv P k 1 A L R := by
  have hAe : OZW (List.replicate P w ++ A) := OZW_append (OZW_rep_w P) hA
  have hne : ∀ c ∈ List.replicate P w ++ A, c ≠ t := OZW_ne_t hAe
  set R1 : List ΓL := (List.replicate P w ++ A).reverse with hR1
  set X : List ΓL := List.replicate k o ++ z :: R with hX
  set S : List ΓL := (List.replicate (P - 1) w ++ A) ++ t ::
      (List.replicate 1 y ++ (List.replicate (k + 1 - 1) o ++ z :: R)) with hS
  have h1 : pullSeg.run ((List.replicate P w ++ A).length + 1) (pInv P k 0 A L R)
      = ⟨0, R1 ++ x :: L, t, o :: X⟩ := by
    rw [pInv, show k + 1 - 0 = k + 1 from rfl, show P - 0 = P from rfl, rep_succ_cons]
    exact ps_go (List.replicate P w ++ A) hne L x (by decide) (o :: X)
  have h2 : pullSeg.run 1 ⟨0, R1 ++ x :: L, t, o :: X⟩
      = ⟨1, t :: (R1 ++ x :: L), o, X⟩ :=
    ps0_t _ _ _
  have h3 : pullSeg.run 1 ⟨1, t :: (R1 ++ x :: L), o, X⟩
      = ⟨2, t :: (R1 ++ x :: L), y, X⟩ :=
    ps1_o _ _
  have h3b : (⟨2, t :: (R1 ++ x :: L), y, X⟩ : Cfg (Fin 10) ΓL)
      = ⟨2, (t :: R1) ++ x :: L, y, X⟩ := rfl
  have h4 : pullSeg.run ((t :: R1).length + 2) ⟨2, (t :: R1) ++ x :: L, y, X⟩
      = ⟨3, L, x, (t :: R1).reverse ++ y :: X⟩ :=
    ps_back _ _ _ _ (by
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact NoX_reverse (OZW_ne_x hAe) c hc) (by decide)
  have h4b : (⟨3, L, x, (t :: R1).reverse ++ y :: X⟩ : Cfg (Fin 10) ΓL)
      = ⟨3, L, x, w :: S⟩ := by
    have eA : (t :: R1).reverse = R1.reverse ++ [t] := List.reverse_cons ..
    have eB : R1.reverse = List.replicate P w ++ A := by rw [hR1, List.reverse_reverse]
    have e1 : (t :: R1).reverse ++ y :: X = List.replicate P w ++ A ++ t :: (y :: X) := by
      rw [eA, assoc_sym, List.singleton_append, eB]
    have eC : y :: X = List.replicate 1 y ++ X := by
      conv_rhs => rw [List.replicate_succ]
      rfl
    have e2 : (List.replicate P w ++ A) ++ t :: (List.replicate 1 y ++ X) = w :: S := by
      rw [hS, hX, List.replicate_one]
      exact pad_cons P A _ (by omega)
    rw [e1, eC, e2]
  have h5 : pullSeg.run 2 ⟨3, L, x, w :: S⟩ = ⟨0, o :: L, x, S⟩ := ps_write _ _
  rw [show 2 * P + 2 * A.length + 8
      = ((List.replicate P w ++ A).length + 1) + (1 + (1 +
          (((t :: R1).length + 2) + 2))) from by
    rw [hR1]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_reverse]
    omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h3b, TM.run_add, h4, h4b, h5]
  rw [pInv, hS, List.replicate_one, List.singleton_append]
  rfl

/-- **一轮（`j ≥ 1`）**：源段左边已经吃了 `j` 个 `o`。 -/
theorem ps_round_pos (P k j : ℕ) (A L R : List ΓL) (hA : OZW A) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hP : j + 2 ≤ P) :
    pullSeg.run (2 * P + 2 * A.length + 8) (pInv P k j A L R) = pInv P k (j + 1) A L R := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hAe : OZW (List.replicate (P - (j' + 1)) w ++ A) := OZW_append (OZW_rep_w _) hA
  have hne : ∀ c ∈ List.replicate (P - (j' + 1)) w ++ A, c ≠ t := OZW_ne_t hAe
  set R1 : List ΓL := (List.replicate (P - (j' + 1)) w ++ A).reverse with hR1
  set X2 : List ΓL := List.replicate (k + 1 - (j' + 1 + 1)) o ++ z :: R with hX2
  set S : List ΓL := (List.replicate (P - (j' + 1 + 1)) w ++ A) ++ t ::
      (List.replicate (j' + 1 + 1) y ++ X2) with hS
  have hyo : List.replicate (j' + 1) y ++ (List.replicate (k + 1 - (j' + 1)) o ++ z :: R)
      = y :: (List.replicate j' y ++ (o :: X2)) := by
    rw [rep_pos_cons y (j' + 1) (by omega), rep_pos_cons o (k + 1 - (j' + 1)) (by omega), hX2]
    rfl
  have h1 : pullSeg.run ((List.replicate (P - (j' + 1)) w ++ A).length + 1)
        (pInv P k (j' + 1) A L R)
      = ⟨0, R1 ++ x :: (List.replicate (j' + 1) o ++ L), t,
          List.replicate (j' + 1) y ++ (List.replicate (k + 1 - (j' + 1)) o ++ z :: R)⟩ := by
    rw [pInv]
    exact ps_go (List.replicate (P - (j' + 1)) w ++ A) hne
      (List.replicate (j' + 1) o ++ L) x (by decide) _
  have h2 : pullSeg.run 1 ⟨0, R1 ++ x :: (List.replicate (j' + 1) o ++ L), t,
        List.replicate (j' + 1) y ++ (List.replicate (k + 1 - (j' + 1)) o ++ z :: R)⟩
      = ⟨1, t :: (R1 ++ x :: (List.replicate (j' + 1) o ++ L)), y,
          List.replicate j' y ++ (o :: X2)⟩ := by
    rw [hyo]
    exact ps0_t _ _ _
  have h3 : pullSeg.run (j' + 2) ⟨1, t :: (R1 ++ x :: (List.replicate (j' + 1) o ++ L)), y,
        List.replicate j' y ++ (o :: X2)⟩
      = ⟨2, List.replicate (j' + 1) y ++ (t :: (R1 ++ x :: (List.replicate (j' + 1) o ++ L))),
          y, X2⟩ :=
    ps_skip j' _ _
  have h3b : (⟨2, List.replicate (j' + 1) y ++ (t :: (R1 ++ x :: (List.replicate (j' + 1) o ++ L))),
        y, X2⟩ : Cfg (Fin 10) ΓL)
      = ⟨2, (List.replicate (j' + 1) y ++ t :: R1) ++ x :: (List.replicate (j' + 1) o ++ L),
          y, X2⟩ := by
    rw [show List.replicate (j' + 1) y ++ (t :: (R1 ++ x :: (List.replicate (j' + 1) o ++ L)))
        = (List.replicate (j' + 1) y ++ t :: R1) ++ x :: (List.replicate (j' + 1) o ++ L)
        from (push_through (c := t) (X := List.replicate (j' + 1) y) (K1 := R1)
          (M := x :: (List.replicate (j' + 1) o ++ L))).symm]
  have h4 : pullSeg.run ((List.replicate (j' + 1) y ++ t :: R1).length + 2)
      ⟨2, (List.replicate (j' + 1) y ++ t :: R1) ++ x :: (List.replicate (j' + 1) o ++ L),
        y, X2⟩
      = ⟨3, List.replicate (j' + 1) o ++ L, x,
          (List.replicate (j' + 1) y ++ t :: R1).reverse ++ y :: X2⟩ :=
    ps_back _ _ _ _ (by
      intro c hc
      rw [List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact NoX_rep_y (j' + 1) c hc
      · decide
      · exact NoX_reverse (OZW_ne_x hAe) c hc) (by decide)
  have h4b : (⟨3, List.replicate (j' + 1) o ++ L, x,
        (List.replicate (j' + 1) y ++ t :: R1).reverse ++ y :: X2⟩ : Cfg (Fin 10) ΓL)
      = ⟨3, List.replicate (j' + 1) o ++ L, x, w :: S⟩ := by
    have eA : (List.replicate (j' + 1) y ++ t :: R1).reverse
        = R1.reverse ++ (t :: (List.replicate (j' + 1) y).reverse) := rev_concat _ _
    have eAr : (List.replicate (j' + 1) y).reverse = List.replicate (j' + 1) y := rev_rep _ _
    have eB : R1.reverse = List.replicate (P - (j' + 1)) w ++ A := by
      rw [hR1, List.reverse_reverse]
    have e1 : (List.replicate (j' + 1) y ++ t :: R1).reverse ++ y :: X2
        = List.replicate (P - (j' + 1)) w ++ A ++ t ::
            (List.replicate (j' + 1) y ++ y :: X2) := by
      rw [eA, eAr, eB, push_through, assoc_sym]
    have eC : List.replicate (j' + 1) y ++ y :: X2 = List.replicate (j' + 1 + 1) y ++ X2 := by
      conv_rhs => rw [List.replicate_succ']
      rw [assoc_sym, List.singleton_append]
    have e2 : (List.replicate (P - (j' + 1)) w ++ A) ++ t ::
          (List.replicate (j' + 1 + 1) y ++ X2) = w :: S := by
      rw [hS]
      exact pad_cons (P - (j' + 1)) A _ (by omega)
    rw [e1, eC, e2]
  have h5 : pullSeg.run 2 ⟨3, List.replicate (j' + 1) o ++ L, x, w :: S⟩
      = ⟨0, o :: (List.replicate (j' + 1) o ++ L), x, S⟩ := ps_write _ _
  rw [show 2 * P + 2 * A.length + 8
      = ((List.replicate (P - (j' + 1)) w ++ A).length + 1) + (1 + ((j' + 2) +
          (((List.replicate (j' + 1) y ++ t :: R1).length + 2) + 2))) from by
    rw [hR1]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_reverse]
    omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h3b, TM.run_add, h4, h4b, h5]
  rw [hS, hX2, pInv, List.replicate_succ]
  rfl

/-- **收尾一趟**：源段只剩 `o^(k+1)`（全被吃成 `y`），收尾写 `s`、挪游标、接受。 -/
theorem ps_fin (P k : ℕ) (A L R : List ΓL) (hA : OZW A) (hP : k + 2 ≤ P) :
    pullSeg.run (2 * P + 2 * A.length + 7) (pInv P k (k + 1) A L R)
      = ⟨8, s :: (List.replicate (k + 1) o ++ L), x,
          List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
            (List.replicate (k + 1) o ++ z :: R)⟩ := by
  have hAe : OZW (List.replicate (P - (k + 1)) w ++ A) := OZW_append (OZW_rep_w _) hA
  have hne : ∀ c ∈ List.replicate (P - (k + 1)) w ++ A, c ≠ t := OZW_ne_t hAe
  set R1 : List ΓL := (List.replicate (P - (k + 1)) w ++ A).reverse with hR1
  set L' : List ΓL := List.replicate (k + 1) o ++ L with hL'
  have h1 : pullSeg.run ((List.replicate (P - (k + 1)) w ++ A).length + 1)
        (pInv P k (k + 1) A L R)
      = ⟨0, R1 ++ x :: L', t, List.replicate (k + 1) y ++ z :: R⟩ := by
    rw [pInv, hL', show k + 1 - (k + 1) = 0 from by omega]
    exact ps_go (List.replicate (P - (k + 1)) w ++ A) hne L' x (by decide) _
  have h2 : pullSeg.run 1 ⟨0, R1 ++ x :: L', t, List.replicate (k + 1) y ++ z :: R⟩
      = ⟨1, t :: (R1 ++ x :: L'), y, List.replicate k y ++ z :: R⟩ := by
    rw [show List.replicate (k + 1) y = y :: List.replicate k y from List.replicate_succ]
    exact ps0_t _ _ _
  have h3 : pullSeg.run (k + 2) ⟨1, t :: (R1 ++ x :: L'), y, List.replicate k y ++ z :: R⟩
      = ⟨5, List.replicate k y ++ (t :: (R1 ++ x :: L')), y, z :: R⟩ :=
    ps_skipToE k _ z (Or.inl rfl) _
  have h3b : (⟨5, List.replicate k y ++ (t :: (R1 ++ x :: L')), y, z :: R⟩ : Cfg (Fin 10) ΓL)
      = ⟨5, (List.replicate k y ++ t :: R1) ++ x :: L', y, z :: R⟩ := by
    rw [show List.replicate k y ++ (t :: (R1 ++ x :: L'))
        = (List.replicate k y ++ t :: R1) ++ x :: L'
        from (push_through (c := t) (X := List.replicate k y) (K1 := R1)
          (M := x :: L')).symm]
  have h4 : pullSeg.run ((List.replicate k y ++ t :: R1).length + 2)
      ⟨5, (List.replicate k y ++ t :: R1) ++ x :: L', y, z :: R⟩
      = ⟨6, L', x, ((y :: (List.replicate k y ++ t :: R1)).map unmark).reverse ++ (z :: R)⟩ :=
    ps_sweep _ _ _ _ (by
      intro c hc
      rw [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · decide
      · exact NoX_rep_y k c hc
      · rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · decide
        · exact NoX_reverse (OZW_ne_x hAe) c hc)
  have hmap : (y :: (List.replicate k y ++ t :: R1)).map unmark
      = List.replicate (k + 1) o ++ z :: R1 := by
    have hunm : List.map unmark R1 = R1 := by
      rw [hR1]
      simp [List.map_reverse, OZW_unmark hA, unmark_w]
    rw [List.map_cons, List.map_append, List.map_cons, unmark_y, unmark_t,
      map_unmark_y_rep, hunm]
    rw [show List.replicate (k + 1) o = o :: List.replicate k o from List.replicate_succ]
    rfl
  have hrev : (List.replicate (k + 1) o ++ z :: R1).reverse
      = R1.reverse ++ z :: List.replicate (k + 1) o := by
    rw [List.reverse_append, List.reverse_cons, rev_rep, List.append_assoc, List.singleton_append]
  have hR1r : R1.reverse = List.replicate (P - (k + 1)) w ++ A := by
    rw [hR1, List.reverse_reverse]
  have h4b : (⟨6, L', x, ((y :: (List.replicate k y ++ t :: R1)).map unmark).reverse ++ (z :: R)⟩
        : Cfg (Fin 10) ΓL)
      = ⟨6, L', x, w :: (List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
          (List.replicate (k + 1) o ++ z :: R))⟩ := by
    rw [hmap, hrev, assoc_sym, ← List.cons_append, hR1r]
    conv_lhs => rw [rep_pos_cons w (P - (k + 1)) (by omega)]
    rfl
  have h5 : pullSeg.run 1 ⟨6, L', x, w :: (List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
        (List.replicate (k + 1) o ++ z :: R))⟩
      = ⟨7, s :: L', w, List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
          (List.replicate (k + 1) o ++ z :: R)⟩ :=
    ps6 _ _ _
  have h6 : pullSeg.run 1 ⟨7, s :: L', w, List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
        (List.replicate (k + 1) o ++ z :: R)⟩
      = ⟨8, s :: L', x, List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
          (List.replicate (k + 1) o ++ z :: R)⟩ :=
    ps7 _ _
  rw [show 2 * P + 2 * A.length + 7
      = ((List.replicate (P - (k + 1)) w ++ A).length + 1) + (1 + ((k + 2) +
          (((List.replicate k y ++ t :: R1).length + 2) + (1 + 1)))) from by
    rw [hR1]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_reverse]
    omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h3b, TM.run_add, h4, h4b, TM.run_add, h5, h6]

/-- 入口形状：`pInv` 在 `j = 0` 时就是「右边 `w^P ++ A ++ t` 接源段」。 -/
theorem pInv_zero_eq (P k : ℕ) (A L R : List ΓL) :
    pInv P k 0 A L R
      = ⟨0, L, x, List.replicate P w ++ A ++ t :: (List.replicate (k + 1) o ++ z :: R)⟩ := rfl

/-- **`j` 轮的复合**：从 `j = 0` 走到任意 `j ≤ k+1`。 -/
theorem ps_rounds (P k : ℕ) (A L R : List ΓL) (hA : OZW A) (hP : k + 3 ≤ P) :
    ∀ j ≤ k + 1, pullSeg.run (j * (2 * P + 2 * A.length + 8)) (pInv P k 0 A L R)
      = pInv P k j A L R := by
  intro j
  induction j with
  | zero => intro _; rw [Nat.zero_mul]; rfl
  | succ i ih =>
    intro hle
    have hi : i ≤ k + 1 := by omega
    rw [Nat.succ_mul]
    rw [TM.run_add, ih hi]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      exact ps_round_zero P k A L R hA (by omega)
    · exact ps_round_pos P k i A L R hA hpos (by omega) (by omega)

/-- **一段抄完**：从 `⟨0, L, x, w^P ++ A ++ t :: o^(k+1) ++ z :: R⟩` 出发，
把源段的 `k+1` 个 `o` 全抄进格区，写 `s`、挪游标，接受。 -/
theorem ps_run (P k : ℕ) (A L R : List ΓL) (hA : OZW A) (hP : k + 3 ≤ P) :
    pullSeg.run ((k + 1) * (2 * P + 2 * A.length + 8) + (2 * P + 2 * A.length + 7))
        ⟨0, L, x, List.replicate P w ++ A ++ t :: (List.replicate (k + 1) o ++ z :: R)⟩
      = ⟨8, s :: (List.replicate (k + 1) o ++ L), x,
          List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
            (List.replicate (k + 1) o ++ z :: R)⟩ := by
  rw [← pInv_zero_eq]
  rw [TM.run_add, ps_rounds P k A L R hA hP (k + 1) le_rfl]
  exact ps_fin P k A L R hA (by omega)

/-! ## 3.5 `ps_pre_accept` / `ps_safe`：全程不停机（`TM.seq` 串接的硬前置）

`TM.seq` 的搬运引理要「`M` 跑到接受之前每一步都没停机」。这里不必逐窗口拆（笔记里的 6 个窗口），
因为有两件现成的工具：

* `TM.not_halted_run_le`：**最后一步之前没停机 ⇒ 前面全都没停机**；
* `ps_fin` 的分解：接受前那一步（`ps6` 之后、`ps7` 之前）的状态是 `7`，头在 `w` 上。

所以只需要把「倒数第二格」算出来（就是 `ps_fin` 少走最后一步），一次到位。 -/

/-- 收尾趟走到 `ps6` 之后、`ps7` 之前：状态 `7`、头在 `w` 上，步数比 `ps_fin` 少 1。 -/
theorem ps_pre_accept (P k : ℕ) (A L R : List ΓL) (hA : OZW A) (hP : k + 2 ≤ P) :
    pullSeg.run (2 * P + 2 * A.length + 6) (pInv P k (k + 1) A L R)
      = ⟨7, s :: (List.replicate (k + 1) o ++ L), w,
          List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
            (List.replicate (k + 1) o ++ z :: R)⟩ := by
  have hAe : OZW (List.replicate (P - (k + 1)) w ++ A) := OZW_append (OZW_rep_w _) hA
  have hne : ∀ c ∈ List.replicate (P - (k + 1)) w ++ A, c ≠ t := OZW_ne_t hAe
  set R1 : List ΓL := (List.replicate (P - (k + 1)) w ++ A).reverse with hR1
  set L' : List ΓL := List.replicate (k + 1) o ++ L with hL'
  have h1 : pullSeg.run ((List.replicate (P - (k + 1)) w ++ A).length + 1)
        (pInv P k (k + 1) A L R)
      = ⟨0, R1 ++ x :: L', t, List.replicate (k + 1) y ++ z :: R⟩ := by
    rw [pInv, hL', show k + 1 - (k + 1) = 0 from by omega]
    exact ps_go (List.replicate (P - (k + 1)) w ++ A) hne L' x (by decide) _
  have h2 : pullSeg.run 1 ⟨0, R1 ++ x :: L', t, List.replicate (k + 1) y ++ z :: R⟩
      = ⟨1, t :: (R1 ++ x :: L'), y, List.replicate k y ++ z :: R⟩ := by
    rw [show List.replicate (k + 1) y = y :: List.replicate k y from List.replicate_succ]
    exact ps0_t _ _ _
  have h3 : pullSeg.run (k + 2) ⟨1, t :: (R1 ++ x :: L'), y, List.replicate k y ++ z :: R⟩
      = ⟨5, List.replicate k y ++ (t :: (R1 ++ x :: L')), y, z :: R⟩ :=
    ps_skipToE k _ z (Or.inl rfl) _
  have h3b : (⟨5, List.replicate k y ++ (t :: (R1 ++ x :: L')), y, z :: R⟩ : Cfg (Fin 10) ΓL)
      = ⟨5, (List.replicate k y ++ t :: R1) ++ x :: L', y, z :: R⟩ := by
    rw [show List.replicate k y ++ (t :: (R1 ++ x :: L'))
        = (List.replicate k y ++ t :: R1) ++ x :: L'
        from (push_through (c := t) (X := List.replicate k y) (K1 := R1)
          (M := x :: L')).symm]
  have h4 : pullSeg.run ((List.replicate k y ++ t :: R1).length + 2)
      ⟨5, (List.replicate k y ++ t :: R1) ++ x :: L', y, z :: R⟩
      = ⟨6, L', x, ((y :: (List.replicate k y ++ t :: R1)).map unmark).reverse ++ (z :: R)⟩ :=
    ps_sweep _ _ _ _ (by
      intro c hc
      rw [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · decide
      · exact NoX_rep_y k c hc
      · rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · decide
        · exact NoX_reverse (OZW_ne_x hAe) c hc)
  have hmap : (y :: (List.replicate k y ++ t :: R1)).map unmark
      = List.replicate (k + 1) o ++ z :: R1 := by
    have hunm : List.map unmark R1 = R1 := by
      rw [hR1]
      simp [List.map_reverse, OZW_unmark hA, unmark_w]
    rw [List.map_cons, List.map_append, List.map_cons, unmark_y, unmark_t,
      map_unmark_y_rep, hunm]
    rw [show List.replicate (k + 1) o = o :: List.replicate k o from List.replicate_succ]
    rfl
  have hrev : (List.replicate (k + 1) o ++ z :: R1).reverse
      = R1.reverse ++ z :: List.replicate (k + 1) o := by
    rw [List.reverse_append, List.reverse_cons, rev_rep, List.append_assoc, List.singleton_append]
  have hR1r : R1.reverse = List.replicate (P - (k + 1)) w ++ A := by
    rw [hR1, List.reverse_reverse]
  have h4b : (⟨6, L', x, ((y :: (List.replicate k y ++ t :: R1)).map unmark).reverse ++ (z :: R)⟩
        : Cfg (Fin 10) ΓL)
      = ⟨6, L', x, w :: (List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
          (List.replicate (k + 1) o ++ z :: R))⟩ := by
    rw [hmap, hrev, assoc_sym, ← List.cons_append, hR1r]
    conv_lhs => rw [rep_pos_cons w (P - (k + 1)) (by omega)]
    rfl
  have h5 : pullSeg.run 1 ⟨6, L', x, w :: (List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
        (List.replicate (k + 1) o ++ z :: R))⟩
      = ⟨7, s :: L', w, List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
          (List.replicate (k + 1) o ++ z :: R)⟩ :=
    ps6 _ _ _
  rw [show 2 * P + 2 * A.length + 6
      = ((List.replicate (P - (k + 1)) w ++ A).length + 1) + (1 + ((k + 2) +
          (((List.replicate k y ++ t :: R1).length + 2) + 1))) from by
    rw [hR1]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_reverse]
    omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h3b, TM.run_add, h4, h4b, h5]

/-- **`ps_safe`**：`pullSeg` 从入口跑到接受（`ps_run` 的显式步数）之前**每一步都不停机**。
这是把它塞进 `TM.seq` 的硬前置（`hM : ∀ i < t, state ≠ accept ∧ state ≠ reject`）。 -/
theorem ps_safe (P k : ℕ) (A L R : List ΓL) (hA : OZW A) (hP : k + 3 ≤ P) :
    ∀ j < (k + 1) * (2 * P + 2 * A.length + 8) + (2 * P + 2 * A.length + 7),
      (pullSeg.run j ⟨0, L, x, List.replicate P w ++ A ++ t ::
          (List.replicate (k + 1) o ++ z :: R)⟩).state ≠ (8 : Fin 10) ∧
      (pullSeg.run j ⟨0, L, x, List.replicate P w ++ A ++ t ::
          (List.replicate (k + 1) o ++ z :: R)⟩).state ≠ (9 : Fin 10) := by
  set N1 : ℕ := (k + 1) * (2 * P + 2 * A.length + 8) with hN1
  have hlast : pullSeg.run (N1 + (2 * P + 2 * A.length + 6))
        ⟨0, L, x, List.replicate P w ++ A ++ t :: (List.replicate (k + 1) o ++ z :: R)⟩
      = ⟨7, s :: (List.replicate (k + 1) o ++ L), w,
          List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
            (List.replicate (k + 1) o ++ z :: R)⟩ := by
    rw [← pInv_zero_eq, TM.run_add, ps_rounds P k A L R hA hP (k + 1) le_rfl]
    exact ps_pre_accept P k A L R hA (by omega)
  have hnh : ¬ pullSeg.halted (pullSeg.run (N1 + (2 * P + 2 * A.length + 6))
      ⟨0, L, x, List.replicate P w ++ A ++ t :: (List.replicate (k + 1) o ++ z :: R)⟩) := by
    rw [hlast]
    show ¬ ((7 : Fin 10) = pullSeg.accept ∨ (7 : Fin 10) = pullSeg.reject)
    exact not_or.mpr ⟨by decide, by decide⟩
  intro j hj
  have hk : ¬ pullSeg.halted (pullSeg.run (N1 + (2 * P + 2 * A.length + 7) - 1)
      ⟨0, L, x, List.replicate P w ++ A ++ t :: (List.replicate (k + 1) o ++ z :: R)⟩) := by
    rw [show N1 + (2 * P + 2 * A.length + 7) - 1 = N1 + (2 * P + 2 * A.length + 6) by omega]
    exact hnh
  have hres := TM.not_halted_run_le pullSeg
    (c := ⟨0, L, x, List.replicate P w ++ A ++ t :: (List.replicate (k + 1) o ++ z :: R)⟩)
    (k := N1 + (2 * P + 2 * A.length + 7) - 1) (i := j) (by omega) hk
  exact ⟨fun hh => hres (Or.inl hh), fun hh => hres (Or.inr hh)⟩

/-! ## 4. 回读：从格区槽位读回段长

`pullSeg` 的出口左文是 `s :: (o^n ++ L)`（**`s` 在前、`o^n` 在后**，与 `Carry.decSlotC` 的
`o^n s :: X` 恰好镜像）。这里给出这套槽位的读回函数与往返引理
（`L` 不以 `o` 开头是本套槽位的边界前提：左文通常是一摞槽位，每摞最左是 `s`）。 -/

/-- 数开头连续 `o` 的个数，返回 `(个数, 剩余)`。 -/
def takeOnes : List ΓL → ℕ × List ΓL
  | [] => (0, [])
  | c :: rest => if c = o then ((takeOnes rest).1 + 1, (takeOnes rest).2) else (0, c :: rest)

/-- 镜像版槽位读回：`s :: o^n ++ X ↦ (n, X)`。 -/
def decSlotL : List ΓL → Option (ℕ × List ΓL)
  | s :: rest => some (takeOnes rest)
  | _ => none

theorem takeOnes_o (rest : List ΓL) :
    takeOnes (o :: rest) = ((takeOnes rest).1 + 1, (takeOnes rest).2) := by
  simp [takeOnes]

theorem takeOnes_ne (c : ΓL) (rest : List ΓL) (hc : c ≠ o) :
    takeOnes (c :: rest) = (0, c :: rest) := by
  simp [takeOnes, hc]

theorem takeOnes_rep (n : ℕ) (X : List ΓL) (hX : X.head? ≠ some o) :
    takeOnes (List.replicate n o ++ X) = (n, X) := by
  induction n with
  | zero =>
    cases X with
    | nil => rfl
    | cons c l =>
      have hc : c ≠ o := by intro h; exact hX (by rw [h]; rfl)
      show takeOnes (List.replicate 0 o ++ (c :: l)) = (0, c :: l)
      rw [List.replicate_zero, List.nil_append, takeOnes_ne c l hc]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, takeOnes_o]
    show ((takeOnes (List.replicate m o ++ X)).1 + 1,
        (takeOnes (List.replicate m o ++ X)).2) = (m + 1, X)
    rw [ih]

/-- **槽位往返**：`s :: o^n ++ X`（`X` 不以 `o` 开头）读回正好是 `(n, X)`。 -/
theorem decSlotL_slot (n : ℕ) (X : List ΓL) (hX : X.head? ≠ some o) :
    decSlotL (s :: (List.replicate n o ++ X)) = some (n, X) := by
  show some (takeOnes (List.replicate n o ++ X)) = some (n, X)
  rw [takeOnes_rep n X hX]

/-- 与 `ps_run` 的出口配套：抄完 `k+1` 个单位后，槽位读回 `k+1`。 -/
theorem ps_run_readback (P k : ℕ) (A L R : List ΓL) (hA : OZW A) (hP : k + 3 ≤ P)
    (hL : L.head? ≠ some o) :
    decSlotL (s :: (List.replicate (k + 1) o ++ L)) = some (k + 1, L) :=
  decSlotL_slot (k + 1) L hL

end GapBridge

end PvsNP
