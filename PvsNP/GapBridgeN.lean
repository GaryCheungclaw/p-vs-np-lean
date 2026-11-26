import PvsNP.GapBridge

/-!
# T3 · `markN`：三次连抄之间的「挪游标 + 补标记」机（`GapBridge` 的缺件 B-2）

`pullSeg`（`GapBridge.ps_run`）一次只抄一个源段，出口是

```
⟨8, s :: o^(k+1) ++ L, x, w^(P-k-2) ++ A ++ z :: (o^(k+1) ++ z :: R)⟩
```

下一段要再抄，必须先把「紧挨下一段的那一个 `z`」就地改成 `t`（`pullSeg` 的段左边界标记），
并把读头退回游标 `x`。本文件造这台机 `markN i`：

**跳过 `M`（`M` 里没有 `z`）→ 吃掉 `i` 组「`z` + 其后的 `o`-串」→ 把第 `i+1` 个 `z` 改写成 `t` → 左扫回 `x`。**

三连抄里 `i = 0, 1, 2`（第 2/3/4 次进入时，前面已经躺了 0/1/2 个抄过的段）。
⚠️ `i` 不能省：`A` 里从第 2 次起就含 `z`（上一段的终止符），
「见第一个 `z` 就停」的写法会把**已经抄过的段**再标一遍，第三段就会抄错（详见 `NOTES_T3_bridge3_gap.md` §2）。

## 逐字结论（`markN_run0` / `markN_run1` / `markN_run2`）

```
入口 ⟨0, L, x, M ++ z :: b :: S⟩           出口 ⟨i+2, L, x, M ++ t :: b :: S⟩   （i = 0）
入口 ⟨0, L, x, M ++ z :: o' :: (r ++ z :: b :: S)⟩
                                          出口 ⟨3, L, x, M ++ z :: o' :: (r ++ t :: b :: S)⟩ （i = 1）
```
前提：`M` 无 `z` 无 `x`；每组段 `o' :: r` 非空、无 `z` 无 `x`；`b ≠ x`。
步数 `2 * (M.length + 组总长) + 5`。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace GapBridgeN

open PvsNP Lookup GapBridge

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ## 0. `NoZ`（材料里没有 `z`） -/

/-- 列表里没有 `z`。 -/
def NoZ (A : List ΓL) : Prop := ∀ c ∈ A, c ≠ z

theorem NoZ_nil : NoZ [] := by intro c hc; simp at hc

theorem NoZ_cons {A : List ΓL} (c : ΓL) (hc : c ≠ z) (h : NoZ A) : NoZ (c :: A) := by
  intro d hd
  rw [List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact hc
  · exact h d hd

theorem NoZ_append {A B : List ΓL} (h1 : NoZ A) (h2 : NoZ B) : NoZ (A ++ B) := by
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with h | h
  · exact h1 c h
  · exact h2 c h

theorem NoZ_reverse {A : List ΓL} (h : NoZ A) : NoZ A.reverse := by
  intro c hc
  rw [List.mem_reverse] at hc
  exact h c hc

theorem NoZ_rep_w (n : ℕ) : NoZ (List.replicate n w) := by
  intro c hc
  simp only [List.mem_replicate] at hc
  rw [hc.2]; decide

/-! ## 1. 机器 -/

/-- `0..i`：计数相（数到 `i` 个 `z` 之后，下一个 `z` 就是目标）；`i+1`：左扫回 `x`；`i+2`：接受。 -/
def markN (i : ℕ) : TM ℕ ΓL where
  start := 0
  accept := i + 2
  reject := i + 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q ≤ i then
      (if g = z then
        (if q < i then (q + 1, z, Dir.right) else (i + 1, t, Dir.right))
       else (q, g, Dir.right))
    else if q = i + 1 then
      (if g = x then (i + 2, x, Dir.stay) else (i + 1, g, Dir.left))
    else (q, g, Dir.stay)

theorem mn_start (i : ℕ) : (markN i).start = 0 := rfl
theorem mn_accept (i : ℕ) : (markN i).accept = i + 2 := rfl

/-! ## 2. 单步 / 扫段 -/

/-- 计数相、脚下不是 `z`：右移写回。 -/
theorem mn_pass (i q : ℕ) (hq : q ≤ i) (L : List ΓL) (b : ΓL) (hb : b ≠ z)
    (c : ΓL) (S : List ΓL) :
    (markN i).run 1 ⟨q, L, b, c :: S⟩ = ⟨q, b :: L, c, S⟩ := by
  have h8 : q ≠ i + 2 := by omega
  have h9 : q ≠ i + 3 := by omega
  show (markN i).step ⟨q, L, b, c :: S⟩ = _
  simp [TM.step, TM.halted, TM.move, markN, hq, hb, h8, h9]

/-- 计数相、脚下是 `z`、还没数够：计数 +1，右移。 -/
theorem mn_z_count (i q : ℕ) (hq : q < i) (L : List ΓL) (b : ΓL) (S : List ΓL) :
    (markN i).run 1 ⟨q, L, z, b :: S⟩ = ⟨q + 1, z :: L, b, S⟩ := by
  have hle : q ≤ i := by omega
  have h8 : q ≠ i + 2 := by omega
  have h9 : q ≠ i + 3 := by omega
  show (markN i).step ⟨q, L, z, b :: S⟩ = _
  simp [TM.step, TM.halted, TM.move, markN, hle, hq, h8, h9]

/-- 计数相、脚下是 `z`、正好数够 `i` 个：改写成 `t`，右移。 -/
theorem mn_z_mark (i : ℕ) (L : List ΓL) (b : ΓL) (S : List ΓL) :
    (markN i).run 1 ⟨i, L, z, b :: S⟩ = ⟨i + 1, t :: L, b, S⟩ := by
  have hle : i ≤ i := le_rfl
  have hlt : ¬ (i < i) := lt_irrefl i
  have h8 : i ≠ i + 2 := by omega
  have h9 : i ≠ i + 3 := by omega
  show (markN i).step ⟨i, L, z, b :: S⟩ = _
  simp [TM.step, TM.halted, TM.move, markN, hle, hlt, h8, h9]

/-- 左扫相、脚下不是 `x`：左移写回。 -/
theorem mn_back_step (i : ℕ) (c : ΓL) (A' : List ΓL) (g : ΓL) (hg : g ≠ x) (S : List ΓL) :
    (markN i).run 1 ⟨i + 1, c :: A', g, S⟩ = ⟨i + 1, A', c, g :: S⟩ := by
  have hle : ¬ (i + 1 ≤ i) := by omega
  have h8 : i + 1 ≠ i + 2 := by omega
  have h9 : i + 1 ≠ i + 3 := by omega
  show (markN i).step ⟨i + 1, c :: A', g, S⟩ = _
  simp [TM.step, TM.halted, TM.move, markN, hle, hg, h8, h9]

/-- 左扫相、脚下是 `x`：接受（不动）。 -/
theorem mn_back_x (i : ℕ) (A : List ΓL) (S : List ΓL) :
    (markN i).run 1 ⟨i + 1, A, x, S⟩ = ⟨i + 2, A, x, S⟩ := by
  have hle : ¬ (i + 1 ≤ i) := by omega
  have h8 : i + 1 ≠ i + 2 := by omega
  have h9 : i + 1 ≠ i + 3 := by omega
  show (markN i).step ⟨i + 1, A, x, S⟩ = _
  simp [TM.step, TM.halted, TM.move, markN, hle, h8, h9]

/-! ## 3. 右扫任意「无 `z` 材料」 -/

theorem mn_go_aux : ∀ (X : List ΓL) (hX : NoZ X) (hxX : NoX X) (i q : ℕ) (hq : q ≤ i)
    (L : List ΓL) (h : ΓL) (hh : h ≠ z) (S : List ΓL),
    (markN i).run (X.length + 1) ⟨q, L, h, X ++ z :: S⟩
      = ⟨q, X.reverse ++ h :: L, z, S⟩ := by
  intro X
  induction X with
  | nil =>
    intro hX hxX i q hq L h hh S
    show (markN i).run 1 ⟨q, L, h, z :: S⟩ = _
    rw [mn_pass i q hq L h hh z S]
    simp
  | cons c X ih =>
    intro hX hxX i q hq L h hh S
    have hc : c ≠ z := hX c (by simp)
    have hX' : NoZ X := fun d hd => hX d (by simp [hd])
    have hxX' : NoX X := fun d hd => hxX d (by simp [hd])
    rw [List.cons_append, show (c :: X).length + 1 = 1 + (X.length + 1) by simp; omega,
      TM.run_add, mn_pass i q hq L h hh c (X ++ z :: S)]
    rw [ih hX' hxX' i q hq (h :: L) c hc S]
    rw [List.reverse_cons, List.append_assoc]
    rfl

/-- 从状态 `q`（`q ≤ i`）、脚下 `h ≠ z` 右扫 `X`（无 `z`、无 `x`），停在 `z` 上。 -/
theorem mn_go (i q : ℕ) (hq : q ≤ i) (X : List ΓL) (hX : NoZ X) (hxX : NoX X)
    (L : List ΓL) (h : ΓL) (hh : h ≠ z) (S : List ΓL) :
    (markN i).run (X.length + 1) ⟨q, L, h, X ++ z :: S⟩
      = ⟨q, X.reverse ++ h :: L, z, S⟩ :=
  mn_go_aux X hX hxX i q hq L h hh S

/-! ## 4. 吃一组 `z :: o' :: r` -/

/-- 吃一组：脚下是这组的 `z`（状态 `q < i`），跳过后落在下一组的 `z` 上，状态 `q+1`。 -/
theorem mn_group (i q : ℕ) (hq : q < i) (o' : ΓL) (r : List ΓL) (ho' : o' ≠ z)
    (hr : NoZ r) (hxo : o' ≠ x) (hxr : NoX r) (L : List ΓL) (S : List ΓL) :
    (markN i).run (r.length + 2) ⟨q, L, z, o' :: (r ++ z :: S)⟩
      = ⟨q + 1, (o' :: r).reverse ++ z :: L, z, S⟩ := by
  rw [show r.length + 2 = 1 + (r.length + 1) by omega, TM.run_add,
    mn_z_count i q hq L o' (r ++ z :: S),
    mn_go i (q + 1) (by omega) r hr hxr (z :: L) o' ho' S]
  rw [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 5. 吃掉 `i` 组 -/

/-- 结合律小工具：`A ++ c :: (B ++ C) = (A ++ c :: B) ++ C`。 -/
theorem assoc3 (A : List ΓL) (c : ΓL) (B : List ΓL) (C : List ΓL) :
    A ++ c :: (B ++ C) = (A ++ c :: B) ++ C := by
  rw [← List.cons_append, ← List.append_assoc]

/-- 左扫相：从 `K ++ x :: L` 走回 `x` 并接受。步数 `|K|+2`。 -/
theorem mn_back_aux : ∀ (K : List ΓL), NoX K → ∀ (i : ℕ) (L : List ΓL) (g : ΓL) (hg : g ≠ x)
    (S : List ΓL),
    (markN i).run (K.length + 2) ⟨i + 1, K ++ x :: L, g, S⟩
      = ⟨i + 2, L, x, K.reverse ++ g :: S⟩ := by
  intro K
  induction K with
  | nil =>
    intro _ i L g hg S
    show (markN i).run 2 ⟨i + 1, x :: L, g, S⟩ = _
    rw [show 2 = 1 + 1 from rfl, TM.run_add, mn_back_step i x L g hg S, mn_back_x i L (g :: S)]
    simp
  | cons k K ih =>
    intro hK i L g hg S
    have hk : k ≠ x := hK k (by simp)
    have hK' : NoX K := fun d hd => hK d (by simp [hd])
    rw [show (k :: K).length + 2 = 1 + (K.length + 2) by simp; omega, TM.run_add]
    rw [List.cons_append]
    rw [mn_back_step i k (K ++ x :: L) g hg S]
    rw [ih hK' i L k hk (g :: S)]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 6. 三个实例（`i = 0, 1, 2`，三连抄只用这三个） -/

/-- `i = 0`：把紧挨材料的那个 `z` 改写成 `t`（第 2 次抄写用）。 -/
theorem markN_run0 (M : List ΓL) (hM : NoZ M) (hxM : NoX M)
    (L : List ΓL) (b : ΓL) (hb : b ≠ x) (S : List ΓL) :
    (markN 0).run (2 * M.length + 5) ⟨0, L, x, M ++ z :: b :: S⟩
      = ⟨2, L, x, M ++ t :: b :: S⟩ := by
  have h1 : (markN 0).run (M.length + 1) ⟨0, L, x, M ++ z :: b :: S⟩
      = ⟨0, M.reverse ++ x :: L, z, b :: S⟩ :=
    mn_go 0 0 (by omega) M hM hxM L x (by decide) (b :: S)
  have h2 : (markN 0).run 1 ⟨0, M.reverse ++ x :: L, z, b :: S⟩
      = ⟨1, t :: (M.reverse ++ x :: L), b, S⟩ :=
    mn_z_mark 0 (M.reverse ++ x :: L) b S
  have h3 : (markN 0).run ((t :: M.reverse).length + 2)
      ⟨1, (t :: M.reverse) ++ x :: L, b, S⟩
      = ⟨2, L, x, (t :: M.reverse).reverse ++ b :: S⟩ :=
    mn_back_aux (t :: M.reverse) (NoX_cons t (by decide) (NoX_reverse hxM)) 0 L b hb S
  rw [show 2 * M.length + 5
      = (M.length + 1) + (1 + ((t :: M.reverse).length + 2)) from by
    simp only [List.length_cons, List.length_reverse]; omega]
  rw [TM.run_add, h1, TM.run_add, h2]
  rw [show t :: (M.reverse ++ x :: L) = (t :: M.reverse) ++ x :: L from rfl, h3]
  rw [show (t :: M.reverse).reverse ++ b :: S = M ++ t :: b :: S from by simp]

/-- `i = 1`：跳过一组 `z :: o' :: r`，把下一个 `z` 改写成 `t`（第 3 次抄写用）。 -/
theorem markN_run1 (M : List ΓL) (hM : NoZ M) (hxM : NoX M)
    (o' : ΓL) (r : List ΓL) (ho' : o' ≠ z) (hr : NoZ r) (hxo : o' ≠ x) (hxr : NoX r)
    (L : List ΓL) (b : ΓL) (hb : b ≠ x) (S : List ΓL) :
    (markN 1).run (2 * (M.length + (r.length + 2)) + 5)
      ⟨0, L, x, M ++ z :: o' :: (r ++ z :: b :: S)⟩
      = ⟨3, L, x, M ++ z :: o' :: (r ++ t :: b :: S)⟩ := by
  set A : List ΓL := (o' :: r).reverse ++ z :: M.reverse with hA
  have h1 : (markN 1).run (M.length + 1) ⟨0, L, x, M ++ z :: o' :: (r ++ z :: b :: S)⟩
      = ⟨0, M.reverse ++ x :: L, z, o' :: (r ++ z :: b :: S)⟩ :=
    mn_go 1 0 (by omega) M hM hxM L x (by decide) (o' :: (r ++ z :: b :: S))
  have h2 : (markN 1).run (r.length + 2) ⟨0, M.reverse ++ x :: L, z, o' :: (r ++ z :: b :: S)⟩
      = ⟨1, A ++ x :: L, z, b :: S⟩ := by
    have hh := mn_group 1 0 (by omega) o' r ho' hr hxo hxr (M.reverse ++ x :: L) (b :: S)
    rw [hA]
    simpa [assoc3] using hh
  have h3 : (markN 1).run 1 ⟨1, A ++ x :: L, z, b :: S⟩
      = ⟨2, t :: (A ++ x :: L), b, S⟩ :=
    mn_z_mark 1 (A ++ x :: L) b S
  have hK : NoX (t :: A) := by
    rw [hA]
    exact NoX_cons t (by decide)
      (NoX_append (NoX_reverse (NoX_cons o' hxo hxr))
        (NoX_cons z (by decide) (NoX_reverse hxM)))
  have h4 : (markN 1).run ((t :: A).length + 2) ⟨2, (t :: A) ++ x :: L, b, S⟩
      = ⟨3, L, x, (t :: A).reverse ++ b :: S⟩ :=
    mn_back_aux (t :: A) hK 1 L b hb S
  rw [show 2 * (M.length + (r.length + 2)) + 5
      = (M.length + 1) + ((r.length + 2) + (1 + ((t :: A).length + 2))) from by
    rw [hA]
    simp only [List.length_cons, List.length_append, List.length_reverse]; omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3]
  rw [show t :: (A ++ x :: L) = (t :: A) ++ x :: L from rfl, h4]
  rw [show (t :: A).reverse ++ b :: S = M ++ z :: o' :: (r ++ t :: b :: S) from by
    rw [hA]
    simp]

/-- `i = 2`：跳过两组，把第三个 `z` 改写成 `t`（第 4 次抄写用）。 -/
theorem markN_run2 (M : List ΓL) (hM : NoZ M) (hxM : NoX M)
    (o₁ : ΓL) (r₁ : List ΓL) (h₁o : o₁ ≠ z) (h₁r : NoZ r₁) (h₁x : o₁ ≠ x) (h₁xr : NoX r₁)
    (o₂ : ΓL) (r₂ : List ΓL) (h₂o : o₂ ≠ z) (h₂r : NoZ r₂) (h₂x : o₂ ≠ x) (h₂xr : NoX r₂)
    (L : List ΓL) (b : ΓL) (hb : b ≠ x) (S : List ΓL) :
    (markN 2).run (2 * (M.length + (r₁.length + 2) + (r₂.length + 2)) + 5)
      ⟨0, L, x, M ++ z :: o₁ :: (r₁ ++ z :: o₂ :: (r₂ ++ z :: b :: S))⟩
      = ⟨4, L, x, M ++ z :: o₁ :: (r₁ ++ z :: o₂ :: (r₂ ++ t :: b :: S))⟩ := by
  set A₁ : List ΓL := (o₁ :: r₁).reverse ++ z :: M.reverse with hA₁
  set A₂ : List ΓL := (o₂ :: r₂).reverse ++ z :: A₁ with hA₂
  have h1 : (markN 2).run (M.length + 1)
      ⟨0, L, x, M ++ z :: o₁ :: (r₁ ++ z :: o₂ :: (r₂ ++ z :: b :: S))⟩
      = ⟨0, M.reverse ++ x :: L, z, o₁ :: (r₁ ++ z :: o₂ :: (r₂ ++ z :: b :: S))⟩ :=
    mn_go 2 0 (by omega) M hM hxM L x (by decide) _
  have h2 : (markN 2).run (r₁.length + 2)
      ⟨0, M.reverse ++ x :: L, z, o₁ :: (r₁ ++ z :: o₂ :: (r₂ ++ z :: b :: S))⟩
      = ⟨1, A₁ ++ x :: L, z, o₂ :: (r₂ ++ z :: b :: S)⟩ := by
    have hh := mn_group 2 0 (by omega) o₁ r₁ h₁o h₁r h₁x h₁xr (M.reverse ++ x :: L)
      (o₂ :: (r₂ ++ z :: b :: S))
    rw [hA₁]
    simpa [assoc3] using hh
  have h3 : (markN 2).run (r₂.length + 2) ⟨1, A₁ ++ x :: L, z, o₂ :: (r₂ ++ z :: b :: S)⟩
      = ⟨2, A₂ ++ x :: L, z, b :: S⟩ := by
    have hh := mn_group 2 1 (by omega) o₂ r₂ h₂o h₂r h₂x h₂xr (A₁ ++ x :: L) (b :: S)
    rw [hA₂]
    simpa [assoc3] using hh
  have h4 : (markN 2).run 1 ⟨2, A₂ ++ x :: L, z, b :: S⟩
      = ⟨3, t :: (A₂ ++ x :: L), b, S⟩ :=
    mn_z_mark 2 (A₂ ++ x :: L) b S
  have hK : NoX (t :: A₂) := by
    rw [hA₂, hA₁]
    exact NoX_cons t (by decide)
      (NoX_append (NoX_reverse (NoX_cons o₂ h₂x h₂xr))
        (NoX_cons z (by decide)
          (NoX_append (NoX_reverse (NoX_cons o₁ h₁x h₁xr))
            (NoX_cons z (by decide) (NoX_reverse hxM)))))
  have h5 : (markN 2).run ((t :: A₂).length + 2) ⟨3, (t :: A₂) ++ x :: L, b, S⟩
      = ⟨4, L, x, (t :: A₂).reverse ++ b :: S⟩ :=
    mn_back_aux (t :: A₂) hK 2 L b hb S
  rw [show 2 * (M.length + (r₁.length + 2) + (r₂.length + 2)) + 5
      = (M.length + 1) + ((r₁.length + 2) + ((r₂.length + 2) +
          (1 + ((t :: A₂).length + 2)))) from by
    rw [hA₂, hA₁]
    simp only [List.length_cons, List.length_append, List.length_reverse]; omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4]
  rw [show t :: (A₂ ++ x :: L) = (t :: A₂) ++ x :: L from rfl, h5]
  rw [show (t :: A₂).reverse ++ b :: S = M ++ z :: o₁ :: (r₁ ++ z :: o₂ :: (r₂ ++ t :: b :: S)) from by
    rw [hA₂, hA₁]
    simp]

end GapBridgeN
end PvsNP
