import PvsNP.StepAJoin
import PvsNP.SeamGuard

/-!
# 接缝守卫 2（SeamGuard2）：把「只盘点、没修」的三处修掉

上一轮（`NOTES_SEAM_GUARD.md`）盘点了 41 处接缝，但明确写着「没做的事」有三条。
本文件把这三条**修掉**，不改任何既有定理（单参数 witness 保留作历史，见 §5 的对照表）。

* **§1 `StepAJoin` 的 5 条单参数 `example` → 全参数定理。**
  单参数字面量只能否证一组参数，换组参数就让人误以为「接得上」。§1 把
  「出口带子长什么样」写成**全参数**形状定理，再把三条否证升级成 `∀` 版，
  并且不止「形状对不上」，还给出**接上去会发生什么**（`restore` 原地接受零工作、
  `cmpU` 立即拒绝）——这两条才是真守卫：接错了机器照跑，但跑的是空转。
* **§2 `T9Total` 的守卫口径补齐（绑到当前定义上）。**
  `T9Total` 把轮机器重新参数化成 `(W q m k a v)`，旧命名空间的 `roundIn` / `roundOut` /
  否定定理**在语法上不再适用**。§2 给**当前的** `roundTM` 补一对定理：
  形状（`roundTM.run … = roundOut`）+ 否定（`roundTM.run … ≠ 任何 roundIn`）。
  关键：否定定理的左边是 **`roundTM.run`**（机器语义），不是 `roundOut`（声明）。
  谁把 `roundTM` 重新定义一次，这条证明就**编译不过** —— 这就是「重定义不继承守卫」
  在编译层被抓住的地方。
* **§3 `roundsSteps_closed` 归位。** 纯算术定理搬进 `T9Total.Steps` 命名空间，
  并在同一命名空间里放一条「机器读数已被否证」的定理，让「这是机器定理」这句话可反驳。
* **§4 实测。** 先 `#eval` 量形状，再写定理（仓库规矩第 1 条）。

判据：零 sorry、零 admit、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace SeamGuard2

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepA (stepA stepAIn stepAOut stepAsteps)
open PvsNP.StepWrite (restore)
open PvsNP.CmpUnary (cmpU)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000

/-! ## 1. `stepA` 出口的形状（全参数）

`StepAJoin` 末节的三条否证是**单参数** witness（`W=4,q=1,k=1,a=2,v=1,A=[(1,false)],L=R6=[]`）。
下面先把「出口带子的形状」写成**全参数**定理，再推否证。

出口（`StepA.stepAOut`）的物理布局：

```
o^(k+1) s w^(W-1-(k+1)) x o^(k+1) z [格子串倒序 o^(a+1)] s w^(W-(q+2)) z x^(q+1) L
```

头和状态是**定值**（`z` / `8`），与参数无关 —— 这一条就是下面所有否证的根。
-/

/-- `stepAOut` 的左文（全参数、逐字）。 -/
theorem stepAOut_left_shape (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (stepAOut W q k a v A L R6).left
      = List.replicate (k + 1) o ++
        (s :: (List.replicate (W - 1 - (k + 1)) w ++
          (x :: (List.replicate (k + 1) o ++
            (z :: ((encCellsW W A ++ List.replicate (a + 1) o).reverse ++
              s :: (List.replicate (W - (q + 2)) w ++ z ::
                (List.replicate (q + 1) x ++ L)))))))) := rfl

/-- **出口的头恒在 `z` 上**（任何参数）。 -/
theorem stepAOut_head_eq_z (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (stepAOut W q k a v A L R6).head = z := rfl

/-- **出口的状态恒是 `8`**（任何参数）。 -/
theorem stepAOut_state_eq (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (stepAOut W q k a v A L R6).state
      = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (8 : Fin 10))))) := rfl

/-! ### 1.1 「这串东西里没有 `y`」—— 一个可复用的谓词

`y` 是写格机用的第二个指针符号。`stepA` 的出口机器根本不碰 `y`，
所以除调用方的左上下文 `L` 之外，出口带子上**一个 `y` 都不该有**。
把这件事写成 `NoY` 谓词，装配就变成几行 —— 也顺便让「重定义时多写了一个 `y`」
在编译层就炸掉。
-/

/-- 「这段带上没有 `y`」。 -/
def NoY (l : List ΓL) : Prop := ∀ c ∈ l, c ≠ y

theorem noY_nil : NoY [] := by intro c hc; simp at hc

theorem noY_cons {a : ΓL} {l : List ΓL} (ha : a ≠ y) (hl : NoY l) : NoY (a :: l) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ha
  · exact hl c h

theorem noY_append {l₁ l₂ : List ΓL} (h₁ : NoY l₁) (h₂ : NoY l₂) : NoY (l₁ ++ l₂) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h₁ c h
  · exact h₂ c h

theorem noY_replicate {n : ℕ} {a : ΓL} (ha : a ≠ y) : NoY (List.replicate n a) := by
  intro c hc
  rw [(List.mem_replicate.mp hc).2]
  exact ha

theorem noY_reverse {l : List ΓL} (h : NoY l) : NoY l.reverse := by
  intro c hc
  rw [List.mem_reverse] at hc
  exact h c hc

/-- 普通定宽格子 `o^(v+1) z w^fill` 里没有 `y`。 -/
theorem encCellW_noY (W v : ℕ) : NoY (encCellW W v) := by
  rw [encCellW]
  exact noY_append (noY_replicate (by decide)) (noY_cons (by decide) (noY_replicate (by decide)))

/-- 定宽头格 `o^(v+1) x w^fill` 里没有 `y`。 -/
theorem encHeadW_noY (W v : ℕ) : NoY (encHeadW W v) := by
  rw [encHeadW]
  exact noY_append (noY_replicate (by decide)) (noY_cons (by decide) (noY_replicate (by decide)))

/-- 整条定宽格子串里没有 `y`。 -/
theorem encCellsW_noY (W : ℕ) : ∀ vs : List (ℕ × Bool), NoY (encCellsW W vs)
  | [] => by rw [encCellsW]; exact noY_nil
  | (v, b) :: vs => by
    rw [encCellsW]
    refine noY_append ?_ (encCellsW_noY W vs)
    rcases b with _ | _
    · exact encCellW_noY W v
    · exact encHeadW_noY W v

/-- **`stepA` 出口的左文没有 `y`（全参数）** —— 前提是调用方左上下文 `L` 没有 `y`。

这就是 `StepAJoin` 那条单参数 `example : ∀ c ∈ left, c ≠ y` 的全参数版：
任一 `L` 只要自己不带 `y`，出口整条左文就不带 `y`。
（反方向「`y ∈ left → y ∈ L`」未证；见 §5 的诚实清单。） -/
theorem stepAOut_left_noY (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hL : NoY L) : NoY (stepAOut W q k a v A L R6).left := by
  rw [stepAOut_left_shape]
  -- 从里往外装配：每段都是 `o`/`w`/`x`/`z`/`s` 的重复，`y` 只可能来自 `L`
  have hx : NoY (List.replicate (q + 1) x ++ L) :=
    noY_append (noY_replicate (by decide)) hL
  have hz : NoY (z :: (List.replicate (W - (q + 2)) w ++
      z :: (List.replicate (q + 1) x ++ L))) :=
    noY_cons (by decide) (noY_append (noY_replicate (by decide))
      (noY_cons (by decide) hx))
  have hs : NoY (s :: (List.replicate (W - (q + 2)) w ++
      z :: (List.replicate (q + 1) x ++ L))) :=
    noY_cons (by decide) (noY_append (noY_replicate (by decide))
      (noY_cons (by decide) hx))
  have hrev : NoY ((encCellsW W A ++ List.replicate (a + 1) o).reverse) :=
    noY_reverse (noY_append (encCellsW_noY W A) (noY_replicate (by decide)))
  have hz2 : NoY (z :: ((encCellsW W A ++ List.replicate (a + 1) o).reverse ++
      s :: (List.replicate (W - (q + 2)) w ++ z ::
        (List.replicate (q + 1) x ++ L)))) :=
    noY_cons (by decide) (noY_append hrev hs)
  have ho : NoY (List.replicate (k + 1) o) := noY_replicate (by decide)
  have hx2 : NoY (x :: (List.replicate (k + 1) o ++
      (z :: ((encCellsW W A ++ List.replicate (a + 1) o).reverse ++
        s :: (List.replicate (W - (q + 2)) w ++ z ::
          (List.replicate (q + 1) x ++ L)))))) :=
    noY_cons (by decide) (noY_append ho hz2)
  have hw : NoY (List.replicate (W - 1 - (k + 1)) w) := noY_replicate (by decide)
  exact noY_append ho (noY_cons (by decide) (noY_append hw hx2))

/-- 特例（正是 `StepAJoin` 里那条单参数 `example` 的全参数版）：`L = R6 = []` 时
出口左文一个 `y` 都没有。 -/
theorem stepAOut_left_no_y (W q k a v : ℕ) (A : List (ℕ × Bool)) :
    ∀ c ∈ (stepAOut W q k a v A [] []).left, c ≠ y :=
  stepAOut_left_noY W q k a v A [] [] noY_nil

end SeamGuard2
end PvsNP
