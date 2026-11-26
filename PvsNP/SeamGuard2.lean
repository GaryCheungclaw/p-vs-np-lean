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

/-! ### 1.2 出口左文的长度（闭式，全参数）

取代 `StepAJoin` 里那条 `left.length = 20`（单参数）。任何参数下都能直接算：

```
len = (k+1) + 1 + (W-1-(k+1)) + 1 + (k+1) + 1 + (|encCellsW W A| + (a+1)) + 1 + (W-(q+2)) + 1 + (q+1) + |L|
```
-/

/-- **出口左文长度的闭式**（全参数）。`W=4,q=1,k=1,a=2,v=1,A=[(1,false)],L=R6=[]` 时
回落到 `StepAJoin` 的 `20`（见下一条）。 -/
theorem stepAOut_left_length (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (stepAOut W q k a v A L R6).left.length
      = (k + 1) + 1 + (W - 1 - (k + 1)) + 1 + (k + 1) + 1
        + ((encCellsW W A).length + (a + 1)) + 1 + (W - (q + 2)) + 1 + (q + 1) + L.length := by
  rw [stepAOut_left_shape]
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_replicate]
  omega

/-- 闭式回落到旧 witness：`W=4,q=1,k=1,a=2,v=1,A=[(1,false)]` ⇒ `20`。 -/
theorem stepAOut_left_length_test :
    (stepAOut 4 1 1 2 1 [(1, false)] [] []).left.length = 20 := by
  rw [stepAOut_left_length]
  decide

/-! ## 2. 三族否证：从单参数 witness 升级成全参数定理

`StepAJoin` 末节（约 124–141 行）的 `example … := by decide` 只否证了**一组**参数。
下面 `∀` 版，并且**每族都给三个层次**：

| 层次 | 说什么 |
|---|---|
| 符号 | `stepAOut` 的头恒是 `z`（全参数） |
| 形状 | 因此它**不可能**是下游机器的入口型（全参数、任何下游参数都不行） |
| 后果 | 真接上去会怎样（`restore` 零工作接受 / `cmpU` 立即拒绝） |

第三层最重要：形状不对**不会**触发任何报错，`TM.seq` 照交接，机器照跑。
-/

/-- 族 1（符号）：出口的头恒不可能是 `y`（任何参数）。 -/
theorem stepAOut_head_ne_y (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (stepAOut W q k a v A L R6).head ≠ y := by
  rw [stepAOut_head_eq_z]
  decide

/-- 族 2（符号）：出口的头恒不可能是 `o`（任何参数）。 -/
theorem stepAOut_head_ne_o (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (stepAOut W q k a v A L R6).head ≠ o := by
  rw [stepAOut_head_eq_z]
  decide

/-! ### 2.1 族 1：接阶段 7（`restore`）

`restore` 唯一的契约（`StepWrite.restore_run`）是

```
restore.run (k+2) ⟨0, L, y, y^k z R⟩ = ⟨1, o^(k+1) L, z, R⟩
```

入口型：状态 `0`、**头压 `y`**。出口的头是 `z`，于是：

* `stepAOut_ne_restore_entry`：无论 `restore` 那边怎么选参数（`L'`、`m'`、`R'`），
  出口**都不是**它的入口型 —— 全参数否定；
* `stepAOut_to_restore_noop`：真接上去，`restore` **一步进接受态、一格没写**（`y→o` 的活全没干）。
  这就是「接错的接缝」最典型的后果：编译过、跑得过、结果错。
-/

/-- **族 1 全参数否定**：`stepAOut` 的出口不是 `restore` 的任何入口型。 -/
theorem stepAOut_ne_restore_entry (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (L' R' : List ΓL) (m' : ℕ) :
    (⟨restore.start, (stepAOut W q k a v A L R6).left,
        (stepAOut W q k a v A L R6).head, (stepAOut W q k a v A L R6).right⟩
          : Cfg (Fin 3) ΓL)
      ≠ ⟨restore.start, L', y, List.replicate m' y ++ z :: R'⟩ := by
  intro h
  have hh : (stepAOut W q k a v A L R6).head = y := by
    have := congrArg (fun c : Cfg (Fin 3) ΓL => c.head) h
    simpa using this
  exact stepAOut_head_ne_y W q k a v A L R6 hh

/-- **族 1 后果**：接上去 `restore` 原地接受，零工作（`y→o` 一个都没改）。 -/
theorem stepAOut_to_restore_noop (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    restore.run 1 ⟨restore.start, (stepAOut W q k a v A L R6).left,
        (stepAOut W q k a v A L R6).head, (stepAOut W q k a v A L R6).right⟩
      = ⟨restore.accept, (stepAOut W q k a v A L R6).left,
        (stepAOut W q k a v A L R6).head, (stepAOut W q k a v A L R6).right⟩ := by
  rw [stepAOut_head_eq_z]
  exact StepWrite.restore_z (stepAOut W q k a v A L R6).left (stepAOut W q k a v A L R6).right

/-! ### 2.2 族 2：接阶段 8c（`roundOne` 的 `cmpU` 前缀）

`cmpU` 的入口型（`CmpUnary.cmpU_ne_lt_explicit` / `cmpU_ne_gt_explicit`）是
状态 `0`、**头压 `o`**，右文 `o^a z o o^b z R`。出口的头是 `z`，于是：

* `stepAOut_ne_cmpU_entry`：全参数否定（任何 `a' b' L' R'` 都不行）；
* `stepAOut_to_cmpU_reject`：真接上去，`cmpU` **第一步就进拒绝态**（`q=0` 且 `g ≠ o` ⇒ `→ 12`）。
  这条和族 1 正好一对：族 1 是「静默空转」，族 2 是「立刻报废」。
-/

/-- **族 2 全参数否定**：`stepAOut` 的出口不是 `cmpU` 的任何入口型。 -/
theorem stepAOut_ne_cmpU_entry (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (a' b' : ℕ) (L' R' : List ΓL) :
    (⟨(0 : Fin 13), (stepAOut W q k a v A L R6).left,
        (stepAOut W q k a v A L R6).head, (stepAOut W q k a v A L R6).right⟩
          : Cfg (Fin 13) ΓL)
      ≠ ⟨(0 : Fin 13), L', o, List.replicate a' o ++ z :: o ::
          (List.replicate b' o ++ z :: R')⟩ := by
  intro h
  have hh : (stepAOut W q k a v A L R6).head = o := by
    have := congrArg (fun c : Cfg (Fin 13) ΓL => c.head) h
    simpa using this
  exact stepAOut_head_ne_o W q k a v A L R6 hh

/-- **族 2 后果**：接上去 `cmpU` 第一步就拒绝（零进展）。 -/
theorem stepAOut_to_cmpU_reject (W q k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    cmpU.run 1 ⟨(0 : Fin 13), (stepAOut W q k a v A L R6).left,
        (stepAOut W q k a v A L R6).head, (stepAOut W q k a v A L R6).right⟩
      = ⟨(12 : Fin 13), (stepAOut W q k a v A L R6).left,
        (stepAOut W q k a v A L R6).head, (stepAOut W q k a v A L R6).right⟩ := by
  rw [stepAOut_head_eq_z]
  simp [TM.run, TM.step, TM.halted, TM.move, CmpUnary.cmpU]

/-! ## 3. `T9Total`：把守卫重新绑到**当前**定义上（形状 + 否定，成对）

### 3.1 病根（`NOTES_SEAM_GUARD` §5.1）

`T9Total` 把轮机器重新参数化成 `(W q m k a v)`，并把 `roundIn` / `roundOut` 换成了
新的形状。旧的否定定理（`T9Loop3` / `T9Loop4` 那批）**在语法上不再适用**，
于是它重新裸奔，直到有人 `#eval` 出垃圾再补一遍。

`TM.seq` 不会提醒你「你换了下游机器」，所以「重定义不继承守卫」只能在**编译层**抓。
抓法：守卫的陈述里必须出现**被重定义的那个名字**。

### 3.2 成对守卫

| 定理 | 陈述里的名字 | 作用 |
|---|---|---|
| `roundTM_run_shape` | `roundTM.run` | 形状：声明口径 `roundOut` **等于**机器真跑的结果 |
| `roundTM_run_ne_roundIn` | `roundTM.run` | 否定：机器真跑的结果**不是任何** `roundIn`（任何参数都不行） |

关键是左端是 `roundTM.run …`（**机器语义**），不是 `roundOut …`（**声明**）。
这两条一改 `roundTM`（重新参数化、换下游、改交接）就同时编译不过；
而 `roundOut_ne_roundIn`（只提 `roundOut`）在那种情形下**会静默失效** ——
它只证明「我们**声称**的出口接不上」，没证明「**机器真的**出口接不上」。

另外两条「定义锚」把这件事钉死到定义本身上（`rfl` 级）：
`roundTM_def_anchor` / `roundIn_def_anchor`。改定义 ⇒ 这两条直接爆。
-/

/-- **形状守卫**（绑 `roundTM.run`）：一轮真跑的结果 = 声明口径 `roundOut`。 -/
theorem roundTM_run_shape (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    T9Total.roundTM.run (T9Total.roundSteps W q m k a v A)
        (T9Total.roundIn W q m k a v A L R6)
      = T9Total.roundOut W q m k a v A L R6 :=
  T9Total.round_run W q m k a v A L R6 hq haW hv hk hm hA

/-- **否定守卫**（绑 `roundTM.run`）：一轮**真跑**的结果不是任何一轮的入口 ——
下游参数怎么选、怎么重新参数化都不行。

跟 `T9Total.roundOut_ne_roundIn` 的区别就在左边：那条说「我们声明的出口 ≠ 入口」，
这条说「**机器跑出来的**东西 ≠ 入口」。后者才经得住 `roundTM` 被重定义。 -/
theorem roundTM_run_ne_roundIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W)
    (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    T9Total.roundTM.run (T9Total.roundSteps W q m k a v A)
        (T9Total.roundIn W q m k a v A L R6)
      ≠ T9Total.roundIn W' q' m' k' a' v' A' L' R6' := by
  rw [T9Total.round_run W q m k a v A L R6 hq haW hv hk hm hA]
  exact T9Total.roundOut_ne_roundIn W q m k a v A L R6 W' q' m' k' a' v' A' L' R6'

/-- 特例：一轮真跑的结果不是**它自己**的入口（没有不动点、没有闭环）。 -/
theorem roundTM_no_self_loop (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    T9Total.roundTM.run (T9Total.roundSteps W q m k a v A)
        (T9Total.roundIn W q m k a v A L R6)
      ≠ T9Total.roundIn W q m k a v A L R6 :=
  roundTM_run_ne_roundIn W q m k a v A L R6 hq haW hv hk hm hA
    W q m k a v A L R6

/-- 定义锚：当前的轮机器就是 `ChainJoin.joinTM`（`oneStep ▸ phase12`）。 -/
theorem roundTM_def_anchor : T9Total.roundTM = ChainJoin.joinTM := rfl

/-- 定义锚：当前的轮入口就是 `oneStepIn` 抬一层。 -/
theorem roundIn_def_anchor (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    T9Total.roundIn W q m k a v A L R6
      = ChainJoin.inject (StepB.oneStepIn W q m k a v A L R6) := rfl

end SeamGuard2
end PvsNP

/-!
## 4. `roundsSteps_closed` 归位：纯算术，与机器无关

`T9Total` §5 里 `roundsSteps_closed`

```
roundsSteps W q m a v A K = K * roundSteps W q m 0 a v A + (2W+11) * Σ_{i<K} i
```

摆在一堆 `CountBits` / `CountAll` 旁边，很容易被读成「k 轮机器已挂上计数层」。
它其实只说了一件事：**「每轮步数对轮号是线性的」⇒「K 轮总步数 = 那个闭式」**。
这一步是**纯算术**，跟机器无关 —— 下面 `roundsSteps_closed_arith_only` 把这件事
证死：换任何 `f`，只要 `f i = f 0 + (2W+11)*i`，同一个闭式就成立。

归位方式（不改 `T9Total.lean`，它本来的定理原封不动）：

1. 纯算术版搬进 `T9Total.Steps` 命名空间（`roundsSteps_closed` / `sum_arith_linear` /
   `roundsSteps_closed_arith_only`）；
2. 同一命名空间里放一条 `roundsSteps_no_machine_reading`：**机器读数**（K 轮串起来）
   已被 §3 否证（`roundTM.run … ≠ roundIn …`），所以这个闭式**不可能**升级成机器定理。
   这条让「它证了机器性质」这句话**可反驳**。
-/

namespace PvsNP
namespace T9Total
namespace Steps

open PvsNP.Lookup (ΓL)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- 「每轮步数对轮号线性」⇒「前 K 轮之和 = 闭式」。纯算术。 -/
theorem sum_arith_linear (c d K : ℕ) :
    (∑ i ∈ Finset.range K, (c + d * i)) = K * c + d * ∑ i ∈ Finset.range K, i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **这条定理不需要任何机器**：只要 `f` 对轮号线性，闭式就成立。
`f` 是步数函数、是骰子点数、是任何东西都行。 -/
theorem roundsSteps_closed_arith_only (W : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i, f i = f 0 + (2 * W + 11) * i) (K : ℕ) :
    (∑ i ∈ Finset.range K, f i) = K * f 0 + (2 * W + 11) * ∑ i ∈ Finset.range K, i := by
  rw [show (∑ i ∈ Finset.range K, f i)
      = ∑ i ∈ Finset.range K, (f 0 + (2 * W + 11) * i) from
    Finset.sum_congr rfl (fun i _ => hf i)]
  exact sum_arith_linear (f 0) (2 * W + 11) K

/-- **归位后的 `roundsSteps_closed`**（纯算术，与机器无关）。
与 `T9Total.roundsSteps_closed` 逐字等价，只是搬进了 `T9Total.Steps`。 -/
theorem roundsSteps_closed (W q m a v : ℕ) (A : List (ℕ × Bool)) (K : ℕ) (hW : 1 ≤ W) :
    roundsSteps W q m a v A K
      = K * roundSteps W q m 0 a v A + (2 * W + 11) * ∑ i ∈ Finset.range K, i :=
  T9Total.roundsSteps_closed W q m a v A K hW

/-- **反面（本命名空间的护栏）**：把这个闭式读成「K 轮机器」是错的 ——
每轮**真跑**的出口接不回任何一轮的入口，K 轮循环不存在。
（搬自 `SeamGuard2.roundTM_run_ne_roundIn`；陈述里带 `roundTM.run`，
谁重新定义轮机器，这条就编译不过。） -/
theorem roundsSteps_no_machine_reading (W q m k a v : ℕ) (A : List (ℕ × Bool))
    (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W)
    (W' q' m' k' a' v' : ℕ) (A' : List (ℕ × Bool)) (L' R6' : List ΓL) :
    roundTM.run (roundSteps W q m k a v A) (roundIn W q m k a v A L R6)
      ≠ roundIn W' q' m' k' a' v' A' L' R6' :=
  PvsNP.SeamGuard2.roundTM_run_ne_roundIn W q m k a v A L R6
    hq haW hv hk hm hA W' q' m' k' a' v' A' L' R6'

end Steps
end T9Total
end PvsNP

/-!
## 5. 实测（先量形状，再写定理）

仓库规矩第 1 条：接缝先 `#eval` 量。下面每组参数都真跑一遍，**不只**旧 witness 那组：

* 出口头恒在 `z`（与参数无关）；
* 出口左文无 `y`（`L = []` 时）；
* 长度闭式在几组参数上都对得上（不只在 `20` 那组）；
* 真接到 `restore`：**1 步接受、带子一字未改**（零工作）；
* 真接到 `cmpU`：**1 步进拒绝态**（`12`）。
-/

namespace PvsNP
namespace SeamGuard2

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepA (stepAOut)

/-- 物理序打印（左文反转，读头在 `<…>` 里）。 -/
def showTape (l : List ΓL) (h : ΓL) (r : List ΓL) : String :=
  s!"{SeamGuard.tp l.reverse} <{SeamGuard.tp [h]}> {SeamGuard.tp r}"

-- 旧 witness 那组：`W=4,q=1,k=1,a=2,v=1,A=[(1,false)]`
#eval s!"[A] stepAOut(4,1,1,2,1) = {showTape (stepAOut 4 1 1 2 1 [(1, false)] [] []).left (stepAOut 4 1 1 2 1 [(1, false)] [] []).head (stepAOut 4 1 1 2 1 [(1, false)] [] []).right}"
#eval s!"[A] left.length = {(stepAOut 4 1 1 2 1 [(1, false)] [] []).left.length}   （闭式 RHS = {(1 + 1) + 1 + (4 - 1 - (1 + 1)) + 1 + (1 + 1) + 1 + ((encCellsW 4 [(1, false)]).length + (2 + 1)) + 1 + (4 - (1 + 2)) + 1 + (1 + 1) + ([] : List ΓL).length}）"

-- 换一组参数：`W=6,q=2,k=3,a=4,v=2,A=[(2,false),(0,false)]`
#eval s!"[B] head = {(stepAOut 6 2 3 4 2 [(2, false), (0, false)] [] []).head}   （z = {z}）"
#eval s!"[B] left.length = {(stepAOut 6 2 3 4 2 [(2, false), (0, false)] [] []).left.length}   （闭式 RHS = {(3 + 1) + 1 + (6 - 1 - (3 + 1)) + 1 + (3 + 1) + 1 + ((encCellsW 6 [(2, false), (0, false)]).length + (4 + 1)) + 1 + (6 - (2 + 2)) + 1 + (2 + 1) + ([] : List ΓL).length}）"
#eval s!"[B] left 里有 y 吗 = {(stepAOut 6 2 3 4 2 [(2, false), (0, false)] [] []).left.contains y}"

-- 族 1 后果：接到 `restore` 一步就接受，带子一字未改
#eval s!"[restore] run 1 → state = {(PvsNP.StepWrite.restore.run 1 ⟨PvsNP.StepWrite.restore.start, (stepAOut 6 2 3 4 2 [] [] []).left, (stepAOut 6 2 3 4 2 [] [] []).head, (stepAOut 6 2 3 4 2 [] [] []).right⟩).state}   （accept = {PvsNP.StepWrite.restore.accept}）"
#eval s!"[restore] 带子改了几个符号 = {(PvsNP.StepWrite.restore.run 1 ⟨PvsNP.StepWrite.restore.start, (stepAOut 6 2 3 4 2 [] [] []).left, (stepAOut 6 2 3 4 2 [] [] []).head, (stepAOut 6 2 3 4 2 [] [] []).right⟩).left == (stepAOut 6 2 3 4 2 [] [] []).left}"

-- 族 2 后果：接到 `cmpU` 一步就拒绝
#eval s!"[cmpU] run 1 → state = {(PvsNP.CmpUnary.cmpU.run 1 ⟨(0 : Fin 13), (stepAOut 6 2 3 4 2 [] [] []).left, (stepAOut 6 2 3 4 2 [] [] []).head, (stepAOut 6 2 3 4 2 [] [] []).right⟩).state}   （reject = {(12 : Fin 13)}）"

end SeamGuard2
end PvsNP

/-! ## 6. 对照表：旧单参数 `example` → 新全参数定理 -/

/-!
`StepAJoin.lean` 末节 5 条 `example`（124–141 行）**原封不动**（作历史 witness），
对应关系：

| `StepAJoin` 行 | 旧 | 新（本文件） | 全参数？ |
|---|---|---|---|
| 124 | `stepAsteps 4 1 1 2 1 [(1,false)] + 1 + 4 = 86` | —（步数定义本身就是全参数，`StepAJoin.stepAback_run` 已是全参数定理） | 无需 |
| 127 | `stepAback.run 86 in = out` | —（同一条已由 `StepAJoin.stepAback_run` 全参数覆盖） | 无需 |
| 134 | `∀ c ∈ left, c ≠ y`（单参数） | `stepAOut_left_noY` / `stepAOut_left_no_y` | ✅ 全参数 |
| 137 | `head = z`（单参数） | `stepAOut_head_eq_z`（+ `stepAOut_head_ne_y` / `stepAOut_head_ne_o`） | ✅ 全参数 |
| 141 | `left.length = 20`（单参数） | `stepAOut_left_length`（闭式）+ `stepAOut_left_length_test`（回落 20） | ✅ 全参数 |

**新增的真守卫（旧文件里没有的）**：

| 定理 | 说什么 |
|---|---|
| `stepAOut_ne_restore_entry` | 出口不是 `restore` 的任何入口型（全参数，下游参数也全称） |
| `stepAOut_to_restore_noop` | 真接上去：`restore` 一步接受、**一格未写**（静默空转） |
| `stepAOut_ne_cmpU_entry` | 出口不是 `cmpU` 的任何入口型（全参数） |
| `stepAOut_to_cmpU_reject` | 真接上去：`cmpU` 一步拒绝（零进展） |

**没做到 / 诚实清单**：

* 「`y ∈ stepAOut.left → y ∈ L`」（反方向）**未证**。现在只证了
  「`NoY L → NoY left`」—— 对守卫够用（重定义里多塞一个 `y` 就会让这条编译不过），
  但不是 `iff`。要补需把左文展成 11 段 `++` 链逐段 `List.mem_append` 剥。
* 「接错了以后继续跑 N 步仍是垃圾」**未做**（要跑完整台机才能算，同 `NOTES_SEAM_GUARD` §7）。
* 没有给 `StepAJoin.lean` 的 5 条 `example` 加「仅此一组」注释（要求不改既有定理；
  取代关系写在本节表格里）。
-/

#print axioms PvsNP.SeamGuard2.stepAOut_left_shape
#print axioms PvsNP.SeamGuard2.stepAOut_head_eq_z
#print axioms PvsNP.SeamGuard2.stepAOut_state_eq
#print axioms PvsNP.SeamGuard2.encCellsW_noY
#print axioms PvsNP.SeamGuard2.stepAOut_left_noY
#print axioms PvsNP.SeamGuard2.stepAOut_left_no_y
#print axioms PvsNP.SeamGuard2.stepAOut_left_length
#print axioms PvsNP.SeamGuard2.stepAOut_left_length_test
#print axioms PvsNP.SeamGuard2.stepAOut_head_ne_y
#print axioms PvsNP.SeamGuard2.stepAOut_head_ne_o
#print axioms PvsNP.SeamGuard2.stepAOut_ne_restore_entry
#print axioms PvsNP.SeamGuard2.stepAOut_to_restore_noop
#print axioms PvsNP.SeamGuard2.stepAOut_ne_cmpU_entry
#print axioms PvsNP.SeamGuard2.stepAOut_to_cmpU_reject
#print axioms PvsNP.SeamGuard2.roundTM_run_shape
#print axioms PvsNP.SeamGuard2.roundTM_run_ne_roundIn
#print axioms PvsNP.SeamGuard2.roundTM_no_self_loop
#print axioms PvsNP.SeamGuard2.roundTM_def_anchor
#print axioms PvsNP.SeamGuard2.roundIn_def_anchor
#print axioms PvsNP.T9Total.Steps.sum_arith_linear
#print axioms PvsNP.T9Total.Steps.roundsSteps_closed_arith_only
#print axioms PvsNP.T9Total.Steps.roundsSteps_closed
#print axioms PvsNP.T9Total.Steps.roundsSteps_no_machine_reading


