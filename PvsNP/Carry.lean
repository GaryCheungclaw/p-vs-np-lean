import PvsNP.StepA
import PvsNP.Search5Run

/-!
# T3 · 缺件 D：把 `q'` / `g'` / `dir` 从表区搬回格区（写进工作区格）

## 为什么选「写进工作区专用段」而不是「段长 = 值」

机器没有寄存器，要带三样东西过带子只有两条路：

1. **写进专用段**（本文件）：值 `v` 落成一元段 `o^(v+1)`，机器做的正是 `StepWrite.copyRun`
   已经证过的事（源段 `encU k` → 目标格左边的一元段），代价是 `O(k·pad)` 步；
2. **段长 = 值**：只能带**一个**值（要带三个得先配对成 `⟨a,b,c⟩`，配对需要一元乘除，正是
   阶段 8b 花大力气躲开的 `O(n²)`），所以三个值用这条路要写三台不同的「按段长解码」机器，
   等价于把问题推给下游。**代价明显更大**，故选 1。

## 布局（本文件钉住的形状）

工作区格 + 表段交替排列，每格 = 「标记 `x` + 右边 `pad` 个 `w` + 分隔符 `s`」，源段紧跟 `s`：

```
⟨0, L, x, w^pad ++ s :: encU k1 ++ (w^pad ++ s :: encU k2 ++ (w^pad ++ s :: encU k3 ++ R))⟩
       └ 目标格 1 ┘       └ 表段 1 ┘  └ 目标格 2 ┘  └ 表段 2 ┘  └ 目标格 3 ┘  └ 表段 3 ┘
```

一次 `copyRun` 之后：源段原样（表只读），值 `o^(k+1)` 写进标记**左边**的区域，标记仍是 `x`，
头停在源段终止符 `z` 上。`markX` 把这个 `z` 变成下一个目标格的标记 `x`，于是可以连抄三次。

出口左半（正序）恰好是 `slotOut k3 pad (slotOut k2 pad (slotOut k1 pad L))`，
`slotOut k pad L = o^(k+1) ++ s :: w^(pad-(k+1)) ++ x :: (o^(k+1) ++ L)`。

## 往返

`decSlotV`（数 `s` 前一元的 `o`，减 1）在 `slotOut k pad X` 上返回 `some (k, …)`：
写进去再读出来等于原值（§3，三条，对应三个值）。

## 接到已有段上

入口形状逐字就是 `StepWrite.copyRun` 的入口（`x | w^pad | s | 源段`），所以：

* 上游：任何把「工作格 + `pad` 个 `w` + `s` + 表段」摆好的机器（`GapFill.fillGap` 就是
  `copyRun`，`fillQ`/`fillG` 只差镜像适配器，即缺件 B）都能直接接 `carry3`；
* 下游：出口是 `⟨Sum.inr 8, slotOut…, z, R⟩`，`z` 后面就是 `R`（表尾/下一项），
  所以 `restore`（阶段 7）或 `backToSep`（阶段 11）可以直接接（它们的入口都是 `s`/`z` 附近）；
* 本文件**没有**做的：从真实表布局（`tabGap` 只有 `w^G` 缝、没有 `s`）造出入口的那台适配器
  （缺件 B），以及「抄完回格区某格」的导航（`StepCellStart.backToCellStart_run` 那条路）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Carry

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false

/-! ## 1. 布局与单抄 -/

/-- `copyRun` 的步数。 -/
def csteps (k pad : ℕ) : ℕ := (k + 1) * (2 * pad + 8) + (pad + 2 * k + 8)

/-- 抄完之后头左边（`left` 域，近端在前）的形状。 -/
def slotOut (k pad : ℕ) (L : List ΓL) : List ΓL :=
  List.replicate (k + 1) o ++ (s :: (List.replicate (pad - (k + 1)) w ++
    (x :: (List.replicate (k + 1) o ++ L))))

/-- `encU k ++ R = o^(k+1) ++ z :: R`（源段的两种写法）。 -/
theorem encU_cons (k : ℕ) (R : List ΓL) :
    Lookup.encU k ++ R = List.replicate (k + 1) o ++ z :: R := by
  simp [Lookup.encU, List.append_assoc]

/-- **抄一段进工作区格**（`copyRun` 的布局化写法）。 -/
theorem copyRun_slot (k pad : ℕ) (L R : List ΓL) (hpad : k + 2 ≤ pad) :
    StepWrite.copyRun.run (csteps k pad)
      ⟨0, L, x, List.replicate pad w ++ s :: (Lookup.encU k ++ R)⟩
      = ⟨8, slotOut k pad L, z, R⟩ := by
  rw [encU_cons]
  exact StepWrite.copyRun_run k pad L R hpad

/-- **抄一段的前缀安全**。 -/
theorem copyRun_slot_state (k pad : ℕ) (L R : List ΓL) (hpad : k + 2 ≤ pad) (i : ℕ)
    (hi : i < csteps k pad) :
    (StepWrite.copyRun.run i
      ⟨0, L, x, List.replicate pad w ++ s :: (Lookup.encU k ++ R)⟩).state ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i
      ⟨0, L, x, List.replicate pad w ++ s :: (Lookup.encU k ++ R)⟩).state ≠ (9 : Fin 10) := by
  rw [encU_cons]
  have hi' : i ≤ (k + 1) * (2 * pad + 8) + (pad + 2 * k + 8) - 1 := by
    simp only [csteps] at hi
    omega
  exact StepA.copyRun_run_state k pad L R hpad i hi'

/-! ## 2. `markX`：把源段终止符 `z` 改写成下一个目标格的标记 `x` -/

/-- `z → x`，原地不动，1 步接受。 -/
def markX : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then (if g = z then (1, x, Dir.stay) else (2, g, Dir.stay))
    else (q, g, Dir.stay)

theorem markX_run (L : List ΓL) (R : List ΓL) :
    markX.run 1 ⟨0, L, z, R⟩ = ⟨1, L, x, R⟩ := by
  show markX.step ⟨0, L, z, R⟩ = _
  simp [TM.step, TM.halted, TM.move, markX, show (0 : Fin 3) ≠ 1 from by decide,
    show (0 : Fin 3) ≠ 2 from by decide]

theorem markX_zero_ne_acc : (0 : Fin 3) ≠ 1 := by decide
theorem markX_zero_ne_rej : (0 : Fin 3) ≠ 2 := by decide

theorem markX_safe (L : List ΓL) (R : List ΓL) (i : ℕ) (hi : i < 1) :
    (markX.run i ⟨0, L, z, R⟩).state ≠ (1 : Fin 3) ∧
    (markX.run i ⟨0, L, z, R⟩).state ≠ (2 : Fin 3) := by
  interval_cases i
  exact ⟨markX_zero_ne_acc, markX_zero_ne_rej⟩

/-! ## 3. 搬运机 `carry3`：抄 ▸ 标 ▸ 抄 ▸ 标 ▸ 抄 -/

/-- 连抄三个值：`copyRun ▸ markX ▸ copyRun ▸ markX ▸ copyRun`。 -/
def carry3 : TM ((((Fin 10 ⊕ Fin 3) ⊕ Fin 10) ⊕ Fin 3) ⊕ Fin 10) ΓL :=
  ((((StepWrite.copyRun.seq markX).seq StepWrite.copyRun).seq markX).seq StepWrite.copyRun)

/-- `carry3` 的步数。 -/
def carry3steps (pad k1 k2 k3 : ℕ) : ℕ :=
  csteps k1 pad + 1 + 1 + 1 + csteps k2 pad + 1 + 1 + 1 + csteps k3 pad

theorem carry3_start : carry3.start
    = Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))) := rfl
theorem carry3_accept : carry3.accept = Sum.inr (8 : Fin 10) := rfl
theorem carry3_reject : carry3.reject = Sum.inr (9 : Fin 10) := rfl

/-- `carry3` 的入口格局（布局：三个目标格 + 三个表段交替）。 -/
def carry3In (pad k1 k2 k3 : ℕ) (L R : List ΓL) : Cfg ((((Fin 10 ⊕ Fin 3) ⊕ Fin 10) ⊕ Fin 3) ⊕ Fin 10) ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))), L, x,
    List.replicate pad w ++ s :: (Lookup.encU k1 ++ (List.replicate pad w ++ s ::
      (Lookup.encU k2 ++ (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩

/-- `carry3` 的出口格局：三样东西都写进格区（标记左边的一元段），头回到最后的源段终止符。 -/
def carry3Out (pad k1 k2 k3 : ℕ) (L R : List ΓL) : Cfg ((((Fin 10 ⊕ Fin 3) ⊕ Fin 10) ⊕ Fin 3) ⊕ Fin 10) ΓL :=
  ⟨Sum.inr (8 : Fin 10), slotOut k3 pad (slotOut k2 pad (slotOut k1 pad L)), z, R⟩

/-! ### 注释里的三段（证明按 `seq_round` 自内向外拼） -/

theorem carry_s1 (pad k1 k2 k3 : ℕ) (L R : List ΓL) (hpad : k1 + 2 ≤ pad) :
    (StepWrite.copyRun.seq markX).run (csteps k1 pad + 1 + 1)
      ⟨Sum.inl (0 : Fin 10), L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
      = ⟨Sum.inr (1 : Fin 3), slotOut k1 pad L, x,
          List.replicate pad w ++ s :: (Lookup.encU k2 ++
            (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))⟩ := by
  have h := Search5Run.seq_round StepWrite.copyRun markX (rfl : z = z)
    ⟨0, L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
      (List.replicate pad w ++ s :: (Lookup.encU k2 ++
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
    (csteps k1 pad)
    ⟨8, slotOut k1 pad L, z,
      List.replicate pad w ++ s :: (Lookup.encU k2 ++
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))⟩
    (copyRun_slot k1 pad L
      (List.replicate pad w ++ s :: (Lookup.encU k2 ++
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) hpad)
    (fun i hi => copyRun_slot_state k1 pad L
      (List.replicate pad w ++ s :: (Lookup.encU k2 ++
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) hpad i hi)
    rfl 1 _ (markX_run (slotOut k1 pad L)
      (List.replicate pad w ++ s :: (Lookup.encU k2 ++
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))
    (fun i hi => markX_safe (slotOut k1 pad L)
      (List.replicate pad w ++ s :: (Lookup.encU k2 ++
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) i hi)
  exact h.1

theorem carry_s2 (pad k1 k2 k3 : ℕ) (L R : List ΓL) (hpad1 : k1 + 2 ≤ pad)
    (hpad2 : k2 + 2 ≤ pad) :
    ((StepWrite.copyRun.seq markX).seq StepWrite.copyRun).run
      (csteps k1 pad + 1 + 1 + 1 + csteps k2 pad)
      ⟨Sum.inl (Sum.inl (0 : Fin 10)), L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
      = ⟨Sum.inr (8 : Fin 10), slotOut k2 pad (slotOut k1 pad L), z,
          List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)⟩ := by
  have h := Search5Run.seq_round (StepWrite.copyRun.seq markX) StepWrite.copyRun
    (rfl : z = z)
    ⟨Sum.inl (0 : Fin 10), L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
      (List.replicate pad w ++ s :: (Lookup.encU k2 ++
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
    (csteps k1 pad + 1 + 1)
    ⟨Sum.inr (1 : Fin 3), slotOut k1 pad L, x,
      List.replicate pad w ++ s :: (Lookup.encU k2 ++
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))⟩
    (carry_s1 pad k1 k2 k3 L R hpad1)
    (fun i hi => (Search5Run.seq_round StepWrite.copyRun markX (rfl : z = z)
      ⟨0, L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
      (csteps k1 pad)
      ⟨8, slotOut k1 pad L, z,
        List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))⟩
      (copyRun_slot k1 pad L
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) hpad1)
      (fun i hi => copyRun_slot_state k1 pad L
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) hpad1 i hi)
      rfl 1 _ (markX_run (slotOut k1 pad L)
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))
      (fun i hi => markX_safe (slotOut k1 pad L)
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) i hi)).2 i hi)
    rfl (csteps k2 pad)
    ⟨8, slotOut k2 pad (slotOut k1 pad L), z,
      List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)⟩
    (copyRun_slot k2 pad (slotOut k1 pad L)
      (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)) hpad2)
    (fun i hi => copyRun_slot_state k2 pad (slotOut k1 pad L)
      (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)) hpad2 i hi)
  exact h.1

theorem carry_s3 (pad k1 k2 k3 : ℕ) (L R : List ΓL) (hpad1 : k1 + 2 ≤ pad)
    (hpad2 : k2 + 2 ≤ pad) :
    (((StepWrite.copyRun.seq markX).seq StepWrite.copyRun).seq markX).run
      (csteps k1 pad + 1 + 1 + 1 + csteps k2 pad + 1 + 1)
      ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 10))), L, x,
        List.replicate pad w ++ s :: (Lookup.encU k1 ++
          (List.replicate pad w ++ s :: (Lookup.encU k2 ++
            (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
      = ⟨Sum.inr (1 : Fin 3), slotOut k2 pad (slotOut k1 pad L), x,
          List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)⟩ := by
  have hM2safe : ∀ i < csteps k1 pad + 1 + 1,
      (((StepWrite.copyRun.seq markX)).run i
        ⟨Sum.inl (0 : Fin 10), L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
          (List.replicate pad w ++ s :: (Lookup.encU k2 ++
            (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩).state
        ≠ (StepWrite.copyRun.seq markX).accept ∧
      (((StepWrite.copyRun.seq markX)).run i
        ⟨Sum.inl (0 : Fin 10), L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
          (List.replicate pad w ++ s :: (Lookup.encU k2 ++
            (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩).state
        ≠ (StepWrite.copyRun.seq markX).reject :=
    fun i hi => (Search5Run.seq_round StepWrite.copyRun markX (rfl : z = z)
      ⟨0, L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
      (csteps k1 pad)
      ⟨8, slotOut k1 pad L, z,
        List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))⟩
      (copyRun_slot k1 pad L
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) hpad1)
      (fun i hi => copyRun_slot_state k1 pad L
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) hpad1 i hi)
      rfl 1 _ (markX_run (slotOut k1 pad L)
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))
      (fun i hi => markX_safe (slotOut k1 pad L)
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) i hi)).2 i hi
  have h := Search5Run.seq_round ((StepWrite.copyRun.seq markX).seq StepWrite.copyRun) markX
    (rfl : z = z)
    ⟨Sum.inl (Sum.inl (0 : Fin 10)), L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
      (List.replicate pad w ++ s :: (Lookup.encU k2 ++
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
    (csteps k1 pad + 1 + 1 + 1 + csteps k2 pad)
    ⟨Sum.inr (8 : Fin 10), slotOut k2 pad (slotOut k1 pad L), z,
      List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)⟩
    (carry_s2 pad k1 k2 k3 L R hpad1 hpad2)
    (fun i hi => (Search5Run.seq_round (StepWrite.copyRun.seq markX) StepWrite.copyRun
      (rfl : z = z)
      ⟨Sum.inl (0 : Fin 10), L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
      (csteps k1 pad + 1 + 1)
      ⟨Sum.inr (1 : Fin 3), slotOut k1 pad L, x,
        List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))⟩
      (carry_s1 pad k1 k2 k3 L R hpad1) hM2safe rfl (csteps k2 pad)
      ⟨8, slotOut k2 pad (slotOut k1 pad L), z,
        List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)⟩
      (copyRun_slot k2 pad (slotOut k1 pad L)
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)) hpad2)
      (fun i hi => copyRun_slot_state k2 pad (slotOut k1 pad L)
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)) hpad2 i hi)).2 i hi)
    rfl 1 _ (markX_run (slotOut k2 pad (slotOut k1 pad L))
      (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))
    (fun i hi => markX_safe (slotOut k2 pad (slotOut k1 pad L))
      (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)) i hi)
  exact h.1

/-- **主定理**：`carry3` 把三个表段的值抄进三个工作区格，源段原样，头回到最后的源段终止符。
全程不停机（`branch`/`seq` 需要的 side condition）。 -/
theorem carry3_run (pad k1 k2 k3 : ℕ) (L R : List ΓL)
    (hpad1 : k1 + 2 ≤ pad) (hpad2 : k2 + 2 ≤ pad) (hpad3 : k3 + 2 ≤ pad) :
    carry3.run (carry3steps pad k1 k2 k3) (carry3In pad k1 k2 k3 L R)
        = carry3Out pad k1 k2 k3 L R
      ∧ ∀ i < carry3steps pad k1 k2 k3,
          (carry3.run i (carry3In pad k1 k2 k3 L R)).state ≠ carry3.accept
          ∧ (carry3.run i (carry3In pad k1 k2 k3 L R)).state ≠ carry3.reject := by
  have hM3safe : ∀ i < csteps k1 pad + 1 + 1 + 1 + csteps k2 pad + 1 + 1,
      ((((StepWrite.copyRun.seq markX).seq StepWrite.copyRun).seq markX).run i
        ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 10))), L, x,
          List.replicate pad w ++ s :: (Lookup.encU k1 ++
            (List.replicate pad w ++ s :: (Lookup.encU k2 ++
              (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩).state
        ≠ (((StepWrite.copyRun.seq markX).seq StepWrite.copyRun).seq markX).accept ∧
      ((((StepWrite.copyRun.seq markX).seq StepWrite.copyRun).seq markX).run i
        ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 10))), L, x,
          List.replicate pad w ++ s :: (Lookup.encU k1 ++
            (List.replicate pad w ++ s :: (Lookup.encU k2 ++
              (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩).state
        ≠ (((StepWrite.copyRun.seq markX).seq StepWrite.copyRun).seq markX).reject := by
    intro i hi
    exact (Search5Run.seq_round ((StepWrite.copyRun.seq markX).seq StepWrite.copyRun) markX
      (rfl : z = z)
      ⟨Sum.inl (Sum.inl (0 : Fin 10)), L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
      (csteps k1 pad + 1 + 1 + 1 + csteps k2 pad)
      ⟨Sum.inr (8 : Fin 10), slotOut k2 pad (slotOut k1 pad L), z,
        List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)⟩
      (carry_s2 pad k1 k2 k3 L R hpad1 hpad2)
      (fun j hj => (Search5Run.seq_round (StepWrite.copyRun.seq markX) StepWrite.copyRun
        (rfl : z = z)
        ⟨Sum.inl (0 : Fin 10), L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
          (List.replicate pad w ++ s :: (Lookup.encU k2 ++
            (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
        (csteps k1 pad + 1 + 1)
        ⟨Sum.inr (1 : Fin 3), slotOut k1 pad L, x,
          List.replicate pad w ++ s :: (Lookup.encU k2 ++
            (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))⟩
        (carry_s1 pad k1 k2 k3 L R hpad1)
        (fun i hi => (Search5Run.seq_round StepWrite.copyRun markX (rfl : z = z)
          ⟨0, L, x, List.replicate pad w ++ s :: (Lookup.encU k1 ++
            (List.replicate pad w ++ s :: (Lookup.encU k2 ++
              (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
          (csteps k1 pad)
          ⟨8, slotOut k1 pad L, z,
            List.replicate pad w ++ s :: (Lookup.encU k2 ++
              (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))⟩
          (copyRun_slot k1 pad L
            (List.replicate pad w ++ s :: (Lookup.encU k2 ++
              (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) hpad1)
          (fun i hi => copyRun_slot_state k1 pad L
            (List.replicate pad w ++ s :: (Lookup.encU k2 ++
              (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) hpad1 i hi)
          rfl 1 _ (markX_run (slotOut k1 pad L)
            (List.replicate pad w ++ s :: (Lookup.encU k2 ++
              (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))
          (fun i hi => markX_safe (slotOut k1 pad L)
            (List.replicate pad w ++ s :: (Lookup.encU k2 ++
              (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))) i hi)).2 i hi)
        rfl (csteps k2 pad)
        ⟨8, slotOut k2 pad (slotOut k1 pad L), z,
          List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)⟩
        (copyRun_slot k2 pad (slotOut k1 pad L)
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)) hpad2)
        (fun i hi => copyRun_slot_state k2 pad (slotOut k1 pad L)
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)) hpad2 i hi)).2 j hj)
      rfl 1 _ (markX_run (slotOut k2 pad (slotOut k1 pad L))
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))
      (fun j hj => markX_safe (slotOut k2 pad (slotOut k1 pad L))
        (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)) j hj)).2 i hi
  have h := Search5Run.seq_round ((((StepWrite.copyRun.seq markX).seq StepWrite.copyRun)).seq markX)
    StepWrite.copyRun (rfl : z = z)
    ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 10))), L, x,
      List.replicate pad w ++ s :: (Lookup.encU k1 ++
        (List.replicate pad w ++ s :: (Lookup.encU k2 ++
          (List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)))))⟩
    (csteps k1 pad + 1 + 1 + 1 + csteps k2 pad + 1 + 1)
    ⟨Sum.inr (1 : Fin 3), slotOut k2 pad (slotOut k1 pad L), x,
      List.replicate pad w ++ s :: (Lookup.encU k3 ++ R)⟩
    (carry_s3 pad k1 k2 k3 L R hpad1 hpad2) hM3safe rfl (csteps k3 pad)
    ⟨8, slotOut k3 pad (slotOut k2 pad (slotOut k1 pad L)), z, R⟩
    (copyRun_slot k3 pad (slotOut k2 pad (slotOut k1 pad L)) R hpad3)
    (fun i hi => copyRun_slot_state k3 pad (slotOut k2 pad (slotOut k1 pad L)) R hpad3 i hi)
  refine ⟨h.1, ?_⟩
  intro i hi
  exact h.2 i hi

#print axioms PvsNP.Carry.carry3_run

/-! ## 4. 往返：写进去再读出来等于原值 -/

/-- 数 `s` 前面有几个 `o`（`s` 就是工作区格的段终止符）。 -/
def decSlotC : List ΓL → Option (ℕ × List ΓL)
  | [] => none
  | c :: r =>
    if c = o then (decSlotC r).map (fun p => (p.1 + 1, p.2))
    else if c = s then some (0, r) else none

/-- 读一格的值（一元记号个数减 1，与 `Lookup.decU` 同规约）。 -/
def decSlotV (l : List ΓL) : Option (ℕ × List ΓL) :=
  (decSlotC l).map (fun p => (p.1 - 1, p.2))

theorem decSlotC_rep : ∀ (n : ℕ) (X : List ΓL),
    decSlotC (List.replicate n o ++ s :: X) = some (n, X)
  | 0, X => by simp [decSlotC, o, s]
  | n + 1, X => by
    rw [show List.replicate (n + 1) o ++ s :: X = o :: (List.replicate n o ++ s :: X) from by
      rw [List.replicate_succ, List.cons_append]]
    simp only [decSlotC]
    rw [decSlotC_rep n X]
    rfl

/-- **一格读回来**：`slotOut k pad X` 的一元前缀读出来就是 `k`。 -/
theorem decSlotV_slot (k pad : ℕ) (X : List ΓL) :
    decSlotV (slotOut k pad X)
      = some (k, List.replicate (pad - (k + 1)) w ++ (x :: (List.replicate (k + 1) o ++ X))) := by
  unfold decSlotV slotOut
  rw [decSlotC_rep (k + 1) (List.replicate (pad - (k + 1)) w ++
    (x :: (List.replicate (k + 1) o ++ X)))]
  simp

/-- **往返（三样都在）**：`carry3` 抄进去的 `q'` / `g'` / `dir` 三段，各自按段读回来都是原值。 -/
theorem carry3_roundtrip (pad k1 k2 k3 : ℕ) (L : List ΓL) :
    decSlotV (slotOut k3 pad (slotOut k2 pad (slotOut k1 pad L)))
        = some (k3, List.replicate (pad - (k3 + 1)) w ++
            (x :: (List.replicate (k3 + 1) o ++ slotOut k2 pad (slotOut k1 pad L))))
      ∧ decSlotV (slotOut k2 pad (slotOut k1 pad L))
        = some (k2, List.replicate (pad - (k2 + 1)) w ++
            (x :: (List.replicate (k2 + 1) o ++ slotOut k1 pad L)))
      ∧ decSlotV (slotOut k1 pad L)
        = some (k1, List.replicate (pad - (k1 + 1)) w ++
            (x :: (List.replicate (k1 + 1) o ++ L))) := by
  refine ⟨decSlotV_slot k3 pad (slotOut k2 pad (slotOut k1 pad L)),
    decSlotV_slot k2 pad (slotOut k1 pad L), decSlotV_slot k1 pad L⟩

#print axioms PvsNP.Carry.carry3_roundtrip

/-! ## 5. 具体验算（`pad = 4`，三个值 `0,1,0`） -/

-- `csteps 0 4 = 1*16 + 12 = 28`，`csteps 1 4 = 2*16 + 14 = 46`
-- 总步数 `28 + 3 + 46 + 3 + 28 = 108`
example : carry3steps 4 0 1 0 = 108 := by decide

end Carry
end PvsNP
