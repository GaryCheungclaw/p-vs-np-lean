import PvsNP.GapBridge3
import PvsNP.StepBSafety
import PvsNP.Carry
import PvsNP.RestoreBack

/-!
# T3 · `stepB`：阶段 7 → 11 串成一台机

阶段表（`NOTES_T3_assembly.md`）里 7→11 这一段，逐段实测形状后能接成一条链
（判定表见 `NOTES_T3_stepB_plan.md` §3）：

```
stepB := restore ▸ markX ▸ carry3 ▸ markX ▸ moveRight ▸ copyRun ▸ backToSep
        (7 还源)  (适配a)  (8 搬运)  (适配b)  (9 移头)   (10 写状态)  (11 回锚点)
```

* 7 `StepWrite.restore`：源段 `y^(k+1) z` 改回 `o^(k+1) z`，出口头在 `z` 上；
* 适配 a `Carry.markX`：把那个 `z` 就地改写成格区标记 `x`（`1` 步）；
* 8 `Carry.carry3`：把三个表段 `q' | g' | dir` 抄进三个工作区格（缺件 D 的落地）；
* 适配 b `Carry.markX`：同上（`carry3` 出口头也在 `z` 上）；
* 9 `StepMove.moveRight`：按 `dir = 1` 把格标记往右挪一格；
* 10 `StepWrite.copyRun`：把新状态 `o^(kk+1)` 写进格；
* 11 `StepBack.backToSep`：往左回到锚点 `s`，站到它右边一格。

`stepBIn` / `stepBOut` 的带子形状逐字写在下面（`#eval` 实测见
`NOTES_T3_stepB_plan.md` §2），步数 `stepBsteps` 显式给出。

⚠️ 口径（别哄）：
* 这条链是 `dir = 1`（向右）那支；向左那支的写状态要 `copyRun` 的镜像机，**不存在**。
* 查表本身（8a–8c：`cmpU` / `search5` / `readDir`）**不在链里**；`carry3` 是「查表结果已经定位在带子上」
  之后的搬运。把它接到本链上，要求那三段（`q'` / `g'` / `dir`）就摆在格区右边；
  把「表区的三段」导航到那个位置的机器（缺件 D 的导航机）**不存在**。
* 因此本文件证的是：**给定上述带子形状**，这台机从阶段 7 入口跑 `stepBsteps` 步到阶段 11 出口、
  全程不停机。这是机器级 run 等式（形状逐字写出），不是「整条算法在真实布局上跑通」。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace StepB

open PvsNP Lookup

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 64

/-! ## 1. 状态类型（六层嵌套 `Sum`）与机器 -/

/-- `carry3` 的状态类型（照 `Carry.carry3`）。 -/
abbrev Qc : Type := (((Fin 10 ⊕ Fin 3) ⊕ Fin 10) ⊕ Fin 3) ⊕ Fin 10

abbrev QB1 : Type := Fin 3 ⊕ Fin 3
abbrev QB2 : Type := QB1 ⊕ Qc
abbrev QB3 : Type := QB2 ⊕ Fin 3
abbrev QB4 : Type := QB3 ⊕ Fin 4
abbrev QB5 : Type := QB4 ⊕ Fin 10
abbrev QB : Type := QB5 ⊕ Fin 3

instance : DecidableEq Qc := by unfold Qc; infer_instance
instance : DecidableEq QB1 := by unfold QB1; infer_instance
instance : DecidableEq QB2 := by unfold QB2; infer_instance
instance : DecidableEq QB3 := by unfold QB3; infer_instance
instance : DecidableEq QB4 := by unfold QB4; infer_instance
instance : DecidableEq QB5 := by unfold QB5; infer_instance
instance : DecidableEq QB := by unfold QB; infer_instance

/-- 阶段 7 ▸ 适配 a。 -/
def sB1 : TM QB1 ΓL := StepWrite.restore.seq Carry.markX
/-- 阶段 8（搬运）。 -/
def sB2 : TM QB2 ΓL := sB1.seq Carry.carry3
/-- 适配 b。 -/
def sB3 : TM QB3 ΓL := sB2.seq Carry.markX
/-- 阶段 9。 -/
def sB4 : TM QB4 ΓL := sB3.seq StepMove.moveRight
/-- 阶段 10。 -/
def sB5 : TM QB5 ΓL := sB4.seq StepWrite.copyRun
/-- 阶段 11，`stepB` 本体。 -/
def stepB : TM QB ΓL := sB5.seq StepBack.backToSep

/-! ## 2. 步数（显式） -/

/-- 阶段 7：`restore` 的 `k+2` 步 + 交接 1 步 + `markX` 1 步。 -/
def sB1steps (k : ℕ) : ℕ := (k + 2) + 1 + 1
/-- 加阶段 8（`carry3steps`）。 -/
def sB2steps (k pad1 k1 k2 k3 : ℕ) : ℕ := sB1steps k + 1 + Carry.carry3steps pad1 k1 k2 k3
/-- 加适配 b。 -/
def sB3steps (k pad1 k1 k2 k3 : ℕ) : ℕ := sB2steps k pad1 k1 k2 k3 + 1 + 1
/-- 加阶段 9（`moveRight` 的 `npad+u+3` 步）。 -/
def sB4steps (k pad1 k1 k2 k3 npad u : ℕ) : ℕ :=
  sB3steps k pad1 k1 k2 k3 + 1 + (npad + u + 3)
/-- 加阶段 10（`copyRun` 的 `csteps`）。 -/
def sB5steps (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) : ℕ :=
  sB4steps k pad1 k1 k2 k3 npad u + 1 + Carry.csteps kk pad2
/-- 加阶段 11（`backToSep` 的 `kk+3` 步）：`stepB` 的总步数。 -/
def stepBsteps (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) : ℕ :=
  sB5steps k pad1 k1 k2 k3 npad u pad2 kk + 1 + (kk + 3)

/-! ## 3. 带子形状 -/

/-- 阶段 8 的入口右文：三个工作格 + 三个表段交替。 -/
def tail8 (pad1 k1 k2 k3 : ℕ) (R : List ΓL) : List ΓL :=
  List.replicate pad1 w ++ s :: (Lookup.encU k1 ++ (List.replicate pad1 w ++ s ::
    (Lookup.encU k2 ++ (List.replicate pad1 w ++ s :: (Lookup.encU k3 ++ R)))))

/-- 阶段 9 的入口右文：本格填充 + 下一格一元段 + 终止符，其后是阶段 10 的 `x | w^pad2 | s | 源`。 -/
def tail9 (npad u pad2 kk : ℕ) (R : List ΓL) : List ΓL :=
  List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
    (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))

/-- `stepB` 入口。 -/
def stepBIn (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL) : Cfg QB ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 3)))))),
    s :: L, y,
    List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩

/-- `stepB` 出口：头回到锚点 `s` 右边一格（`o`），左文是「新状态格 + 三段抄写 + 原左文」。 -/
def stepBOut (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL) : Cfg QB ΓL :=
  ⟨Sum.inr (1 : Fin 3),
    s :: (List.replicate (pad2 - (kk + 1)) w ++
      (x :: (List.replicate (kk + 1) o ++
        ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++
          z :: Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1
            (Carry.slotOut k1 pad1 (List.replicate (k + 1) o ++ s :: L))))))),
    o, List.replicate kk o ++ z :: R⟩

/-! ## 4. 各段的 run 等式（前 5 条逐步拼） -/

/-- 第一段左边（`restore` 出口左文的规范写法）。 -/
def L1 (k : ℕ) (L : List ΓL) : List ΓL := List.replicate (k + 1) o ++ s :: L

/-- **`sB1 = restore ▸ markX`**：`sB1steps k` 步，头从 `y` 换到格标记 `x`。 -/
theorem sB1_run (k : ℕ) (L R0 : List ΓL) :
    sB1.run (sB1steps k)
        ⟨Sum.inl (0 : Fin 3), s :: L, y, List.replicate k y ++ z :: R0⟩
      = ⟨Sum.inr (1 : Fin 3), L1 k L, x, R0⟩
    ∧ ∀ i < sB1steps k,
        (sB1.run i ⟨Sum.inl (0 : Fin 3), s :: L, y, List.replicate k y ++ z :: R0⟩).state
            ≠ sB1.accept
        ∧ (sB1.run i ⟨Sum.inl (0 : Fin 3), s :: L, y,
            List.replicate k y ++ z :: R0⟩).state ≠ sB1.reject := by
  have hr : StepWrite.restore.run (k + 2)
      ⟨(0 : Fin 3), s :: L, y, List.replicate k y ++ z :: R0⟩
      = ⟨1, List.replicate k o ++ o :: (s :: L), z, R0⟩ := by
    simpa using StepWrite.restore_run k (s :: L) R0
  have hsm : ∀ i < k + 2,
      (StepWrite.restore.run i ⟨(0 : Fin 3), s :: L, y,
        List.replicate k y ++ z :: R0⟩).state ≠ StepWrite.restore.accept
      ∧ (StepWrite.restore.run i ⟨(0 : Fin 3), s :: L, y,
        List.replicate k y ++ z :: R0⟩).state ≠ StepWrite.restore.reject := by
    intro i hi
    have h := StepBSafe.restore_run_state k (s :: L) R0 i (by omega)
    simpa [StepWrite.restore] using h
  have hm : Carry.markX.run 1
      ⟨(0 : Fin 3), List.replicate k o ++ o :: (s :: L), z, R0⟩
      = ⟨1, List.replicate k o ++ o :: (s :: L), x, R0⟩ :=
    Carry.markX_run _ _
  have hms : ∀ i < 1,
      (Carry.markX.run i ⟨(0 : Fin 3), List.replicate k o ++ o :: (s :: L), z, R0⟩).state
          ≠ Carry.markX.accept
      ∧ (Carry.markX.run i ⟨(0 : Fin 3), List.replicate k o ++ o :: (s :: L), z, R0⟩).state
          ≠ Carry.markX.reject := by
    intro i hi
    have h := Carry.markX_safe (List.replicate k o ++ o :: (s :: L)) R0 i hi
    simpa [Carry.markX] using h
  have h := Search5Run.seq_round StepWrite.restore Carry.markX rfl
    ⟨(0 : Fin 3), s :: L, y, List.replicate k y ++ z :: R0⟩ (k + 2)
    ⟨1, List.replicate k o ++ o :: (s :: L), z, R0⟩ hr hsm rfl 1
    ⟨(1 : Fin 3), List.replicate k o ++ o :: (s :: L), x, R0⟩ hm hms
  refine ⟨?_, h.2⟩
  simpa [sB1, sB1steps, L1, List.replicate_succ', List.append_assoc] using h.1

/-- **`sB2 = sB1 ▸ carry3`**：把 `q'` / `g'` / `dir` 三段抄进三个工作格。 -/
theorem sB2_run (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h1 : k1 + 2 ≤ pad1) (h2 : k2 + 2 ≤ pad1) (h3 : k3 + 2 ≤ pad1) :
    sB2.run (sB2steps k pad1 k1 k2 k3)
        ⟨Sum.inl (Sum.inl (0 : Fin 3)), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
      = ⟨Sum.inr (Sum.inr (8 : Fin 10)),
          Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (L1 k L))),
          z, tail9 npad u pad2 kk R⟩
    ∧ ∀ i < sB2steps k pad1 k1 k2 k3,
        (sB2.run i ⟨Sum.inl (Sum.inl (0 : Fin 3)), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩).state
            ≠ sB2.accept
        ∧ (sB2.run i ⟨Sum.inl (Sum.inl (0 : Fin 3)), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩).state
            ≠ sB2.reject := by
  have h1r := sB1_run k L (tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R))
  have hc := Carry.carry3_run pad1 k1 k2 k3 (L1 k L) (tail9 npad u pad2 kk R) h1 h2 h3
  have h := Search5Run.seq_round sB1 Carry.carry3 rfl
    ⟨Sum.inl (0 : Fin 3), s :: L, y,
      List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
    (sB1steps k)
    ⟨Sum.inr (1 : Fin 3), L1 k L, x, tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
    h1r.1 h1r.2 rfl (Carry.carry3steps pad1 k1 k2 k3)
    ⟨Sum.inr (8 : Fin 10),
      Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (L1 k L))),
      z, tail9 npad u pad2 kk R⟩
    hc.1 hc.2
  exact ⟨by simpa [sB2, sB2steps] using h.1, h.2⟩

/-- **`sB3 = sB2 ▸ markX`**：把 `carry3` 留在头下的 `z` 换成标记 `x`。 -/
theorem sB3_run (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h1 : k1 + 2 ≤ pad1) (h2 : k2 + 2 ≤ pad1) (h3 : k3 + 2 ≤ pad1) :
    sB3.run (sB3steps k pad1 k1 k2 k3)
        ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
      = ⟨Sum.inr (1 : Fin 3),
          Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (L1 k L))),
          x, tail9 npad u pad2 kk R⟩
    ∧ ∀ i < sB3steps k pad1 k1 k2 k3,
        (sB3.run i ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩).state
            ≠ sB3.accept
        ∧ (sB3.run i ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩).state
            ≠ sB3.reject := by
  set left3 : List ΓL :=
    Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (L1 k L))) with hleft3
  have h2r := sB2_run k pad1 k1 k2 k3 npad u pad2 kk L R h1 h2 h3
  have hm : Carry.markX.run 1 ⟨(0 : Fin 3), left3, z, tail9 npad u pad2 kk R⟩
      = ⟨1, left3, x, tail9 npad u pad2 kk R⟩ :=
    Carry.markX_run left3 (tail9 npad u pad2 kk R)
  have hms : ∀ i < 1,
      (Carry.markX.run i ⟨(0 : Fin 3), left3, z, tail9 npad u pad2 kk R⟩).state
          ≠ Carry.markX.accept
      ∧ (Carry.markX.run i ⟨(0 : Fin 3), left3, z, tail9 npad u pad2 kk R⟩).state
          ≠ Carry.markX.reject := by
    intro i hi
    have h := Carry.markX_safe left3 (tail9 npad u pad2 kk R) i hi
    simpa [Carry.markX] using h
  have h := Search5Run.seq_round sB2 Carry.markX rfl
    ⟨Sum.inl (Sum.inl (0 : Fin 3)), s :: L, y,
      List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
    (sB2steps k pad1 k1 k2 k3)
    ⟨Sum.inr (Sum.inr (8 : Fin 10)), left3, z, tail9 npad u pad2 kk R⟩
    (by simpa [hleft3] using h2r.1) (by simpa [hleft3] using h2r.2) rfl 1
    ⟨(1 : Fin 3), left3, x, tail9 npad u pad2 kk R⟩ hm hms
  exact ⟨by simpa [sB3, sB3steps, hleft3] using h.1, h.2⟩

/-- **`sB4 = sB3 ▸ moveRight`**（阶段 9，`dir = 1`）：`x` 往右挪进下一格。 -/
theorem sB4_run (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h1 : k1 + 2 ≤ pad1) (h2 : k2 + 2 ≤ pad1) (h3 : k3 + 2 ≤ pad1) :
    sB4.run (sB4steps k pad1 k1 k2 k3 npad u)
        ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 3)))), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
      = ⟨Sum.inr (2 : Fin 4),
          (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z ::
            Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1
              (Carry.slotOut k1 pad1 (L1 k L))),
          x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩
    ∧ ∀ i < sB4steps k pad1 k1 k2 k3 npad u,
        (sB4.run i ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 3)))), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩).state
            ≠ sB4.accept
        ∧ (sB4.run i ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 3)))), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩).state
            ≠ sB4.reject := by
  set left3 : List ΓL :=
    Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (L1 k L))) with hleft3
  have h3r := sB3_run k pad1 k1 k2 k3 npad u pad2 kk L R h1 h2 h3
  have hmv : StepMove.moveRight.run (npad + u + 3)
      ⟨StepMove.moveRight.start, left3, x, List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
          (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩
      = ⟨2, (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: left3,
          x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩ :=
    StepMove.moveRight_run npad u left3 _
  have hmvs : ∀ i < npad + u + 3,
      (StepMove.moveRight.run i ⟨StepMove.moveRight.start, left3, x,
        List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
          (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state
          ≠ StepMove.moveRight.accept
      ∧ (StepMove.moveRight.run i ⟨StepMove.moveRight.start, left3, x,
        List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
          (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩).state
          ≠ StepMove.moveRight.reject := by
    intro i hi
    have h := PhaseSafe.moveRight_run_state npad u left3
      (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)) i (by omega)
    simpa [StepMove.moveRight] using h
  have h := Search5Run.seq_round sB3 StepMove.moveRight rfl
    ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))), s :: L, y,
      List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
    (sB3steps k pad1 k1 k2 k3)
    ⟨Sum.inr (1 : Fin 3), left3, x, tail9 npad u pad2 kk R⟩
    (by simpa [hleft3] using h3r.1) (by simpa [hleft3] using h3r.2) rfl (npad + u + 3)
    ⟨(2 : Fin 4),
      (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: left3,
      x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩
    (by simpa [tail9, hleft3] using hmv) (by simpa [tail9, hleft3] using hmvs)
  exact ⟨by simpa [sB4, sB4steps] using h.1, h.2⟩

/-- **`sB5 = sB4 ▸ copyRun`**（阶段 10）：新状态 `o^(kk+1)` 写进格区。 -/
theorem sB5_run (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h1 : k1 + 2 ≤ pad1) (h2 : k2 + 2 ≤ pad1) (h3 : k3 + 2 ≤ pad1)
    (h4 : kk + 2 ≤ pad2) :
    sB5.run (sB5steps k pad1 k1 k2 k3 npad u pad2 kk)
        ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))))), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
      = ⟨Sum.inr (8 : Fin 10),
          Carry.slotOut kk pad2
            ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z ::
              Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1
                (Carry.slotOut k1 pad1 (L1 k L)))),
          z, R⟩
    ∧ ∀ i < sB5steps k pad1 k1 k2 k3 npad u pad2 kk,
        (sB5.run i ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))))), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩).state
            ≠ sB5.accept
        ∧ (sB5.run i ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))))), s :: L, y,
          List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩).state
            ≠ sB5.reject := by
  set left4 : List ΓL :=
    (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z ::
      Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (L1 k L)))
    with hleft4
  have h4r := sB4_run k pad1 k1 k2 k3 npad u pad2 kk L R h1 h2 h3
  have hcp := Carry.copyRun_slot kk pad2 left4 R h4
  have hcps : ∀ i < Carry.csteps kk pad2,
      (StepWrite.copyRun.run i ⟨(0 : Fin 10), left4,
        x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩).state
          ≠ StepWrite.copyRun.accept
      ∧ (StepWrite.copyRun.run i ⟨(0 : Fin 10), left4,
        x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩).state
          ≠ StepWrite.copyRun.reject := by
    intro i hi
    have h := Carry.copyRun_slot_state kk pad2 left4 R h4 i hi
    simpa [StepWrite.copyRun] using h
  have h := Search5Run.seq_round sB4 StepWrite.copyRun rfl
    ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 3)))), s :: L, y,
      List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
    (sB4steps k pad1 k1 k2 k3 npad u)
    ⟨Sum.inr (2 : Fin 4), left4, x, List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R)⟩
    (by simpa [hleft4] using h4r.1) (by simpa [hleft4] using h4r.2) rfl (Carry.csteps kk pad2)
    ⟨(8 : Fin 10), Carry.slotOut kk pad2 left4, z, R⟩ hcp hcps
  exact ⟨by simpa [sB5, sB5steps, hleft4] using h.1, h.2⟩

/-! ## 5. 主定理：`stepB` = 阶段 7 → 11 -/

/-- `(w^npad ++ o^(u+1)).reverse = o^(u+1) ++ w^npad`（翻过来写，收尾 `rw` 用）。 -/
theorem rev_pad (npad u : ℕ) :
    (List.replicate npad w ++ List.replicate (u + 1) o).reverse
      = List.replicate (u + 1) o ++ List.replicate npad w := by
  rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]

/-- `slotOut` 展开成 `A'' ++ b :: s :: L` 的形状（供 `backToSep` 用）。 -/
theorem slotOut_split (kk pad2 : ℕ) (X : List ΓL) :
    Carry.slotOut kk pad2 X
      = List.replicate kk o ++ o :: (s :: (List.replicate (pad2 - (kk + 1)) w ++
          (x :: (List.replicate (kk + 1) o ++ X)))) := by
  rw [Carry.slotOut, List.replicate_succ']
  simp [List.append_assoc]

/-- **主定理**：`stepB` 从阶段 7 入口跑 `stepBsteps` 步，落在阶段 11 的出口。 -/
theorem stepB_run_aux (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h1 : k1 + 2 ≤ pad1) (h2 : k2 + 2 ≤ pad1) (h3 : k3 + 2 ≤ pad1)
    (h4 : kk + 2 ≤ pad2) :
    stepB.run (stepBsteps k pad1 k1 k2 k3 npad u pad2 kk)
        (stepBIn k pad1 k1 k2 k3 npad u pad2 kk L R)
      = stepBOut k pad1 k1 k2 k3 npad u pad2 kk L R
    ∧ ∀ i < stepBsteps k pad1 k1 k2 k3 npad u pad2 kk,
        (stepB.run i (stepBIn k pad1 k1 k2 k3 npad u pad2 kk L R)).state ≠ stepB.accept
        ∧ (stepB.run i (stepBIn k pad1 k1 k2 k3 npad u pad2 kk L R)).state
            ≠ stepB.reject := by
  have h5r := sB5_run k pad1 k1 k2 k3 npad u pad2 kk L R h1 h2 h3 h4
  -- 阶段 11 的入口：`slotOut kk pad2 left4` 拆成 `A'' ++ b :: s :: L5`
  set left4 : List ΓL :=
    (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z ::
      Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (L1 k L)))
    with hleft4
  set L5 : List ΓL := List.replicate (pad2 - (kk + 1)) w ++
      (x :: (List.replicate (kk + 1) o ++ left4)) with hL5
  have hAs : ∀ c ∈ List.replicate kk o, c ≠ s := by
    intro c hc
    have hc' : c = o := (List.mem_replicate.mp hc).2
    subst hc'
    exact (by decide : o ≠ s)
  have hbs : StepBack.backToSep.run (kk + 3)
      ⟨(0 : Fin 3), Carry.slotOut kk pad2 left4, z, R⟩
      = ⟨1, s :: L5, o, List.replicate kk o ++ z :: R⟩ := by
    rw [slotOut_split]
    have h := StepBack.backToSep_run (List.replicate kk o) o L5 R z hAs
      (by decide : z ≠ s) (by decide : o ≠ s)
    simpa [List.reverse_replicate] using h
  have hbss : ∀ i < kk + 3,
      (StepBack.backToSep.run i
        ⟨StepBack.backToSep.start, Carry.slotOut kk pad2 left4, z, R⟩).state
          ≠ StepBack.backToSep.accept
      ∧ (StepBack.backToSep.run i
        ⟨StepBack.backToSep.start, Carry.slotOut kk pad2 left4, z, R⟩).state
          ≠ StepBack.backToSep.reject := by
    intro i hi
    have h := BackSafe.backToSep_run_state (List.replicate kk o) o L5 R z hAs
      (by decide : z ≠ s) (by decide : o ≠ s) i
      (by simp only [List.length_replicate]; omega)
    simpa [StepBack.backToSep, slotOut_split] using h
  have h := Search5Run.seq_round sB5 StepBack.backToSep rfl
    ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))))), s :: L, y,
      List.replicate k y ++ z :: tail8 pad1 k1 k2 k3 (tail9 npad u pad2 kk R)⟩
    (sB5steps k pad1 k1 k2 k3 npad u pad2 kk)
    ⟨Sum.inr (8 : Fin 10), Carry.slotOut kk pad2 left4, z, R⟩
    (by simpa [hleft4] using h5r.1)
    (by simpa [hleft4] using h5r.2)
    rfl (kk + 3) ⟨(1 : Fin 3), s :: L5, o, List.replicate kk o ++ z :: R⟩ hbs hbss
  refine ⟨?_, ?_⟩
  · simpa [stepB, stepBsteps, stepBIn, stepBOut, hleft4, hL5, rev_pad, L1] using h.1
  · intro i hi
    have hi' : i < sB5steps k pad1 k1 k2 k3 npad u pad2 kk + 1 + (kk + 3) := by
      simpa [stepBsteps] using hi
    exact h.2 i hi'

/-- **`stepB_run`**：入口 → 出口的 run 等式（步数显式）。 -/
theorem stepB_run (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h1 : k1 + 2 ≤ pad1) (h2 : k2 + 2 ≤ pad1) (h3 : k3 + 2 ≤ pad1)
    (h4 : kk + 2 ≤ pad2) :
    stepB.run (stepBsteps k pad1 k1 k2 k3 npad u pad2 kk)
        (stepBIn k pad1 k1 k2 k3 npad u pad2 kk L R)
      = stepBOut k pad1 k1 k2 k3 npad u pad2 kk L R :=
  (stepB_run_aux k pad1 k1 k2 k3 npad u pad2 kk L R h1 h2 h3 h4).1

/-- **`stepB_run_safe`**：跑到接受态之前不停机（外层 `seq` / `branch` 要的 side condition）。 -/
theorem stepB_run_safe (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h1 : k1 + 2 ≤ pad1) (h2 : k2 + 2 ≤ pad1) (h3 : k3 + 2 ≤ pad1)
    (h4 : kk + 2 ≤ pad2) (i : ℕ)
    (hi : i < stepBsteps k pad1 k1 k2 k3 npad u pad2 kk) :
    (stepB.run i (stepBIn k pad1 k1 k2 k3 npad u pad2 kk L R)).state ≠ stepB.accept
    ∧ (stepB.run i (stepBIn k pad1 k1 k2 k3 npad u pad2 kk L R)).state
        ≠ stepB.reject :=
  (stepB_run_aux k pad1 k1 k2 k3 npad u pad2 kk L R h1 h2 h3 h4).2 i hi

/-! ## 6. 每段的 `decide` 小实例（真跑一遍）

参数：`k = 1`、`pad1 = 3`、`k₁ = k₂ = k₃ = 0`、`npad = 1`、`u = 0`、`pad2 = 3`、`kk = 0`、
`L = [w]`、`R = []`。 -/

/-- 阶段 7（`sB1steps 1 = 5` 步）。 -/
example : sB1.run (sB1steps 1)
    ⟨Sum.inl (0 : Fin 3), s :: [w], y, List.replicate 1 y ++ z :: [o]⟩
    = ⟨Sum.inr (1 : Fin 3), L1 1 [w], x, [o]⟩ := by decide

/-- `L1` 的形状核对：`L1 1 [w] = [o, o, s, w]`。 -/
example : L1 1 [w] = [o, o, s, w] := by decide

/-- 阶段 7→8（`sB2steps 1 3 0 0 0 = 87` 步）：三段抄进格区。 -/
example : sB2.run (sB2steps 1 3 0 0 0)
    ⟨Sum.inl (Sum.inl (0 : Fin 3)), s :: [w], y,
      List.replicate 1 y ++ z :: tail8 3 0 0 0 (tail9 1 0 3 0 [])⟩
    = ⟨Sum.inr (Sum.inr (8 : Fin 10)),
        Carry.slotOut 0 3 (Carry.slotOut 0 3 (Carry.slotOut 0 3 (L1 1 [w]))),
        z, tail9 1 0 3 0 []⟩ := by decide

/-- 适配 b 之后的左文（`sB3`）真跑核对。 -/
example : sB3.run (sB3steps 1 3 0 0 0)
    ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))), s :: [w], y,
      List.replicate 1 y ++ z :: tail8 3 0 0 0 (tail9 1 0 3 0 [])⟩
    = ⟨Sum.inr (1 : Fin 3),
        Carry.slotOut 0 3 (Carry.slotOut 0 3 (Carry.slotOut 0 3 (L1 1 [w]))),
        x, tail9 1 0 3 0 []⟩ := by decide

/-- 阶段 9：`moveRight`（`npad=1,u=0`）4 步。 -/
example : StepMove.moveRight.run 4 ⟨(0 : Fin 4), [s, o], x, [w, o, z, w, w, w, s, o, z]⟩
    = ⟨2, [o, w, z, s, o], x, [w, w, w, s, o, z]⟩ := by decide

/-- 阶段 10：`copyRun` 的步数 `csteps 0 3 = 25`。 -/
example : Carry.csteps 0 3 = 25 := by decide

/-- 阶段 10 真跑：`copyRun`（`kk=0,pad2=3`）。 -/
example : StepWrite.copyRun.run (Carry.csteps 0 3)
    ⟨(0 : Fin 10), [s, o], x, List.replicate 3 w ++ s :: (Lookup.encU 0 ++ [o])⟩
    = ⟨8, Carry.slotOut 0 3 [s, o], z, [o]⟩ := by decide

/-- 阶段 11：`backToSep`（`kk=0`）3 步。 -/
example : StepBack.backToSep.run 3 ⟨(0 : Fin 3), [o, s, w, x], z, [o]⟩
    = ⟨1, [s, w, x], o, [z, o]⟩ := by decide

/-- 总步数：`stepBsteps 1 3 0 0 0 1 0 3 0 = 124`。 -/
example : stepBsteps 1 3 0 0 0 1 0 3 0 = 124 := by decide

section
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- **全程真跑**：`stepB` 从入口到出口（`124` 步），`decide` 逐格核对。 -/
example : stepB.run (stepBsteps 1 3 0 0 0 1 0 3 0)
    (stepBIn 1 3 0 0 0 1 0 3 0 [w] []) = stepBOut 1 3 0 0 0 1 0 3 0 [w] [] := by
  decide

end

end StepB
end PvsNP

#print axioms PvsNP.StepB.stepB_run
#print axioms PvsNP.StepB.stepB_run_safe
#print axioms PvsNP.StepB.stepB_run_aux
