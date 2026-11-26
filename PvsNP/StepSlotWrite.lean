import PvsNP.StepCfgW2
import PvsNP.StepBGapD
import PvsNP.StepErase
import PvsNP.StepWrite

/-!
# T3 · 缺件 D 装配第三、四步：`slotWrite`（擦 ▸ 推 ▸ 抄）与 `zMark`（`x→z`）

`NOTES_T3_gapD_design.md` §2：状态槽的第 0 格**没人造**，它是原地重写出来的：
`eraseCell ▸ pushx ▸ copyRun` 把一格宽 `W` 的旧值格重写成同宽的新值格。
`stepA` 内部（阶段 4–6）已经做过这三段，但**带了一条内建限制 `a + 2 = W`**
（头格的填充长度被压成 0）。本文件把它**一般化成 `v + 2 ≤ W`**，
并把这三段抽成一台独立的 `slotWrite`。

## 入口 / 出口（逐字）

```
入口（头压在待改写那格的 `x` 上，`x` 左邻是上一格的终止符 `z`）：
    L | o^(v+1) z | ⟨x⟩ | w^(W-(v+2)) s  源段 encU k  R
出口（同一格原地变成 `encHeadW W k`，宽度仍是 `W`；源段原样）：
    L | z | encHeadW W k  s  源段 encU k  R      （头停在源段终止符 `z` 上）
```

`+2` 的口径：`v` 是**旧值**，`k` 是**新值**。旧值只要求 `v + 2 ≤ W`（格子装得下）；
新值走 `copyRun`，它要求 `k + 2 ≤ pad` 而这里 `pad = W - 1`，所以 `k + 3 ≤ W`。
`stepA` 里 `a` 是旧值且被钉成 `a + 2 = W`，本文件不再需要——这是「一般化掉」的确切含义
（`stepA` 的既有定理一条没动）。

`zMark`：`x → z` 一步。乘积格 `encHeadW W k` 里的 `x` 改成 `z` 就是 `encCellW W k`
（下一趟阶段 1 `readState` 要的形状）。

判据：零 sorry、零新 axiom（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace StepB

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. `slotWrite` 的组合与步数 -/

/-- 把一格原地重写：擦（`eraseCell`）▸ 推光标（`pushx`）▸ 抄值（`copyRun`）。 -/
def slotWrite : TM (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL :=
  StepErase.eraseCell.seq (StepWrite.pushx.seq StepWrite.copyRun)

/-- `slotWrite` 的步数：三段之和 + 两次交接各一步。 -/
def slotWrite_steps (W v k : ℕ) : ℕ :=
  (2 * v + 5) + 1 + ((4 * (v + 1) + 2) + 1 + Carry.csteps k (W - 1))

theorem slotWrite_accept : slotWrite.accept = Sum.inr (Sum.inr (8 : Fin 10)) := rfl
theorem slotWrite_reject : slotWrite.reject = Sum.inr (Sum.inr (9 : Fin 10)) := rfl

/-- 入口格局。头压在被改写那格的 `x` 上（`x` 左邻是上一格的终止符 `z`），
右边依次是：本格填充 `w^(W-(v+2))`、分隔符 `s`、源段 `encU k`、尾巴 `R`。 -/
def slotWriteIn (W v k : ℕ) (L R : List ΓL) :
    Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inl (0 : Fin 5), List.replicate (v + 1) o ++ z :: L, x,
    List.replicate (W - (v + 2)) w ++ s :: (Lookup.encU k ++ R)⟩

/-- 出口格局：同一格原地变成 `Carry.slotOut k (W-1) (z :: L)`（物理序见 `slotWrite_phys`）。 -/
def slotWriteOut (W k : ℕ) (L R : List ΓL) :
    Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inr (Sum.inr (8 : Fin 10)), Carry.slotOut k (W - 1) (z :: L), z, R⟩

/-- 填充补齐：`w^(v+1) ++ w^(W-(v+2)) = w^(W-1)`。 -/
theorem pushx_fill (W v : ℕ) (hv : v + 2 ≤ W) :
    List.replicate (v + 1) w ++ List.replicate (W - (v + 2)) w
      = List.replicate (W - 1) w := by
  rw [← List.replicate_add]
  congr 1
  omega

/-- **`slotWrite` 主定理**：一格宽 `W` 的值格 `encHeadW W v`（头压在它的 `x` 上）
原地重写成 `encHeadW W k`，宽度不变；源段 `encU k` 原样留在 `s` 右边。
后半句是接 `TM.seq` / `branch` 用的中途不停机。 -/
theorem slotWrite_run (W v k : ℕ) (L R : List ΓL) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1) :
    slotWrite.run (slotWrite_steps W v k) (slotWriteIn W v k L R)
        = slotWriteOut W k L R
      ∧ ∀ i < slotWrite_steps W v k,
          (slotWrite.run i (slotWriteIn W v k L R)).state ≠ slotWrite.accept
          ∧ (slotWrite.run i (slotWriteIn W v k L R)).state ≠ slotWrite.reject := by
  set Rbig : List ΓL := s :: (Lookup.encU k ++ R) with hRbig
  -- 1) 擦段：`o^(v+1) → w^(v+1)`，长度不变
  have r1 : StepErase.eraseCell.run (2 * v + 5)
      ⟨(0 : Fin 5), List.replicate (v + 1) o ++ z :: L, x,
        List.replicate (W - (v + 2)) w ++ Rbig⟩
      = ⟨(3 : Fin 5), List.replicate (v + 1) w ++ z :: L, x,
          List.replicate (W - (v + 2)) w ++ Rbig⟩ :=
    StepErase.eraseCell_run v (W - (v + 2)) L Rbig
  have s1 : ∀ i < 2 * v + 5,
      (StepErase.eraseCell.run i ⟨(0 : Fin 5), List.replicate (v + 1) o ++ z :: L, x,
          List.replicate (W - (v + 2)) w ++ Rbig⟩).state ≠ (3 : Fin 5) ∧
      (StepErase.eraseCell.run i ⟨(0 : Fin 5), List.replicate (v + 1) o ++ z :: L, x,
          List.replicate (W - (v + 2)) w ++ Rbig⟩).state ≠ (4 : Fin 5) := by
    intro i hi
    exact StepA.eraseCell_run_state v (W - (v + 2)) L Rbig i (by omega)
  -- 2) 推光标：`x` 落到格子最左端
  have r2 : StepWrite.pushx.run (4 * (v + 1) + 2)
      ⟨(0 : Fin 6), List.replicate (v + 1) w ++ z :: L, x,
        List.replicate (W - (v + 2)) w ++ Rbig⟩
      = ⟨(1 : Fin 6), z :: L, x, List.replicate (W - 1) w ++ Rbig⟩ := by
    rw [← pushx_fill W v hv]
    exact StepWrite.pushx_run v (W - (v + 2)) L Rbig
  have s2 : ∀ i < 4 * (v + 1) + 2,
      (StepWrite.pushx.run i ⟨(0 : Fin 6), List.replicate (v + 1) w ++ z :: L, x,
          List.replicate (W - (v + 2)) w ++ Rbig⟩).state ≠ (1 : Fin 6) ∧
      (StepWrite.pushx.run i ⟨(0 : Fin 6), List.replicate (v + 1) w ++ z :: L, x,
          List.replicate (W - (v + 2)) w ++ Rbig⟩).state ≠ (5 : Fin 6) := by
    intro i hi
    exact StepA.pushx_run_state v (W - (v + 2)) L Rbig i (by omega)
  -- 3) 抄值：源段 `encU k` 抄进这块空白
  have r3 : StepWrite.copyRun.run (Carry.csteps k (W - 1))
      ⟨(0 : Fin 10), z :: L, x, List.replicate (W - 1) w ++ Rbig⟩
      = ⟨(8 : Fin 10), Carry.slotOut k (W - 1) (z :: L), z, R⟩ := by
    rw [hRbig]
    exact Carry.copyRun_slot k (W - 1) (z :: L) R hk
  have s3 : ∀ i < Carry.csteps k (W - 1),
      (StepWrite.copyRun.run i ⟨(0 : Fin 10), z :: L, x,
          List.replicate (W - 1) w ++ Rbig⟩).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨(0 : Fin 10), z :: L, x,
          List.replicate (W - 1) w ++ Rbig⟩).state ≠ (9 : Fin 10) := by
    intro i hi
    rw [hRbig]
    exact Carry.copyRun_slot_state k (W - 1) (z :: L) R hk i hi
  -- 拼：先 `pushx ▸ copyRun`，再套 `eraseCell`
  obtain ⟨r23, s23⟩ := seq_round StepWrite.pushx StepWrite.copyRun rfl
    ⟨(0 : Fin 6), List.replicate (v + 1) w ++ z :: L, x,
      List.replicate (W - (v + 2)) w ++ Rbig⟩
    (4 * (v + 1) + 2)
    ⟨(1 : Fin 6), z :: L, x, List.replicate (W - 1) w ++ Rbig⟩ r2 s2 rfl
    (Carry.csteps k (W - 1))
    ⟨(8 : Fin 10), Carry.slotOut k (W - 1) (z :: L), z, R⟩ r3 s3
  obtain ⟨rAll, sAll⟩ := seq_round StepErase.eraseCell
    (StepWrite.pushx.seq StepWrite.copyRun) rfl
    ⟨(0 : Fin 5), List.replicate (v + 1) o ++ z :: L, x,
      List.replicate (W - (v + 2)) w ++ Rbig⟩
    (2 * v + 5)
    ⟨(3 : Fin 5), List.replicate (v + 1) w ++ z :: L, x,
      List.replicate (W - (v + 2)) w ++ Rbig⟩ r1 s1 rfl
    (4 * (v + 1) + 2 + 1 + Carry.csteps k (W - 1))
    ⟨Sum.inr (8 : Fin 10), Carry.slotOut k (W - 1) (z :: L), z, R⟩ r23 s23
  refine ⟨?_, ?_⟩
  · simpa [slotWrite, slotWriteIn, slotWriteOut, slotWrite_steps] using rAll
  · intro i hi
    have hacc2 : (StepWrite.pushx.seq StepWrite.copyRun).accept = Sum.inr (8 : Fin 10) := rfl
    have hrej2 : (StepWrite.pushx.seq StepWrite.copyRun).reject = Sum.inr (9 : Fin 10) := rfl
    rw [hacc2, hrej2] at sAll
    rw [slotWrite_accept, slotWrite_reject]
    simpa [slotWrite, slotWriteIn, slotWriteOut, slotWrite_steps, hRbig] using sAll i hi

/-- 出口物理序（左→右）：`L ++ z :: encHeadW W k ++ s :: encU k ++ R`。
即「上一格的终止符 `z`」+「同宽的新值格 `encHeadW W k`」+「`s`」+「源段原样」。 -/
theorem slotWrite_phys (W v k : ℕ) (L R : List ΓL) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1) :
    (slotWrite.run (slotWrite_steps W v k) (slotWriteIn W v k L R)).left.reverse
        ++ (slotWrite.run (slotWrite_steps W v k) (slotWriteIn W v k L R)).head ::
          (slotWrite.run (slotWrite_steps W v k) (slotWriteIn W v k L R)).right
      = L.reverse ++ z :: (encHeadW W k ++ s :: (Lookup.encU k ++ R)) := by
  rw [(slotWrite_run W v k L R hv hk).1]
  simp only [slotWriteOut]
  rw [slotOut_rev k (W - 1) (z :: L) (by omega), show W - 1 + 1 = W from by omega]
  simp [List.reverse_cons, List.append_assoc, Lookup.encU, List.append_assoc]

/-- **宽度不变**：改写前后那一格都是 `W`。 -/
theorem slotWrite_width (W v k : ℕ) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1) :
    (encHeadW W k).length = (encHeadW W v).length := by
  rw [encHeadW_length W k (by omega), encHeadW_length W v hv]

/-! ## 2. `zMark`：`x → z`（乘积格变成普通格） -/

/-- 把光标下的 `x` 改成 `z`，原地不动，1 步接受。 -/
def zMark : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then (if g = x then (1, z, Dir.stay) else (2, g, Dir.stay))
    else (q, g, Dir.stay)

theorem zMark_run (L R : List ΓL) : zMark.run 1 ⟨0, L, x, R⟩ = ⟨1, L, z, R⟩ := by
  show zMark.step ⟨0, L, x, R⟩ = _
  simp [TM.step, TM.halted, TM.move, zMark, show (0 : Fin 3) ≠ 1 from by decide,
    show (0 : Fin 3) ≠ 2 from by decide]

theorem zMark_zero_ne_acc : (0 : Fin 3) ≠ 1 := by decide
theorem zMark_zero_ne_rej : (0 : Fin 3) ≠ 2 := by decide

/-- `zMark` 前缀安全（1 步之内不停机）。 -/
theorem zMark_safe (L R : List ΓL) (i : ℕ) (hi : i < 1) :
    (zMark.run i ⟨0, L, x, R⟩).state ≠ (1 : Fin 3) ∧
    (zMark.run i ⟨0, L, x, R⟩).state ≠ (2 : Fin 3) := by
  interval_cases i
  exact ⟨zMark_zero_ne_acc, zMark_zero_ne_rej⟩

/-- **一格 `x→z`**：头压在 `o^(k+1) x w^(W-(k+2))` 的 `x` 上，走 1 步后整带就是
`… encCellW W k …`（宽度仍是 `W`，`x` 没了）。这就是下一趟阶段 1 `readState` 要的形状。 -/
theorem zMark_tape (W k : ℕ) (L R : List ΓL) :
    (zMark.run 1 ⟨0, List.replicate (k + 1) o ++ L, x,
        List.replicate (W - (k + 2)) w ++ R⟩).left.reverse
      ++ (zMark.run 1 ⟨0, List.replicate (k + 1) o ++ L, x,
        List.replicate (W - (k + 2)) w ++ R⟩).head ::
          (zMark.run 1 ⟨0, List.replicate (k + 1) o ++ L, x,
            List.replicate (W - (k + 2)) w ++ R⟩).right
      = L.reverse ++ (encCellW W k ++ R) := by
  rw [zMark_run]
  show (List.replicate (k + 1) o ++ L).reverse ++ z ::
      (List.replicate (W - (k + 2)) w ++ R) = L.reverse ++ (encCellW W k ++ R)
  rw [List.reverse_append, List.reverse_replicate, encCellW]
  simp [List.append_assoc]

/-! ## 3. 具体验算（内核 `decide` 真跑）

`W = 5`、旧值 `v = 1`、新值 `k = 1`、源段 `encU 1 = o,o,z`：

* 入口：`o,o,z | ⟨x⟩ | w,w s o,o,z`（头压在待改写那格的 `x` 上）
* 步数：`2*1+5 + 1 + (4*2+2) + 1 + csteps 1 4`（`csteps 1 4 = 46`）
* 出口物理序：`z | o,o,x,w,w | s | o,o,z`（那格原地变成 `encHeadW 5 1`）
* 再走一步 `zMark`：`z | o,o,z,w,w | s | o,o,z`（= `encCellW 5 1`，宽度 5） -/

example : slotWrite_steps 5 1 1 = 65 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
example : (slotWrite.run 65 ⟨Sum.inl (0 : Fin 5), [o, o, z], x,
    [w, w, s, o, o, z]⟩).left.reverse
    = [z, o, o, x, w, w, s, o, o] := by decide

-- 整带（左→右）：`z | o,o,x,w,w | s | o,o,z`，头停在源段终止符上
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
example : (slotWrite.run 65 ⟨Sum.inl (0 : Fin 5), [o, o, z], x,
    [w, w, s, o, o, z]⟩).left.reverse ++
      (slotWrite.run 65 ⟨Sum.inl (0 : Fin 5), [o, o, z], x,
        [w, w, s, o, o, z]⟩).head ::
      (slotWrite.run 65 ⟨Sum.inl (0 : Fin 5), [o, o, z], x,
        [w, w, s, o, o, z]⟩).right
    = [z, o, o, x, w, w, s, o, o, z] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
example : (slotWrite.run 65 ⟨Sum.inl (0 : Fin 5), [o, o, z], x,
    [w, w, s, o, o, z]⟩).head = z := by decide

example : zMark.run 1 ⟨(0 : Fin 3), [o, o], x, [w, w]⟩
    = ⟨1, [o, o], z, [w, w]⟩ := by decide

-- `zMark` 之后那格就是 `encCellW 5 1`（宽度 5）
example : (zMark.run 1 ⟨(0 : Fin 3), [o, o], x, [w, w]⟩).left.reverse
    ++ (zMark.run 1 ⟨(0 : Fin 3), [o, o], x, [w, w]⟩).head ::
      (zMark.run 1 ⟨(0 : Fin 3), [o, o], x, [w, w]⟩).right
    = encCellW 5 1 := by decide

end StepB
end PvsNP

#print axioms PvsNP.StepB.slotWrite_run
#print axioms PvsNP.StepB.slotWrite_phys
#print axioms PvsNP.StepB.slotWrite_width
#print axioms PvsNP.StepB.zMark_run
#print axioms PvsNP.StepB.zMark_safe
#print axioms PvsNP.StepB.zMark_tape
