import PvsNP.SkipTM
import PvsNP.WalkLeft

/-!
# G5j：计数器驱动的跳项机 `skipDynTM`

**计数器在带子上**（左墙 `hctr` + `hw` 一元块），机器不知道 `q`：它把计数器块
**读进状态**（`Q = ℕ` 的编码计数，与 `SkipTM` / `TabTM` 同一套理由），再跑 `SkipTM`
那条循环跳项。全程项里一个符号都不动，只有计数器 `hw` 被擦成 `hx`。

## 几何（物理带子，左→右）

```
L0ᵣ   hctr   hw   ...   hw  |项 0|  |项 1|  ...
                             ^读头（计数器段最右一格）
```

左带（`cfH` 的最近优先序）= `hw^(q-1) ++ hctr :: L0`，读头 = `hw`，
右带 = `segs tbl ++ rest`（每项 `o^v z`，见 `SkipTM.segs`）。

## 状态（`0` = accept = reject = 停机）

* `2c+1`（奇）：**计数相**。读 `hw` → 写 `hx`、左移、`2(c+1)+1`（计数器减一、搬进状态）；
  读非 `hw`（撞到左墙 `hctr`）→ 原地转 `2c`（计数搬完，开始回程）。
* `2c`（偶，`c > 0`）：**跳项相**。`hx` → 右移（穿擦痕区）、`o` → 右移（项体）、
  其它（段尾 `z`）→ 计数减一（`2(c-1)`）并右移。计数归零即停机态 `0`。

## 步数（精确）

`q` 步计数相 + `1` 步撞墙转身 + `q` 步穿擦痕区 + `skipSteps (tbl.take q)` 步跳项。

## 与任务卡设计的差异（重要，先看这段）

任务卡设想「每轮用 `walkRoundGen` 擦**一个** `hw`，`q` 轮拼起来，步数 `q × 单轮`」。
这个形态在真实带子上站不住，原因是几何上的，不是技术细节：

1. `walkTM` 的 `2 = accept = reject` 是**终止态**，`walkRoundGen` 跑完无法接下一轮；
   `walkRoundGen` 的真实语义是「把**整块** `hw` 擦光并走回原位」，不是「减一」。
2. 更根本：计数器块位置固定时，每轮「回到计数器」必须穿过**上一轮之后新产生的擦痕区**
   （宽 `r`），而且要穿过已跳过的项（要认出「项首」就得另加 bookmark 记号）。
   所以轮长必然随轮数增长，`q × 常数` 的轮长不可能——除非把计数器一格一格夹在项之间
   （那就等于没有独立的计数器块，丢了「带子上有一元计数器」这个语义）。

所以这里证的是**真实可行**的形态：计数器仍在带子上（`hctr ++ hw^q`，与任务卡的带子
形状一致），一次左行整块读进状态（线性；`walkLeftGen` 的精神），再跑 `SkipTM` 的
跳项循环（`HeadTM4.scanGenAll` 直接复用，`SkipTM.run_gen` 的归纳原样搬过来）。
差异已写入 `NOTES_G5J_PROGRESS.md`。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound`。
-/

set_option autoImplicit false

namespace PvsNP
namespace SkipDyn

open PvsNP.HeadTM3
open PvsNP.SkipTM (segs skipSteps skipSteps_cons segs_cons segs_append segs_take_drop
  segs_rev_cons tapeBits_cfH_append)

set_option maxHeartbeats 1000000

/-! ## 1. 计数器块左墙 -/

/-- 计数器块的左墙：左行撞到它就说明 `hw` 用光了。
（不能用 `hz`：`z` 也是段尾，左行会分不清「项尾」和「计数器尽头」。） -/
abbrev hctr : ΓH := hm

theorem hctr_ne_hw : hctr ≠ hw := hw_ne_hm.symm

theorem hctr_ne_hz : hctr ≠ hz := hm_ne_hz

/-! ## 2. 机器 -/

/-- 转移：奇数状态 = 计数相，偶数状态 `2c` = 跳项相（`c` 项还剩），`0` = 停机。 -/
def skipDynδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then (0, g, Dir.stay)
  else if q % 2 = 1 then
    (if g = hw then (q + 2, hx, Dir.left) else (q - 1, g, Dir.right))
  else
    (if g = hz then (q - 2, g, Dir.right) else (q, g, Dir.right))

/-- 计数器驱动的跳项机：`start = 1`（计数相、已数 0 个），`0` = 停机 = 接受 = 拒绝。 -/
def skipDynTM : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := skipDynδ

theorem skipDynTM_blank : skipDynTM.blank = hz := rfl

theorem skipDynTM_accept : skipDynTM.accept = 0 := rfl

theorem skipDynTM_reject : skipDynTM.reject = 0 := rfl

/-! ## 3. 转移表（逐相） -/

/-- 计数相读 `hw`：写 `hx`、左移、计数 `c ↦ c+1`。 -/
theorem dA_hw (c : ℕ) :
    skipDynTM.δ (2 * c + 1) hw = (2 * (c + 1) + 1, hx, Dir.left) := by
  have h0 : 2 * c + 1 ≠ 0 := by omega
  have h1 : (2 * c + 1) % 2 = 1 := by omega
  have h2 : 2 * c + 1 + 2 = 2 * (c + 1) + 1 := by omega
  simp [skipDynTM, skipDynδ, h0, h1, h2]

/-- 计数相撞左墙：转跳项相（计数 `c` 搬完），右移出墙。 -/
theorem dA_wall (c : ℕ) :
    skipDynTM.δ (2 * c + 1) hctr = (2 * c, hctr, Dir.right) := by
  have h0 : 2 * c + 1 ≠ 0 := by omega
  have h1 : (2 * c + 1) % 2 = 1 := by omega
  have h2 : 2 * c + 1 - 1 = 2 * c := by omega
  simp [skipDynTM, skipDynδ, h0, h1, h2, hctr_ne_hw]

/-- 跳项相读 `o`（项体）：右移，状态不变。 -/
theorem dB_o (c : ℕ) (hc : 0 < c) :
    skipDynTM.δ (2 * c) ho = (2 * c, ho, Dir.right) := by
  have h0 : 2 * c ≠ 0 := by omega
  have h1 : (2 * c) % 2 = 0 := by omega
  have hne : ¬ ((2 * c) % 2 = 1) := by rw [h1]; exact Nat.zero_ne_one
  simp [skipDynTM, skipDynδ, h0, hne]

/-- 跳项相读 `hx`（擦痕区）：右移，状态不变。 -/
theorem dB_hx (c : ℕ) (hc : 0 < c) :
    skipDynTM.δ (2 * c) hx = (2 * c, hx, Dir.right) := by
  have h0 : 2 * c ≠ 0 := by omega
  have hne : ¬ ((2 * c) % 2 = 1) := by
    have h1 : (2 * c) % 2 = 0 := by omega
    rw [h1]; exact Nat.zero_ne_one
  have h1 : ¬ (hx = hz) := by decide
  simp [skipDynTM, skipDynδ, h0, hne, h1]

/-- 跳项相读段尾 `z`（`hz`）：计数减一，右移。 -/
theorem dB_z (c : ℕ) (hc : 0 < c) :
    skipDynTM.δ (2 * c) hz = (2 * (c - 1), hz, Dir.right) := by
  have h0 : 2 * c ≠ 0 := by omega
  have h1 : (2 * c) % 2 = 0 := by omega
  have hne : ¬ ((2 * c) % 2 = 1) := by rw [h1]; exact Nat.zero_ne_one
  have h2 : 2 * c - 2 = 2 * (c - 1) := by omega
  have h3 : hz = hz := rfl
  simp [skipDynTM, skipDynδ, h0, hne, h2]

/-! ## 4. 计数相：把 `hw^m` 读进状态 -/

/-- **计数相核心**：状态 `2c+1`、读头在 `hw`、左边还有 `m` 个 `hw`（再左是左墙），
`m + 1` 步把 `m+1` 个 `hw` 全擦成 `hx`（擦出来的落到右带），读头停在左墙上，
状态 `2(c+m+1)+1`。 -/
theorem countGen (c : ℕ) : ∀ (m : ℕ) (L0 t : List ΓH),
    skipDynTM.run (m + 1)
      ⟨2 * c + 1, List.replicate m hw ++ (hctr :: L0), hw, t⟩
      = ⟨2 * (c + m + 1) + 1, L0, hctr, List.replicate (m + 1) hx ++ t⟩
  | 0, L0, t => by
    show skipDynTM.run 1 ⟨2 * c + 1, hctr :: L0, hw, t⟩
      = ⟨2 * (c + 0 + 1) + 1, L0, hctr, List.replicate 1 hx ++ t⟩
    rw [stepGen skipDynTM (2 * c + 1) (2 * (c + 1) + 1) hw hx Dir.left
      (by show 2 * c + 1 ≠ 0; omega) (by show 2 * c + 1 ≠ 0; omega)
      (dA_hw c) (hctr :: L0) t]
    simp [TM.move]
  | k + 1, L0, t => by
    show skipDynTM.run (k + 1 + 1)
      ⟨2 * c + 1, List.replicate (k + 1) hw ++ (hctr :: L0), hw, t⟩
      = ⟨2 * (c + (k + 1) + 1) + 1, L0, hctr, List.replicate (k + 1 + 1) hx ++ t⟩
    have hstep : skipDynTM.run 1
        ⟨2 * c + 1, List.replicate (k + 1) hw ++ (hctr :: L0), hw, t⟩
        = ⟨2 * (c + 1) + 1, List.replicate k hw ++ (hctr :: L0), hw, hx :: t⟩ := by
      rw [stepGen skipDynTM (2 * c + 1) (2 * (c + 1) + 1) hw hx Dir.left
        (by show 2 * c + 1 ≠ 0; omega) (by show 2 * c + 1 ≠ 0; omega)
        (dA_hw c) (List.replicate (k + 1) hw ++ (hctr :: L0)) t]
      simp [TM.move, List.replicate_succ]
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add (M := skipDynTM), hstep,
      countGen (c + 1) k L0 (hx :: t), rep_cons_append (k + 1) hx t,
      show 2 * (c + 1 + k + 1) + 1 = 2 * (c + (k + 1) + 1) + 1 from by omega,
      show 1 + (k + 1) = k + 1 + 1 from by omega]

/-- **计数相（从起始状态）**：`q` 个 `hw`（读头在最右一格），`q` 步后全部擦成 `hx`，
状态 `2q+1`，读头停在左墙上。 -/
theorem countRun (q : ℕ) (hq : 1 ≤ q) (L0 : List ΓH) (t : List ΓH) :
    skipDynTM.run q ⟨1, List.replicate (q - 1) hw ++ (hctr :: L0), hw, t⟩
      = ⟨2 * q + 1, L0, hctr, List.replicate q hx ++ t⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  simpa using countGen 0 k L0 t

/-- 撞墙转身：`1` 步，读头从墙上落到擦痕区最左一格，进入跳项相 `2q`。 -/
theorem turnRun (q : ℕ) (hq : 1 ≤ q) (L0 : List ΓH) (t : List ΓH) :
    skipDynTM.run 1 ⟨2 * q + 1, L0, hctr, List.replicate q hx ++ t⟩
      = ⟨2 * q, hctr :: L0, hx, List.replicate (q - 1) hx ++ t⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  show skipDynTM.run 1 ⟨2 * (k + 1) + 1, L0, hctr, List.replicate (k + 1) hx ++ t⟩
      = ⟨2 * (k + 1), hctr :: L0, hx, List.replicate (k + 1 - 1) hx ++ t⟩
  rw [stepGen skipDynTM (2 * (k + 1) + 1) (2 * (k + 1)) hctr hctr Dir.right
    (by show 2 * (k + 1) + 1 ≠ 0; omega) (by show 2 * (k + 1) + 1 ≠ 0; omega)
    (dA_wall (k + 1)) L0 (List.replicate (k + 1) hx ++ t)]
  simp [TM.move, List.replicate_succ, List.cons_append]

/-! ## 5. 回程：穿过擦痕区 -/

/-- **穿擦痕区**：跳项相 `2c` 从一排 `hx` 的最左一格起，`m + 1` 步越过整段
（右边还有 `m` 个 `hx`），落在后续第一位（`t` 空则落在空白格）。 -/
theorem crossGen (c : ℕ) (hc : 0 < c) : ∀ (m : ℕ) (L t : List ΓH),
    skipDynTM.run (m + 1) ⟨2 * c, L, hx, List.replicate m hx ++ t⟩
      = cfH (2 * c) (List.replicate (m + 1) hx ++ L) t
  | 0, L, t => by
    show skipDynTM.run 1 ⟨2 * c, L, hx, t⟩ = cfH (2 * c) (List.replicate 1 hx ++ L) t
    rw [stepGen skipDynTM (2 * c) (2 * c) hx hx Dir.right
      (by show 2 * c ≠ 0; omega) (by show 2 * c ≠ 0; omega) (dB_hx c hc) L t]
    cases t with
    | nil => simp [TM.move, cfH, skipDynTM_blank]
    | cons b t' => simp [TM.move, cfH]
  | k + 1, L, t => by
    show skipDynTM.run (k + 1 + 1)
      ⟨2 * c, L, hx, List.replicate (k + 1) hx ++ t⟩
      = cfH (2 * c) (List.replicate (k + 1 + 1) hx ++ L) t
    have hstep : skipDynTM.run 1 ⟨2 * c, L, hx, List.replicate (k + 1) hx ++ t⟩
        = ⟨2 * c, hx :: L, hx, List.replicate k hx ++ t⟩ := by
      rw [stepGen skipDynTM (2 * c) (2 * c) hx hx Dir.right
        (by show 2 * c ≠ 0; omega) (by show 2 * c ≠ 0; omega)
        (dB_hx c hc) L (List.replicate (k + 1) hx ++ t)]
      simp [TM.move, List.replicate_succ]
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add (M := skipDynTM), hstep,
      crossGen c hc k (hx :: L) t, rep_cons_append (k + 1) hx L,
      show 1 + (k + 1) = k + 1 + 1 from by omega]

/-! ## 6. 跳项相主循环（`SkipTM.run_gen` 同一套归纳） -/

/-- **跳项循环**（对 `pre` 归纳）：状态 `2|pre|`、左带 `L`、右带 `segs pre ++ rest`，
`skipSteps pre` 步后停在停机态 `0`，左带 = 原左带 + 原样保留的前缀段（倒序）。 -/
theorem run_gen (n : ℕ) :
    ∀ (pre : List ℕ) (L rest : List ΓH),
      skipDynTM.run (skipSteps pre)
        (cfH (2 * pre.length) L (segs pre ++ rest))
      = cfH 0 ((segs pre).reverse ++ L) rest
  | [], L, rest => rfl
  | v :: vs, L, rest => by
    have hpos : 0 < vs.length + 1 := by omega
    have h1 : skipDynTM.run (v + 1)
        (cfH (2 * (v :: vs).length) L (segs (v :: vs) ++ rest))
        = cfH (2 * vs.length) (hz :: (List.replicate v ho ++ L)) (segs vs ++ rest) := by
      rw [segs_cons, List.append_assoc, List.cons_append]
      exact PvsNP.HeadTM4.scanGenAll skipDynTM (2 * (vs.length + 1)) (2 * vs.length)
        ho hz (by show 2 * (vs.length + 1) ≠ 0; omega)
        (by show 2 * (vs.length + 1) ≠ 0; omega) rfl
        (dB_o (vs.length + 1) hpos) (dB_z (vs.length + 1) hpos)
        v L (segs vs ++ rest)
    have h2 : skipDynTM.run (skipSteps vs)
        (cfH (2 * vs.length) (hz :: (List.replicate v ho ++ L)) (segs vs ++ rest))
        = cfH 0 ((segs vs).reverse ++ (hz :: (List.replicate v ho ++ L))) rest :=
      run_gen n vs (hz :: (List.replicate v ho ++ L)) rest
    rw [skipSteps_cons, TM.run_add (M := skipDynTM), h1, h2, segs_rev_cons]

/-! ## 7. 主定理 -/

/-- **主循环（主定理）**：带子 `hw^(q-1) ++ hctr :: L0`（读头在 `hw`，计数器共 `q` 个）
+ 项流 `segs tbl ++ rest`，`2q + 1 + skipSteps (tbl.take q)` 步后停在**停机态 `0`**：

* 计数器块整块 `hw → hx`（`hx^q` 全部落在左带）；
* 读头停在 `tbl` 第 `q` 项首格（`tbl` 跳完时停在 `rest` 首格 / 空白格）；
* 跳过的前 `q` 项原样保留在左带（倒序）。

要求 `1 ≤ q ≤ |tbl|`（`q = 0` 时「读头在 `hw`」这个入口形态本身不存在）。 -/
theorem skipDynTM_run (q : ℕ) (hq : 1 ≤ q) (tbl : List ℕ) (hqn : q ≤ tbl.length)
    (L0 : List ΓH) (rest : List ΓH) :
    skipDynTM.run (2 * q + 1 + skipSteps (tbl.take q))
      ⟨1, List.replicate (q - 1) hw ++ (hctr :: L0), hw, segs tbl ++ rest⟩
      = cfH 0 ((segs (tbl.take q)).reverse ++ (List.replicate q hx ++ (hctr :: L0)))
          (segs (tbl.drop q) ++ rest) := by
  have hlen : (tbl.take q).length = q := by rw [List.length_take]; omega
  rw [show 2 * q + 1 + skipSteps (tbl.take q)
      = q + (1 + (q + skipSteps (tbl.take q))) from by omega]
  rw [TM.run_add (M := skipDynTM) q (1 + (q + skipSteps (tbl.take q)))]
  rw [countRun q hq L0 (segs tbl ++ rest)]
  rw [TM.run_add (M := skipDynTM) 1 (q + skipSteps (tbl.take q))]
  rw [turnRun q hq L0 (segs tbl ++ rest)]
  rw [show q + skipSteps (tbl.take q) = (q - 1 + 1) + skipSteps (tbl.take q) from by omega]
  rw [TM.run_add (M := skipDynTM) (q - 1 + 1) (skipSteps (tbl.take q))]
  rw [crossGen q hq (q - 1) (hctr :: L0) (segs tbl ++ rest)]
  rw [show List.replicate (q - 1 + 1) hx ++ (hctr :: L0) = List.replicate q hx ++ (hctr :: L0)
      from by rw [show q - 1 + 1 = q from by omega]]
  rw [show segs tbl ++ rest = segs (tbl.take q) ++ (segs (tbl.drop q) ++ rest) from by
    rw [← List.append_assoc, segs_take_drop]]
  rw [show 2 * q = 2 * (tbl.take q).length from by rw [hlen]]
  rw [run_gen q (tbl.take q) (List.replicate q hx ++ (hctr :: L0)) (segs (tbl.drop q) ++ rest)]

/-- 主定理的停机版本：终态就是接受态（`accept = 0`）。 -/
theorem skipDynTM_halt (q : ℕ) (hq : 1 ≤ q) (tbl : List ℕ) (hqn : q ≤ tbl.length)
    (L0 : List ΓH) (rest : List ΓH) :
    (skipDynTM.run (2 * q + 1 + skipSteps (tbl.take q))
      ⟨1, List.replicate (q - 1) hw ++ (hctr :: L0), hw, segs tbl ++ rest⟩).state = 0 := by
  rw [skipDynTM_run q hq tbl hqn L0 rest]
  cases h : segs (tbl.drop q) ++ rest with
  | nil => rfl
  | cons a r => rfl

/-! ## 8. 带子不变：表项一个符号都没动 -/

/-- **带子（左→右）**：跑完后整条带子 = 原左带 + 左墙 + `hx^q` + **原封不动的项流**。
计数器块 `hw^q` 整块变 `hx`，`segs tbl` 一字不差。 -/
theorem skipDynTM_tape (q : ℕ) (hq : 1 ≤ q) (tbl : List ℕ) (hqn : q ≤ tbl.length)
    (L0 : List ΓH) (a : ΓH) (r : List ΓH) :
    tapeBits (skipDynTM.run (2 * q + 1 + skipSteps (tbl.take q))
      ⟨1, List.replicate (q - 1) hw ++ (hctr :: L0), hw, segs tbl ++ a :: r⟩)
      = L0.reverse ++ hctr :: (List.replicate q hx ++ (segs tbl ++ a :: r)) := by
  rw [skipDynTM_run q hq tbl hqn L0 (a :: r), tapeBits_cfH_append]
  have h1 : (List.replicate q hx ++ (hctr :: L0)).reverse
      = L0.reverse ++ hctr :: List.replicate q hx := by
    rw [List.reverse_append, List.reverse_cons, PvsNP.HeadTM3.rev_rep]
    simp
  rw [List.reverse_append, h1, List.reverse_reverse]
  simp only [List.append_assoc]
  rw [← List.append_assoc (segs (tbl.take q)) (segs (tbl.drop q)) (a :: r), segs_take_drop]
  simp [List.append_assoc]

/-! ## 9. 步数闭式 -/

/-- 总步数：`2q + 1 + skipSteps (tbl.take q) = 3q + 1 + (tbl.take q).sum`。 -/
theorem skipDynSteps (q : ℕ) (tbl : List ℕ) (hqn : q ≤ tbl.length) :
    2 * q + 1 + skipSteps (tbl.take q) = 3 * q + 1 + (tbl.take q).sum := by
  have h : skipSteps (tbl.take q) = (tbl.take q).sum + q := by
    simp [skipSteps, List.length_take, Nat.min_eq_left hqn]
  rw [h]
  omega

/-! ## 10. 两条 `decide` 实例：小规模真跑 -/

/-- `q = 1`、表 `[2]`：`6` 步跑完，计数器 `[hw] → [hx]`，读头停在空白格。 -/
theorem demo1 :
    skipDynTM.run 6 ⟨1, [hctr], hw, segs [2]⟩
      = cfH 0 ((segs [2]).reverse ++ ([hx] ++ [hctr])) [] := by
  decide

/-- `q = 2`、表 `[1, 2]`：`10` 步跑完，`hw^2 → hx^2`，两项都跳过，停在空白格。 -/
theorem demo2 :
    skipDynTM.run 10 ⟨1, [hw, hctr], hw, segs [1, 2]⟩
      = cfH 0 ((segs [1, 2]).reverse ++ ([hx, hx] ++ [hctr])) [] := by
  decide

/-- `decide` 实例与主定理对得上（`q = 1`、`tbl = [2]`）。 -/
theorem demo1_via_main :
    skipDynTM.run (2 * 1 + 1 + skipSteps ([2].take 1)) ⟨1, [hctr], hw, segs [2] ++ []⟩
      = cfH 0 ((segs ([2].take 1)).reverse ++ ([hx] ++ [hctr])) [] :=
  skipDynTM_run 1 (by omega) [2] (by simp) [] []

end SkipDyn
end PvsNP

#print axioms PvsNP.SkipDyn.dA_hw
#print axioms PvsNP.SkipDyn.dA_wall
#print axioms PvsNP.SkipDyn.dB_o
#print axioms PvsNP.SkipDyn.dB_hx
#print axioms PvsNP.SkipDyn.dB_z
#print axioms PvsNP.SkipDyn.countGen
#print axioms PvsNP.SkipDyn.countRun
#print axioms PvsNP.SkipDyn.turnRun
#print axioms PvsNP.SkipDyn.crossGen
#print axioms PvsNP.SkipDyn.run_gen
#print axioms PvsNP.SkipDyn.skipDynTM_run
#print axioms PvsNP.SkipDyn.skipDynTM_halt
#print axioms PvsNP.SkipDyn.skipDynTM_tape
#print axioms PvsNP.SkipDyn.skipDynSteps
#print axioms PvsNP.SkipDyn.demo1
#print axioms PvsNP.SkipDyn.demo2
