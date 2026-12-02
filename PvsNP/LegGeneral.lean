/-
# L7cq · 一条 leg 的 `∀ k` 通用模板：`readH`

交接卡：`CARD_L7cq_leg通用模板.md`。只新增，不改已有文件。

把 `StepFinal.legH`（k=1、`m = 7`）推广成 `legH_general (k) (hk : 0 < k) (v s') (hv : v < 2^k)`，
相位仍走 `StepTMV2General.stepV2 k v s'` 的九相流水线。

## `m = 7` 的分类（关键）

`m = 7` 是**步数**，不是相位下标。拆开：

* `preList k [] v []` 的宽度 = `k + 3`（`start / hd / sep` 三桩 + `bits k v` 的 `k` 位）；
  k=1 时恰为 4。
* 读头收尾固定 `k + 2` 步（扫完剩余 k 位 + 撞 `sep` 后的两拍，见
  `readHeadV3_run_cfg` 的 `preList.length + R.length*(k+1) + k + 3`）。
* 故通用 `m = (k+3) + k + 2 = 2k + 5`，k=1 时退化为 7。**随 k 变：块宽类**。

真正与 k 无关的是**相位下标**：`Ph` 九个构造子、`Ph.next` 转移表、
`Leg` 里 `p := Ph.readH` 是流水线第 2 站——这些数字/位置一个都不随 k 变。

## 旧证明里藏着的 k=1（明说）

`legH` 的前提 `hv : v < 2` 就是 `v < 2^1`——这是把 `k = 1` 写进**前提**的实质内容；
入口 `initCfg 1 …`、带面 `R0 = encodeV3 1 …` 同理。证明内部没有别的 k=1 硬内容：
`readHeadV3_not_halted_before` / `readHeadV3_run_cfg` 本就带 `k` 参数，
所以通用化 = 换前提 + 换实例 + 重算一处步数。

## 其余各段照此推广要改什么（清单）

1. **rew2/rew3/rew4/rew5（四段回首页机）**：机器与 k 无关，直接套
   `RewindV3TM.rewindV3_run`；只缺一条「沿途恒 `go`、accept 前不撞停机」引理
   （`∀ i ≤ xs.length+1, state = .go`）。证成一次，五处共用，`m` 不随 k 变。
2. **readS**：与 `readH` 完全同构照抄。`m = (preVal k [] v []).length + 1 + (cell k s').length + 1`，
   用 `bits_length : (bits k n).length = k` 收成闭式；前提换成 `s' < 2^k`。
3. **writeH**：`m : 2` 是 k=1 的步数，换成 `writeHeadV3_run_cfg` 的步数公式（含 `k`），
   前提 `v < 2^k`。
4. **writeS**：`pre = preList 1 [] v []` → `preList k [] v []`，`old = bits 1 s'` → `bits k s'`，
   前提 `s' < 2^k`。
5. **stepV2_run2 的 48 步总账**：k=1 的 48 要变成 `Σ mᵢ(k)`；但 `(7,1,10,4,2,3,6)`
   里**没有相位下标**，全是步数——链结构（九站 `next`）和相位表原样不动。
-/

import PvsNP.StepTMV2General
import PvsNP.StepTMV2Run
import PvsNP.StepBridges
import PvsNP.ReadNotHalted

namespace PvsNP
namespace LegGeneral

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym encodeV3)
open PvsNP.StepTMV2 (Ph PhaseSys St Leg SameTape nextCfg)
open PvsNP.StepTMV2General (Qph Mph)

set_option autoImplicit false

/-- 通用 `d = 0` 入口：单表项编码带子的尾部（宽度随 `k`）。 -/
def R0 (k v s' : ℕ) : List (Option V3Sym) :=
  (encodeV3 k ⟨[], v, [], s'⟩).tail.map some

/-- `rew1` 的入口（相位类型按 `k`）。 -/
def entry (k : ℕ) (_v _s' : ℕ) (R : List (Option V3Sym)) :
    Cfg (Qph k Ph.rew1) (Option V3Sym) :=
  ⟨RewindV3TM.St.go, [], some V3Sym.start, R⟩

/-- 通用第二段入口（`nextCfg` 与 k 无关，只是型变）。 -/
def c2 (k v s' : ℕ) (R : List (Option V3Sym)) :
    Cfg (Qph k Ph.readH) (Option V3Sym) :=
  nextCfg (S := StepTMV2General.stepV2 k v s') (p := Ph.rew1) (entry k v s' R) 0

/-! ## 1. `rew1` 一步后的入口（k 无关的 rewind 一步） -/

theorem hstep0 (k v s' : ℕ) : RewindV3TM.rewindV3TM.run (0 + 1)
      (⟨RewindV3TM.St.go, [], some V3Sym.start, R0 k v s'⟩ :
        Cfg RewindV3TM.St (Option V3Sym))
      = ⟨RewindV3TM.St.done, [], some V3Sym.start, R0 k v s'⟩ :=
  RewindV3TM.step_go_start [] (R0 k v s')

theorem c2_left (k v s' : ℕ) : (c2 k v s' (R0 k v s')).left = [] := by
  show (RewindV3TM.rewindV3TM.run (0 + 1)
    ⟨RewindV3TM.St.go, [], some V3Sym.start, R0 k v s'⟩).left = []
  simp only [hstep0]

theorem c2_head (k v s' : ℕ) : (c2 k v s' (R0 k v s')).head = some V3Sym.start := by
  show (RewindV3TM.rewindV3TM.run (0 + 1)
    ⟨RewindV3TM.St.go, [], some V3Sym.start, R0 k v s'⟩).head = some V3Sym.start
  simp only [hstep0]

theorem c2_right (k v s' : ℕ) : (c2 k v s' (R0 k v s')).right = R0 k v s' := by
  show (RewindV3TM.rewindV3TM.run (0 + 1)
    ⟨RewindV3TM.St.go, [], some V3Sym.start, R0 k v s'⟩).right = R0 k v s'
  simp only [hstep0]

/-! ## 2. `initCfg` 三件套（全部 k 通用） -/

theorem init_left (k v s' : ℕ) :
    (ReadHeadV3TM.initCfg k [] v [] s' []).left = [] := by
  simp [ReadHeadV3TM.initCfg, ReadHeadV3TM.zc]

theorem init_head (k v s' : ℕ) :
    (ReadHeadV3TM.initCfg k [] v [] s' []).head = some V3Sym.start := by
  simp [ReadHeadV3TM.initCfg, ReadHeadV3TM.zc, encodeV3, ReadHeadV3TM.headOpt]

theorem init_right (k v s' : ℕ) :
    (ReadHeadV3TM.initCfg k [] v [] s' []).right = R0 k v s' := by
  simp [ReadHeadV3TM.initCfg, ReadHeadV3TM.zc, R0]

/-- `preList` 在单项表入口的宽度：三桩 + `k` 位 = `k + 3`。 -/
theorem preList_nil_length (k v : ℕ) :
    (ReadHeadV3TM.preList k [] v []).length = k + 3 := by
  simp [ReadHeadV3TM.preList, PvsNP.TapeV3.cells, PvsNP.TapeV3.bits_length]

/-! ## 3. `readH` 段：`∀ k`（模板本体；k=1 时 `m = 7`） -/

/-- 通用 `readH` 段：`m = 2k+5`，第 `2k+6` 步恰 accept。 -/
def legH_general (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.readH
      (ReadHeadV3TM.initCfg k [] v [] s' []) where
  m := 2 * k + 5
  hne := by
    have _hk := hk
    intro i hi
    have hlen : (ReadHeadV3TM.preList k [] v []).length = k + 3 :=
      preList_nil_length k v
    have hi' : i ≤ (ReadHeadV3TM.preList k [] v []).length
        + ([] : List ℕ).length * (k + 1) + k + 2 := by
      rw [hlen]
      simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
      omega
    have h := ReadNotHalted.readHeadV3_not_halted_before k [] v [] s' [] (by simp) i hi'
    change ((ReadHeadV3TM.readHeadV3TM k).run i
        (ReadHeadV3TM.initCfg k [] v [] s' [])).state ≠ (ReadHeadV3TM.readHeadV3TM k).accept ∧
      ((ReadHeadV3TM.readHeadV3TM k).run i
        (ReadHeadV3TM.initCfg k [] v [] s' [])).state ≠ (ReadHeadV3TM.readHeadV3TM k).reject
    exact ⟨fun hacc => h (Or.inl hacc), fun hrej => h (Or.inr hrej)⟩
  hacc := by
    have hlen : (ReadHeadV3TM.preList k [] v []).length = k + 3 :=
      preList_nil_length k v
    have h := StepBridges.readHeadV3_run_cfg k v [] [] s' [] hv (by simp)
    rw [show (ReadHeadV3TM.preList k [] v []).length + ([] : List ℕ).length * (k + 1)
          + k + 3 = (2 * k + 5) + 1 from by
        rw [hlen]
        simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
        omega] at h
    change ((ReadHeadV3TM.readHeadV3TM k).run (2 * k + 5 + 1)
        (ReadHeadV3TM.initCfg k [] v [] s' [])).state = (ReadHeadV3TM.readHeadV3TM k).accept
    exact congrArg Cfg.state h

/-- 段长就是 `2k+5`（k=1 给 7）。 -/
theorem legH_general_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    (legH_general k hk v s' hv).m = 2 * k + 5 := rfl

/-- **第二段无假设（通用 k）**：把 `legH_general` 搬到流水线入口 `c2`。 -/
def leg_readH_general (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.readH (c2 k v s' (R0 k v s')) :=
  Leg.transport (S := StepTMV2General.stepV2 k v s') (p := Ph.readH)
    (c := c2 k v s' (R0 k v s')) (c' := ReadHeadV3TM.initCfg k [] v [] s' []) rfl
    ⟨(c2_left k v s').trans (init_left k v s').symm,
     (c2_head k v s').trans (init_head k v s').symm,
     (c2_right k v s').trans (init_right k v s').symm⟩
    (legH_general k hk v s' hv)

/-! ## 4. 公理表 -/

#print axioms hstep0
#print axioms c2_left
#print axioms c2_head
#print axioms c2_right
#print axioms init_left
#print axioms init_head
#print axioms init_right
#print axioms preList_nil_length
#print axioms legH_general
#print axioms legH_general_m
#print axioms leg_readH_general

end LegGeneral
end PvsNP
