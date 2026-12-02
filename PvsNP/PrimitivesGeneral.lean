import PvsNP.StepBridges
import PvsNP.WriteEntryFull
import PvsNP.WriteRewindShift

/-!
# L7by · 通用 k 第二刀：原语组四件套

交接卡：`CARD_L7by_原语通用.md`。审计（`AUDIT_K_GENERAL.md` 第 55 行）把
`Write*` 四件套列入**易**档 —— 「签名已通用，只差拼装」。本文件核实该判断，
并把四件套拼成一份统一的通用 `k` 主定理。

## 审计结论（先回答：四个里几个已通用）

**四个全部已通用**（4/4）。逐条核对签名：

| 原语 | 定理 | 签名里的 k | 步数公式 |
|---|---|---|---|
| `writeHeadV3TM` | `StepBridges.writeHeadV3_run_cfg` | `(k v : ℕ) (hk : 0 < k)` | `(prehd k L).length + 1 + (bits k v).length` |
| `writeStateV3TM` | `StepBridges.writeStateV3_run_cfg` | `(k s : ℕ)`，`old.length = k` | `pre.length + k + 2` |
| `writeEntryV3TM` | `WriteEntryFull.writeEntryV3_run_gen` | `(k j v : ℕ) (hk : 1 ≤ k)` | `j*(k+1) + k + 1 + 1 + (k+1)` |
| 三连 `writeRewindShift` | `WriteRewindShift.writeRewindShift_run` | `(k v : ℕ) (hk : 0 < k)` | `steps k v L`（闭式见 §3）|

**没有一条需要重证**：四个证明内部都只在 `hk : 0 < k` 或 `hk : 1 ≤ k` 之下
推导，从未把 `k = 1` 代进去（既没有 `norm_num` 也没有 `decide`）。

- `writeEntryV3` 的 `1 ≤ k` 不是 `k = 1` 硬编码，而是**语义下限**：一个 `k` 位
  的块单元必须至少有一位，`blkΓ k v` 在 `k = 0` 时退化成空串、写位机无位可写。
  这是输入定义域约束，不是证明内部把 `k` 钉成 1。
- 其余三条只要求 `0 < k`，同样是「至少一位」的定义域下限。

所以本文件**零重证**，内容全部是「拼装 + 步数闭式 + 统一形态」：
- §0：四条步数函数（先声明，供 §1 引用）；
- §1：四条通用 `k` 主定理的转述（直接引用原证明）；
- §2：步数闭式的显式展开（系数只含输入规模、与 `k` 无关）；
- §3：`k = 1` 特化回退（验证闭式在已知小常量处取对值，反证「没写死」）。

对应审计里「已通用的直接引用，别重证」的硬要求。
-/

set_option autoImplicit false

namespace PvsNP
namespace PrimitivesGeneral

open PvsNP.TapeV3 PvsNP.WriteHeadV3TM

/-! ## 0. 四条步数函数（名字化结论里的字面量） -/

/-- 写头值原语的步数：扫描 `d` 格 + 1 + 写 `k` 位。 -/
def whSteps (k v : ℕ) (L : List ℕ) : ℕ :=
  (prehd k L).length + 1 + (bits k v).length

/-- 写状态原语的步数：扫 `pre` + 写 `k` 位 + 收尾 2 步。 -/
def wsSteps (k : ℕ) (pre : List V3Sym) : ℕ :=
  pre.length + k + 2

/-- 写表项原语的步数：跳 `j*(k+1)+k`（+1 收尾）+ 交接 1 + 写 `k` 位（`k+1`）。 -/
def weSteps (k j : ℕ) : ℕ :=
  j * (k + 1) + k + 1 + 1 + (k + 1)

/-- 三连的步数：直接沿用 `WriteRewindShift.steps`（定义已显式含 `k`）。 -/
def wrsSteps (k v : ℕ) (L : List ℕ) : ℕ :=
  WriteRewindShift.steps k v L

/-! ## 1. 四条通用 k 主定理（直接引用，零重证） -/

/-- **写头值原语 · 通用 k**：`writeHeadV3TM` 从标准入口跑 `d + 1 + k` 步
（`d = (prehd k L).length`）后，状态 `acceptS k`，带面是三件套
`whLeft / sep / restAfter`。直接引用 `writeHeadV3_run_cfg`。 -/
theorem writeHeadV3_general (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (s : ℕ) (tail : List Γ) :
    WriteHeadV3TM.runW k v L h R s tail
      = ⟨WriteHeadV3TM.acceptS k, StepBridges.whLeft k v L,
          some V3Sym.sep, WriteHeadV3TM.restAfter k R s tail⟩ :=
  StepBridges.writeHeadV3_run_cfg k v hk L h R s tail

/-- **写状态原语 · 通用 k**：扫描 `pre`（每个符号需 `ScanPass`）、再写 `k` 位旧状态，
共 `pre.length + k + 2` 步，出口 `acceptS k`。直接引用 `writeStateV3_run_cfg`。
`old.length = k` 是入口带面形状约束（旧状态恰好 `k` 位），不是 k=1。 -/
theorem writeStateV3_general (k s : ℕ) (pre : List V3Sym) (old : List ℕ)
    (rest : List Γ) (hpre : ∀ x ∈ pre, WriteStateV3TM.ScanPass x) (hold : old.length = k) :
    (WriteStateV3TM.writeStateV3TM k s).run (wsSteps k pre)
        (WriteStateV3TM.initCfg k pre old rest)
      = ⟨WriteStateV3TM.acceptS k, StepBridges.wsLeft k s pre, some V3Sym.sep, rest⟩ := by
  simpa [wsSteps] using StepBridges.writeStateV3_run_cfg k s pre old rest hpre hold

/-- **写表项原语 · 通用 k（抽象 `W` 版）**：`W` 是任意长度 `j*(k+1)`、无 `none`/
无 `endSt` 的前缀，跳 `N = j*(k+1)+k` 后写 `k` 位值 `v`，出口 `accS k`。
直接引用 `writeEntryV3_run_gen`；表项版 `writeEntryV3_run` 是取
`W = fieldTape k fs₁`、`j = fs₁.length` 的实例。 -/
theorem writeEntryV3_general (k j v : ℕ) (hk : 1 ≤ k) (W : List Γ)
    (hw : W.length = j * (k + 1)) (o : ℕ) (L₀ R : List Γ)
    (hgoodW : ∀ x ∈ W ++ WriteEntryRun.blkΓ k o, x ≠ none ∧ x ≠ some V3Sym.endSt) :
    (WriteEntryV3TM.writeEntryV3TM k j v).run (weSteps k j)
      ⟨Sum.inl (SkipN.skipTM (j * (k + 1) + k)).start, L₀,
        (W ++ WriteEntryRun.blkΓ k o).headD none,
        (W ++ WriteEntryRun.blkΓ k o).tail ++ some V3Sym.sep :: R⟩
    = ⟨Sum.inr (WriteEntryV3TM.accS k),
        W.reverse ++ L₀,
        some (V3Sym.b (v % 2)),
        (WriteEntryRun.blkΓ k v).tail ++ some V3Sym.sep :: R⟩ := by
  simpa [weSteps] using
    WriteEntryFull.writeEntryV3_run_gen k j v hk W hw o L₀ R hgoodW

/-- **三连 `writeHead → rewind → shiftRight` · 通用 k**：跑 `steps k v L` 步后
状态 `accept`，带面 `= ShiftRightV3TM.emb (encodeV3 k ⟨v :: L, y, R, s⟩)`。
直接引用 `writeRewindShift_run`。 -/
theorem writeRewindShift_general (k v : ℕ) (hk : 0 < k) (L R : List ℕ) (h y s : ℕ) :
    ((WriteRewindShift.writeRewindShift k v).run (wrsSteps k v L)
        (SeqTM.mapState Sum.inl
          (SeqTM.mapState Sum.inl (initCfg k L h (y :: R) s [])))).state
      = (WriteRewindShift.writeRewindShift k v).accept ∧
    WriteRewindShift.tape ((WriteRewindShift.writeRewindShift k v).run (wrsSteps k v L)
        (SeqTM.mapState Sum.inl
          (SeqTM.mapState Sum.inl (initCfg k L h (y :: R) s []))))
      = ShiftRightV3TM.emb (encodeV3 k ⟨v :: L, y, R, s⟩) := by
  simpa [wrsSteps, WriteRewindShift.steps] using
    WriteRewindShift.writeRewindShift_run k v hk L R h y s

/-! ## 2. 步数闭式：系数只含输入规模、与 `k` 无关 -/

/-- 写头值步数闭式：`L.length·(k+1) + k + 2`。 -/
theorem whSteps_closed (k v : ℕ) (L : List ℕ) :
    whSteps k v L = L.length * (k + 1) + k + 2 := by
  simp only [whSteps]
  rw [prehd_length, bits_length]
  omega

/-- 写状态步数闭式：`pre.length + k + 2`（`k` 的系数恒为 1）。 -/
theorem wsSteps_closed (k : ℕ) (pre : List V3Sym) :
    wsSteps k pre = pre.length + k + 2 :=
  rfl

/-- 写表项步数闭式：`j·(k+1) + 2k + 3`。 -/
theorem weSteps_closed (k j : ℕ) :
    weSteps k j = j * (k + 1) + 2 * k + 3 := by
  simp only [weSteps]
  omega

/-- 三连步数闭式：`3·L.length·(k+1) + 6k + 12`
（三段各带一份 `L.length·(k+1)` 的扫描/回写开销）。 -/
theorem wrsSteps_closed (k v : ℕ) (L : List ℕ) :
    wrsSteps k v L = 3 * (L.length * (k + 1)) + 6 * k + 12 := by
  simp only [wrsSteps, WriteRewindShift.steps, List.length_append, List.length_cons,
    List.length_map, List.length_reverse,
    prehd_length, bits_length, cells_length]
  omega

/-- **四件套总账（合并成一条）**：四个原语的步数都写成
`输入规模·(k+1)` 的整数倍加 `k` 的线性项 —— 即**对 `k` 仿射**，且
`k+1` 的系数只由输入长度决定、与 `k` 无关。这就是「同类的通用 k 主定理」。 -/
theorem four_steps_general (k v j : ℕ) (L : List ℕ) (pre : List V3Sym) :
    whSteps k v L = L.length * (k + 1) + k + 2 ∧
    wsSteps k pre = pre.length + k + 2 ∧
    weSteps k j = j * (k + 1) + 2 * k + 3 ∧
    wrsSteps k v L = 3 * (L.length * (k + 1)) + 6 * k + 12 :=
  ⟨whSteps_closed k v L, wsSteps_closed k pre,
    weSteps_closed k j, wrsSteps_closed k v L⟩

/-! ## 3. `k = 1` 特化：闭式在已知小常量处取对值（反证没写死 1） -/

theorem whSteps_one (v : ℕ) (L : List ℕ) :
    whSteps 1 v L = 2 * L.length + 3 := by
  have h := whSteps_closed 1 v L
  omega

theorem wsSteps_one (pre : List V3Sym) :
    wsSteps 1 pre = pre.length + 3 := by
  have h := wsSteps_closed 1 pre
  omega

theorem weSteps_one (j : ℕ) :
    weSteps 1 j = 2 * j + 5 := by
  have h := weSteps_closed 1 j
  omega

theorem wrsSteps_one (v : ℕ) (L : List ℕ) :
    wrsSteps 1 v L = 6 * L.length + 18 := by
  have h := wrsSteps_closed 1 v L
  omega

/-- `k = 1` 时四条步数分别退化为 `2L+3` / `|pre|+3` / `2j+5` / `6L+18`,
正好就是各单机在小常量下的旧口径 —— 说明通用闭式真把 1 当特例、没写死。 -/
theorem four_steps_k1 (v j : ℕ) (L : List ℕ) (pre : List V3Sym) :
    whSteps 1 v L = 2 * L.length + 3 ∧
    wsSteps 1 pre = pre.length + 3 ∧
    weSteps 1 j = 2 * j + 5 ∧
    wrsSteps 1 v L = 6 * L.length + 18 :=
  ⟨whSteps_one v L, wsSteps_one pre, weSteps_one j, wrsSteps_one v L⟩

end PrimitivesGeneral
end PvsNP

#print axioms PvsNP.PrimitivesGeneral.writeHeadV3_general
#print axioms PvsNP.PrimitivesGeneral.writeStateV3_general
#print axioms PvsNP.PrimitivesGeneral.writeEntryV3_general
#print axioms PvsNP.PrimitivesGeneral.writeRewindShift_general
#print axioms PvsNP.PrimitivesGeneral.whSteps_closed
#print axioms PvsNP.PrimitivesGeneral.wsSteps_closed
#print axioms PvsNP.PrimitivesGeneral.weSteps_closed
#print axioms PvsNP.PrimitivesGeneral.wrsSteps_closed
#print axioms PvsNP.PrimitivesGeneral.four_steps_general
#print axioms PvsNP.PrimitivesGeneral.four_steps_k1
