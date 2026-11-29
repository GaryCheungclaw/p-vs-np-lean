import PvsNP.StepChainFinal
import PvsNP.FetchPhaseNoHalt

/-!
# P33 C10：读表出口带形 → 删格入口（`FetchToCtr`）

起点 `240b850`（C9 已交 `StepChainFinal`：四相位整链 `stepRTM_full_run` 全绿，留三条显式前提）。
本文件只**新增**，不改任何已存在的 `.lean`。

## 这一轮做的是 C9 前提清单的第 1 条

C9 的 `stepRTM_full_run` 把「读表出口正好落在 `out3 q' g' dcode (ctrSeg q K)` 上」当成
**显式前提** `hf`（它的 §5 第 2 条自己标了「本文件没做」）。本轮要把它接上。

## 结论（先说）：**不是搬运，是编码差；差得可证伪**

真实读表出口（`UniformStepFetch.fetch3H_reads`，本文件 §1 逐字重述为 `fetchToCtr_run`）：

```
左带 = out3 q' g' dcode (fetchExitRest pre s L0)
fetchExitRest pre s L0 = (segsH pre).reverse ++ (hx^s ++ hctr :: L0),   s = |cntRev q m g| + 1
```

C9 要的是 `out3 q' g' dcode (ctrSeg q K)`，而

```
ctrSeg q K = hz :: (o^(q+1) ++ x^K)
```

两边的「剩余区」符号表不同：

| | 真实出口 `fetchExitRest` | C9 要的 `ctrSeg q K` |
|---|---|---|
| 主符号 | `hw` 块 / `hz` / `hx` / `hctr` | `ho` 块（`o^(q+1)`） |
| `ho` 出现？ | **不出现**（`ho ∉ fetchExitRest`，前提 `ho ∉ L0`） | **必出现**（`q+1 ≥ 1`） |
| `hctr` 位置 | 区**中间**（`hx^s` 之后、`L0` 之前） | 区里**没有**（C9 由删格机在末尾补） |
| 内容含义 | 被跳过的整段表项（`q*m+g` 个 `hw` 格，倒序） | 旧状态块 `q+1` 格 + `K` 个续行标记 |

所以 `fetchExitRest pre s L0 = ctrSeg q K` 是**假命题**（`ho ∉ L0` 时，
`fetchExitRest_ne_ctrSeg`）；`L0 = []` 时无条件假（`fetchExitRest_ne_ctrSeg_nil`）。
进一步：同一次真实运行的出口配置**不等于** C9 要的那个配置（`fetch3H_exit_ne_ctrSeg`）——
即 C9 的 `hf` 在真管线上**不可能成立**，它不是「接线」，而是「少一台把 `hw` 编码的
消耗区改写成 `o` 编码的计数区（并把 `hctr` 挪到末尾）的机器」；那台机器不是搬运
（要改符号、要按 `q·m+g` 的数**算**出 `q+1`、要让 `hctr` 跨区移动），仓库里没有。

**所以本轮交付的是「证明这条前提接不上 + 把整链改成不需要它」**：
`stepRTM_full_run'` 里读表段是**已证定理**（不再是前提），只留
① `hk`/`hpre`（读表机本身的前提，`fetch3H_reads` 本来就要）、
② 一台**明确标注的运输/改写机**的 run 前提 `htr`（它就是把 `fetchExitRest` 带搬到
`dropEntry` 带的那台缺失机器的**规格**）。相较 C9 的 `hf`+`hR₀`：**显式前提少两条**
（`hf` 变定理，`hR₀` 内联），且 `hf` 那种「无法被真读表满足的黑盒」被消掉了。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace FetchToCtr

open PvsNP.HeadTM3
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.UniformStepWire
open PvsNP.UniformStepDL
open PvsNP.UniformStepFetch
open PvsNP.UniformStepAlign
open PvsNP.UniformStepFinal
open PvsNP.SegOut3
open PvsNP.DropSegOut3
open PvsNP.Read3TM (out3 read3TM)
open PvsNP.SkipMul (skipMulTM cntSteps cntRev segsH segsH_cons)
open PvsNP.SkipTM (skipSteps)
open PvsNP.SkipDyn (hctr)
open PvsNP.StepChainFinal

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## 0. 真实出口的「剩余区」：`segsH` / `L0` 那套形 -/

/-- **读表出口剩余区**（C9 `ctrSeg` 的**真**对应物）：跳过的表项倒序 ++ `hx^s` ++ `hctr` ++ `L0`。 -/
def fetchExitRest (pre : List ℕ) (s : ℕ) (L0 : List ΓH) : List ΓH :=
  (segsH pre).reverse ++ (List.replicate s hx ++ hctr :: L0)

theorem fetchExitRest_eq (pre : List ℕ) (s : ℕ) (L0 : List ΓH) :
    fetchExitRest pre s L0 = (segsH pre).reverse ++ (List.replicate s hx ++ hctr :: L0) := rfl

/-- 读表段步数（ℕ 口径两段相加：跳表 + 读三块）。 -/
abbrev fetchToCtrSteps (q m g : ℕ) (pre : List ℕ) (q' g' dcode : ℕ) : ℕ :=
  cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))) + ((q' + 1) + (g' + 1) + (dcode + 1))

theorem fetchToCtrSteps_eq (q m g : ℕ) (pre : List ℕ) (q' g' dcode : ℕ) :
    fetchToCtrSteps q m g pre q' g' dcode
      = cntSteps q m g + skipSteps (pre.take (3 * (q * m + g)))
        + ((q' + 1) + (g' + 1) + (dcode + 1)) := rfl

/-! ## 1. 主接线定理 `fetchToCtr_run`（真实出口，逐字） -/

/-- **`fetchToCtr_run`**：`fetch3H` 从标准入口
`⟨1, cntRev q m g ++ hctr :: L0, hz, segsH (pre ++ [q',g',dcode]) ++ rest⟩` 跑
`cntSteps + skipSteps + ((q'+1)+(g'+1)+(dcode+1))` 步，出口

* 状态 `3`（读表停机态）；
* 左带 `out3 q' g' dcode (fetchExitRest pre (|cntRev|+1) L0)`——**逐字**；
* 读头 = `rest` 首格，右带 = `rest` 尾巴。

这是 `fetch3H_reads` 的「剩余区」改写（`fetchExitRest` 命名），不带任何前提。 -/
theorem fetchToCtr_run (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 : List ΓH) (rest : List ΓH)
    (q' g' dcode : ℕ) :
    read3TM.run ((q' + 1) + (g' + 1) + (dcode + 1))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ (hctr :: L0), hz,
          segsH (pre ++ [q', g', dcode]) ++ rest⟩)
      = cfH 3 (out3 q' g' dcode
          (fetchExitRest pre ((cntRev q m g).length + 1) L0)) rest := by
  have htake : pre.take (3 * (q * m + g)) = pre := by rw [hpre, List.take_length]
  rw [fetch3H_reads q m g hk pre hpre L0 rest q' g' dcode, htake]
  rfl

/-- **整条带子（左→右）口径**：同一出口写成 `tapeBits`——跳过的表项原封不动，
读出的三元组是 `entry q' g' dcode`。（`fetch3H_reads_tape` 的重述，供带子层面的调用方用。） -/
theorem fetchToCtr_tape (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 : List ΓH) (q' g' dcode : ℕ)
    (x : ΓH) (r : List ΓH) :
    tapeBits (read3TM.run ((q' + 1) + (g' + 1) + (dcode + 1))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ (hctr :: L0), hz,
          segsH (pre ++ [q', g', dcode]) ++ x :: r⟩))
      = L0.reverse ++ hctr :: (List.replicate ((cntRev q m g).length + 1) hx ++
          (segsH pre ++ (PvsNP.Read3TM.entry q' g' dcode ++ x :: r))) := by
  have htake : pre.take (3 * (q * m + g)) = pre := by rw [hpre, List.take_length]
  rw [fetch3H_reads_tape q m g hk pre hpre L0 q' g' dcode x r, htake]

/-- **读表段全程不停机**（C5 `FetchPhaseNoHalt.fetchPhase_noHalt` 的重述）：
`fetch3HTM`（`skipMul ▸ read3`，`seq` 口径）从标准入口起，
`cntSteps + skipSteps + 1 + ((q'+1)+(g'+1)+(dcode+1))` 步内状态恒 `≠ fetchHalt`。

（注意口径：`fetchToCtr_run` 是 ℕ 型两段式 `run`，本条的 `+1` 是 `seq` 的交接步；
`fetchHalt = fetch3HTM.accept = fetch3HTM.reject`。） -/
theorem fetchToCtr_noHalt (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest : List ΓH) (q' g' dcode : ℕ) :
    ∀ t < fetchToCtrSteps q m g pre q' g' dcode + 1,
      (PvsNP.Fetch3H.fetch3HTM.run t
        ⟨Sum.inl (1 : ℕ), cntRev q m g ++ (hctr :: L0), hz,
          segsH (pre ++ [q', g', dcode]) ++ rest⟩).state ≠ fetchHalt := by
  intro t ht
  have hN : t < cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))) + 1
      + ((q' + 1) + (g' + 1) + (dcode + 1)) := by
    rw [fetchToCtrSteps_eq] at ht
    omega
  exact PvsNP.FetchPhaseNoHalt.fetchPhase_noHalt q m g hk pre hpre L0 rest q' g' dcode t hN

/-! ## 2. 语义差：`fetchExitRest` 永远不等于 `ctrSeg`

`ctrSeg q K = hz :: o^(q+1) ++ x^K` 里**必有一个 `ho`**（`q+1 ≥ 1`），
而 `fetchExitRest pre s L0` 里**一个 `ho` 都没有**（只要远端 `L0` 没有 `ho`；
`L0 = []` 时无条件）。所以两者是不同符号表的对象，不是「同一段带子换个写法」。 -/

theorem ho_ne_hz : (ho : ΓH) ≠ hz := by decide

theorem ho_ne_hw : (ho : ΓH) ≠ hw := by decide

theorem ho_ne_hx : (ho : ΓH) ≠ hx := by decide

theorem ho_ne_hctr : (ho : ΓH) ≠ hctr := by decide

/-- `segsH` 只含 `hw`/`hz`：`ho` 永不在里面。 -/
theorem ho_notMem_segsH (t : List ℕ) : (ho : ΓH) ∉ segsH t := by
  induction t with
  | nil => simp [segsH]
  | cons v vs ih =>
    rw [segsH_cons]
    intro h
    rcases List.mem_append.mp h with h | h
    · rw [List.mem_replicate] at h
      exact absurd h.2 ho_ne_hw
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h ho_ne_hz
      · exact ih h

/-- **`ho` 不在真实出口剩余区里**（要求远端 `L0` 没有 `ho`；`L0 = []` 时自动）。 -/
theorem ho_notMem_fetchExitRest (pre : List ℕ) (s : ℕ) (L0 : List ΓH) (hL0 : (ho : ΓH) ∉ L0) :
    (ho : ΓH) ∉ fetchExitRest pre s L0 := by
  intro h
  rw [fetchExitRest_eq] at h
  rcases List.mem_append.mp h with h | h
  · rw [List.mem_reverse] at h
    exact ho_notMem_segsH pre h
  · rcases List.mem_append.mp h with h | h
    · rw [List.mem_replicate] at h
      exact absurd h.2 ho_ne_hx
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h ho_ne_hctr
      · exact hL0 h

/-- **`ho` 必在 `ctrSeg q K` 里**（`q+1 ≥ 1`）。 -/
theorem ho_mem_ctrSeg (q K : ℕ) : (ho : ΓH) ∈ ctrSeg q K := by
  show ho ∈ hz :: (List.replicate (q + 1) ho ++ List.replicate K hx)
  exact List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_replicate.mpr ⟨Nat.succ_ne_zero q, rfl⟩))

/-- **主 no-go**：远端没有 `ho` 时，真实出口剩余区**不等于** `ctrSeg q K`（任何 `q K s`）。 -/
theorem fetchExitRest_ne_ctrSeg (pre : List ℕ) (s q K : ℕ) (L0 : List ΓH)
    (hL0 : (ho : ΓH) ∉ L0) :
    fetchExitRest pre s L0 ≠ ctrSeg q K := by
  intro h
  have : (ho : ΓH) ∈ fetchExitRest pre s L0 := h ▸ ho_mem_ctrSeg q K
  exact ho_notMem_fetchExitRest pre s L0 hL0 this

/-- 无条件版（`L0 = []`：整条带子的最左端就是 `hctr`）。 -/
theorem fetchExitRest_ne_ctrSeg_nil (pre : List ℕ) (s q K : ℕ) :
    fetchExitRest pre s [] ≠ ctrSeg q K :=
  fetchExitRest_ne_ctrSeg pre s q K [] (by simp)

/-- **改写机要的只有「剩余区」，三个 `o` 块已经在位**：删格入口左带 = 近端 `z` 之后就是
`delBlk dcode g'` → `o^q'` → 计数区，与真实出口的前缀**逐字相同**（`out3_split`）。
所以缺失的机器只须把剩余区 `fetchExitRest pre s L0` 换成 `ctrSeg q K ++ hctr :: hz^p₀`——
不必移动那三个 `o` 块。 -/
theorem dropEntry_neck (q q' g' dcode K p₀ : ℕ) (x : ΓH) (r : List ΓH) :
    (dropEntry q q' g' dcode K p₀ x r).left
      = delBlk dcode g'
        ++ (List.replicate q' ho ++ (ctrSeg q K ++ hctr :: List.replicate p₀ hz)) := by
  simp [PvsNP.StepChainFinal.dropEntry_left, ctrSeg, List.append_assoc]

/-- `out3` 对最后一格参数单射（它是 `固定前缀 ++ T`）。 -/
theorem out3_inj (a b c : ℕ) {T₁ T₂ : List ΓH} (h : out3 a b c T₁ = out3 a b c T₂) :
    T₁ = T₂ := by
  have h' : (hz :: (List.replicate c ho ++ hz :: (List.replicate b ho
        ++ hz :: List.replicate a ho))) ++ T₁
      = (hz :: (List.replicate c ho ++ hz :: (List.replicate b ho
        ++ hz :: List.replicate a ho))) ++ T₂ := by
    simpa [out3, List.append_assoc] using h
  exact List.append_cancel_left h'

/-- **决定性一条**：真实读表运行（`fetchToCtr_run` 那次运行）的出口配置，
**不可能**等于 C9 的 `hf` 所要求的 `⟨fetchHalt, out3 q' g' dcode (ctrSeg q K), hs, x :: R₀⟩`

（`ho ∉ L0`；`L0 = []` 见下条）。这就是「C9 的 `hf` 不是接线缺口」的形式化。 -/
theorem fetch3H_exit_ne_ctrSeg (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 : List ΓH) (hL0 : (ho : ΓH) ∉ L0)
    (x : ΓH) (r : List ΓH) (q' g' dcode K : ℕ) (R₀ : List ΓH) :
    read3TM.run ((q' + 1) + (g' + 1) + (dcode + 1))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ (hctr :: L0), hz,
          segsH (pre ++ [q', g', dcode]) ++ x :: r⟩)
      ≠ (⟨3, out3 q' g' dcode (ctrSeg q K), hs, x :: R₀⟩ : Cfg ℕ ΓH) := by
  intro h
  rw [fetchToCtr_run q m g hk pre hpre L0 (x :: r) q' g' dcode] at h
  have hl : out3 q' g' dcode (fetchExitRest pre ((cntRev q m g).length + 1) L0)
      = out3 q' g' dcode (ctrSeg q K) := congrArg Cfg.left h
  exact fetchExitRest_ne_ctrSeg pre _ q K L0 hL0 (out3_inj q' g' dcode hl)

/-- 无条件版（`L0 = []`）。 -/
theorem fetch3H_exit_ne_ctrSeg_nil (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (x : ΓH) (r : List ΓH) (q' g' dcode K : ℕ)
    (R₀ : List ΓH) :
    read3TM.run ((q' + 1) + (g' + 1) + (dcode + 1))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ [hctr], hz,
          segsH (pre ++ [q', g', dcode]) ++ x :: r⟩)
      ≠ (⟨3, out3 q' g' dcode (ctrSeg q K), hs, x :: R₀⟩ : Cfg ℕ ΓH) :=
  fetch3H_exit_ne_ctrSeg q m g hk pre hpre [] (by simp) x r q' g' dcode K R₀

/-! ## 3. 加强版整链 `stepRTM_full_run'`：读表段是定理，缺的只有那一台改写机

C9 的前提清单（`hf`、`hR₀` + 一批不等式）。本节的版本：

* 读表段**不再假设**——直接用 `fetchToCtr_run`（定理），输入即真实入口；
* `hR₀` 内联（`Rb` 直接在语句里写出，不再是一个等式前提）；
* 剩下的唯一「带形缺口」= 一台把 `fetchExitRest` 出口带搬到 `dropEntry` 入口带的机器
  `Mtr`（`TransportHyp`）。它是**规格**，不是已证事实——§2 已证这种搬迁必须改符号表，
  所以它不可能是 C9 ① 那种零步接口，必须是一台新机器（本文件不造，见交接卡 §4）。

说明：`Mtr` 与 `dropTM` 状态类型不同，所以整链仍是「两段 run + 带形接口」（同 C9 口径）。 -/

/-- **缺失机器的规格**：`Mtr` 把「读表出口带」搬到「删格入口带」（含读头 `hk1`、
右带隔开的 `x`）。（这是 C9 ① 的接口在这里**接不上之后的替代品**：需要一台真机器。） -/
def TransportHyp {Q : Type} [DecidableEq Q] (Mtr : TM Q ΓH) (Ntr : ℕ) (q m g : ℕ) (pre : List ℕ)
    (L0 : List ΓH) (q' g' dcode K p₀ : ℕ) (x : ΓH) (Rb : List ΓH) : Prop :=
  Mtr.run Ntr
      ⟨Mtr.start, out3 q' g' dcode (fetchExitRest pre ((cntRev q m g).length + 1) L0),
        x, Rb⟩
    = ⟨Mtr.accept, (dropEntry q q' g' dcode K p₀ x Rb).left, hk1, x :: Rb⟩

/-- **整链总步数（加强版）**：读表段（真步数）+ 改写机 + 删格 + 搬运 + 状态段。 -/
abbrev chainSteps' (q m g : ℕ) (pre : List ℕ) (Ntr q' g' dcode K W v u : ℕ)
    (vsL vsR : List ℕ) : ℕ :=
  fetchToCtrSteps q m g pre q' g' dcode + Ntr
    + dropSteps q q' g' dcode K + segSteps q q' K + stepSteps W g' q q' v u vsL vsR

/-- **`stepRTM_full_run'`**：读表 → 改写 → 删格 → 搬运 → 状态段。

相比 C9 `stepRTM_full_run`：`hf`（读表整段黑盒）→ **已证定理** `fetchToCtr_run`；
`hR₀` → 内联。**显式前提少两条**，且不再残留「无法被真读表满足」的假设。 -/
theorem stepRTM_full_run'
    (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 : List ΓH)
    (q' g' dcode K p₀ W v u : ℕ) (vsL vsR : List ℕ) (x : ΓH) (rest : List ΓH)
    {Q : Type} [DecidableEq Q] (Mtr : TM Q ΓH) (Ntr : ℕ)
    (htr : TransportHyp Mtr Ntr q m g pre L0 q' g' dcode K p₀ x
      (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest))
    (hq' : 1 ≤ q') (hK : 1 ≤ K)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') :
    -- ① 读表（真跑，定理）
    (read3TM.run ((q' + 1) + (g' + 1) + (dcode + 1))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ (hctr :: L0), hz,
          segsH (pre ++ [q', g', dcode])
            ++ x :: (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest)⟩)
      = cfH 3 (out3 q' g' dcode (fetchExitRest pre ((cntRev q m g).length + 1) L0))
          (x :: (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest))) ∧
    -- ② 改写（缺失机器的规格，写成 run）
    (TransportHyp Mtr Ntr q m g pre L0 q' g' dcode K p₀ x
      (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest)) ∧
    -- ③ 删格（真跑，定理）
    (dropTM.run (dropSteps q q' g' dcode K)
      (dropEntry q q' g' dcode K p₀ x
        (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest))
      = ⟨(0, DPh.halt),
          srcSeg q q' K ++ List.replicate (p₀ + (delBlk dcode g').length) hz, x,
          rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩) ∧
    -- ④ 搬运（真跑，定理）
    (segOut3TM.run (segSteps q q' K)
      ⟨0, srcSeg q q' K ++ List.replicate (p₀ + (delBlk dcode g').length) hz, x,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      = ⟨6, entryL (K + 1 + (p₀ + (delBlk dcode g').length)) q q', hs,
          rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩) ∧
    -- ⑤ 状态段（真跑，定理）
    (stepRTM.run (stepSteps W g' q q' v u vsL vsR)
      ⟨Sum.inl PS.pre, entryL (K + 1 + (p₀ + (delBlk dcode g').length)) q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      = ⟨Sum.inr SSt.done, exitL (K + 1 + (p₀ + (delBlk dcode g').length)) q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩) ∧
    -- ⑥ 出口口径（`PadEq`，定理）
    PadEq (p₀ + (delBlk dcode g').length)
      (tapH (⟨Sum.inr SSt.done, exitL (K + 1) q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
        : Cfg (PS ⊕ SSt) ΓH))
      (tapH (⟨Sum.inr SSt.done, exitL (K + 1 + (p₀ + (delBlk dcode g').length)) q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
        : Cfg (PS ⊕ SSt) ΓH)) := by
  refine ⟨?_, htr, ?_, ?_, ?_, ?_⟩
  · exact fetchToCtr_run q m g hk pre hpre L0
      (x :: (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest))
      q' g' dcode
  · exact dropEntry_run q q' g' dcode K p₀ x
      (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest)
  · rw [segOut3_run_pad q q' K (p₀ + (delBlk dcode g').length) hq' hK x
      (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest),
      ← entryL_pad (K + 1) (p₀ + (delBlk dcode g').length) q q']
  · exact stepRTM_run_right (K + 1 + (p₀ + (delBlk dcode g').length)) q q' W g' v u vsL vsR rest
      (by omega) hW hWg hv hg1 hq'
  · exact ⟨rfl, rfl, exitL_pad (K + 1) q q' (p₀ + (delBlk dcode g').length)⟩

/-- **`chainSteps'` 闭式**（删格段用 `dropSteps_closed` 收成乘积）。 -/
theorem chainSteps'_closed (q m g : ℕ) (pre : List ℕ) (Ntr q' g' dcode K W v u : ℕ)
    (vsL vsR : List ℕ) :
    chainSteps' q m g pre Ntr q' g' dcode K W v u vsL vsR
      = (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g)))
            + ((q' + 1) + (g' + 1) + (dcode + 1)))
        + Ntr
        + (2 * ((dcode + g' + 2) * ((dcode + g' + 2)
            + (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
              ++ List.replicate K hx))).length))
          + 4 * (dcode + g' + 2) - (dcode + g' + 2) * (dcode + g' + 2) + 2)
        + (2 * K + 2 * q + 2 * q' + 10)
        + (stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q') := by
  dsimp only [chainSteps', fetchToCtrSteps, dropSteps, segSteps, stepSteps]
  rw [dropSteps_closed]

/-! ## 4. `decide` 小例 -/

/-- `decide`：真实出口剩余区在 `pre = [1], s = 2, L0 = []` 的字面值。 -/
theorem demo_fetchExitRest : fetchExitRest [1] 2 [] = [hz, hw, hx, hx, hctr] := by decide

/-- `decide`：`ctrSeg 0 0 = [hz, ho]`，里面有 `ho`，跟上面的剩余区不是一回事。 -/
theorem demo_ctrSeg : ctrSeg 0 0 = [hz, ho] := by decide

/-- `decide`：no-go 的实例（`pre = [1], s = 1, L0 = []` vs `ctrSeg 0 0`）。 -/
theorem demo_not_ctrSeg : fetchExitRest [1] 1 [] ≠ ctrSeg 0 0 := by decide

/-- `decide`：`ho` 在 `ctrSeg 0 0` 里、不在 `fetchExitRest [1] 1 []` 里（这就是 no-go 的机理）。 -/
theorem demo_ho_mem : (ho : ΓH) ∈ ctrSeg 0 0 ∧ (ho : ΓH) ∉ fetchExitRest [1] 1 [] := by
  decide

end FetchToCtr
end PvsNP

/-! ## 5. 审计 -/

#print axioms PvsNP.FetchToCtr.fetchToCtr_run
#print axioms PvsNP.FetchToCtr.fetchToCtr_tape
#print axioms PvsNP.FetchToCtr.fetchToCtr_noHalt
#print axioms PvsNP.FetchToCtr.ho_notMem_segsH
#print axioms PvsNP.FetchToCtr.ho_notMem_fetchExitRest
#print axioms PvsNP.FetchToCtr.ho_mem_ctrSeg
#print axioms PvsNP.FetchToCtr.fetchExitRest_ne_ctrSeg
#print axioms PvsNP.FetchToCtr.out3_inj
#print axioms PvsNP.FetchToCtr.fetch3H_exit_ne_ctrSeg
#print axioms PvsNP.FetchToCtr.stepRTM_full_run'
#print axioms PvsNP.FetchToCtr.chainSteps'_closed
#print axioms PvsNP.FetchToCtr.demo_not_ctrSeg
#print axioms PvsNP.FetchToCtr.demo_ho_mem
