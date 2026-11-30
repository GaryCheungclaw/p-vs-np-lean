import PvsNP.InterpBMachineStep
import PvsNP.InterpBSeg2Assemble

/-!
# L197 · OTM 层接线：块级单步相 → 配置级 / oracle / 空间恰 `E`

**不改任何已存在的 `.lean`。**

L196（`InterpBMachineStep.lean`）已把 5′ 单步相在**块机层面**证死：
`11` 个块机步 = 被模拟机一步，形状复原、相位回 `r0`、`q` 推进。但那一层只有
`Cfg (BState Q Γ) (Option Bool)`，还没接到段 2 真正要的东西上：

* 编码层 `encCfg p c : Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))`；
* oracle 接口（`OCfg` / `ostep` / `ask` / `answer`）；
* 空间的**精确等式**（`acceptsInSpace` 对预算不单调，所以只能给 `=`，不能给 `≤`）。

本文件只做**接线**（不重证子机、不构造整机）：

| 名字 | 内容 |
|---|---|
| `stepPhaseIn_space` | 单步相入口的**精确**空间：`= 4 * c.space + 4 * (i + j)` |
| `otmGlue` / `otmGlue_space` | 三区组装（外层编码 ‖ 分隔 ‖ 内层区）空间**精确** `= c.space + 内层长 + 1` |
| `otmStep_space_budget` | 上式的 `n^e + e` 形态：内层区取 `\|x\|^E + E` 格 |
| `stepPhase_run_otm` | 块级一步抬到 OTM：`11` 步把 `encCfg` 层推进 `M.toTM` 一步 |
| `otmStep_run` | `11 * n` 步 → 同形状出口 + 相位 `r0` + `q = (M.toTM.run n c).state` |
| `otmStep_run_encState` | **配置级**：`encCfg p (M.toTM.run n c)` 的状态解码 = 块机 `q`（两边一致） |
| `otmStep_loop` | `k ≤ n` 的循环版（形状复原 / 补白 / 相位 / `q` 一次拿全） |
| `otmStep_steps_const` | 步数常数 `κ = 11`，与带长无关 |
| `ostep_decomp` / `ostep_cfg_notask` / `ostep_cfg_ask` | oracle 调用点对齐：`ostep` 的三分支分解 |
| `answer_tape` / `answer_state` | oracle 应答只动状态，**纸带一格不动** |
| `answer_encCfg_tape` | 应答后**编码层**纸带三区不变、状态解码 = `yes/no`（经 `bridge_bundle` 的状态桥） |
| `otmStep_nonask` | 非 `ask` 点：`11` 步块机 = 一次 `M.ostep`（真的走 OTM 的一步） |
| `OTMStepWiring` / `otmStepWiring_holds` | 本卡覆盖的全部义务收成一个 `def … : Prop` 并**真证** |
| `OTMStepCore` / `seg2MachinePending_split` | 把 `Seg2MachinePending` 记成「已证的接线 ∧ 仍缺的整机」 |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；
**不改任何已存在 `.lean`**。
-/

namespace PvsNP
namespace InterpBMachineOTM

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlankNorm
open PvsNP.InterpBSeg2
open PvsNP.InterpBMachineStep
open PvsNP.InterpBSeg456 (glueCfg glueCfg_space)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## 0. 块编码的长度账（单步相空间等式要的两个小引理） -/

theorem encList4_length {Γ : Type} (e : Γ → Blk4) (t : List Γ) :
    (encList4 e t).length = 4 * t.length := by
  induction t with
  | nil => simp [encList4]
  | cons g gs ih => simp [encList4, ih]; omega

theorem encLeft4_length {Γ : Type} (e : Γ → Blk4) (t : List Γ) :
    (encLeft4 e t).length = 4 * t.length := by
  induction t with
  | nil => simp [encLeft4]
  | cons g gs ih => simp [encLeft4, ih]; omega

/-! ## 1. 单步相入口的空间：**精确**等式 `4 * c.space + 4 * (i + j)`

`Cfg.space c = c.left.length + 1 + c.right.length`；块编码把每格换成 4 格，
所以入口带的长度恰是 `4 * (|l| + i) + 1 + (3 + 4 * (|r| + j)) = 4 * c.space + 4 * (i + j)`。
**不是 `≤`**——这是 `acceptsInSpace` 非单调下唯一能用的口径。 -/

theorem stepPhaseIn_space {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseIn M e c i j).space = 4 * c.space + 4 * (i + j) := by
  unfold stepPhaseIn BlockSim.bz BlockSim.st0 Cfg.space
  simp [encList4_length, encLeft4_length, List.length_append, List.length_replicate,
    List.length_cons]
  omega

/-- 编码层零开销：`encCfg` **不改**空间（`space_encCfg` 的 OTM 口径重述）。 -/
theorem otmStep_space_encode {k m P ki ctrl B : ℕ} (p : Fin P) (c : Cfg (Fin k) (Fin m)) :
    (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).space = c.space :=
  space_encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c

/-! ## 2. 三区组装的空间：**精确**等式（`glueCfg_space` 的编码实例）

模拟器带 = 外层区（`encCfg` 的左/右，逐格原生）‖ 头格 ‖ 分隔 ‖ 内层区。
三条区并排单带放，空间只多分隔那 1 格：`= c.space + 内层长 + 1`。 -/

/-- **三区组装配置**：外层编码的左栈 / 头格 / 右带，后跟分隔 + 内层区。 -/
def otmGlue {k m P ki ctrl B : ℕ} (p : Fin P) (c : Cfg (Fin k) (Fin m))
    (inner : List (Fin (altCount m B))) (sep : Fin (altCount m B)) :
    Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)) :=
  glueCfg (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).state
    (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).left
    (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).head
    (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).right
    sep inner

/-- **三区组装的空间（精确等式）**：`= c.space + inner.length + 1`。
用了 `glueCfg_space`（三区 = 三段长 + 2）+ `space_encCfg`（外层编码零开销）。 -/
theorem otmGlue_space {k m P ki ctrl B : ℕ} (p : Fin P) (c : Cfg (Fin k) (Fin m))
    (inner : List (Fin (altCount m B))) (sep : Fin (altCount m B)) :
    (otmGlue (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c inner sep).space
      = c.space + inner.length + 1 := by
  unfold otmGlue
  rw [glueCfg_space]
  have h := space_encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c
  unfold Cfg.space at h ⊢
  omega

/-- **`n^e + e` 形态**：内层区取 `|x|^E + E` 格时，组装空间恰是
`c.space + (|x|^E + E) + 1`。这就是段 2「声明空间恰为预算」那一格的可证形状。 -/
theorem otmStep_space_budget {k m P ki ctrl B : ℕ} (p : Fin P) (c : Cfg (Fin k) (Fin m))
    (sep : Fin (altCount m B)) (x : List Bool) (E : ℕ) :
    ∃ inner : List (Fin (altCount m B)),
      inner.length = x.length ^ E + E
      ∧ (otmGlue (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c inner sep).space
          = c.space + (x.length ^ E + E) + 1 := by
  refine ⟨List.replicate (x.length ^ E + E) sep, by simp, ?_⟩
  rw [otmGlue_space]
  simp

/-! ## 3. 块级一步抬到 OTM 层 -/

/-- **`stepPhase_run_otm`**：把 L196 的块级 `stepPhase_run` 搬到 OTM 上
（`M.toTM` 是 OTM 的底层 `TM`）。`11` 步 = 被模拟 OTM 一步。 -/
theorem stepPhase_run_otm {k m : ℕ} (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (dec : Blk4 → Fin m) (hdec : ∀ g, dec (e g) = g) (c : Cfg (Fin k) (Fin m))
    (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hc : ¬ M.toTM.halted c) :
    ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i ≤ i' + 1 ∧ j ≤ j' + 1 ∧
      (blockSim M.toTM e dec).run 11 (stepPhaseIn M.toTM e c i j)
        = stepPhaseOut M.toTM e (M.toTM.step c) i' j' :=
  stepPhase_run M.toTM e dec hdec c i j hi hj hc

/-- **`otmStep_run`**（本卡主交付）：两侧补白 `n` 的入口起，`11 * n` 个块机步把被模拟
**OTM** 推进 `n` 步（沿途不停机），落到 `M.toTM.run n c` 的**同形状**出口；
相位回 `r0`（出口即下次入口），`q` 恰是 `(M.toTM.run n c).state`。

步数 `11 * n`（常数开销为 0：初始化/写回的常数归 4′/6′ 两相，不在本相）。 -/
theorem otmStep_run {k m : ℕ} (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (dec : Blk4 → Fin m) (hdec : ∀ g, dec (e g) = g) (n : ℕ) (c : Cfg (Fin k) (Fin m))
    (hhalt : ∀ t, t < n → ¬ M.toTM.halted (M.toTM.run t c)) :
    ∃ i j, i ≤ n ∧ j ≤ n ∧
      (blockSim M.toTM e dec).run (11 * n) (stepPhaseIn M.toTM e c n n)
          = stepPhaseOut M.toTM e (M.toTM.run n c) i j
      ∧ ((blockSim M.toTM e dec).run (11 * n) (stepPhaseIn M.toTM e c n n)).state.ph
          = Ph.r0
      ∧ ((blockSim M.toTM e dec).run (11 * n) (stepPhaseIn M.toTM e c n n)).state.q
          = (M.toTM.run n c).state := by
  obtain ⟨i, j, hi, hj, hrun⟩ := stepPhase_run_many M.toTM e dec hdec n c hhalt
  refine ⟨i, j, hi, hj, hrun, ?_, ?_⟩
  · rw [hrun]; exact stepPhaseOut_ph M.toTM e (M.toTM.run n c) i j
  · rw [hrun]; exact stepPhaseOut_q M.toTM e (M.toTM.run n c) i j

/-- **配置级抬升**（任务 1 的字面形状）：块机 11·n 步后状态分量 `q`，与
**编码配置** `encCfg p (M.toTM.run n c)` 的状态解码**逐字一致**。
即：块级 `Cfg` 上的推进，在 `encCfg` 层的状态桥上读出来就是 `(p, M.run n c 的状态)`。 -/
theorem otmStep_run_encState {k m P ki ctrl B : ℕ} (hk : 0 < k) (M : OTM (Fin k) (Fin m))
    (e : Fin m → Blk4) (dec : Blk4 → Fin m) (hdec : ∀ g, dec (e g) = g)
    (n : ℕ) (c : Cfg (Fin k) (Fin m)) (p : Fin P)
    (hhalt : ∀ t, t < n → ¬ M.toTM.halted (M.toTM.run t c)) :
    ∃ i j, i ≤ n ∧ j ≤ n ∧
      stateDecode (ki := ki) (ctrl := ctrl) hk
          (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p (M.toTM.run n c)).state
        = Sum.inl (p,
            ((blockSim M.toTM e dec).run (11 * n) (stepPhaseIn M.toTM e c n n)).state.q) := by
  obtain ⟨i, j, hi, hj, _hshape, _hph, hq⟩ := otmStep_run M e dec hdec n c hhalt
  refine ⟨i, j, hi, hj, ?_⟩
  show stateDecode (ki := ki) (ctrl := ctrl) hk
      (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p (M.toTM.run n c).state)
    = Sum.inl (p,
        ((blockSim M.toTM e dec).run (11 * n) (stepPhaseIn M.toTM e c n n)).state.q)
  rw [stateDecode_outerState hk p, hq]

/-- **`otmStep_loop`**：`k ≤ n` 的循环版——形状复原 ∧ 补白不耗光 ∧ 相位 `r0` ∧
`q = (M.toTM.run k c).state` 一次拿全（L196 `stepPhase_loop_inv` 的 OTM 搬运）。 -/
theorem otmStep_loop {k m : ℕ} (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (dec : Blk4 → Fin m) (hdec : ∀ g, dec (e g) = g) (n : ℕ) :
    ∀ (t : ℕ) (c : Cfg (Fin k) (Fin m)), t ≤ n →
      (∀ s, s < t → ¬ M.toTM.halted (M.toTM.run s c)) →
      ∃ i j, i ≤ n ∧ j ≤ n ∧ i + t ≥ n ∧ j + t ≥ n ∧
        (blockSim M.toTM e dec).run (11 * t) (stepPhaseIn M.toTM e c n n)
            = stepPhaseOut M.toTM e (M.toTM.run t c) i j
        ∧ ((blockSim M.toTM e dec).run (11 * t) (stepPhaseIn M.toTM e c n n)).state.ph
            = Ph.r0
        ∧ ((blockSim M.toTM e dec).run (11 * t) (stepPhaseIn M.toTM e c n n)).state.q
            = (M.toTM.run t c).state :=
  stepPhase_loop_inv M.toTM e dec hdec n

/-- **步数常数 `κ = 11`**：与带长/块数无关（块数只影响空间，不影响每步步数）。 -/
theorem otmStep_steps_const (n : ℕ) : ∃ κ : ℕ, κ = 11 ∧ 11 * n = κ * n :=
  ⟨11, rfl, rfl⟩

/-! ## 4. oracle 调用点对齐

`OTM.ostep` 的三分支：停机 → 原样；`ask` → 取 `O c.buf` 后**只改状态**、清空缓冲；
其余 → `M.toTM.step`（纸带步）+ 缓冲追加。三条都是 `rfl` 级展开，但正是模拟器
「在 `ask` 处岔开、在普通态走块机」的接线点。 -/

/-- `ostep` 的三分支分解（定义即此，`rfl`）。 -/
theorem ostep_decomp {k m : ℕ} (M : OTM (Fin k) (Fin m)) (O : List Bool → Bool)
    (c : OCfg (Fin k) (Fin m)) :
    M.ostep O c
      = if M.toTM.halted c.cfg then c
        else if c.cfg.state = M.ask then M.answer c (O c.buf) else M.plain c := rfl

/-- **调用点对齐（普通态）**：不停机且不在 `ask` 时，一次 `ostep` 的**纸带步**就是
`M.toTM.step c.cfg`（缓冲记账在 `.buf`，不影响 `.cfg`）。 -/
theorem ostep_cfg_notask {k m : ℕ} (M : OTM (Fin k) (Fin m)) (O : List Bool → Bool)
    (c : OCfg (Fin k) (Fin m)) (hh : ¬ M.toTM.halted c.cfg) (hne : c.cfg.state ≠ M.ask) :
    (M.ostep O c).cfg = M.toTM.step c.cfg := by
  unfold OTM.ostep OTM.plain
  rw [if_neg hh, if_neg hne]

/-- **调用点对齐（`ask` 态）**：在 `ask` 处，一次 `ostep` **不动纸带**，只把状态送到
`yes/no`（`O c.buf` 的结果），并把缓冲清空。 -/
theorem ostep_cfg_ask {k m : ℕ} (M : OTM (Fin k) (Fin m)) (O : List Bool → Bool)
    (c : OCfg (Fin k) (Fin m)) (hh : ¬ M.toTM.halted c.cfg) (ha : c.cfg.state = M.ask) :
    (M.ostep O c).cfg = { c.cfg with state := (if O c.buf then M.yes else M.no) }
      ∧ (M.ostep O c).buf = [] := by
  unfold OTM.ostep OTM.answer
  rw [if_neg hh, if_pos ha]
  exact ⟨rfl, rfl⟩

/-- **应答不动纸带**：`answer` 只改状态、清空缓冲，三区（左/头/右）逐字不动。 -/
theorem answer_tape {k m : ℕ} (M : OTM (Fin k) (Fin m)) (c : OCfg (Fin k) (Fin m))
    (b : Bool) :
    (M.answer c b).cfg.left = c.cfg.left
      ∧ (M.answer c b).cfg.head = c.cfg.head
      ∧ (M.answer c b).cfg.right = c.cfg.right
      ∧ (M.answer c b).buf = [] := by
  simp [OTM.answer]

/-- 应答后的状态分量：`if b then yes else no`。 -/
theorem answer_state {k m : ℕ} (M : OTM (Fin k) (Fin m)) (c : OCfg (Fin k) (Fin m))
    (b : Bool) :
    (M.answer c b).cfg.state = (if b then M.yes else M.no) := by
  simp [OTM.answer]

/-- **应答后的编码层**：纸带三区（左/头/右）在 `encCfg` 下**一格不变**，
状态经 `bridge_bundle` 的状态桥（`stateDecode ∘ outerState`）解出 `(p, yes/no)`。
这就是「oracle 应答如何映射到本机接口」的那一条引理。 -/
theorem answer_encCfg_tape {k m P ki ctrl B : ℕ} (hk : 0 < k) (M : OTM (Fin k) (Fin m))
    (p : Fin P) (c : Cfg (Fin k) (Fin m)) (b : Bool) :
    (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p (M.answer ⟨c, []⟩ b).cfg).left
        = (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).left
      ∧ (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p (M.answer ⟨c, []⟩ b).cfg).head
        = (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).head
      ∧ (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p (M.answer ⟨c, []⟩ b).cfg).right
        = (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).right
      ∧ stateDecode (ki := ki) (ctrl := ctrl) hk
          (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p (M.answer ⟨c, []⟩ b).cfg).state
        = Sum.inl (p, (if b then M.yes else M.no)) := by
  obtain ⟨h1, h2, h3, _⟩ := answer_tape M ⟨c, []⟩ b
  have hst := answer_state M ⟨c, []⟩ b
  refine ⟨?_, ?_, ?_, ?_⟩
  · show encCells (B := B) (M.answer ⟨c, []⟩ b).cfg.left = encCells (B := B) c.left
    rw [h1]
  · show symEmbed (B := B) (M.answer ⟨c, []⟩ b).cfg.head = symEmbed (B := B) c.head
    rw [h2]
  · show encCells (B := B) (M.answer ⟨c, []⟩ b).cfg.right = encCells (B := B) c.right
    rw [h3]
  · show stateDecode (ki := ki) (ctrl := ctrl) hk
        (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p
          (M.answer ⟨c, []⟩ b).cfg.state)
      = Sum.inl (p, (if b then M.yes else M.no))
    rw [hst, stateDecode_outerState hk p]

/-- **一次真正的 OTM 步**：非 `ask` 点时，`11` 个块机步 = 一次 `M.ostep` 的纸带步，
且出口形状复原（`q` 已换成 `M.ostep` 后配置的状态，纸带与 `M.toTM.step c` 同）。
这是「块机在普通态推进 OTM」的最终接线。 -/
theorem otmStep_nonask {k m : ℕ} (M : OTM (Fin k) (Fin m)) (O : List Bool → Bool)
    (e : Fin m → Blk4) (dec : Blk4 → Fin m) (hdec : ∀ g, dec (e g) = g)
    (c : Cfg (Fin k) (Fin m)) (buf : List Bool) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hh : ¬ M.toTM.halted c) (hne : c.state ≠ M.ask) :
    (M.ostep O ⟨c, buf⟩).cfg = M.toTM.step c
      ∧ ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i ≤ i' + 1 ∧ j ≤ j' + 1
        ∧ (blockSim M.toTM e dec).run 11 (stepPhaseIn M.toTM e c i j)
            = stepPhaseOut M.toTM e (M.toTM.step c) i' j' :=
  ⟨ostep_cfg_notask M O ⟨c, buf⟩ hh hne,
   stepPhase_run M.toTM e dec hdec c i j hi hj hh⟩

/-! ## 5. 义务收窄：本卡覆盖的那一块写成 `def … : Prop` 并真证 -/

/-- **本卡的 OTM 层义务**（三件，都**真证**）：

1. **块机模拟**：任意 OTM + 可解码编码，5′ 单步相义务成立（`= 一步一相`）；
2. **oracle 调用点**：普通态下 `ostep` 的纸带步 = `M.toTM.step`（`ask` 处岔开见 §4）；
3. **空间精确**：三区组装空间 `= c.space + 内层长 + 1`（`≤` 不行，必须 `=`）。 -/
def OTMStepWiring : Prop :=
  (∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4) (dec : Blk4 → Fin m),
      (∀ g, dec (e g) = g) → StepPhaseObligation M.toTM e dec)
  ∧ (∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (O : List Bool → Bool)
        (c : OCfg (Fin k) (Fin m)),
      ¬ M.toTM.halted c.cfg → c.cfg.state ≠ M.ask → (M.ostep O c).cfg = M.toTM.step c.cfg)
  ∧ (∀ (k m P ki ctrl B : ℕ) (p : Fin P) (c : Cfg (Fin k) (Fin m))
        (inner : List (Fin (altCount m B))) (sep : Fin (altCount m B)),
      (otmGlue (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c inner sep).space
        = c.space + inner.length + 1)

/-- **OTM 层义务恒成立**（⇒ 这一块不是 `Seg2MachinePending` 的缺口）。 -/
theorem otmStepWiring_holds : OTMStepWiring := by
  refine ⟨?_, ?_, ?_⟩
  · intro k m M e dec hdec
    exact stepPhaseObligation_holds M.toTM e dec hdec
  · intro k m M O c hh hne
    exact ostep_cfg_notask M O c hh hne
  · intro k m P ki ctrl B p c inner sep
    exact otmGlue_space p c inner sep

/-- **本卡**未覆盖的剩余（一字未减）：段 2 的**整机构造** `s.M`——逐位模拟 + 相位记账
+ `ask` 分支 + 接受判据 + 声明空间恰取 `E`。本卡只接 OTM 层，不构造这台机器。 -/
def OTMStepCore : Prop := PvsNP.InterpBSeg2Assemble.Seg2MachinePending

/-- **记账分解**：`Seg2MachinePending ↔ 已证的 OTM 接线 ∧ 仍缺的整机**。
右边第一件由 `otmStepWiring_holds` 无条件兑现；第二件与 `Seg2MachinePending` 逐字相同
（`OTMStepCore := Seg2MachinePending`），即本卡**没有**动整机构造，只把 OTM 层单独证掉。

这不是进展声明，而是把「还差什么」钉死：差的就是 `OTMStepCore` 那一台机器。 -/
theorem seg2MachinePending_split :
    PvsNP.InterpBSeg2Assemble.Seg2MachinePending ↔ OTMStepWiring ∧ OTMStepCore :=
  ⟨fun h => ⟨otmStepWiring_holds, h⟩, fun h => h.2⟩

/-! ## 6. 摘要 -/

/-- 常数自检：块机一步的步数常数 `11 = 4 + 3 + 4`（与 L196 一致）。 -/
theorem otmStep_const_eq : (11 : ℕ) = 4 + 3 + 4 := rfl

/-- **L197 总交付一条拿全**（全部真证）。 -/
theorem l197_summary :
    OTMStepWiring
      ∧ (∀ {k m : ℕ} (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4) (dec : Blk4 → Fin m),
          (∀ g, dec (e g) = g) → ∀ (n : ℕ) (c : Cfg (Fin k) (Fin m)),
            (∀ t, t < n → ¬ M.toTM.halted (M.toTM.run t c)) →
            ∃ i j, i ≤ n ∧ j ≤ n ∧
              (blockSim M.toTM e dec).run (11 * n) (stepPhaseIn M.toTM e c n n)
                  = stepPhaseOut M.toTM e (M.toTM.run n c) i j)
      ∧ (PvsNP.InterpBSeg2Assemble.Seg2MachinePending
          ↔ OTMStepWiring ∧ OTMStepCore) := by
  refine ⟨otmStepWiring_holds, ?_, seg2MachinePending_split⟩
  intro k m M e dec hdec n c hhalt
  obtain ⟨i, j, hi, hj, hshape, _hph, _hq⟩ := otmStep_run M e dec hdec n c hhalt
  exact ⟨i, j, hi, hj, hshape⟩

end InterpBMachineOTM
end PvsNP

#print axioms PvsNP.InterpBMachineOTM.encList4_length
#print axioms PvsNP.InterpBMachineOTM.encLeft4_length
#print axioms PvsNP.InterpBMachineOTM.stepPhaseIn_space
#print axioms PvsNP.InterpBMachineOTM.otmGlue_space
#print axioms PvsNP.InterpBMachineOTM.otmStep_space_budget
#print axioms PvsNP.InterpBMachineOTM.stepPhase_run_otm
#print axioms PvsNP.InterpBMachineOTM.otmStep_run
#print axioms PvsNP.InterpBMachineOTM.otmStep_run_encState
#print axioms PvsNP.InterpBMachineOTM.otmStep_loop
#print axioms PvsNP.InterpBMachineOTM.otmStep_steps_const
#print axioms PvsNP.InterpBMachineOTM.ostep_decomp
#print axioms PvsNP.InterpBMachineOTM.ostep_cfg_notask
#print axioms PvsNP.InterpBMachineOTM.ostep_cfg_ask
#print axioms PvsNP.InterpBMachineOTM.answer_tape
#print axioms PvsNP.InterpBMachineOTM.answer_encCfg_tape
#print axioms PvsNP.InterpBMachineOTM.otmStep_nonask
#print axioms PvsNP.InterpBMachineOTM.otmStepWiring_holds
#print axioms PvsNP.InterpBMachineOTM.seg2MachinePending_split
#print axioms PvsNP.InterpBMachineOTM.l197_summary
