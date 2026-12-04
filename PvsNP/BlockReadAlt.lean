/-
# E22 · `Q24` 死结量化 + 替代可观测量（带子形状 / 状态计数）

**首句**：只新建本文件 `PvsNP/BlockReadAlt.lean`，不改任何已存在的 `.lean`。
零 `sorry` / `admit` / 新 `axiom`。

## 这一轮回答什么

A57（`PvsNP/BlockReadBridge.lean`）证明：`Q24` 从 `Q18` 圈起点（`initW 4 0`，状态 `127`）
出发，`22` 步后落在 **吸收态 `ι 132`**，配置永久冻结、块读数恒为 `some 0`；
于是 `no_readout_transport` 判「`k` 圈块读数不能跨机搬」。

本文件把这条负结果**量化到步**，并检验两条替代可观测量。结论（详见 `/tmp/pnp3/RESULT_E22.md`）：

1. **死结量化（成）**
   * `run24_132`：从 `ι 132` 出发任意步都原地（引用 A57 `step24_iota132`，行 293）。
   * `enters132_at_15`：`k ≤ 14` 时，`Q24` 从 `lift (initW 4 k)` 出发**第 15 步**就进 `ι 132`
     （比 A57 的 `22` 更紧）；`enters132_le22` 给出要求的 `≤ 22` 形式。
   * `dead24_after22` / `stuck_state_code`：`T ≥ 22` 后配置冻结、状态码恒 `132`。

2. **替代可观测量（两条都证伪）**
   * **带子形状法**：`geom24`（带长 / 左带长 / 右带长）在死点是常数 `(12, 11, 0)`，
     `geom18` 在 `Q18` 的 `k` 圈端点也是常数 `(5, 0, 4)`。故任何**几何**函数都读不出 `k`
     （`geometry_cannot_recover` / `geometry_cannot_recover_q18`）。
     形状法的死因不是「`Q24` 坏了」，而是**计数器从来不在几何里，只在符号内容里**；
     而读内容就是块解码器本身，不是替代物。
   * **状态计数法**：`Q24` 从 `lift (initW 4 k)` 出发的**整条状态码轨迹**在 `t = 22` 内
     与 `k` 无关（`orbit24_at22_indep`），故任何 `List.countP` 组合都读不出 `k`
     （`count_cannot_recover`）。对照 `Q18`：`count 127 = k+1`、`count 128 = k`
     （`count18_127`），计数在 `Q18` 上确实携带 `k`——失败点是 `Q24` 的编码，不是计数这个想法。

3. **一个必须报出的正面修正（半成）**
   `block24_dead_read`：`Q24` 从 `lift (initW 4 k)`（即 `Q18` 的**第 `k` 圈端点**）出发
   `22` 步后，块读数仍是 `some k`（`k ≤ 14`）。所以 A57 的 `no_readout_transport`
   **只是 `k = 0` 的特例**，不是一般负结果：死点不破坏带面上的块字段。
   但这是「输入回显」而非「圈计数」：`no_next_lap` 证明它**永远走不到下一圈**
   （`run T` 的状态是 `ι 132`，而 `lift (initW 4 (k+1))` 的状态是 `ι 127`）。
   所以它替代不了 A57 的 ③（`k` 圈动力学），只能替代「最终读数」这一步。

4. **死因与最小改动建议**（见报告 §4）
   死点是一个**布局前置条件错配**：`Q24` 的写回相（`WBCode`）按 17 格 `tapeAt` 布局
   （标记 + 零块 + 三块计数器）写回；`Q18` 的圈起点只有 5 格（`blank :: scratchW 4 k`）。
   写回相扫过字段后在空白上退出，出口码 `15` 直接执行 `127` 的第一步 `128`；
   `128` 的守卫要空白（通过），`129` 读到空白（非位）→ `qRej = 132`。
   实测：`bridge_death_locus`（第 14 步 `129` 读空白 → 第 15 步 `132`）与
   `native_129_reads_bit`（原生协议第 245 步 `129` 读位 `z0` → 继续）。
-/

import PvsNP.BlockReadBridge
import PvsNP.SavitchK14

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace BlockReadAlt

open TM SavitchRealTM SavitchScratchW SavitchCombined SavitchBlockReset SavitchRewind
  SavitchK14 ParamBlockMachine SavitchParamWidth SavitchLapGeneral

/-! ## §0 记号 -/

/-- 抬升的本地缩写（与 `BlockReadBridge.liftCfg` 定义相等）。 -/
abbrev lift (c : Cfg Q18 Alph) : Cfg Q24 Alph := BlockReadBridge.liftCfg c

/-- `Q18` 的 `k` 圈端点就是 `initW 4 k`（`run_prefix` 的 `w = 4` 实例）。 -/
theorem q18_lap_endpoint (k : ℕ) (hk : k ≤ 14) :
    SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 k)
        (ParamBlockMachine.initW 4 0) = ParamBlockMachine.initW 4 k := by
  have hk' : k ≤ 2 ^ 4 - 2 := by norm_num; omega
  simpa [ParamBlockMachine.lapsW, ParamBlockMachine.initW] using
    SavitchFullLedger.run_prefix 4 k hk'

/-! ## §1 死结量化

### 1.1 吸收态：从 `ι 132` 出发任意步都不动 -/

/-- `ι 132` 是任意带面的一步不动点。
    引用 A57 `BlockReadBridge.step24_iota132`（`PvsNP/BlockReadBridge.lean` 第 293 行）。 -/
theorem step24_132 (l : List Alph) (a : Alph) (r : List Alph) :
    SavitchBlockReset.realTM24.step
        (lift (⟨BlockReadBridge.z132, l, a, r⟩ : Cfg Q18 Alph))
      = lift (⟨BlockReadBridge.z132, l, a, r⟩ : Cfg Q18 Alph) :=
  BlockReadBridge.step24_iota132 l a r

/-- 从 `ι 132` 出发，任意 `t` 步仍在原地：`run t = id`。
    （`BlockReadBridge.run_fixed`，`PvsNP/BlockReadBridge.lean` 第 179 行。） -/
theorem run24_132 (t : ℕ) (l : List Alph) (a : Alph) (r : List Alph) :
    SavitchBlockReset.realTM24.run t
        (lift (⟨BlockReadBridge.z132, l, a, r⟩ : Cfg Q18 Alph))
      = lift (⟨BlockReadBridge.z132, l, a, r⟩ : Cfg Q18 Alph) :=
  BlockReadBridge.run_fixed _ (step24_132 l a r) t

/-- 状态码 `ι 132 ↦ 132`（`#eval`/判定用）。 -/
theorem q24Code_132 :
    SavitchBlockReset.q24Code (Q24VsQ18.iota BlockReadBridge.z132) = 132 := by decide

/-! ### 1.2 进入时刻：第 `15` 步（不是 `22`） -/

/-- **有限版（`decide`）**：`k ≤ 14` 时，`Q24` 从 `lift (initW 4 k)` 出发第 `15` 步状态 = `ι 132`。 -/
theorem enters132_at_15_fin : ∀ j : Fin 15,
    (SavitchBlockReset.realTM24.run 15
        (lift (ParamBlockMachine.initW 4 j.val))).state
      = Q24VsQ18.iota BlockReadBridge.z132 := by
  decide

/-- **一般版**：`k ≤ 14` 时第 `15` 步就进 `132`。 -/
theorem enters132_at_15 (k : ℕ) (hk : k ≤ 14) :
    (SavitchBlockReset.realTM24.run 15
        (lift (ParamBlockMachine.initW 4 k))).state
      = Q24VsQ18.iota BlockReadBridge.z132 :=
  enters132_at_15_fin ⟨k, by omega⟩

/-- **要求的 `≤ 22` 形式**（实际是 `≤ 15`，更强）。 -/
theorem enters132_le22 (k : ℕ) (hk : k ≤ 14) :
    ∃ t : ℕ, t ≤ 22 ∧
      (SavitchBlockReset.realTM24.run t
        (lift (ParamBlockMachine.initW 4 k))).state
        = Q24VsQ18.iota BlockReadBridge.z132 :=
  ⟨15, by norm_num, enters132_at_15 k hk⟩

/-- 第 `22` 步（A57 的 `deadCfg` 口径）状态仍是 `ι 132`（有限版）。 -/
theorem dead24_state_fin : ∀ j : Fin 15,
    (SavitchBlockReset.realTM24.run 22
        (lift (ParamBlockMachine.initW 4 j.val))).state
      = Q24VsQ18.iota BlockReadBridge.z132 := by
  decide

/-- 第 `22` 步状态是 `ι 132`（一般版）。 -/
theorem dead24_state (k : ℕ) (hk : k ≤ 14) :
    (SavitchBlockReset.realTM24.run 22
        (lift (ParamBlockMachine.initW 4 k))).state
      = Q24VsQ18.iota BlockReadBridge.z132 :=
  dead24_state_fin ⟨k, by omega⟩

/-- **不死点也是不动点（任意带面）**：第 `22` 步配置对 `realTM24` 一步不动。
    证明同 A57 `deadCfg_fixed`（第 314 行），只是带面取第 `22` 步的实际带面。 -/
theorem dead24_step_fixed (k : ℕ) (hk : k ≤ 14) :
    SavitchBlockReset.realTM24.step
        (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k)))
      = SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k)) := by
  have hs := dead24_state k hk
  have h := step24_132
    (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k))).left
    (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k))).head
    (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k))).right
  have he : SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k))
      = lift (⟨BlockReadBridge.z132,
          (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k))).left,
          (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k))).head,
          (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k))).right⟩
        : Cfg Q18 Alph) := by
    cases hd : SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k)) with
    | mk st l a r =>
      have hs' : st = Q24VsQ18.iota BlockReadBridge.z132 := by simpa [hd] using hs
      subst hs'
      rfl
  rw [he]
  exact h

/-- **冻结**：第 `22` 步之后再跑任意 `t` 步都不变。 -/
theorem dead24_frozen (k : ℕ) (hk : k ≤ 14) (t : ℕ) :
    SavitchBlockReset.realTM24.run t
        (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k)))
      = SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k)) :=
  BlockReadBridge.run_fixed _ (dead24_step_fixed k hk) t

/-- **`T ≥ 22` 后配置恒等于第 `22` 步配置**（A57 `no_lap_counter_transport` 的一般 `k` 版）。 -/
theorem dead24_after22 (k : ℕ) (hk : k ≤ 14) (T : ℕ) (hT : 22 ≤ T) :
    SavitchBlockReset.realTM24.run T (lift (ParamBlockMachine.initW 4 k))
      = SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k)) := by
  obtain ⟨t, rfl⟩ : ∃ t, T = 22 + t := ⟨T - 22, by omega⟩
  rw [TM.run_add]
  exact dead24_frozen k hk t

/-- **状态码也冻结在 `132`**。 -/
theorem stuck_state_code (k : ℕ) (hk : k ≤ 14) (T : ℕ) (hT : 22 ≤ T) :
    SavitchBlockReset.q24Code
        (SavitchBlockReset.realTM24.run T (lift (ParamBlockMachine.initW 4 k))).state
      = 132 := by
  rw [dead24_after22 k hk T hT, dead24_state k hk, q24Code_132]

/-! ### 1.3 死点定位：第 `14` 步 `129` 读空白，第 `15` 步落 `132` -/

/-- **桥的死点**（`k = 1`，`Q18` 圈起点）：`t = 14` 状态 `129`、头读空白；`t = 15` 落 `132`。 -/
theorem bridge_death_locus :
    (SavitchBlockReset.realTM24.run 14 (lift (ParamBlockMachine.initW 4 1))).state
        = Q24VsQ18.iota SavitchCombined.z129
      ∧ (SavitchBlockReset.realTM24.run 14 (lift (ParamBlockMachine.initW 4 1))).head = blankA
      ∧ (SavitchBlockReset.realTM24.run 15 (lift (ParamBlockMachine.initW 4 1))).state
        = Q24VsQ18.iota BlockReadBridge.z132 := by
  decide

/-- **原生协议的对照**：第 `245` 步同样是 `129`，但头读的是位 `z0`（码 `2`），于是继续走。 -/
theorem native_129_reads_bit :
    (SavitchBlockReset.realTM24.run 245 (SavitchBlockReset.init24 4)).state
        = Q24VsQ18.iota SavitchCombined.z129
      ∧ (SavitchBlockReset.realTM24.run 245 (SavitchBlockReset.init24 4)).head.val = 2 := by
  decide

/-! ## §2 替代可观测量 (a)：带子形状法 → **证伪**

几何指纹只取三个长度。下面证明它在两台机的端点都是**与 `k` 无关的常数**。 -/

/-- `Q24` 配置的几何指纹：带长 / 左带长 / 右带长。 -/
def geom24 (c : Cfg Q24 Alph) : ℕ × ℕ × ℕ :=
  ((SavitchBlockReset.band24 c).length, c.left.length, c.right.length)

/-- `Q18` 配置的几何指纹。 -/
def geom18 (c : Cfg Q18 Alph) : ℕ × ℕ × ℕ :=
  ((SavitchCombined.tapeOf c).length, c.left.length, c.right.length)

/-- `Q24` 死点的几何指纹恒为 `(12, 11, 0)`（`k = 0..14`）。 -/
theorem geom24_dead_fin : ∀ j : Fin 15,
    geom24 (SavitchBlockReset.realTM24.run 22
      (lift (ParamBlockMachine.initW 4 j.val))) = (12, 11, 0) := by
  decide

/-- 一般版。 -/
theorem geom24_dead (k : ℕ) (hk : k ≤ 14) :
    geom24 (SavitchBlockReset.realTM24.run 22
      (lift (ParamBlockMachine.initW 4 k))) = (12, 11, 0) :=
  geom24_dead_fin ⟨k, by omega⟩

/-- 死点几何与 `k` 无关。 -/
theorem geom24_dead_indep (k₁ k₂ : ℕ) (h₁ : k₁ ≤ 14) (h₂ : k₂ ≤ 14) :
    geom24 (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k₁)))
      = geom24 (SavitchBlockReset.realTM24.run 22 (lift (ParamBlockMachine.initW 4 k₂))) := by
  rw [geom24_dead k₁ h₁, geom24_dead k₂ h₂]

/-- `Q18` 的 `k` 圈端点几何指纹恒为 `(5, 0, 4)`。 -/
theorem geom18_lap (k : ℕ) (hk : k ≤ 14) :
    geom18 (SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 k)
      (ParamBlockMachine.initW 4 0)) = (5, 0, 4) := by
  rw [q18_lap_endpoint k hk]
  simp [geom18, ParamBlockMachine.initW, SavitchParamWidth.startKw,
    SavitchScratchW.scratchW_len, SavitchCombined.tapeOf]

/-- **形状法在 `Q24` 上失败**：不存在只吃几何指纹的函数能读出 `k`。 -/
theorem geometry_cannot_recover :
    ¬ ∃ F : ℕ × ℕ × ℕ → ℕ,
        ∀ k : ℕ, k ≤ 14 →
          F (geom24 (SavitchBlockReset.realTM24.run 22
            (lift (ParamBlockMachine.initW 4 k)))) = k := by
  rintro ⟨F, hF⟩
  have h0 : F (geom24 (SavitchBlockReset.realTM24.run 22
      (lift (ParamBlockMachine.initW 4 0)))) = 0 := hF 0 (by norm_num)
  have h1 : F (geom24 (SavitchBlockReset.realTM24.run 22
      (lift (ParamBlockMachine.initW 4 1)))) = 1 := hF 1 (by norm_num)
  have he := geom24_dead_indep 0 1 (by norm_num) (by norm_num)
  rw [he] at h0
  omega

/-- **形状法在 `Q18` 上也失败**：连真计数的那台机的几何都与 `k` 无关。
    这钉死「计数器不在几何里」不是 `Q24` 的编码问题。 -/
theorem geometry_cannot_recover_q18 :
    ¬ ∃ F : ℕ × ℕ × ℕ → ℕ,
        ∀ k : ℕ, k ≤ 14 →
          F (geom18 (SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 k)
            (ParamBlockMachine.initW 4 0))) = k := by
  rintro ⟨F, hF⟩
  have h0 : F (geom18 (SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 0)
      (ParamBlockMachine.initW 4 0))) = 0 := hF 0 (by norm_num)
  have h1 : F (geom18 (SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 1)
      (ParamBlockMachine.initW 4 0))) = 1 := hF 1 (by norm_num)
  have he : geom18 (SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 0)
        (ParamBlockMachine.initW 4 0))
      = geom18 (SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 1)
        (ParamBlockMachine.initW 4 0)) := by
    rw [geom18_lap 0 (by norm_num), geom18_lap 1 (by norm_num)]
  rw [he] at h0
  omega

/-! ## §3 替代可观测量 (b)：状态计数法 → **证伪**

统计轨道里经过某状态码的次数（`List.count`，即 `countP` 的特例）。
关键：`Q24` 从 `lift (initW 4 k)` 出发的**整条状态轨迹**在 `t = 22` 内与 `k` 无关，
所以任何计数（以及任何轨迹函数）都读不出 `k`。 -/

/-- `Q24` 轨道前 `t+1` 个状态码。 -/
def orbitCodes24 (t : ℕ) (c : Cfg Q24 Alph) : List ℕ :=
  (List.range (t + 1)).map (fun i =>
    SavitchBlockReset.q24Code (SavitchBlockReset.realTM24.run i c).state)

/-- `Q18` 轨道前 `t+1` 个状态值。 -/
def orbitVals18 (t : ℕ) (c : Cfg Q18 Alph) : List ℕ :=
  (List.range (t + 1)).map (fun i =>
    (SavitchRewind.realTM18b.run i c).state.val)

/-- **轨迹与 `k` 无关**（`decide`：`k = 0..14` 逐条算）。 -/
theorem orbit24_at22_indep_fin : ∀ j : Fin 15,
    orbitCodes24 22 (lift (ParamBlockMachine.initW 4 j.val))
      = orbitCodes24 22 (lift (ParamBlockMachine.initW 4 0)) := by
  decide

/-- 一般版：`k ≤ 14` 的轨迹与 `k = 0` 的轨迹逐字相等。 -/
theorem orbit24_at22_indep (k : ℕ) (hk : k ≤ 14) :
    orbitCodes24 22 (lift (ParamBlockMachine.initW 4 k))
      = orbitCodes24 22 (lift (ParamBlockMachine.initW 4 0)) :=
  orbit24_at22_indep_fin ⟨k, by omega⟩

/-- 任何单状态计数都与 `k` 无关。 -/
theorem orbit24_count_indep (s k : ℕ) (hk : k ≤ 14) :
    (orbitCodes24 22 (lift (ParamBlockMachine.initW 4 k))).count s
      = (orbitCodes24 22 (lift (ParamBlockMachine.initW 4 0))).count s := by
  rw [orbit24_at22_indep k hk]

/-- **计数法失败（单状态版）**：不存在只吃「某个状态出现次数」的函数能读出 `k`。 -/
theorem count_cannot_recover :
    ¬ ∃ F : List ℕ → ℕ,
        ∀ k : ℕ, k ≤ 14 →
          F (orbitCodes24 22 (lift (ParamBlockMachine.initW 4 k))) = k := by
  rintro ⟨F, hF⟩
  have h0 : F (orbitCodes24 22 (lift (ParamBlockMachine.initW 4 0))) = 0 :=
    hF 0 (by norm_num)
  have h1 : F (orbitCodes24 22 (lift (ParamBlockMachine.initW 4 1))) = 1 :=
    hF 1 (by norm_num)
  have he := orbit24_at22_indep 1 (by norm_num)
  rw [he] at h1
  omega

/-- **对照（`Q18` 侧计数确实携带 `k`）**：`127` 的访问次数 = `k+1`。 -/
theorem count18_127_fin : ∀ j : Fin 15,
    (orbitVals18 (ParamBlockMachine.lapsW 4 j.val)
      (ParamBlockMachine.initW 4 0)).count 127 = j.val + 1 := by
  decide

/-- **对照（`Q18` 侧）**：`128` 的访问次数 = `k`。 -/
theorem count18_128_fin : ∀ j : Fin 15,
    (orbitVals18 (ParamBlockMachine.lapsW 4 j.val)
      (ParamBlockMachine.initW 4 0)).count 128 = j.val := by
  decide

/-- **两台机的计数明确分叉**：`Q18` 在 `k = 1, 2` 的 `127` 计数是 `2, 3`；
    `Q24` 的对应计数都是 `1`（且 `132` 都是 `8`）。 -/
theorem state_count_diverges :
    (orbitVals18 (ParamBlockMachine.lapsW 4 1) (ParamBlockMachine.initW 4 0)).count 127 = 2
      ∧ (orbitVals18 (ParamBlockMachine.lapsW 4 2) (ParamBlockMachine.initW 4 0)).count 127 = 3
      ∧ (orbitCodes24 22 (lift (ParamBlockMachine.initW 4 1))).count 127 = 1
      ∧ (orbitCodes24 22 (lift (ParamBlockMachine.initW 4 2))).count 127 = 1
      ∧ (orbitCodes24 22 (lift (ParamBlockMachine.initW 4 2))).count 132 = 8 := by
  decide

/-! ## §4 正面修正：块字段在死点**没有**被破坏（但只回显输入）

A57 的 `q24_lap_readout_never_pos` 只对 `k = 0` 成立。对**第 `k` 圈端点**，
`Q24` 走 `22` 步后块读数仍是 `some k`。 -/

/-- **死点读数 = `some k`**（`decide`：`k = 0..14`）。 -/
theorem block24_dead_read_fin : ∀ j : Fin 15,
    BlockReadBridge.blockOf24 4
      (SavitchBlockReset.realTM24.run 22
        (lift (ParamBlockMachine.initW 4 j.val))) = some j.val := by
  decide

/-- 一般版。 -/
theorem block24_dead_read (k : ℕ) (hk : k ≤ 14) :
    BlockReadBridge.blockOf24 4
      (SavitchBlockReset.realTM24.run 22
        (lift (ParamBlockMachine.initW 4 k))) = some k :=
  block24_dead_read_fin ⟨k, by omega⟩

/-- **端到端读数桥（半成）**：`Q18` 跑 `k` 圈 → 抬升 → `Q24` 走 `22` 步 → 读回 `some k`。 -/
theorem readout_bridge (k : ℕ) (hk : k ≤ 14) :
    BlockReadBridge.blockOf24 4
      (SavitchBlockReset.realTM24.run 22
        (lift (SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 k)
          (ParamBlockMachine.initW 4 0)))) = some k := by
  rw [q18_lap_endpoint k hk]
  exact block24_dead_read k hk

/-- 读数在死点之后**任意时刻**都保持 `some k`。 -/
theorem readout_bridge_any_time (k : ℕ) (hk : k ≤ 14) (t : ℕ) :
    BlockReadBridge.blockOf24 4
      (SavitchBlockReset.realTM24.run (22 + t)
        (lift (ParamBlockMachine.initW 4 k))) = some k := by
  rw [TM.run_add, dead24_frozen k hk t]
  exact block24_dead_read k hk

/-- **但它不是圈计数器**：死点之后永远到不了下一圈端点。
    状态是 `ι 132`，而下一圈端点的状态是 `ι 127`，二者由 `ι` 单射区分。 -/
theorem no_next_lap (k : ℕ) (hk : k ≤ 14) (T : ℕ) (hT : 22 ≤ T) :
    SavitchBlockReset.realTM24.run T (lift (ParamBlockMachine.initW 4 k))
      ≠ lift (ParamBlockMachine.initW 4 (k + 1)) := by
  intro h
  have hs : (SavitchBlockReset.realTM24.run T
      (lift (ParamBlockMachine.initW 4 k))).state
      = Q24VsQ18.iota BlockReadBridge.z132 := by
    rw [dead24_after22 k hk T hT, dead24_state k hk]
  have hs2 : (lift (ParamBlockMachine.initW 4 (k + 1))).state
      = Q24VsQ18.iota SavitchCombined.z127 := rfl
  rw [h] at hs
  rw [hs2] at hs
  have hEq : SavitchCombined.z127 = BlockReadBridge.z132 :=
    BlockReadBridge.iota_injective hs
  have hv : (127 : ℕ) = 132 := congrArg Fin.val hEq
  omega

/-! ## §5 数值探针（可复现证据） -/

-- (k, 第 22 步状态码, 块读数, 几何指纹)
#eval (List.range 5).map (fun k =>
  let c := SavitchBlockReset.realTM24.run 22
    (lift (ParamBlockMachine.initW 4 k))
  (k, SavitchBlockReset.q24Code c.state, BlockReadBridge.blockOf24 4 c,
   ((SavitchBlockReset.band24 c).length, c.left.length, c.right.length)))

-- (k, Q18 的 127 计数, Q18 的 128 计数, Q24 的 127 计数, Q24 的 132 计数)
#eval (List.range 4).map (fun k =>
  let sts18 := orbitVals18 (ParamBlockMachine.lapsW 4 k) (ParamBlockMachine.initW 4 0)
  let sts24 := orbitCodes24 22 (lift (ParamBlockMachine.initW 4 k))
  (k, sts18.count 127, sts18.count 128, sts24.count 127, sts24.count 132))

-- 死点定位：桥在 t=14 的状态/头符，t=15 的状态；原生在 t=245 的状态/头符
#eval (
  let c14 := SavitchBlockReset.realTM24.run 14 (lift (ParamBlockMachine.initW 4 1))
  let c15 := SavitchBlockReset.realTM24.run 15 (lift (ParamBlockMachine.initW 4 1))
  let n245 := SavitchBlockReset.realTM24.run 245 (SavitchBlockReset.init24 4)
  (SavitchBlockReset.q24Code c14.state, c14.head.val,
   SavitchBlockReset.q24Code c15.state,
   SavitchBlockReset.q24Code n245.state, n245.head.val))

/-! ## §6 公理自检 -/

#print axioms run24_132
#print axioms enters132_at_15
#print axioms enters132_le22
#print axioms dead24_after22
#print axioms stuck_state_code
#print axioms bridge_death_locus
#print axioms native_129_reads_bit
#print axioms geom24_dead
#print axioms geom18_lap
#print axioms geometry_cannot_recover
#print axioms geometry_cannot_recover_q18
#print axioms orbit24_at22_indep
#print axioms orbit24_count_indep
#print axioms count_cannot_recover
#print axioms count18_127_fin
#print axioms state_count_diverges
#print axioms q18_lap_endpoint
#print axioms block24_dead_read
#print axioms readout_bridge
#print axioms readout_bridge_any_time
#print axioms no_next_lap

end BlockReadAlt
end PvsNP
