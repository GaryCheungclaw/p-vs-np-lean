/-
# E26 · `Q24` 归一化入口：`padTM2×3 + mark` → `17` 格原生布局

**首句**：只新建本文件 `PvsNP/Q24NormEntry.lean`，不改任何已存在的 `.lean`。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。

## 这一卡回答什么

E22（`PvsNP/BlockReadAlt.lean` §4）把 A57 的死结定位成**布局前提错配**：
`Q24` 的写回相按 `17` 格 `tapeAt` 布局（`z0` 标记 + `zeros4` + 三块计数器）写回，
而 `Q18` 的圈起点只有 `5` 格（`blank :: scratchW 4 k`，带面长 `5`）。写回相扫过字段后
在空白上退出，`WB` 出口码 `15` → `128` → `129` 读到空白（`bridge_death_locus`，
第 `14` 步 `129` 读 `blankA`）→ `qRej = 132`。

本卡把 E22 的修复建议（入口走 `realTM21` 的 `padTM2×3 + mark`）**在 `Q24` 内部**建出来，
并机器检验它修到哪一层。三条结论分开写：

### ① 入口路径（成，全部 `decide` 逐步核验）

`entry24`：`Q24` 状态域里的 `padTM2` 入口（`.pass1 mZ`），带面 = `Q18` 的 `k = 0`
圈起点带面（`scratchW 4 0`，`entry24_tape_eq_q18_zero`）。
`199` 步 → `107`（`.base (up19 up19_107)`，右带 `17` 格 = `z0 :: tape16`，`entry_path_199`）；
`200` 步 → 清零相 `rStart`；`221` 步 → **`127` + `tapeAt 0`（`17` 格）**（`entry_path_221`、
`normEntry_shape`）。── 主目标的「入口路径」这一半，是真·构造，不是只证形状。

### ② 写回前置条件（成，强版：不止 `k = 0`）

只要带面是 `tapeAt k`（`17` 格，块在第 `5..8` 格），写回相 `22` 步把块 `k → k+1`，
**永不落 `132`**：

* `wb_from_tapeAt`：`∀ k : Fin 16`，`run 22` 后状态 = `WB 15`、右带 = `tapeAt (k+1)`
  （`k = 15` 的进位回绕也含在内，`tapeAt 16 = tapeAt 0`）。
* `wb_never_132`：`∀ k : Fin 16, ∀ t ≤ 34`，状态 ≠ `ι 132`。
* `wb_129_reads_data`：`∀ k : Fin 16`，第 `24` 步（写回出口后第一次到 `129`）头读 `z0`；
  `tapeAt_nonblank` 给出结构理由：`tapeAt k` 的 `17` 格每一格都 ≠ `blankA`。

`entry_path_round`：从 `entry24` 起 `255` 步 = 入口 `199` + `1` + 清零 `21` + 写回 `22`
+ 单圈 `12`，落 `C 1`（`127`、`17` 格、块 `some 1`，`entry_path_readout`），
`t ≤ 255` 全程无 `132`（`entry_path_no_132`）。

### ③ 负结果（必须报出）：`padTM2×3 + mark` **不是**形状通用的归一化器

`padTM2` 的 `δ` 读输入符号（`mAdd` 是二进制加一），产物随输入变：
`padTM2_output_len_input_dep` 实测 `65` 步输出右带长 `8 / 7 / 6`（输入 `scratchW 4 0/1/2`）。
于是「`Q18` 第 `k` 圈起点（`scratchW 4 k`）→ 归一化 → `107`」对 `k ≥ 1` **不成立**：
`k1_route_fails` 是机器检验反例——`199` 步时状态码 `3010`（清零相 `rRew`）、右带 `10` 格，
既不是 `107`、也不是 `17` 格。`q18_lap_tape_ne_zero` 说明 `k ≥ 1` 的圈起点带面本就 ≠ `k = 0` 的。

所以：**归一化入口只对 `k = 0`（整机真实入口）成立**；`k ≥ 1` 需要另一台
「先把字段清零/搬位」的机器，本卡没有，也不硬说成功。

### ④ 另一个如实口径

`tapeAt` 是**写回相**的前置条件，不是整圈的循环不变量：从 `tapeAt 1` 跑 `34` 步虽然也回
`127`，但带面不是 `tapeAt 2`（`tapeAt_not_round_invariant`）。整圈真正的循环布局是
`C k`（`SavitchLedgerGeneral.C`，`entry_path_round` 落的就是 `C 1`）。
-/

import PvsNP.BlockReadAlt
import PvsNP.SavitchBaseFill
import PvsNP.SavitchLedgerGeneral

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace Q24NormEntry

open TM SavitchStackTM SavitchRealTM SavitchCombined SavitchBlockReset SavitchRewind
  SavitchScratchW SavitchParamWidth SavitchLapGeneral ParamBlockMachine SavitchBaseFill
  SavitchWriteBack SavitchPadMerge SavitchUnifiedBase SavitchLedgerGeneral Q24VsQ18

/-! ## §0 记号与四个配置 -/

/-- `Q18` 的第 `k` 圈起点（直接引用 `initW`，不重写机器）。 -/
def q18LapStart (k : ℕ) : Cfg Q18 Alph := ParamBlockMachine.initW 4 k

/-- **归一化入口**：`Q24` 状态域里的 `padTM2` 入口（`.pass1 mZ`），带面与 `Q18` 的
    `k = 0` 圈起点逐字相同（`scratchW 4 0`）。 -/
def entry24 : Cfg Q24 Alph :=
  ⟨.inl (.inl (.inl (.pass1 mZ))), [], blankA, scratchW 4 0⟩

/-- 入口段终点：`107`（`.base (up19 up19_107)`），右带 `17` 格 = `z0 :: tape16`。 -/
def at107Q24 : Cfg Q24 Alph :=
  ⟨.inl (.inl (.inl (.base (up19 up19_107)))), [], blankA, symOf SG.z0 :: tape16⟩

/-- **归一化后的原生入口**：`127` + `tapeAt 0`（`17` 格，写回相的原生前置布局）。 -/
def normEntry : Cfg Q24 Alph :=
  ⟨.inl (.inl (.inr z127)), [], blankA, tapeAt 0⟩

/-- 任意 `4` 位块值的写回入口（`127` + `tapeAt k`）。 -/
def wbEntry (k : ℕ) : Cfg Q24 Alph :=
  ⟨.inl (.inl (.inr z127)), [], blankA, tapeAt k⟩

/-- `Q18` 第 `k` 圈起点直接喂进 `padTM2` 链的 `Q24` 配置（§5 的反例用）。 -/
def entryK (k : ℕ) : Cfg Q24 Alph :=
  ⟨.inl (.inl (.inl (.pass1 mZ))), [], blankA, scratchW 4 k⟩

/-- 死点状态（`Q24` 里的 `ι 132`）。 -/
def dead24 : Q24 := Q24VsQ18.iota BlockReadBridge.z132

/-! ## §1 入口路径：`199 → 107 → 200 → 清零 → 221 → 127 + 17 格`

### 1.1 起点的带面就是 `Q18` 的 `k = 0` 圈起点 -/

/-- **入口带面对齐**：`entry24` 的右带 = `Q18` 的 `k = 0` 圈起点右带（`rfl`）。
    这是「归一化入口」与「`Q18` 圈起点」唯一真正接上的那一格。 -/
theorem entry24_tape_eq_q18_zero : entry24.right = (q18LapStart 0).right := rfl

/-- `k ≥ 1` 的圈起点带面 **不是** 归一化入口带面（`scratchW 4 k ≠ scratchW 4 0`）。
    证明：块解码器把两者分别读成 `some k` 与 `some 0`，`k ≥ 1` 时不可能相等。 -/
theorem q18_lap_tape_ne_zero (k : ℕ) (hk : 0 < k) (hk14 : k ≤ 14) :
    (q18LapStart k).right ≠ (q18LapStart 0).right := by
  intro h
  have hk16 : k < 2 ^ 4 := by norm_num; omega
  have h1 : readScratchW (scratchW 4 k) 4 = some k :=
    readScratchW_read ([] : List Alph) 4 k hk16
  have h0 : readScratchW (scratchW 4 0) 4 = some 0 :=
    readScratchW_read ([] : List Alph) 4 0 (by norm_num)
  simp only [q18LapStart, ParamBlockMachine.initW, SavitchParamWidth.startKw] at h
  rw [h] at h1
  rw [h0] at h1
  injection h1 with hv
  omega

/-! ### 1.2 `199` 步到 `107`（`17` 格） -/

/-- **`199` 步落 `107`**：与 `SavitchBaseFill.run199_at107` 同一个落点，只是在 `Q24` 里跑
    （`realTM24` 对 `.pass1/pass2/pass3/mark` 段逐字沿用 `delta21`）。 -/
theorem entry_path_199 : realTM24.run 199 entry24 = at107Q24 := by decide

/-- `107` 处右带 `17` 格（`1 + 4·W 4`，与 `SavitchBaseFill` 的实测一致）。 -/
theorem at107Q24_right_len : at107Q24.right.length = 17 := by
  simp [at107Q24, tape16, tape12, tape8, scratchW_len, W]

/-! ### 1.3 `221` 步落 `127` + `tapeAt 0`（`17` 格） -/

/-- **归一化完成**：`entry24` 跑 `221` 步 = `normEntry`（`127` + `tapeAt 0`）。
    `221 = 199`（写零三段 + `mark`）+ `1`（`107 → 清零相`）+ `21`（清零相）。 -/
theorem entry_path_221 : realTM24.run 221 entry24 = normEntry := by decide

/-- **归一化后的形状（主目标的前置条件）**：左带空、头在空白、右带恰是 `tapeAt 0`、
    长度 `17`、状态恰是 `127`。 -/
theorem normEntry_shape :
    normEntry.left = []
      ∧ normEntry.head = blankA
      ∧ normEntry.right = tapeAt 0
      ∧ normEntry.right.length = 17
      ∧ normEntry.state = Q24VsQ18.iota z127 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  exact tapeAt_len 0

/-- 写回相要的块（带面偏移 `6..9`）在归一化后是 `some 0`（清零相真的清了零）。 -/
theorem normEntry_block_zero :
    readScratchW ((band24 normEntry).drop 6) 4 = some 0 := by decide

/-- 清零相只走 `21` 步（`6 + 4 + 10 + 1`），与 `SavitchBlockReset.resetCost` 对齐。 -/
theorem normEntry_reset_steps : (221 : ℕ) = 199 + 1 + SavitchBlockReset.resetCost := by
  unfold SavitchBlockReset.resetCost; decide

/-! ## §2 写回前置条件：`tapeAt` 布局 ⇒ 写回相永不落 `132`

这一节是「从而 `Q24` 的写回相不再误落 `132`」的正面半边，且**不只对 `k = 0`**：
对全部 `4` 位块值（`Fin 16`，含 `15` 的进位回绕）都成立。 -/

/-- `tapeAt k` 的 `17` 格每一格都不是空白（`z0` 标记 / 零块 / 计数器位全非空白）。 -/
theorem zeros4_nonblank : ∀ x ∈ zeros4, x ≠ blankA := by
  intro x hx
  simp only [zeros4, List.mem_replicate] at hx
  obtain ⟨-, rfl⟩ := hx
  exact symOf_ne_blank _

/-- `scratchW` 的每一格都是 `z0/z1`，故非空白。 -/
theorem scratchW_nonblank (w k : ℕ) : ∀ x ∈ scratchW w k, x ≠ blankA := by
  intro x hx
  simp only [scratchW, List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact symOf_ne_blank a

/-- **`17` 格布局全非空白**：这就是 `129` 不会读到空白的结构原因。 -/
theorem tapeAt_nonblank (k : ℕ) : ∀ x ∈ tapeAt k, x ≠ blankA := by
  intro x hx
  simp only [tapeAt, List.mem_cons, List.mem_append, or_assoc] at hx
  rcases hx with rfl | hx | hx | hx | hx
  · exact symOf_ne_blank _
  · exact zeros4_nonblank x hx
  · exact scratchW_nonblank 4 k x hx
  · exact scratchW_nonblank 4 4 x hx
  · exact scratchW_nonblank 4 4 x hx

/-- `tapeAt` 长度就是 `17`（引用 `SavitchWriteBack.tapeAt_len`）。 -/
theorem wbEntry_right_len (k : ℕ) : (tapeAt k).length = 17 := tapeAt_len k

/-- **写回相（`22` 步）对任意 `4` 位块值都成功**：块 `k → k+1`，出口状态 `WB 15`
    （下一步由 `15` 重放 `127` 的边进 `128`）。`k = 15` 时进位回绕到 `0`（`tapeAt 16 = tapeAt 0`）。 -/
theorem wb_from_tapeAt : ∀ k : Fin 16,
    realTM24.run 22 (wbEntry k.val)
      = (⟨.inl (.inr (15 : WBCode)), [], blankA, tapeAt (k.val + 1)⟩ : Cfg Q24 Alph) := by
  decide

/-- **写回相整段（`34` 步）永不落 `132`**：`tapeAt` 布局下，全部 `4` 位块值都安全。 -/
theorem wb_never_132 : ∀ k : Fin 16, ∀ t : Fin 35,
    (realTM24.run t.val (wbEntry k.val)).state ≠ dead24 := by
  decide

/-- **`129` 读到的是数据位**：任意 `4` 位块值的 `tapeAt` 布局，第 `24` 步都是 `129` 读 `z0`。 -/
theorem wb_129_reads_data : ∀ k : Fin 16,
    (realTM24.run 24 (wbEntry k.val)).state = Q24VsQ18.iota z129
      ∧ (realTM24.run 24 (wbEntry k.val)).head = symOf SG.z0 := by
  decide

/-- **写回相 + 单圈都回 `127` 且带面仍 `17` 格**（`34 = 22 + 12`）。 -/
theorem wb_round_lands_127 : ∀ k : Fin 16,
    (realTM24.run 34 (wbEntry k.val)).state = Q24VsQ18.iota z127
      ∧ (realTM24.run 34 (wbEntry k.val)).right.length = 17 := by
  decide

/-- `normEntry` 就是 `wbEntry 0`（定义相等）：§1 的入口落点与 §2 的写回前提是同一个配置。 -/
theorem normEntry_eq_wbEntry0 : normEntry = wbEntry 0 := rfl

/-! ## §3 主目标的正面兑现：入口 + 写回 + 一圈，全路径无 `132`

`221`（入口）+ `22`（写回）+ `12`（单圈 `lapCostW 4 0`）= `255`。 -/

/-- 单圈步数：`lapCostW 4 0 = 12`，故整圈 `22 + 12 = 34`。 -/
theorem round_steps_zero : 22 + lapCostW 4 0 = 34 := by decide

/-- **主目标收口**：`entry24` 跑 `255` 步 = `C 1`（`127` + `17` 格 + 块 `some 1`）。 -/
theorem entry_path_round : realTM24.run 255 entry24 = SavitchLedgerGeneral.C 1 := by decide

/-- 走完一整圈后的块读数 = `some 1`（写回真的加了一，而不是清零/冻结）。 -/
theorem entry_path_readout : BlockReadBridge.blockOf24 4 (realTM24.run 255 entry24) = some 1 := by
  rw [entry_path_round]
  decide

/-- **全路径无 `132`**：`entry24` 起 `255` 步内（写零三段 + `mark` + 清零 + 写回 + 单圈）
    一次都没落死点。 -/
theorem entry_path_no_132 : ∀ t : Fin 256,
    (realTM24.run t.val entry24).state ≠ dead24 := by
  decide

/-- **主目标的一句话形式**（`∃ t`，且 `t` 之前无 `132`、之后有 `some 1`）。 -/
theorem normalized_entry_ok :
    (realTM24.run 34 normEntry).state = Q24VsQ18.iota z127
      ∧ BlockReadBridge.blockOf24 4 (realTM24.run 34 normEntry) = some 1
      ∧ (∀ t : Fin 35, (realTM24.run t.val normEntry).state ≠ dead24)
      ∧ (realTM24.run 255 entry24).state = Q24VsQ18.iota z127 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [entry_path_round]; rfl

/-! ## §4 与 `bridge_death_locus` 的逐步对照：`129` 读空白 vs 读数据位 -/

/-- **坏的一半（引用 E22）**：`5` 格带面下，`129` 第 `14` 步读 `blankA`。 -/
theorem broken_129_reads_blank :
    (realTM24.run 14 (BlockReadBridge.liftCfg (ParamBlockMachine.initW 4 1))).state
        = Q24VsQ18.iota z129
      ∧ (realTM24.run 14 (BlockReadBridge.liftCfg (ParamBlockMachine.initW 4 1))).head = blankA :=
  ⟨BlockReadAlt.bridge_death_locus.1, BlockReadAlt.bridge_death_locus.2.1⟩

/-- **好的一半（本卡）**：`17` 格归一化布局下，`129` 第 `24` 步读 `z0`。 -/
theorem norm_129_reads_data :
    (realTM24.run 24 normEntry).state = Q24VsQ18.iota z129
      ∧ (realTM24.run 24 normEntry).head = symOf SG.z0 := by
  have h := wb_129_reads_data ⟨0, by norm_num⟩
  simpa [normEntry_eq_wbEntry0] using h

/-- `129` 之后继续走（到 `130`），不是 `132`。 -/
theorem norm_129_continues :
    (realTM24.run 25 normEntry).state = Q24VsQ18.iota z130 := by decide

/-- **`locus` 对照（本条是 E26 的核心判词）**：同一个 `129` 号态，
    坏配置读 `blankA`、归一化配置读 `z0`；两者符号不同（`symOf z0 ≠ blankA`）。 -/
theorem locus_contrast :
    (∃ t : ℕ, (realTM24.run t (BlockReadBridge.liftCfg (ParamBlockMachine.initW 4 1))).state
          = Q24VsQ18.iota z129
        ∧ (realTM24.run t (BlockReadBridge.liftCfg (ParamBlockMachine.initW 4 1))).head = blankA)
      ∧ (∃ t : ℕ, (realTM24.run t normEntry).state = Q24VsQ18.iota z129
        ∧ (realTM24.run t normEntry).head = symOf SG.z0)
      ∧ symOf SG.z0 ≠ blankA
      ∧ (band24 normEntry).length = 18
      ∧ (band24 (BlockReadBridge.liftCfg (ParamBlockMachine.initW 4 1))).length = 5 := by
  refine ⟨⟨14, broken_129_reads_blank.1, broken_129_reads_blank.2⟩,
    ⟨24, norm_129_reads_data.1, norm_129_reads_data.2⟩, symOf_ne_blank _, ?_, ?_⟩
  · simp [band24, normEntry, tapeAt_len]
  · simp [band24, BlockReadBridge.liftCfg, ParamBlockMachine.initW, SavitchParamWidth.startKw,
      scratchW_len]

/-! ## §5 负结果：`padTM2×3 + mark` 不是形状通用的归一化器

`padTM2` 的 `mAdd` 是二进制加一、`mWalk` 读的是输入符号，所以它的产物长度/内容随输入变。
下面三条都是机器检验（`decide` / `#eval` 同源）的事实。 -/

/-- **`padTM2` 的 `65` 步产物随输入变长**：`8 / 7 / 6` 格（输入 `scratchW 4 0/1/2`）。
    这就是「`padTM2` 不能当形状通用归一化器」的直接证据。 -/
theorem padTM2_output_len_input_dep :
    (padTM2.run 65 (⟨mZ, [], blankA, scratchW 4 0⟩ : Cfg (Fin 12) Alph)).right.length = 8
      ∧ (padTM2.run 65 (⟨mZ, [], blankA, scratchW 4 1⟩ : Cfg (Fin 12) Alph)).right.length = 7
      ∧ (padTM2.run 65 (⟨mZ, [], blankA, scratchW 4 2⟩ : Cfg (Fin 12) Alph)).right.length = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **`k = 1` 的归一化路线失败（机器检验反例）**：`199` 步时状态码 `3010`
    （清零相 `rRew`）、右带 `10` 格——不是 `107`、也不是 `17` 格。 -/
theorem k1_route_fails :
    realTM24.run 199 (entryK 1) ≠ at107Q24
      ∧ (realTM24.run 199 (entryK 1)).right.length = 10
      ∧ SavitchBlockReset.q24Code (realTM24.run 199 (entryK 1)).state = 3010 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **`k = 1` 的路线在 `221` 步也不是 `normEntry`**（它压根没进 `127`）。 -/
theorem k1_route_fails_221 :
    realTM24.run 221 (entryK 1) ≠ normEntry
      ∧ (realTM24.run 221 (entryK 1)).right.length = 10 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **`tapeAt` 不是整圈的循环不变量**：从 `tapeAt 1` 跑 `34` 步回 `127`，
    但带面不是 `tapeAt 2`（标记被推到右端）。整圈的布局是 `C k`，不是 `tapeAt k`。 -/
theorem tapeAt_not_round_invariant :
    (realTM24.run 34 (wbEntry 1)).state = Q24VsQ18.iota z127
      ∧ realTM24.run 34 (wbEntry 1) ≠ wbEntry 2 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- 对照：`k = 0` 的整圈落点 `C 1` 带面长也是 `17`，但排列是 `C` 的排列
    （`scratchW 4 1 ++ z0 :: …`），不是 `tapeAt 2`（`z0 :: zeros4 ++ …`）。
    故「写回相前置条件成立」与「整圈循环不变量成立」是两件事。 -/
theorem C_one_ne_tapeAt_two : SavitchLedgerGeneral.C 1 ≠ wbEntry 2 := by
  decide

/-! ## §6 数值探针（可复现证据） -/

-- 入口路径：(t, 状态码, 右带长) 在 199 / 200 / 221 / 255
#eval ([199, 200, 221, 255]).map (fun t =>
  let c := realTM24.run t entry24
  (t, SavitchBlockReset.q24Code c.state, c.right.length))

-- 写回相：k = 0..15 的 22 步产物（状态码, 带长, 写回块 offset 5..8）
#eval (List.range 16).map (fun k =>
  let c := realTM24.run 22 (wbEntry k)
  (k, SavitchBlockReset.q24Code c.state, c.right.length,
   readScratchW ((band24 c).drop 6) 4))

-- 129 那一步的读符：坏配置（k=1 圈起点，5 格）vs 归一化（17 格）
#eval (
  (realTM24.run 14 (BlockReadBridge.liftCfg (ParamBlockMachine.initW 4 1))).head.val,
  (realTM24.run 24 normEntry).head.val,
  blankA.val)

-- 负结果：输入 scratchW 4 k 时 padTM2 的 65 步产物长度
#eval (List.range 4).map (fun k =>
  (k, (padTM2.run 65 (⟨mZ, [], blankA, scratchW 4 k⟩ : Cfg (Fin 12) Alph)).right.length))

/-! ## §7 公理自检 -/

#print axioms entry24_tape_eq_q18_zero
#print axioms q18_lap_tape_ne_zero
#print axioms entry_path_199
#print axioms at107Q24_right_len
#print axioms entry_path_221
#print axioms normEntry_shape
#print axioms normEntry_block_zero
#print axioms normEntry_reset_steps
#print axioms zeros4_nonblank
#print axioms scratchW_nonblank
#print axioms tapeAt_nonblank
#print axioms wbEntry_right_len
#print axioms wb_from_tapeAt
#print axioms wb_never_132
#print axioms wb_129_reads_data
#print axioms wb_round_lands_127
#print axioms normEntry_eq_wbEntry0
#print axioms round_steps_zero
#print axioms entry_path_round
#print axioms entry_path_readout
#print axioms entry_path_no_132
#print axioms normalized_entry_ok
#print axioms broken_129_reads_blank
#print axioms norm_129_reads_data
#print axioms norm_129_continues
#print axioms locus_contrast
#print axioms padTM2_output_len_input_dep
#print axioms k1_route_fails
#print axioms k1_route_fails_221
#print axioms tapeAt_not_round_invariant
#print axioms C_one_ne_tapeAt_two

end Q24NormEntry
end PvsNP
