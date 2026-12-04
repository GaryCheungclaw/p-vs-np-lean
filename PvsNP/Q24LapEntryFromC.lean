/-
# E29 · 从 `C k` 布局到 `127 + tapeAt k` 的入口：k ≤ 3 的存在性枚举

只新建本文件 `PvsNP/Q24LapEntryFromC.lean`，不改任何已有文件。
零占位证明、零新增公理；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。

## 判词（先给结论，证明在下面）

* **`k = 0`：存在，且是 `0` 步。** `C 0` 与写回相前置 `127 + tapeAt 0` 是**同一个配置**
  （`C_zero_eq_lapEntry`，`rfl` 级：两边都是 `17` 个 `z0`）。
* **`k = 1, 2, 3`：不存在 ≤ `300` 步的入口。** 不是「没找到」，是逐点 `decide` 证否：
  `no_direct_entry_small`（`Fin 3 × Fin 301` 全枚举）。
* **更强的结构负结果（任意 `k`）**：`0 < k < 16` 时 `C k ≠ 127 + tapeAt k`
  （`C_ne_lapEntry`，不是数值巧合，是解码论证：`C k` 的前 `4` 格解出 `k`，
  `tapeAt k` 的前 `4` 格解出 `0`）。
* **必须更正的卡面口径**：`∀ t ≤ 300, (run t (C 1)).state ≠ 127` **是假命题**
  （`t = 0` 就在 `127`，`t = 34, 70, 106, ...` 也回 `127`）。正确的负结果是
  「`127` 出现过，但那些时刻的右带不是 `tapeAt k`」。`state_127_occurs` 明确记下这一点。
* **`C k` 在 `realTM24` 下跑 `22 / 50 / 255` 步都不进 `132`**（`no_132_within_255`，
  对 `k ∈ {0,1,2,3}`、`t < 256` 全枚举）。落点表见 §5（`table_22/50/255` 是机器检验的等式）。

## 结构原因（为什么 k ≥ 1 一定对不上）

（定义原文见 §1，行号是对仓库文件的。）

```
C k     的右带 = bits(k) ++ z0 :: (bits(k) ++ bits(4) ++ bits(4))
tapeAt k 的右带 = z0 :: (zeros4 ++ bits(k) ++ bits(4) ++ bits(4))
```

两者**第二块**（偏移 `5..8`，`bits(k)`）相同，但第一块错位：

* `C k`：偏移 `0..3` 是计数器 `k`，偏移 `4` 是 `z0` 间隔格；
* `tapeAt k`：偏移 `0` 是 `z0` 标记，偏移 `1..4` 是 `zeros4`。

所以只有 `bits(k) = zeros4`（即 `k = 0`）时两串逐字相等。这就是「入口只在 `k = 0` 成立」
的机械原因，与 E26 的 `k1_route_fails` 是同一件事的两个侧面：E26 说的是
`padTM2×3 + mark` 不能把 `k` 圈起点归一化成 `tapeAt k`；本卡说的是**即使不归一化、
直接从 `C k` 跑，也到不了 `tapeAt k`**——因为 `C k` 与 `tapeAt k` 本身差一个块位置，
而整机在此后的动力学里只把「第二块」当计数器 `k → k+1` 写回（`round24`），
从不把第一块搬成 `z0/zeros4` 布局。

## 与既有结论的关系

* `SavitchLedgerGeneral.round24`：`C k → C (k+1)`（一圈 `22 + lapCostW 4 k` 步）。
  本卡 §5 的轨迹证实：`127` 时刻的右带是 `C j`，不是 `tapeAt j`（`j ≥ 1`）。
* `Q24NormEntry.wb_from_tapeAt`：`127 + tapeAt k` 的写回相是好的（`k → k+1`，永不 `132`）。
  本卡说明的是**怎么进这个前置布局**：从 `C k` 进不去（`k ≥ 1`），只有 `k = 0` 天然就在里面。
-/

import PvsNP.SavitchLedgerGeneral
import PvsNP.Q24VsQ18
import PvsNP.BlockReadBridge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace PvsNP
namespace Q24LapEntryFromC

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined
  SavitchLapGeneral SavitchFullLedger SavitchWriteBack SavitchBlockReset
  SavitchLedgerGeneral Q24VsQ18

/-! ## §1 定义对照（本卡只引用，不重写机器）

**`C k`** —— `PvsNP/SavitchLedgerGeneral.lean:572-575`：

```
def C (k : ℕ) : Cfg Q24 Alph :=
  ⟨.inl (.inl (.inr z127)), [], blankA,
   scratchW 4 k ++ symOf SG.z0 :: (scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4)⟩
```

**`tapeAt k`** —— `PvsNP/SavitchWriteBack.lean:117-119`（`zeros4` 在同文件 `113-114`）：

```
def zeros4 : List Alph := List.replicate 4 (symOf SG.z0)

def tapeAt (k : ℕ) : List Alph :=
  symOf SG.z0 :: (zeros4 ++ scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4)
```

**`realTM24`** —— `PvsNP/SavitchBlockReset.lean:90-96`：`realTM23` + 清零相 `RCode = Fin 16`，
`δ = delta24`（唯一改的边：`107 → 清零相`；清零相 `10` 撞空白 → `127`）。

**`band24` / `q24Code` / `scratchW`** —— 同文件 `104` / `107-110`；`SavitchScratchW.lean:44-47`。
-/

/-- 写回相的原生前置（`Q24NormEntry.wbEntry` 的定义原文；该文件没有编译产物，故按定义重述）。 -/
def lapEntry (k : ℕ) : Cfg Q24 Alph :=
  ⟨.inl (.inl (.inr z127)), [], blankA, tapeAt k⟩

/-- 死点：`Q18` 的 `132` 抬进 `Q24`（与 `Q24NormEntry.dead24` 同一个项）。 -/
def dead24 : Q24 := Q24VsQ18.iota BlockReadBridge.z132

/-- 状态码（`#eval` / 表用）：`inl` 段沿用 `q23Code`，清零相 `3000 + c`。 -/
def stateCode (c : Cfg Q24 Alph) : ℕ := q24Code c.state

/-! ## §2 `k = 0`：入口存在，且 `0` 步就到

`C 0` 的右带 = `z0` 重复 `17` 次（`scratchW 4 0 = zeros4`），与 `tapeAt 0` 逐字相同。 -/

/-- `scratchW 4 0` 就是零块（两条定义都展开成 `4` 个 `z0`）。 -/
theorem scratchW_zero_eq_zeros4 : scratchW 4 0 = zeros4 := by decide

/-- **`k = 0` 的入口是零步**：`C 0 = 127 + tapeAt 0`（`rfl`，不是 `decide`）。 -/
theorem C_zero_eq_lapEntry : C 0 = lapEntry 0 := rfl

/-- **存在性（k = 0）**：`t = 0` 就同时满足「状态 `127`」和「右带 `tapeAt 0`」。 -/
theorem entry_zero_hit :
    (realTM24.run 0 (C 0)).state = (Q24VsQ18.iota z127 : Q24)
      ∧ (realTM24.run 0 (C 0)).right = tapeAt 0 := by
  rw [C_zero_eq_lapEntry]
  exact ⟨rfl, rfl⟩

/-! ## §3 一般结构负结果：`0 < k < 16` 时 `C k ≠ lapEntry k`

证明用解码器，不用枚举：`readScratchW` 只看前 `4` 格。

* `C k` 前 `4` 格 = `scratchW 4 k` ⇒ 解出 `some k`；
* `tapeAt k` 前 `4` 格 = `zeros4` ⇒ 解出 `some 0`。

两值不同（`k > 0`），故两串不可能相等。 -/

/-- `tapeAt k` 的前 `4` 格就是零块（`z0` 标记把其余部分整体后移，`take 4` 只看到 `z0`）。 -/
theorem tapeAt_eq_zeros4_append (k : ℕ) :
    tapeAt k = scratchW 4 0 ++
      (symOf SG.z0 :: scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4) := by
  rw [scratchW_zero_eq_zeros4]
  simp [tapeAt, zeros4, List.replicate_succ]

/-- **一般负结果**：`0 < k < 16` 时，`C k` 不是写回相前置 `127 + tapeAt k`。 -/
theorem C_ne_lapEntry {k : ℕ} (hk0 : 0 < k) (hk : k < 16) : C k ≠ lapEntry k := by
  intro h
  have hright : (C k).right = tapeAt k := by
    have hh := congrArg (fun c : Cfg Q24 Alph => c.right) h
    simpa [C, lapEntry] using hh
  have hC : readScratchW ((C k).right) 4 = some k := by
    show readScratchW (scratchW 4 k ++ symOf SG.z0 ::
      (scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4)) 4 = some k
    exact readScratchW_read _ 4 k (by norm_num; omega)
  have hT : readScratchW (tapeAt k) 4 = some 0 := by
    rw [tapeAt_eq_zeros4_append]
    exact readScratchW_read _ 4 0 (by norm_num)
  rw [hright] at hC
  rw [hT] at hC
  injection hC with hv
  omega

/-- `k = 1` 的特例（表格里的第一行）。 -/
theorem C_one_ne_lapEntry_one : C 1 ≠ lapEntry 1 :=
  C_ne_lapEntry (by norm_num) (by norm_num)

/-- `k = 2` 的特例。 -/
theorem C_two_ne_lapEntry_two : C 2 ≠ lapEntry 2 :=
  C_ne_lapEntry (by norm_num) (by norm_num)

/-- `k = 3` 的特例。 -/
theorem C_three_ne_lapEntry_three : C 3 ≠ lapEntry 3 :=
  C_ne_lapEntry (by norm_num) (by norm_num)

/-! ## §4 枚举负结果：`k = 1,2,3` 在 `300` 步内无入口

形式是「要么状态不是 `127`，要么右带不是 `tapeAt k`」——不是「状态永远不是 `127`」
（后者为假，见 `state_127_occurs`）。 -/

/-- **核心负结果（`k = 1,2,3` 打包）**：`≤ 300` 步内没有任何时刻同时是
    `127` 与 `tapeAt (k+1)` 布局。 -/
theorem no_direct_entry_small : ∀ k : Fin 3, ∀ t : Fin 301,
    (realTM24.run t.val (C (k.val + 1))).state ≠ (Q24VsQ18.iota z127 : Q24)
      ∨ (realTM24.run t.val (C (k.val + 1))).right ≠ tapeAt (k.val + 1) := by
  decide

/-- `k = 1` 的展开形式（卡面要求的 `∀ t ≤ 300`）。 -/
theorem no_direct_entry_one : ∀ t : Fin 301,
    (realTM24.run t.val (C 1)).state ≠ (Q24VsQ18.iota z127 : Q24)
      ∨ (realTM24.run t.val (C 1)).right ≠ tapeAt 1 :=
  no_direct_entry_small ⟨0, by norm_num⟩

/-- `k = 2` 的展开形式。 -/
theorem no_direct_entry_two : ∀ t : Fin 301,
    (realTM24.run t.val (C 2)).state ≠ (Q24VsQ18.iota z127 : Q24)
      ∨ (realTM24.run t.val (C 2)).right ≠ tapeAt 2 :=
  no_direct_entry_small ⟨1, by norm_num⟩

/-- `k = 3` 的展开形式。 -/
theorem no_direct_entry_three : ∀ t : Fin 301,
    (realTM24.run t.val (C 3)).state ≠ (Q24VsQ18.iota z127 : Q24)
      ∨ (realTM24.run t.val (C 3)).right ≠ tapeAt 3 :=
  no_direct_entry_small ⟨2, by norm_num⟩

/-! ## §5 轨迹证据与落点表

### 5.1 `127` 确实会出现——但右带是 `C j`，不是 `tapeAt j` -/

/-- **`127` 出现（`k = 1`，`t = 34`）**：`C 1` 跑完一圈回到 `127`、落 `C 2`。 -/
theorem tail_one : realTM24.run 34 (C 1) = C 2 := by decide

/-- `t = 34` 的状态就是 `127`。 -/
theorem state_127_at_34 : (realTM24.run 34 (C 1)).state = (Q24VsQ18.iota z127 : Q24) := by
  rw [tail_one]; rfl

/-- 但 `t = 34` 的右带不是 `tapeAt 1`（它是 `C 2` 的右带）。 -/
theorem at_34_not_tapeAt : (realTM24.run 34 (C 1)).right ≠ tapeAt 1 := by
  rw [tail_one]; decide

/-- **卡面建议形式的反例**：`∃ t ≤ 300, state = 127` 为真（`t = 0` 就是）。
    「`∀ t, state ≠ 127`」因此不能作为负结果。 -/
theorem state_127_occurs : ∃ t : Fin 301,
    (realTM24.run t.val (C 1)).state = (Q24VsQ18.iota z127 : Q24) :=
  ⟨⟨0, by norm_num⟩, rfl⟩

/-- **`127` 时刻被完全枚举**：`0..300` 内 `C 1` 只在 `0, 34, 70, 106, 140, 174, 212, 250, 284`
    这 `9` 个时刻处于 `127`（与 `round24` 的圈长 `22 + lapCostW 4 j` 完全一致）。 -/
theorem orbit_one_127_times : ∀ t : Fin 301,
    (realTM24.run t.val (C 1)).state = (Q24VsQ18.iota z127 : Q24) →
      t.val ∈ [0, 34, 70, 106, 140, 174, 212, 250, 284] := by
  decide

/-- 上述时刻的前四个，落点配置是 `C 1 → C 2 → C 3 → C 4`。 -/
theorem orbit_one_layouts :
    realTM24.run 0 (C 1) = C 1
      ∧ realTM24.run 34 (C 1) = C 2
      ∧ realTM24.run 70 (C 1) = C 3
      ∧ realTM24.run 106 (C 1) = C 4 := by
  refine ⟨rfl, by decide, by decide, by decide⟩

/-- **`k = 0` 的入口唯一**：`t > 0` 的 `127` 时刻（`34, 68, 104, ...`）右带都不是 `tapeAt 0`。
    即「`k = 0` 存在入口」只在 `t = 0` 这一格成立。 -/
theorem no_entry_zero_after_zero : ∀ t : Fin 301, 0 < t.val →
    (realTM24.run t.val (C 0)).state ≠ (Q24VsQ18.iota z127 : Q24)
      ∨ (realTM24.run t.val (C 0)).right ≠ tapeAt 0 := by
  decide

/-- 对照：`C 0` 跑到 `22` 步时右带**确实**变成了 `tapeAt 1`，但状态是写回相出口 `WB 15`
    （`2015`），不是 `127`。所以「带面到 `tapeAt`」与「入口」是两件事。 -/
theorem tapeAt_one_at_22_from_C0 :
    (realTM24.run 22 (C 0)).right = tapeAt 1
      ∧ q24Code (realTM24.run 22 (C 0)).state = (2015 : ℕ) := by
  constructor <;> decide

/-! ### 5.2 落点表（`t = 22 / 50 / 255`，`k = 0..3`） -/

/-- 一行的观测量：`(状态码, 整带长, 偏移 6 的块读数, 右带长)`。 -/
def row (t k : ℕ) : ℕ × ℕ × Option ℕ × ℕ :=
  let c := realTM24.run t (C k)
  (q24Code c.state, (band24 c).length, readScratchW ((band24 c).drop 6) 4, c.right.length)

/-- `t = 22` 的表（写回相出口 `WB 15 = 2015`；块 `k+1`；右带 `17` 格）。 -/
theorem table_22 :
    ([row 22 0, row 22 1, row 22 2, row 22 3] : List (ℕ × ℕ × Option ℕ × ℕ))
      = [(2015, 18, some 1, 17), (2015, 18, some 2, 17),
         (2015, 18, some 3, 17), (2015, 18, some 4, 17)] := by
  decide

/-- `t = 50` 的表（写回相中段 `WB 14 = 2014`；右带开始变短）。 -/
theorem table_50 :
    ([row 50 0, row 50 1, row 50 2, row 50 3] : List (ℕ × ℕ × Option ℕ × ℕ))
      = [(2014, 18, some 2, 12), (2014, 18, some 3, 12),
         (2014, 18, some 4, 10), (2014, 18, some 5, 10)] := by
  decide

/-- `t = 255` 的表（`k = 0` 落 `WB 8`；`k = 1,2` 落 `WB 4`；`k = 3` 落 `WB 6`）。 -/
theorem table_255 :
    ([row 255 0, row 255 1, row 255 2, row 255 3] : List (ℕ × ℕ × Option ℕ × ℕ))
      = [(2008, 18, some 4, 9), (2004, 18, some 8, 13),
         (2004, 18, some 9, 13), (2006, 18, some 10, 11)] := by
  decide

/-! ### 5.3 不进 `132` -/

/-- **`255` 步内无死点**：`k ∈ {0,1,2,3}`、`t < 256`，状态从不等于 `ι 132`。
    这同时排除了「`C k` 也像 `Q18` 圈起点那样在 `129` 读空白、掉 `132`」的类比。 -/
theorem no_132_within_255 : ∀ k : Fin 4, ∀ t : Fin 256,
    (realTM24.run t.val (C k.val)).state ≠ dead24 := by
  decide

/-- 表里三个时刻的状态码都不是 `132`（`132` 是 `Q18` 域码，表里出现的是 `2004/2006/2008/2014/2015`）。 -/
theorem table_codes_ne_132 :
    (2008 : ℕ) ≠ 132 ∧ (2004 : ℕ) ≠ 132 ∧ (2006 : ℕ) ≠ 132
      ∧ (2014 : ℕ) ≠ 132 ∧ (2015 : ℕ) ≠ 132 := by
  decide

/-! ## §6 公理表 -/

#print axioms C_zero_eq_lapEntry
#print axioms entry_zero_hit
#print axioms C_ne_lapEntry
#print axioms C_one_ne_lapEntry_one
#print axioms no_direct_entry_small
#print axioms no_direct_entry_one
#print axioms no_direct_entry_two
#print axioms no_direct_entry_three
#print axioms tail_one
#print axioms state_127_at_34
#print axioms orbit_one_127_times
#print axioms orbit_one_layouts
#print axioms no_entry_zero_after_zero
#print axioms tapeAt_one_at_22_from_C0
#print axioms table_22
#print axioms table_50
#print axioms table_255
#print axioms no_132_within_255

end Q24LapEntryFromC
end PvsNP
