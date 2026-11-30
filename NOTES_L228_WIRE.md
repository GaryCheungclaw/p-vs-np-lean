# L228 · `Fin 4` 层 ↔ 目标字母表的接驳：`blockCode` + 5′→6′ 带形路由

**文件**：`PvsNP/MulVarBlockSim4Wire.lean`（新，不改任何已存在 `.lean`）
**namespace**：`PvsNP.BlockSim4Wire`
**gate**：`lake env lean PvsNP/MulVarBlockSim4Wire.lean` → `EXIT=0`，零 `sorry`。
**公理**：`⊆ {propext, Classical.choice, Quot.sound}`（见文件尾 `#print axioms`）。

## 做了什么

1. **接驳映射 `blockCode : Fin 4 → Fin (altCount m B)`**（需 `B2 : 2 ≤ B`）：

   | 源 | 目标 | 下标 |
   |---|---|---|
   | `sL = 0` | `wmL`（`markEmbed ⟨0,·⟩`） | `m + 2` |
   | `sR = 1` | `wmR` | `m + 3` |
   | `sZ = 2` | `bitEmbed false` | `m` |
   | `sO = 3` | `bitEmbed true` | `m + 1` |

   * `blockCode_sL/_sR/_sZ/_sO`：四像逐字（`rfl`）。
   * `blockCode_sL_val … blockCode_sO_val`：四像的精确下标。
   * `blockCode_injective`：单射（`fin_cases` + 下标互异 + `omega`；`B ≥ 2` 保证 `m+3 < altCount m B`）。
   * `band_vals_in_range`：带形四个必需值**全在像里** ← 这正是 L218 `no_band_with_content`
     卡死的地方，现在正面给出四个原像 `sL/sR/sZ/sO`。

2. **位格原像 + `pack` 位编码**：
   * `bitPre : Bool → Fin 4`（`false↦sZ, true↦sO`）+ `blockCode_bitPre`、`map_blockCode_bitPre`。
   * `simCells_eq_map_bitEmbed`：Seg2c `simCells g = ((enc10 g).map bOf).map bitEmbed`。
   * `pack_eq_map_bitEmbed`：`pack t` 逐字 = 一串 `bitEmbed`（⇒ 内容段全落在位区）。
   * `pack_is_bit_coded`：`∃ bs : List Bool, bs.map bitEmbed = pack t`（**无条件**）。

3. **`encList4` 逐块接驳**：
   * `encList4_map_blockCode`：`(encList4 e l).map blockCode = l.flatMap (fun g => (e g).toList.map blockCode)`。
   * `constBlk` + `encList4_constBlk_map`：常值块特化（每块四格同值 ⇒ 逐格转写）。

4. **5′→6′ 路由（`Fin 4` 层）**：
   * `routeStepWrite_bits`：`∃ l, l.map blockCode = wmL :: bs.map bitEmbed ++ wmR :: tl.map blockCode`
     —— **无任何非空前提**。
   * `routeStepWrite_block`：`∃ l, l.map blockCode = wmL :: pack t ++ wmR :: tl'.map blockCode`
     —— `pack t` **非空/含两种位格也成立**（L218 证否的方向，靠 4 符号字母表绕开）。
   * `routeStepWrite_block_nil`：真 6′ 带（尾 `[]`）`wmL :: pack t ++ [wmR]`，**无条件**。
   * `map_blockCode_injective` / `routeStepWrite_block_unique`：路由源**唯一**。
   * `blockCode_ι4`：与 L225 的 `ι4 = refl` 平凡交换（留接口）。

## 诚实边界（重要）

* 内容段 `pack t` **总**在像里（`pack_is_bit_coded`，无前提）——这是本卡的真内容。
* 环境尾 `tl` 若含**原生符号格** `symEmbed`（值 `< m`）则不在像里；`routeStepWrite_block`
  因此把尾写成 `tl'.map blockCode`（即尾也须来自四符号）。6′ 真带以 `wmR` 收尾，
  对应无条件的 `routeStepWrite_block_nil`。
* 本卡只做「转录映射 + 带形对齐」；**不**声称 `blockSim4` 整机 `run` 已走通
  （那是后续把 §5 的路由接到 `blockSim_run` 上的事）。

## 环境坑（记一笔）

在 `namespace PvsNP` 内部，非限定名 `simCells` 会解析到 **`PvsNP.simCells`（数值占用界，`ℕ→ℕ→ℕ→ℕ`）**，
压过 `open PvsNP.InterpBSeg2c` 的位打包 `simCells`（`G10 → List (Fin …)`）。
⇒ 本文件一律写限定名 `InterpBSeg2c.simCells / .pack / .bOf / .G10`、`MulVarBits.enc10`。
另：`InterpBSeg2c` 的 olean 存在；`MulVarBlockSim4Edge` 的 olean 用
`lake env lean -o .lake/build/lib/lean/PvsNP/MulVarBlockSim4Edge.olean …` 补编（`EXIT=0`）。
