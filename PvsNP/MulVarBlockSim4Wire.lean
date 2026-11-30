import PvsNP.MulVarBlockSim4Edge
import PvsNP.InterpBSeg2c
import PvsNP.InterpBMachineWrite
import PvsNP.InterpBAlphabetWiden

/-!
# L228 · `Fin 4` 层与目标字母表的接驳：`blockCode` 与 5′→6′ 带形路由

新文件（不改任何已存在 `.lean`），namespace `PvsNP.BlockSim4Wire`。

## 背景

* L218 `no_band_with_content`：5′→6′ 路由
  `l.map ι = wmL :: pack t ++ wmR :: tl` 在 `pack t` 非空（同时含 `bitEmbed false`
  与 `bitEmbed true`）时，对 **任何** `ι : Option Bool → Γ` 都**拼不出**带形 ——
  需要 4 个互异格值，源字母表 `Option Bool` 只有 3 个元素。
* L220 `widen_verdict`：把源字母表扩到 4 符号（`m, m+1, m+2, m+3`）后**够用**。
* L225 `ι4 := refl`：`Fin 4` 层四符号 `sL/sR/sZ/sO` 穷尽且两两互异（下界恰为 4）。

本卡把「够用」落成**具体的接驳映射**并在 `Fin 4` 层给出带形路由的**存在性**。

## 交什么

| 名字 | 内容 |
|---|---|
| `blockCode` | `Fin 4 → Fin (altCount m B)`：`sL ↦ wmL (=m+2)`、`sR ↦ wmR (=m+3)`、`sZ ↦ bitEmbed false (=m)`、`sO ↦ bitEmbed true (=m+1)` |
| `blockCode_sL_val` … `blockCode_sO_val` | 四个像的**精确下标** `m+2 / m+3 / m / m+1` |
| `blockCode_injective` | `blockCode` **单射**（四值互异，`B ≥ 2` 保证 `m+3 < altCount m B`） |
| `band_vals_in_range` | 带形四个必需值**都在像里**（正面顶掉 L218 的证否） |
| `bitPre` / `blockCode_bitPre` | 位格的原像：`false ↦ sZ`、`true ↦ sO` |
| `pack_eq_map_bitEmbed` | `pack t` 逐字 = 一串 `bitEmbed`（⇒ `pack t` 的所有格都是位格） |
| `pack_is_bit_coded` | `∃ bs : List Bool, bs.map bitEmbed = pack t`（带内容必在像内） |
| `encList4_map_blockCode` | **逐块**：`encList4` 后过 `blockCode` = 各块拍平后再过 `blockCode` |
| `encList4_constBlk_map` | 常值块特化（源符号 = 格值，逐格转写） |
| `routeStepWrite_bits` | 位串带的 5′→6′ 路由存在（无任何非空前提） |
| `routeStepWrite_block` | `pack t` 版路由：`∃ l : List (Fin 4), l.map blockCode = wmL :: pack t ++ wmR :: tl'`（`tl'` 为环境尾，须在像里） |
| `routeStepWrite_block_nil` | 6′ 带（尾 `[]`）**无条件**路由存在 |
| `map_blockCode_injective` / `routeStepWrite_block_unique` | 路由源**唯一**（单射 ⇒ `List.map` 单射） |

## 诚实边界

* `pack t` 这一**内容段**永远在 `blockCode` 像里（`pack_is_bit_coded`），这正是 L218 卡住的地方，
  现在没有前提。
* 环境尾 `tl` 若含**原生符号格**（`symEmbed`，值 `< m`）则不在像里；故 `routeStepWrite_block`
  的尾取一组**已在像里**的源格 `tl'`（`tl = tl'.map blockCode`）。6′ 的真带以 `wmR` 收尾，
  对应 `routeStepWrite_block_nil`，**无条件**。
* 本卡只做「转录映射 + 带形对齐」这一层；它**不**声称 `blockSim4` 的整机 `run` 已走通。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace BlockSim4Wire

open PvsNP.TM
open PvsNP.BlockSim4
open PvsNP.InterpBSeg2
open PvsNP.InterpBSeg2c
open PvsNP.InterpBMachineWrite
open PvsNP.MulVarBits (enc10)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m B : ℕ}

/-! ## §1 接驳映射 `blockCode : Fin 4 → Fin (altCount m B)` -/

/-- 四符号块码：`sL ↦ wmL`、`sR ↦ wmR`、`sZ ↦ 位 false`、`sO ↦ 位 true`。
（`sL = 0`、`sR = 1`、`sZ = 2`、`sO = 3`。） -/
def blockCode (B2 : 2 ≤ B) (i : Fin 4) : Fin (altCount m B) :=
  match i.val with
  | 0 => wmL (m := m) (B := B) B2
  | 1 => wmR (m := m) (B := B) B2
  | 2 => bitEmbed (m := m) (B := B) false
  | _ => bitEmbed (m := m) (B := B) true

@[simp] theorem blockCode_sL (B2 : 2 ≤ B) :
    blockCode (m := m) (B := B) B2 sL = wmL (m := m) (B := B) B2 := rfl

@[simp] theorem blockCode_sR (B2 : 2 ≤ B) :
    blockCode (m := m) (B := B) B2 sR = wmR (m := m) (B := B) B2 := rfl

@[simp] theorem blockCode_sZ (B2 : 2 ≤ B) :
    blockCode (m := m) (B := B) B2 sZ = bitEmbed (m := m) (B := B) false := rfl

@[simp] theorem blockCode_sO (B2 : 2 ≤ B) :
    blockCode (m := m) (B := B) B2 sO = bitEmbed (m := m) (B := B) true := rfl

/-- `sL` 的像下标：`m + 2`（= `wmL`）。 -/
theorem blockCode_sL_val (B2 : 2 ≤ B) :
    (blockCode (m := m) (B := B) B2 sL).val = m + 2 := rfl

/-- `sR` 的像下标：`m + 3`（= `wmR`）。 -/
theorem blockCode_sR_val (B2 : 2 ≤ B) :
    (blockCode (m := m) (B := B) B2 sR).val = m + 3 := by
  show (wmR (m := m) (B := B) B2).val = m + 3
  simp [wmR, markEmbed]

/-- `sZ` 的像下标：`m`（= 位 `false`）。 -/
theorem blockCode_sZ_val (B2 : 2 ≤ B) :
    (blockCode (m := m) (B := B) B2 sZ).val = m := rfl

/-- `sO` 的像下标：`m + 1`（= 位 `true`）。 -/
theorem blockCode_sO_val (B2 : 2 ≤ B) :
    (blockCode (m := m) (B := B) B2 sO).val = m + 1 := rfl

/-- **单射**：四值 `m+2, m+3, m, m+1` 两两互异（`B ≥ 2` ⇒ 全落在 `altCount m B` 内）。 -/
theorem blockCode_injective (B2 : 2 ≤ B) :
    Function.Injective (blockCode (m := m) (B := B) B2) := by
  intro i j h
  have hv := congrArg Fin.val h
  fin_cases i <;> fin_cases j <;>
    simp [blockCode, wmL, wmR, markEmbed, bitEmbed] at hv ⊢ <;> omega

/-- **带形四个必需值都在像里**：正面顶掉 L218 `no_band_with_content` 的三符号证否。 -/
theorem band_vals_in_range (B2 : 2 ≤ B) :
    (∃ i, blockCode (m := m) (B := B) B2 i = wmL (m := m) (B := B) B2)
      ∧ (∃ i, blockCode (m := m) (B := B) B2 i = wmR (m := m) (B := B) B2)
      ∧ (∃ i, blockCode (m := m) (B := B) B2 i = bitEmbed (m := m) (B := B) false)
      ∧ (∃ i, blockCode (m := m) (B := B) B2 i = bitEmbed (m := m) (B := B) true) :=
  ⟨⟨sL, blockCode_sL B2⟩, ⟨sR, blockCode_sR B2⟩,
   ⟨sZ, blockCode_sZ B2⟩, ⟨sO, blockCode_sO B2⟩⟩

/-! ## §2 位格的原像 `bitPre` -/

/-- 位格的原像：`false ↦ sZ`、`true ↦ sO`。 -/
def bitPre : Bool → Fin 4
  | false => sZ
  | true => sO

/-- `bitPre` 是 `bitEmbed` 在 `blockCode` 下的原像。 -/
@[simp] theorem blockCode_bitPre (B2 : 2 ≤ B) (b : Bool) :
    blockCode (m := m) (B := B) B2 (bitPre b) = bitEmbed (m := m) (B := B) b := by
  cases b <;> rfl

/-- 位串经 `bitPre` 再经 `blockCode` 复原为 `bitEmbed` 串。 -/
theorem map_blockCode_bitPre (B2 : 2 ≤ B) (bs : List Bool) :
    (bs.map bitPre).map (blockCode (m := m) (B := B) B2)
      = bs.map (bitEmbed (m := m) (B := B)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [blockCode_bitPre B2, ih]

/-! ## §3 `pack` 的位编码：`pack t` 的所有格都是 `bitEmbed` -/

/-- `simCells` 逐字 = `enc10` 取比特后再 `bitEmbed`。 -/
theorem simCells_eq_map_bitEmbed (g : InterpBSeg2c.G10) :
    InterpBSeg2c.simCells (m := m) (B := B) g
      = ((MulVarBits.enc10 g).map InterpBSeg2c.bOf).map (bitEmbed (m := m) (B := B)) := by
  unfold InterpBSeg2c.simCells
  rw [List.map_map]
  rfl

/-- `pack t` 逐字 = 一串 `bitEmbed`（内容段的格全落在位区）。 -/
theorem pack_eq_map_bitEmbed (t : List InterpBSeg2c.G10) :
    InterpBSeg2c.pack (m := m) (B := B) t
      = (t.flatMap (fun g => (MulVarBits.enc10 g).map InterpBSeg2c.bOf)).map (bitEmbed (m := m) (B := B)) := by
  induction t with
  | nil => rfl
  | cons g gs ih =>
      have hstep : InterpBSeg2c.pack (m := m) (B := B) (g :: gs)
          = InterpBSeg2c.simCells (m := m) (B := B) g
              ++ InterpBSeg2c.pack (m := m) (B := B) gs := rfl
      rw [hstep, simCells_eq_map_bitEmbed (m := m) (B := B) g, ih]
      simp [List.flatMap_cons, List.map_append]

/-- **内容段必在像内**：`pack t` 有一串位原像。 -/
theorem pack_is_bit_coded (t : List InterpBSeg2c.G10) :
    ∃ bs : List Bool, bs.map (bitEmbed (m := m) (B := B)) = InterpBSeg2c.pack (m := m) (B := B) t :=
  ⟨t.flatMap (fun g => (MulVarBits.enc10 g).map InterpBSeg2c.bOf), (pack_eq_map_bitEmbed (m := m) (B := B) t).symm⟩

/-! ## §4 `encList4` 逐块转写（块层接驳） -/

/-- **逐块**：`encList4` 后过 `blockCode` = 各块拍平后再过 `blockCode`。 -/
theorem encList4_map_blockCode {Γ : Type} (B2 : 2 ≤ B) (e : Γ → Blk4f) (l : List Γ) :
    (encList4 e l).map (blockCode (m := m) (B := B) B2)
      = l.flatMap (fun g => (e g).toList.map (blockCode (m := m) (B := B) B2)) := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
      simp only [encList4_cons, List.map_cons, List.flatMap_cons, Blk4f.toList]
      rw [ih]
      rfl

/-- 常值块：源符号直接当四格块（逐格转写要用）。 -/
def constBlk (g : Fin 4) : Blk4f := ⟨g, g, g, g⟩

@[simp] theorem constBlk_toList (g : Fin 4) : (constBlk g).toList = [g, g, g, g] := rfl

/-- 常值块特化：`encList4` 打出的每块四格同值，逐格过 `blockCode`。 -/
theorem encList4_constBlk_map (B2 : 2 ≤ B) (l : List (Fin 4)) :
    (encList4 constBlk l).map (blockCode (m := m) (B := B) B2)
      = l.flatMap (fun g =>
          [blockCode (m := m) (B := B) B2 g, blockCode (m := m) (B := B) B2 g,
           blockCode (m := m) (B := B) B2 g, blockCode (m := m) (B := B) B2 g]) := by
  rw [encList4_map_blockCode (m := m) (B := B) B2]
  simp [constBlk, Blk4f.toList]

/-! ## §5 5′→6′ 带形路由（`Fin 4` 层） -/

/-- **位串带的 5′→6′ 路由存在**（无任何非空前提）：给出 `Fin 4` 源格串，
使逐格 `blockCode` 恰为 `wmL :: bs.bitEmbed ++ wmR :: 尾`。 -/
theorem routeStepWrite_bits (B2 : 2 ≤ B) (bs : List Bool) (tl : List (Fin 4)) :
    ∃ l : List (Fin 4),
      l.map (blockCode (m := m) (B := B) B2)
        = wmL (m := m) (B := B) B2
            :: bs.map (bitEmbed (m := m) (B := B))
              ++ wmR (m := m) (B := B) B2
                :: tl.map (blockCode (m := m) (B := B) B2) := by
  refine ⟨sL :: (bs.map bitPre ++ sR :: tl), ?_⟩
  simp [List.map_append, map_blockCode_bitPre B2]

/-- **`pack t` 版 5′→6′ 路由**：即使 `pack t` 非空（含两种位格）也成立 ——
L218 证否的方向，靠 4 符号字母表绕开。尾 `tl'` 须是已在像里的源格串。 -/
theorem routeStepWrite_block (B2 : 2 ≤ B) (t : List InterpBSeg2c.G10) (tl' : List (Fin 4)) :
    ∃ l : List (Fin 4),
      l.map (blockCode (m := m) (B := B) B2)
        = wmL (m := m) (B := B) B2
            :: InterpBSeg2c.pack (m := m) (B := B) t
              ++ wmR (m := m) (B := B) B2
                :: tl'.map (blockCode (m := m) (B := B) B2) := by
  obtain ⟨bs, hbs⟩ := pack_is_bit_coded (m := m) (B := B) t
  obtain ⟨l, hl⟩ := routeStepWrite_bits (m := m) (B := B) B2 bs tl'
  exact ⟨l, by rw [hl, hbs]⟩

/-- **6′ 真带（尾 `[]`）无条件路由存在**。 -/
theorem routeStepWrite_block_nil (B2 : 2 ≤ B) (t : List InterpBSeg2c.G10) :
    ∃ l : List (Fin 4),
      l.map (blockCode (m := m) (B := B) B2)
        = wmL (m := m) (B := B) B2 :: InterpBSeg2c.pack (m := m) (B := B) t
            ++ [wmR (m := m) (B := B) B2] := by
  obtain ⟨l, hl⟩ := routeStepWrite_block (m := m) (B := B) B2 t []
  exact ⟨l, by simpa using hl⟩

/-! ## §6 路由源唯一（单射 ⇒ `List.map` 单射） -/

/-- `blockCode` 单射提升到表层。 -/
theorem map_blockCode_injective (B2 : 2 ≤ B) :
    Function.Injective
      (fun l : List (Fin 4) => l.map (blockCode (m := m) (B := B) B2)) := by
  intro l
  induction l with
  | nil =>
      intro l' h
      cases l' with
      | nil => rfl
      | cons b bs => simp at h
  | cons a as ih =>
      intro l' h
      cases l' with
      | nil => simp at h
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨h1, h2⟩ := h
          rw [blockCode_injective (m := m) (B := B) B2 h1, ih h2]

/-- 路由源唯一：同一带形只有一个 `Fin 4` 源格串。 -/
theorem routeStepWrite_block_unique (B2 : 2 ≤ B) {l l' : List (Fin 4)}
    (h : l.map (blockCode (m := m) (B := B) B2)
          = l'.map (blockCode (m := m) (B := B) B2)) : l = l' :=
  map_blockCode_injective (m := m) (B := B) B2 h

/-! ## §7 与 L225 `ι4` 的相容（`ι4 = refl`，平凡但留接口） -/

/-- `ι4 : Fin 4 ≃ Fin 4` 是恒等，故与 `blockCode` 交换。 -/
theorem blockCode_ι4 (B2 : 2 ≤ B) (i : Fin 4) :
    blockCode (m := m) (B := B) B2 (BlockSim4Edge.ι4 i)
      = blockCode (m := m) (B := B) B2 i := rfl

end BlockSim4Wire
end PvsNP

#print axioms PvsNP.BlockSim4Wire.blockCode_injective
#print axioms PvsNP.BlockSim4Wire.band_vals_in_range
#print axioms PvsNP.BlockSim4Wire.pack_is_bit_coded
#print axioms PvsNP.BlockSim4Wire.encList4_map_blockCode
#print axioms PvsNP.BlockSim4Wire.routeStepWrite_block
#print axioms PvsNP.BlockSim4Wire.routeStepWrite_block_nil
#print axioms PvsNP.BlockSim4Wire.routeStepWrite_block_unique
