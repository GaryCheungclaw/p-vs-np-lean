import PvsNP.InterpBSeg2b
import PvsNP.MulVarBits

/-!
# L180 · `InlineSimSpecB_weak` 段 2c：`simCells` 位打包 ↔ `Blk4` 块 的接口

**不改任何已存在的 `.lean`。** 详见 `NOTES_L180_SEG2C.md`。

## 为什么单开一块（不能并进 2b）

段 2b 的 `transport` / `decode_commutes_transport` 是**块级**的（`List α` 上相邻两段交换），
它假定了「一个被模拟符号 = 带上一个格子」。但内层机 `sA.M` 的字母表是 `ΓH = Fin 10`，
而模拟器带子上的内层区只有**两种比特格**（段 2a 的 `bitEmbed : Bool ↪ Fin (m+2+B)`）。
所以两个 packing 不是同一个：

* **位级 packing** `simCells : G10 → (Fin (m+2+B))^4`：一个符号 ↦ **4 个比特格**
  （`MulVarBits.enc10` 的 4 格二值码，逐格换成 `bitEmbed`）；
* **块级对象** `Blk4`：**定长 4 格**的类型化块（长度信息在类型里，不存在「半块」）。

本文件交的是这两层之间的两向转换及其与 2b 搬运原语的交换图，外加段 2d 的
`copyIn`/`copyOut` 边界形状（**只给命题，不造双指针机**）。

## 诚实边界

* `unpack` 对**非法输入**（长度不是 4 的倍数、或块内出现非比特符号）**静默截断/出错**。
  本文件给了两条反例（`unpack_not_injective`、`unpack_truncates_tail`）说明
  `IsLegal` 这个前提**不是真空的**、不可省。
* 不含任何 `∃ TM, …` 的存在性；不含机器构造。
-/

namespace PvsNP
namespace InterpBSeg2c

open PvsNP.InterpBSeg2
open PvsNP.MulVarBits (enc10 dec10 dec10_enc10 enc10_length enc10_eq_four)

/-- `ΓH`（`= Fin 10`，被模拟机 `mulU`/`sA.M` 的字母表）。写成 abbrev 只为不引歧义
（仓库里 `HeadTM` / `HeadTM2` / `HeadTM3` 都叫 `ΓH`，三者定义都是 `Fin 10`）。 -/
abbrev G10 : Type := PvsNP.HeadTM3.ΓH

variable {m B : ℕ}

/-! ## §1 位级 packing：一个符号 ↦ 4 个比特格 -/

/-- `Option Bool` 格 → 比特：`some true ↦ true`，其余（含空白）`↦ false`。
（在 `enc10` 的像里只出现 `B0 = some false` 与 `B1 = some true`，故此处无损。） -/
def bOf : Option Bool → Bool
  | some true => true
  | _ => false

/-- **位级 packing** `simCells`：`ΓH` 的一个符号摊成 **4 个比特格**
（`enc10` 的 4 格二值码逐格嵌进段 2a 字母表的「位」区）。 -/
def simCells (g : G10) : List (Fin (altCount m B)) :=
  (enc10 g).map (fun c => bitEmbed (bOf c))

/-- 位打包是**定长 4**（块边界靠计数，不靠扫描）。 -/
theorem simCells_length (g : G10) : (simCells (m := m) (B := B) g).length = 4 := by
  unfold simCells
  rw [List.length_map, enc10_length]

/-- 位打包后可显式拆成 4 格（`Blk4` 的构造要用）。 -/
theorem simCells_eq_four (g : G10) :
    ∃ x0 x1 x2 x3 : Fin (altCount m B),
      simCells (m := m) (B := B) g = [x0, x1, x2, x3] := by
  obtain ⟨a, b, c, d, hE⟩ := enc10_eq_four g
  refine ⟨bitEmbed (bOf a), bitEmbed (bOf b), bitEmbed (bOf c), bitEmbed (bOf d), ?_⟩
  unfold simCells
  rw [hE]
  rfl

/-- 位打包的每一格都**落在位区**（不是原生符号格、不是标记格）。
段 2d 靠这条确认「内层区里只有比特」。 -/
theorem simCells_cells_are_bits (g : G10) :
    ∀ c ∈ simCells (m := m) (B := B) g, ∃ b : Bool, c = bitEmbed (m := m) (B := B) b := by
  intro c hc
  unfold simCells at hc
  obtain ⟨c', _, h⟩ := List.mem_map.mp hc
  exact ⟨bOf c', h.symm⟩

/-- 位区与原生符号区**不交**：位打包出来的格永远不是 `symEmbed` 的像。 -/
theorem simCells_ne_symEmbed (g : G10) (a : Fin m) :
    symEmbed (B := B) a ∉ simCells (m := m) (B := B) g := by
  intro hmem
  obtain ⟨b, hb⟩ := simCells_cells_are_bits (m := m) (B := B) g _ hmem
  exact symEmbed_ne_bitEmbed (m := m) (B := B) a b hb

/-- 比特格读回：`bitEmbed b` 的格内容解回 `some b`（走段 2a 的 `cellDecode`）。 -/
def cellBit (c : Fin (altCount m B)) : Option Bool :=
  match cellDecode c with
  | some (Sum.inr (Sum.inl b)) => some b
  | _ => none

theorem cellBit_bitEmbed (b : Bool) :
    cellBit (m := m) (B := B) (bitEmbed (m := m) (B := B) b) = some b := by
  unfold cellBit
  rw [cellDecode_bitEmbed]

/-- 一个块的解码：4 格 → `enc10` 形状 → `dec10` 回符号（非法块给 `none`）。 -/
def decBlk (blk : List (Fin (altCount m B))) : Option G10 :=
  dec10 (blk.map (fun c => cellBit (m := m) (B := B) c))

/-- 「`some` 抹掉 `bOf`」——`enc10` 的像只含 `B0`/`B1`，故恒等（10 个符号逐个判）。 -/
theorem map_some_bOf_enc10 (g : G10) :
    (enc10 g).map (fun c => some (bOf c)) = enc10 g := by
  revert g; decide

/-- 位打包后逐格读出 = `enc10`（把 `bitEmbed`/`cellBit` 这一嵌一解对消掉）。 -/
theorem map_cellBit_simCells (g : G10) :
    (simCells (m := m) (B := B) g).map (fun c => cellBit (m := m) (B := B) c) = enc10 g := by
  unfold simCells
  rw [List.map_map]
  rw [show (cellBit (m := m) (B := B) ∘ fun c => bitEmbed (bOf c))
        = (fun c => some (bOf c)) from by
      funext c; exact cellBit_bitEmbed (bOf c)]
  exact map_some_bOf_enc10 g

/-- **单块回读**：位打包后原样解回符号。 -/
theorem decBlk_simCells (g : G10) : decBlk (m := m) (B := B) (simCells g) = some g := by
  unfold decBlk
  rw [map_cellBit_simCells, dec10_enc10]

/-- 位打包**单射**：一个符号的 4 格唯一确定该符号。 -/
theorem simCells_injective :
    Function.Injective (simCells (m := m) (B := B) : G10 → List (Fin (altCount m B))) := by
  intro g h hgh
  have := congrArg (decBlk (m := m) (B := B)) hgh
  rw [decBlk_simCells, decBlk_simCells] at this
  exact Option.some.inj this

/-! ## §2 块级对象 `Blk4` 与两向转换 -/

/-- **块级对象**：定长 4 格。长度信息在类型里 ⇒ 「半块」不可表示。 -/
structure Blk4 (m B : ℕ) where
  c0 : Fin (altCount m B)
  c1 : Fin (altCount m B)
  c2 : Fin (altCount m B)
  c3 : Fin (altCount m B)

namespace Blk4

/-- 块 → 4 格列表。 -/
def toCells (b : Blk4 m B) : List (Fin (altCount m B)) := [b.c0, b.c1, b.c2, b.c3]

/-- 4 格列表 → 块（**恰好 4 格才成功**，否则 `none`）。 -/
def ofCells : List (Fin (altCount m B)) → Option (Blk4 m B)
  | [a, b, c, d] => some ⟨a, b, c, d⟩
  | _ => none

/-- 往返（块 → 格 → 块）。 -/
theorem ofCells_toCells (b : Blk4 m B) : ofCells b.toCells = some b := by
  cases b with
  | mk a b c d => rfl

/-- 往返（合法域：格 → 块 → 格 逐字还原）。 -/
theorem toCells_ofCells {l : List (Fin (altCount m B))} {b : Blk4 m B}
    (h : ofCells l = some b) : b.toCells = l := by
  cases l with
  | nil => simp [ofCells] at h
  | cons x l1 =>
    cases l1 with
    | nil => simp [ofCells] at h
    | cons y l2 =>
      cases l2 with
      | nil => simp [ofCells] at h
      | cons z l3 =>
        cases l3 with
        | nil => simp [ofCells] at h
        | cons w l4 =>
          cases l4 with
          | nil =>
            simp only [ofCells, Option.some.injEq] at h
            subst h
            rfl
          | cons v l5 => simp [ofCells] at h

/-- 块由 4 格唯一确定（`ofCells` 在像上单射）。 -/
theorem toCells_injective {b b' : Blk4 m B} (h : b.toCells = b'.toCells) : b = b' := by
  have h1 : ofCells b.toCells = ofCells b'.toCells := by rw [h]
  rwa [ofCells_toCells, ofCells_toCells, Option.some.injEq] at h1

end Blk4

/-- 定长 4 的列表被 4 个 `getD` 还原（`getD` 的通用版本，供 `simBlk` 用）。 -/
theorem getD_four {α : Type} (l : List α) (d : α) (h : l.length = 4) :
    [l.getD 0 d, l.getD 1 d, l.getD 2 d, l.getD 3 d] = l := by
  cases l with
  | nil => simp at h
  | cons a l1 =>
    cases l1 with
    | nil => simp at h
    | cons b l2 =>
      cases l2 with
      | nil => simp at h
      | cons c l3 =>
        cases l3 with
        | nil => simp at h
        | cons d' l4 =>
          cases l4 with
          | nil => rfl
          | cons e l5 => simp at h

/-- **单格 → 块**：把一个符号的 4 个比特格装进定长块。 -/
def simBlk (g : G10) : Blk4 m B where
  c0 := (simCells (m := m) (B := B) g).getD 0 (bitEmbed false)
  c1 := (simCells (m := m) (B := B) g).getD 1 (bitEmbed false)
  c2 := (simCells (m := m) (B := B) g).getD 2 (bitEmbed false)
  c3 := (simCells (m := m) (B := B) g).getD 3 (bitEmbed false)

/-- 块级打包与位级打包**逐字一致**（`getD` 因定长 4 而恰好取出 4 格）。 -/
theorem simBlk_toCells (g : G10) :
    (simBlk (m := m) (B := B) g).toCells = simCells (m := m) (B := B) g := by
  simp only [Blk4.toCells, simBlk]
  exact getD_four _ _ (simCells_length g)

/-- 块级解码。 -/
def decBlk4 (b : Blk4 m B) : Option G10 :=
  decBlk (m := m) (B := B) b.toCells

theorem decBlk4_simBlk (g : G10) : decBlk4 (m := m) (B := B) (simBlk g) = some g := by
  unfold decBlk4
  rw [simBlk_toCells, decBlk_simCells]

/-! ## §3 整带 `pack` / `unpack` -/

/-- **整带位打包**：符号串 ↦ 比特格串（每符号 4 格）。 -/
def pack : List G10 → List (Fin (altCount m B))
  | [] => []
  | g :: gs => simCells (m := m) (B := B) g ++ pack gs

/-- **格数账**：打包后格数恰为 `4 × 原格数`（常数 `4`，空间不爆）。 -/
theorem pack_length (t : List G10) : (pack (m := m) (B := B) t).length = 4 * t.length := by
  induction t with
  | nil => rfl
  | cons g gs ih =>
      simp only [pack, List.length_append, simCells_length, List.length_cons, ih]
      omega

/-- 格数上界（2b 的预算形状 `≤ C·(原格数+1)`，此处 `C = 4`）。 -/
theorem pack_length_le (t : List G10) :
    (pack (m := m) (B := B) t).length ≤ 4 * (t.length + 1) := by
  rw [pack_length]; omega

/-- 打包与拼接交换。 -/
theorem pack_append (u v : List G10) :
    pack (m := m) (B := B) (u ++ v) = pack u ++ pack v := by
  induction u with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, pack, ih, List.append_assoc]

/-- **整带解包**：4 格一组解回符号；尾部不足 4 格的残块**静默丢弃**（见 §3.2 反例）。 -/
def unpack : List (Fin (altCount m B)) → Option (List G10)
  | c0 :: c1 :: c2 :: c3 :: rest =>
      (decBlk (m := m) (B := B) [c0, c1, c2, c3]).bind
        (fun g => (unpack rest).map (List.cons g))
  | _ => some []

/-- **往返一致（主定理）**：`unpack ∘ pack = some`，无任何前提。 -/
theorem unpack_pack (t : List G10) : unpack (m := m) (B := B) (pack t) = some t := by
  induction t with
  | nil => rfl
  | cons g gs ih =>
      obtain ⟨c0, c1, c2, c3, hS⟩ := simCells_eq_four (m := m) (B := B) g
      have hpk : pack (m := m) (B := B) (g :: gs) = c0 :: c1 :: c2 :: c3 :: pack gs := by
        simp [pack, hS]
      have hstep : unpack (m := m) (B := B) (c0 :: c1 :: c2 :: c3 :: pack gs)
          = (decBlk (m := m) (B := B) [c0, c1, c2, c3]).bind
              (fun g' => (unpack (m := m) (B := B) (pack gs)).map (List.cons g')) := rfl
      rw [hpk, hstep]
      have hd : decBlk (m := m) (B := B) [c0, c1, c2, c3] = some g := by
        rw [← hS]; exact decBlk_simCells g
      rw [hd, ih]
      rfl

/-- 打包单射（由往返一致推出）。 -/
theorem pack_injective :
    Function.Injective (pack (m := m) (B := B) : List G10 → List (Fin (altCount m B))) := by
  intro u v h
  have := congrArg (unpack (m := m) (B := B)) h
  rwa [unpack_pack, unpack_pack, Option.some.injEq] at this

/-! ### §3.1 与段 2b 搬运原语交换（搬运不破坏 packing） -/

/-- **搬运不破坏 packing**：先搬后打包 = 先打包后搬。 -/
theorem pack_transport (u v : List G10) :
    pack (m := m) (B := B) (InterpBSeg2b.transport u v)
      = InterpBSeg2b.transport (pack (m := m) (B := B) u) (pack (m := m) (B := B) v) := by
  unfold InterpBSeg2b.transport
  rw [pack_append]

/-- **解码侧**：打包带上搬运后再解包 = 被模拟机上的搬运。 -/
theorem unpack_transport (u v : List G10) :
    unpack (m := m) (B := B)
        (InterpBSeg2b.transport (pack (m := m) (B := B) u) (pack (m := m) (B := B) v))
      = some (InterpBSeg2b.transport u v) := by
  rw [← pack_transport]
  exact unpack_pack _

/-- **单格搬运**：一格推到段尾（`rot1`）在打包带上 = **一个整块**推出段尾
（块级对应物是 `transport (simCells g) (pack t)`，不是把单个格 `rot1`）。 -/
theorem pack_rot1 (g : G10) (t : List G10) :
    pack (m := m) (B := B) (InterpBSeg2b.rot1 g t)
      = InterpBSeg2b.transport (simCells (m := m) (B := B) g) (pack t) := by
  rw [InterpBSeg2b.rot1, pack_append, InterpBSeg2b.transport]
  simp [pack]

/-- 搬运步数账（直接吃 2b）：打包后段的搬运步数 `≤ 2·(块数+1)`。 -/
theorem pack_transportSteps_le (t u : List G10) :
    InterpBSeg2b.transportSteps (pack (m := m) (B := B) t).length
      ≤ 2 * ((InterpBSeg2b.transport (pack (m := m) (B := B) t)
            (pack (m := m) (B := B) u)).length + 1) :=
  InterpBSeg2b.transportSteps_le _ _

/-! ### §3.2 合法域与两条反例（说明前提不真空） -/

/-- **合法域**：恰好是某个符号串的位打包。 -/
def IsLegal (l : List (Fin (altCount m B))) : Prop := ∃ t : List G10, l = pack t

theorem pack_isLegal (t : List G10) : IsLegal (m := m) (B := B) (pack t) := ⟨t, rfl⟩

/-- 合法域上解包成功且是右逆。 -/
theorem isLegal_unpack {l : List (Fin (altCount m B))} (h : IsLegal (m := m) (B := B) l) :
    ∃ t : List G10, unpack (m := m) (B := B) l = some t := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, unpack_pack t⟩

/-- **反例 1**：`unpack` **不是单射**——非法输入（不足 4 格的残块）全被吞成 `some []`。 -/
theorem unpack_not_injective :
    ∃ x y : List (Fin (altCount m B)),
      x ≠ y ∧ unpack (m := m) (B := B) x = unpack (m := m) (B := B) y := by
  refine ⟨[bitEmbed true], [bitEmbed false], ?_, rfl⟩
  intro h
  have hhead : bitEmbed (m := m) (B := B) true = bitEmbed false := (List.cons.inj h).1
  exact absurd (bitEmbed_injective hhead) (by decide)

/-- **反例 2**：非法输入（4 格块后多挂 1 格）被**静默截断**，
解出来的长度与原格数不对应 ⇒ `IsLegal` 假设不可省。 -/
theorem unpack_truncates_tail (g : G10) :
    unpack (m := m) (B := B) (simCells (m := m) (B := B) g ++ [bitEmbed true])
      = some [g] := by
  obtain ⟨c0, c1, c2, c3, hS⟩ := simCells_eq_four (m := m) (B := B) g
  rw [hS]
  show unpack (m := m) (B := B)
        (c0 :: c1 :: c2 :: c3 :: [bitEmbed (m := m) (B := B) true]) = some [g]
  have hstep : unpack (m := m) (B := B)
        (c0 :: c1 :: c2 :: c3 :: [bitEmbed (m := m) (B := B) true])
      = (decBlk (m := m) (B := B) [c0, c1, c2, c3]).bind
          (fun g' => (unpack (m := m) (B := B) [bitEmbed true]).map (List.cons g')) := rfl
  rw [hstep]
  have hd : decBlk (m := m) (B := B) [c0, c1, c2, c3] = some g := by
    rw [← hS]; exact decBlk_simCells g
  rw [hd]
  rfl

/-! ## §4 段 2d 的边界条件接口（只给命题，不实现双指针机） -/

/-- **`copyIn` 的输入形状**：外层带交给内层区的那一段，必须**恰好是某个 `t` 的位打包**。
2d 的机器只需做到「从带内某段读出这串格」这一步，正确性不必再证。 -/
def CopyInSpec (t : List G10) (seg : List (Fin (altCount m B))) : Prop := seg = pack t

/-- **`copyOut` 的输出形状**：内层区写回外层带的段，同样必须是 `pack t`。 -/
def CopyOutSpec (t : List G10) (seg : List (Fin (altCount m B))) : Prop := seg = pack t

/-- 输入形状 ⇒ 解包成功（2d 拿到 `some t` 就能继续跑被模拟机）。 -/
theorem copyIn_unpack {t : List G10} {seg : List (Fin (altCount m B))}
    (h : CopyInSpec (m := m) (B := B) t seg) : unpack (m := m) (B := B) seg = some t := by
  unfold CopyInSpec at h
  rw [h]
  exact unpack_pack t

/-- 输出形状的**可实现性**：对任意 `t` 都存在满足 `CopyOutSpec` 的段（就是 `pack t`）。 -/
theorem copyOut_exists (t : List G10) :
    ∃ seg : List (Fin (altCount m B)),
      CopyOutSpec (m := m) (B := B) t seg
        ∧ unpack (m := m) (B := B) seg = some t :=
  ⟨pack t, rfl, unpack_pack t⟩

/-- 进出形状**互逆**：`copyOut` 写出的段正好能被 `copyIn` 读回同一个 `t`。 -/
theorem copyInOut_roundtrip (t : List G10) :
    CopyInSpec (m := m) (B := B) t (pack t) ∧ CopyOutSpec (m := m) (B := B) t (pack t) :=
  ⟨rfl, rfl⟩

/-- 2d 的**长度/块账**：一次 `copyIn`/`copyOut` 的段长恰 `4 × |t|`，
故搬运预算按 2b 的 `≤ 2·(块数+1)` 走，不需要新常数。 -/
theorem copy_seg_length (t : List G10) :
    (pack (m := m) (B := B) t).length = 4 * t.length
      ∧ InterpBSeg2b.transportSteps (pack (m := m) (B := B) t).length
          ≤ 2 * ((InterpBSeg2b.transport (pack (m := m) (B := B) t)
                (pack (m := m) (B := B) t)).length + 1) :=
  ⟨pack_length t, pack_transportSteps_le t t⟩

/-! ## §5 汇总 -/

/-- **段 2c 的总交付（一处拿全）**，段 2d 直接吃：

1. 位打包定长 4 + 单射 + 每格都是位区格；
2. 单块/块级往返（`Blk4.ofCells ∘ toCells = some`、`decBlk4 ∘ simBlk = some`）；
3. 整带往返、格数账、打包单射；
4. 与 2b 搬运原语的交换图（`transport` 与 `rot1` 两条）；
5. 合法域上的解包成功（`IsLegal → ∃ t, unpack l = some t`）。 -/
theorem seg2c_summary :
    (∀ g : G10, (simCells (m := m) (B := B) g).length = 4)
    ∧ Function.Injective (simCells (m := m) (B := B) : G10 → List (Fin (altCount m B)))
    ∧ (∀ (g : G10) (c : Fin (altCount m B)), c ∈ simCells (m := m) (B := B) g →
        ∃ b : Bool, c = bitEmbed (m := m) (B := B) b)
    ∧ (∀ b : Blk4 m B, Blk4.ofCells b.toCells = some b)
    ∧ (∀ g : G10, decBlk4 (m := m) (B := B) (simBlk g) = some g)
    ∧ (∀ t : List G10, unpack (m := m) (B := B) (pack t) = some t)
    ∧ (∀ t : List G10, (pack (m := m) (B := B) t).length = 4 * t.length)
    ∧ Function.Injective (pack (m := m) (B := B) : List G10 → List (Fin (altCount m B)))
    ∧ (∀ u v : List G10, pack (m := m) (B := B) (InterpBSeg2b.transport u v)
        = InterpBSeg2b.transport (pack (m := m) (B := B) u) (pack (m := m) (B := B) v))
    ∧ (∀ u v : List G10, unpack (m := m) (B := B)
        (InterpBSeg2b.transport (pack (m := m) (B := B) u) (pack (m := m) (B := B) v))
        = some (InterpBSeg2b.transport u v))
    ∧ (∀ (l : List (Fin (altCount m B))), IsLegal (m := m) (B := B) l →
        ∃ t : List G10, unpack (m := m) (B := B) l = some t) :=
  ⟨fun g => simCells_length g,
   simCells_injective,
   fun g c hc => simCells_cells_are_bits g c hc,
   fun b => Blk4.ofCells_toCells b,
   fun g => decBlk4_simBlk g,
   fun t => unpack_pack t,
   fun t => pack_length t,
   pack_injective,
   fun u v => pack_transport u v,
   fun u v => unpack_transport u v,
   fun _ h => isLegal_unpack h⟩

end InterpBSeg2c
end PvsNP

#print axioms PvsNP.InterpBSeg2c.simCells_length
#print axioms PvsNP.InterpBSeg2c.cellBit_bitEmbed
#print axioms PvsNP.InterpBSeg2c.decBlk_simCells
#print axioms PvsNP.InterpBSeg2c.simCells_injective
#print axioms PvsNP.InterpBSeg2c.Blk4.ofCells_toCells
#print axioms PvsNP.InterpBSeg2c.Blk4.toCells_ofCells
#print axioms PvsNP.InterpBSeg2c.simBlk_toCells
#print axioms PvsNP.InterpBSeg2c.decBlk4_simBlk
#print axioms PvsNP.InterpBSeg2c.pack_length
#print axioms PvsNP.InterpBSeg2c.unpack_pack
#print axioms PvsNP.InterpBSeg2c.pack_injective
#print axioms PvsNP.InterpBSeg2c.pack_transport
#print axioms PvsNP.InterpBSeg2c.unpack_transport
#print axioms PvsNP.InterpBSeg2c.pack_rot1
#print axioms PvsNP.InterpBSeg2c.unpack_not_injective
#print axioms PvsNP.InterpBSeg2c.unpack_truncates_tail
#print axioms PvsNP.InterpBSeg2c.copyIn_unpack
#print axioms PvsNP.InterpBSeg2c.copyOut_exists
#print axioms PvsNP.InterpBSeg2c.seg2c_summary
