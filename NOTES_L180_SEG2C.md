# NOTES_L180_SEG2C —— 段 2c：`simCells` 位打包 ↔ `Blk4` 块 的接口

文件：`PvsNP/InterpBSeg2c.lean`（新文件，未改任何已存在 `.lean`，未改 lakefile）
Gate：`lake env lean PvsNP/InterpBSeg2c.lean` ⇒ **EXIT=0，零 sorry / 零 admit，零 warning**
公理：全部定理 ⊆ `[propext, Classical.choice, Quot.sound]`（逐条 `#print axioms` 已附在文件尾）

## 交付（定理签名逐字）

§1 位级 packing

```lean
abbrev G10 : Type := PvsNP.HeadTM3.ΓH          -- = Fin 10
def bOf : Option Bool → Bool                    -- some true ↦ true，其余 ↦ false
def simCells (g : G10) : List (Fin (altCount m B))            -- = (enc10 g).map (bitEmbed ∘ bOf)
theorem simCells_length (g : G10) : (simCells (m:=m) (B:=B) g).length = 4
theorem simCells_eq_four (g : G10) : ∃ x0 x1 x2 x3, simCells g = [x0,x1,x2,x3]
theorem simCells_cells_are_bits (g) : ∀ c ∈ simCells g, ∃ b : Bool, c = bitEmbed b
theorem simCells_ne_symEmbed (g) (a : Fin m) : symEmbed a ∉ simCells g
def cellBit (c : Fin (altCount m B)) : Option Bool                        -- 走段 2a cellDecode
theorem cellBit_bitEmbed (b : Bool) : cellBit (bitEmbed b) = some b
def decBlk (blk : List (Fin (altCount m B))) : Option G10                 -- = dec10 (blk.map cellBit)
theorem map_some_bOf_enc10 (g) : (enc10 g).map (some ∘ bOf) = enc10 g    -- decide（10 符号）
theorem map_cellBit_simCells (g) : (simCells g).map cellBit = enc10 g
theorem decBlk_simCells (g : G10) : decBlk (simCells g) = some g
theorem simCells_injective : Function.Injective (simCells (m:=m) (B:=B))
```

§2 块级对象 `Blk4` + 两向转换

```lean
structure Blk4 (m B : ℕ) where c0 c1 c2 c3 : Fin (altCount m B)
def Blk4.toCells (b) : List (Fin (altCount m B))          -- [c0,c1,c2,c3]
def Blk4.ofCells : List (Fin (altCount m B)) → Option (Blk4 m B)   -- 恰好 4 格才有 some
theorem Blk4.ofCells_toCells (b) : ofCells b.toCells = some b
theorem Blk4.toCells_ofCells (h : ofCells l = some b) : b.toCells = l
theorem Blk4.toCells_injective (h : b.toCells = b'.toCells) : b = b'
theorem getD_four (h : l.length = 4) : [l.getD 0 d, l.getD 1 d, l.getD 2 d, l.getD 3 d] = l
def simBlk (g : G10) : Blk4 m B                            -- 4 个 getD 装块
theorem simBlk_toCells (g) : (simBlk g).toCells = simCells g
def decBlk4 (b : Blk4 m B) : Option G10
theorem decBlk4_simBlk (g) : decBlk4 (simBlk g) = some g
```

§3 整带 pack/unpack（+ 与 2b 交换）

```lean
def pack : List G10 → List (Fin (altCount m B))
theorem pack_length (t) : (pack t).length = 4 * t.length
theorem pack_length_le (t) : (pack t).length ≤ 4 * (t.length + 1)
theorem pack_append (u v) : pack (u ++ v) = pack u ++ pack v
def unpack : List (Fin (altCount m B)) → Option (List G10)     -- 4 格一组；残块静默丢弃
theorem unpack_pack (t) : unpack (pack t) = some t              -- 主定理，无前提
theorem pack_injective : Function.Injective (pack (m:=m) (B:=B))

theorem pack_transport (u v) :
  pack (transport u v) = transport (pack u) (pack v)
theorem unpack_transport (u v) :
  unpack (transport (pack u) (pack v)) = some (transport u v)
theorem pack_rot1 (g) (t) :
  pack (rot1 g t) = transport (simCells g) (pack t)   -- 块级对应物：整块推出，不是单格 rot1
theorem pack_transportSteps_le (t u) :
  transportSteps (pack t).length ≤ 2 * ((transport (pack t) (pack u)).length + 1)
```

§3.2 合法域 + 两条反例（证明前提不真空）

```lean
def IsLegal (l) : Prop := ∃ t : List G10, l = pack t
theorem pack_isLegal (t) : IsLegal (pack t)
theorem isLegal_unpack (h : IsLegal l) : ∃ t, unpack l = some t
theorem unpack_not_injective : ∃ x y, x ≠ y ∧ unpack x = unpack y
theorem unpack_truncates_tail (g) : unpack (simCells g ++ [bitEmbed true]) = some [g]
```

§4 段 2d 的边界条件接口（只给命题，不实现双指针机）

```lean
def CopyInSpec  (t : List G10) (seg) : Prop := seg = pack t
def CopyOutSpec (t : List G10) (seg) : Prop := seg = pack t
theorem copyIn_unpack (h : CopyInSpec t seg) : unpack seg = some t
theorem copyOut_exists (t) : ∃ seg, CopyOutSpec t seg ∧ unpack seg = some t
theorem copyInOut_roundtrip (t) : CopyInSpec t (pack t) ∧ CopyOutSpec t (pack t)
theorem copy_seg_length (t) : (pack t).length = 4*t.length
  ∧ transportSteps (pack t).length ≤ 2*((transport (pack t) (pack t)).length + 1)
```

§5 `seg2c_summary`：以上 11 条一处打包（给 2d 一粒入口）。

## 关键判断（为什么是这种形状）

1. **两个 packing 确实不同**：2b 的 `transport` 是 `List α` 上一层（一格=一符号），
   而内层区带子上只有段 2a 的 `bitEmbed : Bool ↪ Fin (m+2+B)` 两种格。
   `simCells` = 「`MulVarBits.enc10`（4 格二值码）逐格换成 `bitEmbed`」⇒ 一个符号占 **4 格**。
   这就是 `pack` 的常数 4（`pack_length` 是**等式**，不是不等式）。
2. **`Blk4` 用结构体而非 `List`**：长度进类型 ⇒ 「半块」不可表示，`ofCells` 才需要 `none` 分支
   （`toCells_ofCells` 给出合法域上的精确逆）。
3. **段 2d 的 `rot1` 对应物是「整块推出」**：`pack_rot1` 右边是 `transport (simCells g) (pack t)`，
   即推一个 4 格块；写成 `rot1 (simCells g) (pack t)` 是**类型错的**（那是 `List (List _)`）。
   这是本段唯一的形状陷阱，已写进定理注释。
4. **`unpack` 对残缺输入的语义如实写死**：不足 4 格的尾巴吞成 `some []`（不是 `none`），
   所以 `unpack` 非单射；`unpack_truncates_tail` 说明「多挂一格」会被静默截断。
   ⇒ 2d 必须真按 `CopyInSpec` 生产段，`IsLegal` 不可省。

## 卡点 / 留给后面

* `unpack` 的 `some []` 分支语义（吞残块）是为了让 `unpack_pack` 的结构递归直接过；
  如果 2d 更想要「残块 ⇒ `none`」的严格版，需要重写 `unpack` 并重证 `unpack_pack`
  （代价：多一个长度整除前提，或改 fuel 递归）。**当前版本对 2d 够用**，因为 2d 只会喂 `pack t`。
* 未做：`pack` 与 `Blk4` 的 `flatMap` 形式对齐（`pack t = (t.map simBlk).flatMap Blk4.toCells`），
  少量 `flatMap_map` 记账，2d 暂不需要。
* 未做：一般字母表 `Fin m`（任意 `m`，`w = ⌈log2 m⌉` 位）的位打包。
  本段按交接卡只做 `ΓH = Fin 10`（借 `MulVarBits.enc10`），一般化需要自建定长二进制编码
  + `m ≤ 2^w` 的假设（`Nat.size` 界的引理仓库没有，得自己证）。
* 上一段遗留：`InterpBSeg2b.olean` 原先不在 `.lake` 里，本段开工时先补编：
  `lake env lean -o .lake/build/lib/lean/PvsNP/InterpBSeg2b.olean PvsNP/InterpBSeg2b.lean`（EXIT=0）。
  该 `.olean` 是**生成物**，未纳入 git。
