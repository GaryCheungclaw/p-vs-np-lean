# NOTES_REEMIT_SWAP_PERM.md —— 段交换接线 + 走位标定（第 N 棒 · 交接卡）

日期：2026-11-29 · 仓库 `projects/frontier/p-vs-np-lean` · 起点 HEAD `acc47a7`

---

## 0. 一句话

**没有重造交换机。** 复用 `PvsNP/LayoutSegH.lean`（commit `100c92c`）的 `swapSegTM`，
只加了两件它没有的东西：① 左侧上下文泛化；② 让换位对能出现在源区**任意位置**的
走位标定机（段长不进入状态）。本文件 = **接线 + 差异**。

## 1. 复用了哪些定理（必读）

| `LayoutSegH` 里的东西 | 本文件怎么用 |
|---|---|
| `swapSegTM : TM (ℕ × ΓH) ΓH` | 原样使用，**未改一行** |
| `bubbleR_run k L T` | `swapGen_le`：把 `L` 从 `ho^a ++ [hx]` 换成 `ho^a ++ hx :: U` |
| `bubbleL_run k L T` | `swapGen_ge`（相 3 起，左向） |
| `swapIn / swapOut / swapInL / swapOutL` | 只读参考（本文件用泛化版直接给 left/head/right） |
| `tapeStr`（= `UniformCell.tapeStr`） | 带串口径一致，未另立口径 |

泛化两条（核心 6 行，全部靠 `bubbleR_run`/`bubbleL_run` 的 `L` 本来就任意）：

```lean
theorem swapGen_le (a b : ℕ) (hab : a ≤ b) (U T : List ΓH) :
    LayoutSegH.swapSegTM.run (3 * (b - a))
      ⟨(0, hz), List.replicate a ho ++ hx :: U, hz, List.replicate b ho ++ hz :: T⟩
    = ⟨(0, hz), List.replicate b ho ++ hx :: U, hz, List.replicate a ho ++ hz :: T⟩

theorem swapGen_ge (a b : ℕ) (hba : b ≤ a) (U T : List ΓH) :
    LayoutSegH.swapSegTM.run (3 * (a - b))
      ⟨(3, hz), List.replicate a ho ++ hx :: U, hz, List.replicate b ho ++ hz :: T⟩
    = ⟨(3, hz), List.replicate b ho ++ hx :: U, hz, List.replicate a ho ++ hz :: T⟩
```

## 2. 带形差异 + 最小补齐（**这就是唯一不一致的地方**）

* `LayoutSegH` 的入口：`hx | ho^a | hz | ho^b | hz T`
  ⇒ 要求换位对**紧贴一个 `hx`**、**后面有一个 `hz`**。
* `ReemitSegsH` 的源区 `segsTape ns`：**首、尾都没有定界**（末段紧接 `hk1`）。

补齐手段（不是缺零件，只是形状）：

```lean
def dsegs : List ℕ → List ΓH
  | [] => [hz]
  | n :: rest => hz :: (List.replicate n ho ++ dsegs rest)   -- hz (ho^n0 hz) (ho^n1 hz) …

theorem dsegs_shift (ns : List ℕ) (h : ns ≠ []) :
    dsegs ns = hz :: (ReemitSegsH.segsTape ns ++ [hz])        -- 只差首尾各一个 hz
```

⇒ 接 `reemitSegs` 时：源区**首尾各补一个 `hz`** 即可（首格 = 标定用定界，尾格 = 最后一对
交换的尾定界）。`dsegs` 的窗口/拼接引理都已证：`dsegs_append`（无条件成立）、
`dsegs_pair`、`dsegs_head`、`dsegs_mark`（`dsegs L = (markLeft L).reverse ++ [hz]`）。

## 3. 本轮**已交付且编译通过**（`lake build PvsNP.ReemitSwapH` EXIT=0，零 sorry 零 warning）

文件：`PvsNP/ReemitSwapH.lean`

1. **带形层**：`dsegs` `dsegs_ne` `dsegs_head` `dsegs_append` `dsegs_pair` `dsegs_shift`
   `markLeft` `markLeft_ne_hx` `dsegs_mark`
2. **复用层**：`swapGen_le` `swapGen_ge`
3. **走位标定机 `markTM`**（状态 `(相, 计数器)`，段长不进状态）：
   单步 7 条（`m0_hx` `m0_ho` `m0_hz` `m0_mark` `m1_ho` `m1_stop`）
   走路 3 条（`m0_ho_run` `m1_walk` `markSeg`）
   **主定理**：

```lean
theorem mark_run (L : List ℕ) (a b : ℕ) (M : List ℕ) (D : List ΓH) :
    (markTMj L.length).run (L.sum + L.length + a + 3)
      ⟨(0, L.length), [], hx, dsegs (L ++ [a, b] ++ M) ++ hk1 :: hz^(…) ++ hx :: D⟩
    = ⟨(9, 0), ho^a ++ hx :: (markLeft L ++ [hx]), hz,
        ho^b ++ hz :: (dsegs M).tail ++ hk1 :: hz^(…) ++ hx :: D⟩
```

   （`markCore` 是它的「从段表首格起」版本，成本闭式 `L.sum + L.length + a + 2`。）

4. **还原机 `unmarkTM` 的机器与单步引理**：`unmarkδ` `unmarkTM` `u0` `u1_ho` `u1_mark`
   `u2_g` `u2_wall`（run 级装配未做，见 §4）

**公理审计**（`#print axioms`）：

```
swapGen_le     : [propext]
swapGen_ge     : [propext]
mark_run       : [propext, Quot.sound]
dsegs_shift    : [propext]
```

⇒ 只用 `propext` / `Quot.sound`（`Classical.choice` 未出现），在允许集合内。

## 4. 未完成（据实列，**不得当作已做完**）

1. **`unmarkCore`**（还原机的 run 主定理）：设计已定 —— 从段间定界左行过新首段（`b` 个 `ho`）、
   把假墙 `hx` 改回 `hz`、再左行到墙 `accept`，成本 `b + |V| + 3`（经手算 7 步 / 4 步两个样例验证）。
   单步引理全过，run 级装配的 `rw` 形状匹配还没磨完。
2. **`relay_le` / `relay_ge`**（三机接力：`markTM` → `swapSegTM` → `unmarkTM`）：
   接口已对齐 —— `mark_run` 的出口 left/head/right **逐字**等于
   `swapGen_le` 的入口（`U := markLeft L ++ [hx]`，`T := (dsegs M).tail ++ …`），
   `swapGen_*` 的出口又逐字等于 `unmarkCore` 的入口（`b := b`）。所以接力**不需要** `tapeStr` 桥，
   直接换状态重建 `Cfg` 即可。
3. **冒泡脚本 `reemitPerm_run`**（任意 π）：脚本 = 相邻对索引表；每步用 `relay_*`，
   逐步把 `L.length` 往前推。**注意**：`swapSegTM` 只换「紧贴 `hx` 的前两段」，
   所以脚本每步必须先用 `markTM` 把标定推到目标位置 ⇒ 脚本 = `List (ℕ)`（相邻对下标），
   每步成本 `L.sum + L.length + a + 3 + 3|a-b| + (b + |markLeft L| + 3)`，总和是多项式。

### 已知坑（省下一棒的时间）

* `dsegs (L ++ [a,b] ++ M)` 里的 `(dsegs …).length` 在 `rw [dsegs_pair]` 时**会被一起改写**，
  造成后面 `rw` 形状全不匹配 ⇒ 用 `nth_rewrite 1 [dsegs_pair …]`（本轮已踩过，修好了 `mark_run`）。
* 各处 `++` 结合律不一致 ⇒ 在 `rw` 大表达式前先
  `rw [show … from by simp [List.append_assoc, List.cons_append]]` 归一化。
* `replicate (1 + j)` 与 `replicate (j + 1)` 不吃同一套 `simp` ⇒ 先 `show 1 + j = j + 1 by omega`；
  助手引理 `rep_push` 已在文件里。
* `hz_ne_hx` / `ho_ne_hx` / `hx_ne_ho` 在 `PvsNP.UniformCell` 里（不是全局），已 `open`；
  `hz_ne_ho` 在 `PvsNP.HeadTM3`。
* `by simp; omega` 写在 `show … from by …` 里时 `;` 会漏到外层目标 ⇒ 必须换行写。

## 5. 下一棒的第一件事

把 §4.1 的 `unmarkCore` 按 `markCore` 的写法装配（成本 `b + |V| + 3`，四路 `cases`：
`b = 0 / k+1` × `V = [] / w :: W`），然后 `relay_le/ge` 就是「换状态重建 Cfg + 三条 rw」，
最后 `decide` 一个 `L=[]、a=2、b=1、M=[]` 的样例（预期 `hz ho ho hz ho hz ↦ hz ho hz ho ho hz`）。
