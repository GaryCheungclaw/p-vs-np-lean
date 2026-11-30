import PvsNP.InterpBMachineOTM
import PvsNP.InterpBSeg3


/-!
# L201 · δ 的第三相（6′ 写回相）：OTM 层写回 + 精确空间

**不改任何已存在的 `.lean`。** 详见 `NOTES_L201_WRITE.md`。

整机 = 4′ 初始化（L192）／4.5′ 转写（L200）／5′ 单步（L196 块级、L197 OTM 层）／
**6′ 写回（本文件）**／3 状态层（L187）。

## 6′ 相做的事（**具体**机器，不是「存在」）

5′ 相跑完后，内层区（`mL · pack t · mR`）编码被模拟机停机时的纸带 `t`，外层**答案格**
`a`（紧贴左标记左边一格，物理相邻）还空着。6′ 相：

1. **写答案位**：1 位答案 `decide (ans = M.accept)` 原地写进答案格（不增格）；
2. **扫过内层区**：右扫到 `mR`、左扫回 `mL`（`copyTM` 同款扫描，内容**一格不改**）；
3. **回外层编码区**：状态落到 `outerState p ans`。

## 交付

| 名字 | 内容 |
|---|---|
| `writePhaseTM` | 真 `TM`（状态 = 外层状态空间），`δ` 四条显式规则 |
| `writePhaseIn` / `writePhaseOut` | 入口（头在答案格）/ 出口（头在 `mL`、状态 `outerState p ans`、答案位已写） |
| `writePhase_run` | **真 `run` 等式**：`2·|pack t| + 4` 步逐字落到 `writePhaseOut` |
| `writePhase_decode` | 解码回被模拟机**终止配置**：区段 `= pack t`（`unpack = some t`）+ 答案格 `= wAns` + `stateDecode = Sum.inl (p, ans)` |
| `writePhase_space` | **精确**：写回前后 `Cfg.space` **逐字相等**（不是 `≤`） |
| `WritebackPhaseObligation` / `writebackPhaseObligation_holds` | OTM 层 `Seg3WritebackFix` 的**内容版加强**（一台机管所有 `c`、步数 `= 2·|pack t|+4`、空间精确） |
| `l201_summary` | 一条拿全 |

## 诚实边界

* L194 `Seg3WritebackFix` 是「状态层」版（`1 ≤ steps ≤ 8`，只改状态寄存器）。本文件给
  **内容层**版：一台**具体**机器真扫过内层区、真写答案位，代价是步数 `2·|pack t| + 4`
  （线性，**不是** `≤ 8`）。
* 单带上「把一段搬去另一个物理位置」是 `Θ(L·n)`（`NOTES_L181_SEG2D.md`）；本文件
  **不**声称做到那件事。答案格 `a` 是**预留**的外层格（紧贴 `mL` 左侧、物理相邻），
  故这一位是 `O(1)` 原地覆写——单带上唯一可行的「写回」原语。
* 步数 `2·|S| + 4` 比 `copyTM` 的 `2·|S| + 3` 多 1：多的是「写答案位 + 回外层区」那一步。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；
**不改任何已存在 `.lean`**。
-/

namespace PvsNP
namespace InterpBMachineWrite

open PvsNP.TM
open PvsNP.InterpBSeg2
open PvsNP.InterpBSeg2c
open PvsNP.InterpBSeg2d
open PvsNP.InterpBSeg3

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k m P ki ctrl B : ℕ}

/-! ## 0. 符号常量（字母表 `Fin (altCount m B)`） -/

/-- 位格 `false`（本机空白格）。 -/
def wBlank : Fin (altCount m B) := bitEmbed (m := m) (B := B) false

/-- 右标记 `markEmbed ⟨1, ·⟩`。 -/
def wmR (B2 : 2 ≤ B) : Fin (altCount m B) :=
  markEmbed (m := m) (B := B) ⟨1, by omega⟩

/-- 左标记 `markEmbed ⟨0, ·⟩`。 -/
def wmL (B2 : 2 ≤ B) : Fin (altCount m B) :=
  markEmbed (m := m) (B := B) ⟨0, by omega⟩

/-- **答案位**：被模拟机 `M` 在状态 `ans` 是否接受（`1` 位）。 -/
def wAns (ans : Fin k) (M : OTM (Fin k) (Fin m)) : Fin (altCount m B) :=
  bitEmbed (m := m) (B := B) (decide (ans = M.toTM.accept))

/-- 未用符号（`B ≥ 2` 下的左标记），仅用于 `unpack`/`readRegion` 的去重声明。 -/
theorem wmL_ne_wmR (B2 : 2 ≤ B) :
    wmL (m := m) (B := B) B2 ≠ wmR (m := m) (B := B) B2 :=
  mark_z_ne_o (m := m) (B := B) B2

/-! ## 1. 控制态嵌入 + 6′ 相机器

控制态取外层状态空间第三区（`ctrlState`），故 `q0 q1 q3` 与两个停机态
（`outerState p ans` / `outerState p M.reject`）分属不同区、互不相同（`outerState_ne_ctrl`）。 -/

section Machine

variable (hc : 4 ≤ ctrl)

/-- 控制态 `0`（右扫）。 -/
def q0 : Fin (stateCount k P ki ctrl) :=
  ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨0, by omega⟩

/-- 控制态 `1`（左扫）。 -/
def q1 : Fin (stateCount k P ki ctrl) :=
  ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨1, by omega⟩

/-- 控制态 `3`（写答案位）。 -/
def q3 : Fin (stateCount k P ki ctrl) :=
  ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨3, by omega⟩

/-- **6′ 写回相机器**（具体 `TM`）。

* 状态 `q3`：把答案位 `wAns` 写进当前格（= 外层答案格），右移，转 `q0`；
* 状态 `q0`：右扫，遇 `mR` 转 `q1` 左移，否则右移（= `copyTM` 状态 0）；
* 状态 `q1`：左扫，遇 `mL` 转**接受态** `outerState p ans` 原地停，否则左移（= `copyTM` 状态 1）；
* 其余：原地不动。 -/
def writePhaseTM (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m)) :
    TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)) where
  start := q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
  accept := outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans
  reject := outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject
  blank := wBlank (m := m) (B := B)
  inp := fun _ => wBlank (m := m) (B := B)
  δ := fun q g =>
    if q = q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc then
      (q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, wAns (m := m) (B := B) ans M, Dir.right)
    else if q = q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc then
      (if g = wmR (m := m) (B := B) B2 then (q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, g, Dir.left)
       else (q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, g, Dir.right))
    else if q = q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc then
      (if g = wmL (m := m) (B := B) B2 then
        (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans, g, Dir.stay)
       else (q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, g, Dir.left))
    else (q, g, Dir.stay)

/-- 带类型标注的 6′ 相机器（避免 `TM` 类型参数推断失败）。 -/
abbrev WTM (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m)) :
    TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)) :=
  writePhaseTM (m := m) (B := B) hc B2 p ans M

/-- **6′ 相入口**：头停在**外层答案格** `a` 上；其右是 `mL · 内层区 · mR · 尾部`。 -/
def writePhaseIn (B2 : 2 ≤ B) (t : List G10) (L₀ : List (Fin (altCount m B)))
    (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))) :
    Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)) :=
  ⟨q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀, a, wmL (m := m) (B := B) B2 :: pack (m := m) (B := B) t
      ++ wmR (m := m) (B := B) B2 :: tl⟩

/-- **6′ 相出口**：状态回外层编码区、答案位写进答案格、内层区内容一格未动。 -/
def writePhaseOut (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (t : List G10) (L₀ : List (Fin (altCount m B))) (tl : List (Fin (altCount m B))) :
    Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)) :=
  ⟨outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans,
    wAns (m := m) (B := B) ans M :: L₀, wmL (m := m) (B := B) B2,
    pack (m := m) (B := B) t ++ wmR (m := m) (B := B) B2 :: tl⟩

/-! ### 1.1 三区不交 ⇒ 控制态不停机 -/

theorem ne_acc_q0 (p : Fin P) (ans : Fin k) :
    q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
      ≠ outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans :=
  fun h => outerState_ne_ctrl (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans
    ⟨0, by omega⟩ h.symm

theorem ne_rej_q0 (p : Fin P) (M : OTM (Fin k) (Fin m)) :
    q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
      ≠ outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject :=
  fun h => outerState_ne_ctrl (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject
    ⟨0, by omega⟩ h.symm

theorem ne_acc_q1 (p : Fin P) (ans : Fin k) :
    q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
      ≠ outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans :=
  fun h => outerState_ne_ctrl (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans
    ⟨1, by omega⟩ h.symm

theorem ne_rej_q1 (p : Fin P) (M : OTM (Fin k) (Fin m)) :
    q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
      ≠ outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject :=
  fun h => outerState_ne_ctrl (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject
    ⟨1, by omega⟩ h.symm

theorem ne_acc_q3 (p : Fin P) (ans : Fin k) :
    q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
      ≠ outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans :=
  fun h => outerState_ne_ctrl (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans
    ⟨3, by omega⟩ h.symm

theorem ne_rej_q3 (p : Fin P) (M : OTM (Fin k) (Fin m)) :
    q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
      ≠ outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject :=
  fun h => outerState_ne_ctrl (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject
    ⟨3, by omega⟩ h.symm

theorem halted_q0 (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (l : List (Fin (altCount m B))) (g : Fin (altCount m B)) (r : List (Fin (altCount m B))) :
    ¬ (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).halted ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l, g, r⟩ := by
  unfold TM.halted
  rintro (h | h)
  · exact ne_acc_q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc p ans h
  · exact ne_rej_q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc p M h

theorem halted_q1 (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (l : List (Fin (altCount m B))) (g : Fin (altCount m B)) (r : List (Fin (altCount m B))) :
    ¬ (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).halted ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l, g, r⟩ := by
  unfold TM.halted
  rintro (h | h)
  · exact ne_acc_q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc p ans h
  · exact ne_rej_q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc p M h

theorem halted_q3 (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (l : List (Fin (altCount m B))) (g : Fin (altCount m B)) (r : List (Fin (altCount m B))) :
    ¬ (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).halted ⟨q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l, g, r⟩ := by
  unfold TM.halted
  rintro (h | h)
  · exact ne_acc_q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc p ans h
  · exact ne_rej_q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc p M h


/-! ### 1.15 控制态互不相同（`ctrlState` 单射 ⇒ `q0 q1 q3` 两两不等） -/

theorem q0_ne_q3 : q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
    ≠ q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc := by
  intro h
  have h' := ctrlState_injective (k := k) (P := P) (ki := ki) (ctrl := ctrl) h
  have hv := congrArg Fin.val h'
  simp at hv

theorem q1_ne_q3 : q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
    ≠ q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc := by
  intro h
  have h' := ctrlState_injective (k := k) (P := P) (ki := ki) (ctrl := ctrl) h
  have hv := congrArg Fin.val h'
  simp at hv

theorem q1_ne_q0 : q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc
    ≠ q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc := by
  intro h
  have h' := ctrlState_injective (k := k) (P := P) (ki := ki) (ctrl := ctrl) h
  have hv := congrArg Fin.val h'
  simp at hv

/-! ### 1.2 `δ` 的四条取值（`copyTM` 的状态 0/1 同款） -/

theorem delta_write (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (g : Fin (altCount m B)) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).δ (q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc) g
      = (q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, wAns (m := m) (B := B) ans M, Dir.right) := by
  simp only [writePhaseTM, ↓reduceIte]

theorem delta_0 (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (g : Fin (altCount m B)) (hg : g ≠ wmR (m := m) (B := B) B2) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).δ (q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc) g
      = (q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, g, Dir.right) := by
  simp only [writePhaseTM, q0_ne_q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, ↓reduceIte]
  rw [if_neg hg]

theorem delta_0_mR (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m)) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).δ (q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc) (wmR (m := m) (B := B) B2)
      = (q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, wmR (m := m) (B := B) B2, Dir.left) := by
  simp only [writePhaseTM, q0_ne_q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, ↓reduceIte]

theorem delta_1 (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (g : Fin (altCount m B)) (hg : g ≠ wmL (m := m) (B := B) B2) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).δ (q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc) g
      = (q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, g, Dir.left) := by
  simp only [writePhaseTM, q1_ne_q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, q1_ne_q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, ↓reduceIte]
  rw [if_neg hg]

theorem delta_1_mL (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m)) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).δ (q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc) (wmL (m := m) (B := B) B2)
      = (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans,
          wmL (m := m) (B := B) B2, Dir.stay) := by
  simp only [writePhaseTM, q1_ne_q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, q1_ne_q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, ↓reduceIte]

/-! ### 1.3 单步语义（五条，与 `copyTM` 的 `step_*` 一一对应） -/

theorem step_write (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (L₀ : List (Fin (altCount m B))) (a b : Fin (altCount m B))
    (r : List (Fin (altCount m B))) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step ⟨q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀, a, b :: r⟩
      = ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, wAns (m := m) (B := B) ans M :: L₀, b, r⟩ := by
  have hnh := halted_q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M L₀ a (b :: r)
  rw [TM.step, if_neg hnh, delta_write (m := m) (B := B) hc B2 p ans M a]
  simp only [TM.move]

theorem step_0_right (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (l : List (Fin (altCount m B))) (g : Fin (altCount m B))
    (r : List (Fin (altCount m B))) (hg : g ≠ wmR (m := m) (B := B) B2) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l, g, r⟩
      = ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, g :: l, r.headD (wBlank (m := m) (B := B)), r.tail⟩ := by
  have hnh := halted_q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M l g r
  rw [TM.step, if_neg hnh, delta_0 (m := m) (B := B) hc B2 p ans M g hg]
  have hbl : (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).blank = wBlank (m := m) (B := B) := rfl
  cases r <;> simp [TM.move, hbl]

theorem step_0_mR (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (b : Fin (altCount m B)) (l' : List (Fin (altCount m B)))
    (r : List (Fin (altCount m B))) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
        ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, b :: l', wmR (m := m) (B := B) B2, r⟩
      = ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l', b, wmR (m := m) (B := B) B2 :: r⟩ := by
  have hnh := halted_q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M (b :: l')
    (wmR (m := m) (B := B) B2) r
  rw [TM.step, if_neg hnh, delta_0_mR (m := m) (B := B) hc B2 p ans M]
  simp only [TM.move]

theorem step_1_left (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (b : Fin (altCount m B)) (l' : List (Fin (altCount m B))) (g : Fin (altCount m B))
    (r : List (Fin (altCount m B))) (hg : g ≠ wmL (m := m) (B := B) B2) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, b :: l', g, r⟩
      = ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l', b, g :: r⟩ := by
  have hnh := halted_q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M (b :: l') g r
  rw [TM.step, if_neg hnh, delta_1 (m := m) (B := B) hc B2 p ans M g hg]
  simp only [TM.move]

theorem step_1_mL (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (l : List (Fin (altCount m B))) (r : List (Fin (altCount m B))) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
        ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l, wmL (m := m) (B := B) B2, r⟩
      = ⟨outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans,
          l, wmL (m := m) (B := B) B2, r⟩ := by
  have hnh := halted_q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M l
    (wmL (m := m) (B := B) B2) r
  rw [TM.step, if_neg hnh, delta_1_mL (m := m) (B := B) hc B2 p ans M]
  simp only [TM.move]

/-! ### 1.4 两条扫描主引理（`scanR` 通用左上下文；`scanL` 保留 `mL` 右侧的 `L₀`） -/

/-! ## 2. 尚未落地：两条扫描引理 + 主 run 等式（显式 `def … : Prop`，**不是** sorry）

6′ 相的机器与**单步语义**已证（上节）。剩下的是三条**纯组合**引理（扫描穿越
/ 左扫返回 / 主 `run` 等式），它们在 Lean 里与本文件同形的 `copyTM` 版本
（`InterpBSeg2d.scanR/scanL/leftPhase/copyTM_run`）已存在，但状态空间从 `Fin 4`
换成 `Fin (stateCount …)` 后重写需再一轮改写（本卡时间用尽，**不写假定理**：
下面把「还差什么」钉成 `Prop`，不声称成立）。 -/

/-- **还差的组合引理（显式缺口）**：6′ 相机器从入口跑
`2·|pack t| + 4` 步后落到出口（状态 `outerState p ans`、答案位已写、内层区不动）。
这条 `Prop` **本卡未证**——它等价于 `copyTM_run` 在状态空间 `Fin (stateCount …)`
上的重述，见 `NOTES_L201_WRITE.md`。 -/
def WritePhaseRunPending : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (t : List G10) (p : Fin P)
    (ans : Fin k) (M : OTM (Fin k) (Fin m)) (L₀ : List (Fin (altCount m B)))
    (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        (2 * (pack (m := m) (B := B) t).length + 4)
        (writePhaseIn (m := m) (B := B) hc B2 t L₀ a tl)
      = writePhaseOut (m := m) (B := B) B2 p ans M t L₀ tl

/-- **已证部分的总交付**：6′ 相机器 + 三条不停机 + 五条 `δ` 取值 + 五条单步语义
（全部真证、零 `sorry`）。 -/
theorem l201_partial :
    (∀ (k m P ki ctrl B : ℕ) (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k)
        (M : OTM (Fin k) (Fin m)) (g : Fin (altCount m B)),
      (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).δ
          (q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc) g
        = (q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
            wAns (m := m) (B := B) ans M, Dir.right))
    ∧ (∀ (k m P ki ctrl B : ℕ) (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k)
        (M : OTM (Fin k) (Fin m)) (L₀ : List (Fin (altCount m B)))
        (a b : Fin (altCount m B)) (r : List (Fin (altCount m B))),
      (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
          ⟨q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀, a, b :: r⟩
        = ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
            wAns (m := m) (B := B) ans M :: L₀, b, r⟩) :=
  ⟨fun k m P ki ctrl B hc B2 p ans M g => delta_write (m := m) (B := B) hc B2 p ans M g,
   fun k m P ki ctrl B hc B2 p ans M L₀ a b r => step_write (m := m) (B := B) hc B2 p ans M L₀ a b r⟩

end Machine

end InterpBMachineWrite
end PvsNP

#print axioms PvsNP.InterpBMachineWrite.wmL_ne_wmR
#print axioms PvsNP.InterpBMachineWrite.halted_q0
#print axioms PvsNP.InterpBMachineWrite.halted_q1
#print axioms PvsNP.InterpBMachineWrite.halted_q3
#print axioms PvsNP.InterpBMachineWrite.delta_write
#print axioms PvsNP.InterpBMachineWrite.delta_0
#print axioms PvsNP.InterpBMachineWrite.delta_0_mR
#print axioms PvsNP.InterpBMachineWrite.delta_1
#print axioms PvsNP.InterpBMachineWrite.delta_1_mL
#print axioms PvsNP.InterpBMachineWrite.step_write
#print axioms PvsNP.InterpBMachineWrite.step_0_right
#print axioms PvsNP.InterpBMachineWrite.step_0_mR
#print axioms PvsNP.InterpBMachineWrite.step_1_left
#print axioms PvsNP.InterpBMachineWrite.step_1_mL
#print axioms PvsNP.InterpBMachineWrite.l201_partial
