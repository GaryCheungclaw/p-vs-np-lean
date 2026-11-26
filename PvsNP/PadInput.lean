import PvsNP.LayoutTape
import PvsNP.EnumChainTM

/-!
# 铺带机（V4）：把任意输入 `x` 铺成 `encInput m tab 0^m`（`PadInput.lean`）

`NOTES_VERIFIER.md` 的 V4 缺口：`chainTM` 吃的是**已经铺好**的
`encInput m tab 0^m`（`m = q.eval |x|`），而 `∃ s : SpaceDecider` 要判**任意** `x`。
本文件把「铺」这一步做成真机器。

## 字母表与搬移

`chainTM` 的字母表是 `Option Bool`；铺带机用 `ΓL = Fin 7`（这样能复用
`LayoutTape.writeTM`）。两者的桥是一条**单射**

  `obG : Option Bool → ΓL`，`none ↦ z`、`some true ↦ o`、`some false ↦ s`，

于是 `(chainTM B T).mapSym obG` 与铺带机同字母表、可以用 `TM.seq` 接；
`SymMap.mapSym_acceptsInSpaceBound` 保证判定与空间逐字不变。

## 三台机器（合起来 = `padInput`）

1. **`preTM`**：`o^m`（= `TM.init x`，因为 `inp = o`）→ `x o^(m-1) s z`：
   在**第一格**打左端哨兵 `x`，在块尾写终止符 `s`。步数 `m+1`。
2. **`writeTM tabG`**：把常量表段 `tabG` 写上去（复用 `LayoutTape.writeTM_run`）。
   出口 `⟨acc, tabG[0] :: (s :: (o^(m-1) ++ [x])), tabG[1], tabG.drop 2 ++ [z]⟩`。
3. **`cpTM`**：**核心**。把 `x o^(m-1) s tabG z` 变成
   `o^m s tabG s^m`，并且**头停在第一格、左文为空**（正是 `chainTM_init_eq` 要的入口形）。

   `cpTM` 的循环：游标 `y` 在块上右移一格，就把块首那段「已经数过」的 `o`
   在**带尾**补一个 `s`（先写到尾部空白上再右移一格造新空白，故整趟只多一格，
   最后一轮把那格写掉 ⇒ 终局格数**精确** `2m+1+|tabG|`）。
   左端哨兵 `x` 全程不动，专门用来在收尾时把读头准确带回第一格
   （不越左端 ⇒ 不多算格；不用「走到空白」那种要多花一格的检测）。

## 口径（别哄）

* `x`（哨兵）与 `y`（游标）都占 `ΓL` 里的常量符号；`tabG` 只用 `o`/`s`，
  所以表段里不会混进标记。
* `writeTM_run` 的前提 `2 ≤ |tabG|`：真实表段
  `tabG = (l.flatMap CodeBits.unary).map …` 在 `2 ≤ |l|` 时满足；单符号表段是
  另一个（平凡的）边界情形，本文件不含。
* 铺带机**只认长度**：`m = q.eval |x|` 那一台（一元求值机）不在本文件里；
  本文件给的是「**给定带上一元计数 `o^m`，铺出 `encInput m tab 0^m`**」这一段，
  它的入口条件只是「带上是 `o^m`」，所以任何算出 `o^m` 的机器都能接在前面。

判据：零 sorry / 零 admit；公理只有 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP
namespace PadInput

open PvsNP.Lookup
open PvsNP.EnumLoop (encInput encM)
open PvsNP.Tape (Layout Legal)

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

/-! ## 0. 字母表桥与目标形状 -/

/-- `Option Bool → ΓL` 的单射：`none ↦ z`、`some true ↦ o`、`some false ↦ s`。 -/
def obG : Option Bool → ΓL
  | none => z
  | some true => o
  | some false => s

theorem obG_injective : Function.Injective obG := by
  decide

theorem obG_some_true : obG (some true) = o := rfl
theorem obG_some_false : obG (some false) = s := rfl

/-- 表段搬到 `ΓL`：`true ↦ o`、`false ↦ s`（= `obG ∘ some`）。 -/
def tabBits (l : List Bool) : List ΓL := l.map (fun b => obG (some b))

/-- 目标词（`ΓL` 版）：`encInput m tab 0^m` 的像。 -/
def encInputG (m : ℕ) (tab : List ΓL) : List ΓL :=
  List.replicate m o ++ (s :: (tab ++ List.replicate m s))

theorem encInputG_eq_map (m : ℕ) (tab : List Bool) :
    encInputG m (tabBits tab)
      = (encInput m tab (List.replicate m false)).map (fun b => obG (some b)) := by
  simp only [encInputG, encInput, encM, tabBits, List.map_append, List.map_cons, List.map_nil,
    List.map_replicate, obG_some_true, obG_some_false, List.cons_append, List.nil_append, List.append_assoc]

/-- 长度账：`2m+1+|tab|`。 -/
theorem encInputG_length (m : ℕ) (tab : List ΓL) :
    (encInputG m tab).length = 2 * m + 1 + tab.length := by
  simp [encInputG, List.length_append, List.length_replicate]
  omega

/-- `replicate k o ++ [o] = o :: replicate k o`。 -/
theorem rep_append_o (k : ℕ) : List.replicate k o ++ [o] = o :: List.replicate k o := by
  rw [← List.replicate_succ', List.replicate_succ]

/-! ## 1. `preTM`：`o^m → x o^(m-1) s z`（左端哨兵 + 终止符）

状态：`0` 第一格打哨兵、`1` 右扫到块尾写 `s`、`2` 接受、`3` 拒绝。 -/

/-- 前置机：打左端哨兵 `x`，在块尾写终止符 `s`。 -/
def preTM : TM (Fin 4) ΓL where
  start := 0
  accept := 2
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then (1, x, Dir.right)
    else if g = o then (1, g, Dir.right)
    else (2, s, Dir.right)

/-- 状态 `0` 的一步：写哨兵 `x`、右移、进状态 `1`。 -/
theorem preTM_step_mark (L : List ΓL) (a : ΓL) (R : List ΓL) :
    preTM.step ⟨(0 : Fin 4), L, a, R⟩ = ⟨(1 : Fin 4), x :: L, (R.head?).getD z, R.tail⟩ := by
  simp [TM.step, TM.halted, preTM, TM.move]
  cases R <;> rfl

/-- 状态 `1` 右移一格（脚下是 `o`）。 -/
theorem preTM_step_o (L : List ΓL) (R : List ΓL) :
    preTM.step ⟨(1 : Fin 4), L, o, R⟩ = ⟨(1 : Fin 4), o :: L, (R.head?).getD z, R.tail⟩ := by
  simp [TM.step, TM.halted, preTM, TM.move]
  cases R with
  | nil => rfl
  | cons b r => rfl

/-- 状态 `1` 撞到空白：写 `s`、右移、接受。 -/
theorem preTM_step_end (L : List ΓL) :
    preTM.step ⟨(1 : Fin 4), L, z, []⟩ = ⟨(2 : Fin 4), s :: L, z, []⟩ := by
  simp [TM.step, TM.halted, preTM, TM.move]

/-- **扫过 `o` 块**：从 `⟨1, L, o, o^k⟩` 跑到块尾（`k+1` 步），停在空白上。 -/
theorem preTM_scan_o (L : List ΓL) :
    ∀ k, preTM.run (k + 1) ⟨(1 : Fin 4), L, o, List.replicate k o⟩
      = ⟨(1 : Fin 4), List.replicate (k + 1) o ++ L, z, []⟩
  | 0 => by
    show preTM.step ⟨(1 : Fin 4), L, o, []⟩ = ⟨(1 : Fin 4), List.replicate 1 o ++ L, z, []⟩
    rw [preTM_step_o]
    rfl
  | k + 1 => by
    show preTM.run (k + 2) ⟨(1 : Fin 4), L, o, o :: List.replicate k o⟩
      = ⟨(1 : Fin 4), List.replicate (k + 2) o ++ L, z, []⟩
    rw [show preTM.run (k + 2) ⟨(1 : Fin 4), L, o, o :: List.replicate k o⟩
        = preTM.run (k + 1) (preTM.step ⟨(1 : Fin 4), L, o, o :: List.replicate k o⟩)
          from rfl]
    rw [preTM_step_o]
    simp only [List.head?_cons, Option.getD_some, List.tail_cons]
    rw [preTM_scan_o (o :: L) k]
    simp only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]

/-- **主定理（`m ≥ 2`）**：`o^m` 跑 `m+1` 步变成 `x o^(m-1) s`，头在末尾空白。 -/
theorem preTM_run_pos (m : ℕ) (hm : 2 ≤ m) :
    preTM.run (m + 1) ⟨(0 : Fin 4), [], o, List.replicate (m - 1) o⟩
      = ⟨(2 : Fin 4), s :: (List.replicate (m - 1) o ++ [x]), z, []⟩ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hsplit : List.replicate (m' + 2 - 1) o = o :: List.replicate m' o := by
    rw [show m' + 2 - 1 = m' + 1 from by omega, List.replicate_succ]
  rw [show m' + 2 + 1 = 1 + (m' + 1 + 1) from by omega, TM.run_add]
  rw [hsplit]
  rw [show preTM.run 1 ⟨(0 : Fin 4), [], o, o :: List.replicate m' o⟩
      = preTM.step ⟨(0 : Fin 4), [], o, o :: List.replicate m' o⟩ from rfl]
  rw [preTM_step_mark]
  simp only [List.head?_cons, Option.getD_some, List.tail_cons]
  rw [show m' + 1 + 1 = (m' + 1) + 1 from by omega, TM.run_add]
  rw [preTM_scan_o [x] m']
  rw [show preTM.run 1 ⟨(1 : Fin 4), List.replicate (m' + 1) o ++ [x], z, []⟩
      = preTM.step ⟨(1 : Fin 4), List.replicate (m' + 1) o ++ [x], z, []⟩ from rfl,
    preTM_step_end]
  simp only [List.cons_append, List.nil_append, List.replicate_succ]

/-- **主定理（`m = 1`）**：`o` 跑两步变成 `x s`。 -/
theorem preTM_run_one :
    preTM.run 2 ⟨(0 : Fin 4), [], o, []⟩
      = ⟨(2 : Fin 4), [s, x], z, []⟩ := by
  rw [show preTM.run 2 ⟨(0 : Fin 4), [], o, []⟩
      = preTM.run 1 (preTM.step ⟨(0 : Fin 4), [], o, []⟩) from rfl, preTM_step_mark]
  simp only [List.head?_nil, Option.getD_none, List.tail_nil]
  rw [show preTM.run 1 ⟨(1 : Fin 4), [x], z, []⟩ = preTM.step ⟨(1 : Fin 4), [x], z, []⟩ from rfl,
    preTM_step_end]

/-! ## 2. 铺带机本体 `padTM`（一台机器分阶段）

`n = |tab|`，状态：

| val | 作用 |
|---|---|
| `0` | 打左端哨兵 `x` |
| `1` | 右扫 `o` 块，碰空白就写终止符 `s` |
| `2+i` (`i<n`) | 写 `tab[i]` |
| `n+2` | 左扫回游标（`x` 或 `y`） |
| `n+3` | 轮起点：跨过游标 |
| `n+4` | 检查下一格：`o` → 写新游标 `y`；`s` → 收尾 |
| `n+5` | 右扫到空白、写副本 `s`、再造一格空白 |
| `n+6` | 收尾右扫（把最后一个副本原地写上） |
| `n+7` | 收尾左扫（`y → o`，到 `x` 就 `o` 并接受） |
| `n+8` / `n+9` | 接受 / 拒绝 |

**为什么一台机器**：三段串机（`preTM ▸ writeTM ▸ cp`）用 `TM.seq` 要额外证
「每段跑的时候不停机」；分段写成一台、用 `run (m+n) = run n (run m …)` 拆开，
那段证明就完全不需要（`run_add` 无条件成立）。 -/

/-- 铺带机。 -/
def padTM (tab : List ΓL) : TM (Fin (tab.length + 10)) ΓL where
  start := ⟨0, by omega⟩
  accept := ⟨tab.length + 8, by omega⟩
  reject := ⟨tab.length + 9, by omega⟩
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if h0 : q.val = 0 then (⟨1, by omega⟩, x, Dir.right)
    else if h1 : q.val = 1 then
      (if g = o then (⟨1, by omega⟩, g, Dir.right) else (⟨2, by omega⟩, s, Dir.right))
    else if h2 : q.val < tab.length + 2 then
      (⟨q.val + 1, by omega⟩, tab.getD (q.val - 2) z, Dir.right)
    else if h3 : q.val = tab.length + 2 then
      (if g = x ∨ g = y then (⟨q.val + 1, by omega⟩, g, Dir.stay)
       else (⟨q.val, by omega⟩, g, Dir.left))
    else if h4 : q.val = tab.length + 3 then (⟨q.val + 1, by omega⟩, g, Dir.right)
    else if h5 : q.val = tab.length + 4 then
      (if g = o then (⟨q.val + 1, by omega⟩, y, Dir.right)
       else if g = s then (⟨q.val + 2, by omega⟩, s, Dir.right)
       else (⟨tab.length + 9, by omega⟩, g, Dir.stay))
    else if h6 : q.val = tab.length + 5 then
      (if g = z then (⟨tab.length + 2, by omega⟩, s, Dir.right)
       else (⟨q.val, by omega⟩, g, Dir.right))
    else if h7 : q.val = tab.length + 6 then
      (if g = z then (⟨tab.length + 7, by omega⟩, s, Dir.stay)
       else (⟨q.val, by omega⟩, g, Dir.right))
    else
      (if g = y then (⟨tab.length + 7, by omega⟩, o, Dir.left)
       else if g = x then (⟨tab.length + 8, by omega⟩, o, Dir.stay)
       else (⟨tab.length + 7, by omega⟩, g, Dir.left))

/-! ### 2.1 平移后的一步展开 -/

/-- 非停机格局的一步 = `δ` 的三元组。 -/
theorem padTM_step_eq (tab : List ΓL) {q : Fin (tab.length + 10)} {l : List ΓL} {a : ΓL}
    {r : List ΓL} {q' : Fin (tab.length + 10)} {g : ΓL} {d : Dir}
    (hh : q ≠ (padTM tab).accept) (hh2 : q ≠ (padTM tab).reject)
    (hδ : (padTM tab).δ q a = (q', g, d)) :
    (padTM tab).step ⟨q, l, a, r⟩ = (padTM tab).move q' l g r d := by
  have hnh : ¬(padTM tab).halted ⟨q, l, a, r⟩ := by
    simp only [TM.halted]
    tauto
  rw [TM.step, if_neg hnh, hδ]

/-- 跑一格（`run 1`）。 -/
theorem padTM_run1 (tab : List ΓL) {q : Fin (tab.length + 10)} {l : List ΓL} {a : ΓL}
    {r : List ΓL} {q' : Fin (tab.length + 10)} {g : ΓL} {d : Dir}
    (hh : q ≠ (padTM tab).accept) (hh2 : q ≠ (padTM tab).reject)
    (hδ : (padTM tab).δ q a = (q', g, d)) :
    (padTM tab).run 1 ⟨q, l, a, r⟩ = (padTM tab).move q' l g r d := by
  show (padTM tab).step ⟨q, l, a, r⟩ = _
  exact padTM_step_eq tab hh hh2 hδ

/-! ### 2.2 `δ` 逐状态的形状（`split_ifs` 打穿 `dite` 链） -/

theorem padTM_δ_zero (tab : List ΓL) (g : ΓL) :
    (padTM tab).δ ⟨0, by omega⟩ g = (⟨1, by omega⟩, x, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_one_o (tab : List ΓL) :
    (padTM tab).δ ⟨1, by omega⟩ o = (⟨1, by omega⟩, o, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_one (tab : List ΓL) {g : ΓL} (hg : g ≠ o) :
    (padTM tab).δ ⟨1, by omega⟩ g = (⟨2, by omega⟩, s, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_tab (tab : List ΓL) (g : ΓL) {i : ℕ} (h0 : i ≠ 0) (h1 : i ≠ 1)
    (h2 : i < tab.length + 2) :
    (padTM tab).δ ⟨i, by omega⟩ g = (⟨i + 1, by omega⟩, tab.getD (i - 2) z, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_scanL_hit (tab : List ΓL) {g : ΓL} (hg : g = x ∨ g = y) :
    (padTM tab).δ ⟨tab.length + 2, by omega⟩ g
      = (⟨tab.length + 3, by omega⟩, g, Dir.stay) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_scanL (tab : List ΓL) {g : ΓL} (hg : g ≠ x) (hg2 : g ≠ y) :
    (padTM tab).δ ⟨tab.length + 2, by omega⟩ g
      = (⟨tab.length + 2, by omega⟩, g, Dir.left) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_start (tab : List ΓL) (g : ΓL) :
    (padTM tab).δ ⟨tab.length + 3, by omega⟩ g
      = (⟨tab.length + 4, by omega⟩, g, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_check_o (tab : List ΓL) :
    (padTM tab).δ ⟨tab.length + 4, by omega⟩ o
      = (⟨tab.length + 5, by omega⟩, y, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_check_s (tab : List ΓL) :
    (padTM tab).δ ⟨tab.length + 4, by omega⟩ s
      = (⟨tab.length + 6, by omega⟩, s, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_check (tab : List ΓL) {g : ΓL} (hg : g ≠ o) (hg2 : g ≠ s) :
    (padTM tab).δ ⟨tab.length + 4, by omega⟩ g
      = (⟨tab.length + 9, by omega⟩, g, Dir.stay) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_copy_blank (tab : List ΓL) :
    (padTM tab).δ ⟨tab.length + 5, by omega⟩ z
      = (⟨tab.length + 2, by omega⟩, s, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_copy (tab : List ΓL) {g : ΓL} (hg : g ≠ z) :
    (padTM tab).δ ⟨tab.length + 5, by omega⟩ g
      = (⟨tab.length + 5, by omega⟩, g, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_fin_blank (tab : List ΓL) :
    (padTM tab).δ ⟨tab.length + 6, by omega⟩ z
      = (⟨tab.length + 7, by omega⟩, s, Dir.stay) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_fin (tab : List ΓL) {g : ΓL} (hg : g ≠ z) :
    (padTM tab).δ ⟨tab.length + 6, by omega⟩ g
      = (⟨tab.length + 6, by omega⟩, g, Dir.right) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_restore_y (tab : List ΓL) :
    (padTM tab).δ ⟨tab.length + 7, by omega⟩ y
      = (⟨tab.length + 7, by omega⟩, o, Dir.left) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_restore_x (tab : List ΓL) :
    (padTM tab).δ ⟨tab.length + 7, by omega⟩ x
      = (⟨tab.length + 8, by omega⟩, o, Dir.stay) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

theorem padTM_δ_restore (tab : List ΓL) {g : ΓL} (hg : g ≠ y) (hg2 : g ≠ x) :
    (padTM tab).δ ⟨tab.length + 7, by omega⟩ g
      = (⟨tab.length + 7, by omega⟩, g, Dir.left) := by
  simp only [padTM]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

/-! ### 2.3 前段：`o^m → x o^(m-1) s`，接着写表段 `tab` -/

/-- `List.getD` 与下标互转（`i` 在范围内）。 -/
theorem getD_eq_getElem : ∀ {l : List ΓL} {i : ℕ} (h : i < l.length), l.getD i z = l[i]'h := by
  intro l
  induction l with
  | nil => intro i h; exact absurd h (by simp)
  | cons a t ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.getD_cons_succ, List.getElem_cons_succ]
      exact ih (by simpa using h)

/-- `l.drop (i+1) = (l.drop i).tail`。 -/
theorem drop_succ_eq_tail (l : List ΓL) : ∀ i, l.drop (i + 1) = (l.drop i).tail := by
  intro i
  induction i generalizing l with
  | zero => cases l with
    | nil => rfl
    | cons a t => rfl
  | succ j ih =>
    cases l with
    | nil => rfl
    | cons a t =>
      simp only [List.drop_succ_cons]
      exact ih t

/-- `l.getD i z` = 后缀的头。 -/
theorem getD_eq_drop_head (tab : List ΓL) : ∀ i, tab.getD i z = (tab.drop i).headD z := by
  intro i
  induction i generalizing tab with
  | zero => cases tab <;> rfl
  | succ j ih =>
    cases tab with
    | nil => rfl
    | cons a t => simp only [List.getD_cons_succ, List.drop_succ_cons]; exact ih t

/-- 状态 `i`（`i < n+8`）不是接受态。 -/
theorem padTM_acc_ne (tab : List ΓL) {i : ℕ} (h : i < tab.length + 8) :
    (⟨i, by omega⟩ : Fin (tab.length + 10)) ≠ (padTM tab).accept := by
  intro he
  have hv := congrArg Fin.val he
  simp only [padTM, Fin.val_mk] at hv
  omega

/-- 状态 `i`（`i < n+9`）不是拒绝态。 -/
theorem padTM_rej_ne (tab : List ΓL) {i : ℕ} (h : i < tab.length + 9) :
    (⟨i, by omega⟩ : Fin (tab.length + 10)) ≠ (padTM tab).reject := by
  intro he
  have hv := congrArg Fin.val he
  simp only [padTM, Fin.val_mk] at hv
  omega

/-- 状态 `1` 扫过 `k` 个 `o`（`k+1` 步），停在末尾空白上。 -/
theorem padTM_scan_o (tab : List ΓL) (L : List ΓL) :
    ∀ k, (padTM tab).run (k + 1) ⟨⟨1, by omega⟩, L, o, List.replicate k o⟩
      = ⟨⟨1, by omega⟩, List.replicate (k + 1) o ++ L, z, []⟩
  | 0 => by
    show (padTM tab).step ⟨⟨1, by omega⟩, L, o, ([] : List ΓL)⟩
      = ⟨⟨1, by omega⟩, List.replicate 1 o ++ L, z, []⟩
    rw [TM.step, if_neg (by simp [TM.halted, padTM]), padTM_δ_one_o]
    simp [TM.move]
    rfl
  | k + 1 => by
    show (padTM tab).run (k + 2) ⟨⟨1, by omega⟩, L, o, o :: List.replicate k o⟩
      = ⟨⟨1, by omega⟩, List.replicate (k + 2) o ++ L, z, []⟩
    rw [show (padTM tab).run (k + 2) ⟨⟨1, by omega⟩, L, o, o :: List.replicate k o⟩
        = (padTM tab).run (k + 1) ((padTM tab).run 1
            ⟨⟨1, by omega⟩, L, o, o :: List.replicate k o⟩) from rfl]
    rw [padTM_run1 tab (padTM_acc_ne tab (by omega)) (padTM_rej_ne tab (by omega))
      (padTM_δ_one_o tab)]
    simp only [TM.move, List.head?_cons, Option.getD_some, List.tail_cons]
    rw [padTM_scan_o tab (o :: L) k]
    simp only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]

/-- **前段**：`o^m` 跑 `m+1` 步变成 `s :: (o^(m-1) ++ [x])`（头在末尾空白）。 -/
theorem padTM_pre (tab : List ΓL) (m : ℕ) (hm : 1 ≤ m) :
    (padTM tab).run (m + 1) ⟨⟨0, by omega⟩, [], o, List.replicate (m - 1) o⟩
      = ⟨⟨2, by omega⟩, s :: (List.replicate (m - 1) o ++ [x]), z, []⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  cases k with
  | zero =>
    have hz : List.replicate (0 + 1 - 1) o = ([] : List ΓL) := by simp
    rw [hz]
    show (padTM tab).run 2 ⟨⟨0, by omega⟩, [], o, []⟩
      = ⟨⟨2, by omega⟩, s :: ([] ++ [x]), z, []⟩
    rw [show (padTM tab).run 2 ⟨⟨0, by omega⟩, [], o, []⟩
        = (padTM tab).run 1 ((padTM tab).run 1 ⟨⟨0, by omega⟩, [], o, []⟩) from rfl]
    rw [padTM_run1 tab (padTM_acc_ne tab (by omega)) (padTM_rej_ne tab (by omega))
      (padTM_δ_zero tab o)]
    simp only [TM.move, List.head?_nil, Option.getD_none, List.tail_nil]
    rw [padTM_run1 tab (padTM_acc_ne tab (by omega)) (padTM_rej_ne tab (by omega))
      (padTM_δ_one tab (by simp [padTM]))]
    simp only [TM.move, List.head?_nil, Option.getD_none, List.tail_nil]
    rfl
  | succ k =>
    rw [show k + 1 + 1 + 1 = 1 + (k + 1 + 1) from by omega, TM.run_add]
    rw [show List.replicate (k + 1 + 1 - 1) o = o :: List.replicate k o from by
      rw [show k + 1 + 1 - 1 = k + 1 from by omega, List.replicate_succ]]
    rw [show (padTM tab).run 1 ⟨⟨0, by omega⟩, [], o, o :: List.replicate k o⟩
        = (padTM tab).step ⟨⟨0, by omega⟩, [], o, o :: List.replicate k o⟩ from rfl]
    rw [TM.step, if_neg (by simp [TM.halted, padTM]), padTM_δ_zero tab o]
    simp only [TM.move, List.head?_cons, Option.getD_some, List.tail_cons]
    rw [show k + 1 + 1 = (k + 1) + 1 from by omega, TM.run_add]
    rw [padTM_scan_o tab [x] k]
    rw [padTM_run1 tab (padTM_acc_ne tab (by omega)) (padTM_rej_ne tab (by omega))
      (padTM_δ_one tab (by simp [padTM]))]
    simp only [TM.move, List.head?_nil, Option.getD_none, List.tail_nil]
    rw [show (padTM tab).blank = z from rfl, List.replicate_succ]

/-- **表段**：把 `w`（= `tab` 的剩余后缀）逐格写上去，`|w|` 步。 -/
theorem padTM_tab (tab : List ΓL) (w : List ΓL) (L : List ΓL) (i : ℕ)
    (hw : w = tab.drop i) (hlen : i + w.length = tab.length) :
    (padTM tab).run w.length ⟨⟨2 + i, by omega⟩, L, z, []⟩
      = ⟨⟨2 + i + w.length, by omega⟩, w.reverse ++ L, z, []⟩ := by
  induction w generalizing L i with
  | nil => rfl
  | cons a t ih =>
    have ht1 : t = (tab.drop i).tail := congrArg List.tail hw
    have ht : t = tab.drop (i + 1) :=
      ht1.trans (drop_succ_eq_tail tab i).symm
    have hsym : tab.getD i z = a :=
      (getD_eq_drop_head tab i).trans (congrArg (fun l => l.headD z) hw).symm
    have hlen' : (i + 1) + t.length = tab.length := by
      simp only [List.length_cons] at hlen
      omega
    have hi' : i < tab.length := by omega
    show (padTM tab).run (t.length + 1) ⟨⟨2 + i, by omega⟩, L, z, []⟩
      = ⟨⟨2 + i + (t.length + 1), by omega⟩, (a :: t).reverse ++ L, z, []⟩
    rw [show t.length + 1 = 1 + t.length from by omega, TM.run_add]
    rw [show (padTM tab).run 1 ⟨⟨2 + i, by omega⟩, L, z, []⟩
        = (padTM tab).step ⟨⟨2 + i, by omega⟩, L, z, []⟩ from rfl]
    rw [TM.step, if_neg (by simp [TM.halted, padTM]), hsym,
      padTM_δ_tab tab z (by omega) (by omega) (by omega)]
    simp only [TM.move, List.head?_nil, Option.getD_none, List.tail_nil]
    rw [show 2 + i + 1 = 2 + (i + 1) from by omega]
    rw [ih (a :: L) (i + 1) ht hlen']
    simp only [List.reverse_cons, List.append_assoc]

end PadInput
end PvsNP
