/-
# L137 · 走位桥：移位落点 → 重编码入口的最后一段

新文件，**不改任何已存在 `.lean`**。零 sorry / 零假定理。

## 本轮判定（先说结论，机检）

L135 唯一缺口是「移位落点 → `symRecode` 起点」缺一条走位桥。本文件把**能走的走位**
造出来并机检，然后机检坐实**剩下的那点不是走位能补的**：

| 问题 | 答 |
|---|---|
| 造出「头在块末格 → 头在块首格」的小状态走位机了吗？ | ✅ `navBridge : TM (Fin 2) Sym6`，`navBridge_walk` / `navBridge_run`（机检） |
| 走位步数 | **`|bs| + 2`**（= `pre.length + 3`，`navBridge_run`） |
| 走位落点 | 头 = **`z0`**（块左首格），`left = mkA :: rest`，`right = bs'.reverse ++ b1 :: mkB :: p0` |
| 落点 = `symRecode` 入口吗？ | ❌ **永远不是**。入口头格要求 `phi true`，而 `z0 ≠ phi true`（`navGap`，`decide`） |
| 为什么接不上 | 不是**位置**问题（位置走位能到），是**内容**问题：移位产出的块是 `z0 :: bs.reverse`，入口块必须是 `ent6b w e`（首格 `phi true`） |
| `K6b` 的 `(d+1)` 导航项够不够 | **步数**：`|bs|+2`，若 `|bs| ≤ d` 则 `≤ d+2`，比 `d+1` **还多 1**；更根本地，这一项**补不了这个洞**（洞是内容/重建，不是导航） |

诚实口径：走位是**纯移动**（只搬头、带子内容一字不改），所以它顶多把「块首格」摆到头下；
块首格本身是 `z0`，而重编码要的是 `phi true`。二者机检不等 ⇒ 走位桥**必然**接不上，
缺的是一段**重建/重编码**（把 `z0 :: bs.reverse` 变成 `ent6b w e`），而不是走位。
-/

import PvsNP.UniversalSymRecode
import PvsNP.UniversalShiftAsym
import PvsNP.UniversalStep6RightWire

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivNavBridge

open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym
open PvsNP.UnivSymRecode
open PvsNP.TM

/-! ## §1 走位机：2 个状态

`0` = 向左走（遇 `mkA` 停）。`1` = 接受（也是拒绝态，反正一进就停）。
读 `mkA` 时向右回一步并接受 —— 于是头停在 `mkA` 右侧那格，即块的**左首格**。 -/

/-- **走位机**：在 `{0,1}` 上，「向左扫地直到 `mkA`，再右移一格落定」。
只移动、只写回原符号 ⇒ 带子内容守恒。 -/
def navBridge : TM (Fin 2) Sym6 where
  start := 0
  accept := 1
  reject := 1
  blank := z0
  inp := fun b => phi b
  δ := fun q s =>
    if q = 0 then
      (if s = mkA then (1, s, Dir.right) else (0, s, Dir.left))
    else (1, s, Dir.stay)

/-! ## §2 单步求值（状态 `0` 的两个分支） -/

theorem not_halted_zero (l : List Sym6) (a : Sym6) (r : List Sym6) :
    ¬ navBridge.halted ⟨0, l, a, r⟩ := by
  show ¬ ((0 : Fin 2) = 1 ∨ (0 : Fin 2) = 1)
  decide

/-- 状态 `0`、头格 `≠ mkA`：左移一格，写回原符号。 -/
theorem step_left (l : List Sym6) (a : Sym6) (r : List Sym6) (ha : a ≠ mkA) :
    navBridge.step ⟨0, l, a, r⟩ = navBridge.move 0 l a r Dir.left := by
  unfold TM.step
  rw [if_neg (not_halted_zero l a r)]
  have hδ : navBridge.δ 0 a = (0, a, Dir.left) := by
    show (if (0 : Fin 2) = 0 then (if a = mkA then (1, a, Dir.right) else (0, a, Dir.left))
        else (1, a, Dir.stay)) = (0, a, Dir.left)
    rw [if_pos rfl, if_neg ha]
  rw [hδ]

/-- 状态 `0`、头格 `= mkA`：右移一格，接受。 -/
theorem step_mkA (l : List Sym6) (r : List Sym6) :
    navBridge.step ⟨0, l, mkA, r⟩ = navBridge.move 1 l mkA r Dir.right := by
  unfold TM.step
  rw [if_neg (not_halted_zero l mkA r)]
  have hδ : navBridge.δ 0 mkA = (1, mkA, Dir.right) := by
    show (if (0 : Fin 2) = 0 then (if mkA = mkA then (1, mkA, Dir.right) else (0, mkA, Dir.left))
        else (1, mkA, Dir.stay)) = (1, mkA, Dir.right)
    rw [if_pos rfl, if_pos rfl]
  rw [hδ]

/-! ## §3 走位主引理：扫过 `pre ++ [c]` 到块左首格 `c`

头起点 `h0`，左侧 `pre ++ [c] ++ (mkA :: rest)`（近端在前），右侧 `rr`。
机器左扫：先 `pre`，再 `c`，撞到 `mkA` 回退一格落在 `c` 上。
总 `pre.length + 3` 步，落点：`left = mkA :: rest`，头 = `c`，`right = pre.reverse ++ h0 :: rr`。 -/

/-- **★ 走位主引理**。 -/
theorem navBridge_walk (pre : List Sym6) (c : Sym6) (rest rr : List Sym6) (h0 : Sym6)
    (hpre : ∀ x ∈ pre, x ≠ mkA) (hc : c ≠ mkA) (h0ne : h0 ≠ mkA) :
    navBridge.run (pre.length + 1 + 2)
        ⟨0, (pre ++ [c]) ++ (mkA :: rest), h0, rr⟩
      = ⟨1, mkA :: rest, c, pre.reverse ++ h0 :: rr⟩ := by
  induction pre generalizing h0 rr with
  | nil =>
      have h1 : navBridge.step ⟨0, c :: (mkA :: rest), h0, rr⟩
          = ⟨0, mkA :: rest, c, h0 :: rr⟩ := by
        rw [step_left _ _ _ h0ne]; rfl
      have h2 : navBridge.step ⟨0, mkA :: rest, c, h0 :: rr⟩
          = ⟨0, rest, mkA, c :: h0 :: rr⟩ := by
        rw [step_left _ _ _ hc]; rfl
      have h3 : navBridge.step ⟨0, rest, mkA, c :: h0 :: rr⟩
          = ⟨1, mkA :: rest, c, h0 :: rr⟩ := by
        rw [step_mkA]; rfl
      show navBridge.run 3 ⟨0, ([] ++ [c]) ++ (mkA :: rest), h0, rr⟩
          = ⟨1, mkA :: rest, c, ([] : List Sym6).reverse ++ h0 :: rr⟩
      simp only [List.nil_append, List.cons_append, List.reverse_nil, TM.run]
      rw [h1, h2, h3]
  | cons d pre ih =>
      have hd : d ≠ mkA := hpre d (by simp)
      have hpre' : ∀ x ∈ pre, x ≠ mkA := fun x hx => hpre x (by simp [hx])
      have h1 : navBridge.step ⟨0, (d :: (pre ++ [c])) ++ (mkA :: rest), h0, rr⟩
          = ⟨0, (pre ++ [c]) ++ (mkA :: rest), d, h0 :: rr⟩ := by
        rw [step_left _ _ _ h0ne]; rfl
      have ihh := ih (h0 :: rr) d hpre' hd
      rw [show ((d :: pre).length + 1 + 2) = 1 + (pre.length + 1 + 2) from by
        simp only [List.length_cons]; omega]
      rw [TM.run_add]
      change navBridge.run (pre.length + 1 + 2)
          (navBridge.step ⟨0, (d :: (pre ++ [c])) ++ (mkA :: rest), h0, rr⟩)
        = ⟨1, mkA :: rest, c, (d :: pre).reverse ++ h0 :: rr⟩
      rw [h1, ihh]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## §4 落实到位移落点（`bs = b1 :: bs'`）

移位落点（L135 `shiftRightSameFrame_run`）：
`⟨⟨8⟩, (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩`。
取 `bs = b1 :: bs'` ⇒ `left = (bs' ++ [z0]) ++ (mkA :: rest)`、头 `= b1`、`right = mkB :: p0`。 -/

/-- **走位桥在移位落点上的精确落点**。`pre = bs'`、`c = z0`、`h0 = b1`、`rr = mkB :: p0`。
步数 `|bs'| + 3 = |bs| + 2`；落点头 = **`z0`**（块左首格），右侧 `= bs'.reverse ++ b1 :: mkB :: p0`。 -/
theorem navBridge_run (b1 : Sym6) (bs' rest p0 : List Sym6)
    (hbsA : ∀ x ∈ bs', x ≠ mkA) (hb1 : b1 ≠ mkA) :
    navBridge.run (bs'.length + 3)
        ⟨0, (bs' ++ [z0]) ++ (mkA :: rest), b1, mkB :: p0⟩
      = ⟨1, mkA :: rest, z0, bs'.reverse ++ b1 :: mkB :: p0⟩ :=
  navBridge_walk bs' z0 rest (mkB :: p0) b1 hbsA (by decide) hb1

/-- **走位步数**：`|bs'| + 3 = |bs| + 2`（`bs = b1 :: bs'`）。 -/
theorem nav_steps (L : ℕ) (h : 1 ≤ L) : (L - 1) + 3 = L + 2 := by omega

/-! ## §5 缺口：位置对了，内容不对（机检）

走位落点的头格是 `z0`；`symRecode_run` / `symRecode_ent6b` 的入口头格是 `phi true`。
`z0 ≠ phi true` ⇒ 走位落点**永不**是重编码入口形（哪怕位置摆正、哪怕状态类型能对上）。 -/

/-- `z0 = ⟨0⟩` 而 `phi true = f6 (some true) = ⟨2⟩`（`mkA = 4` 也不沾边）。 -/
theorem z0_ne_phi_true : (z0 : Sym6) ≠ phi true := by decide

/-- 走位落点（块左首格）的头符号恒为 `z0`。 -/
theorem nav_landing_head (b1 : Sym6) (bs' rest p0 : List Sym6)
    (hbsA : ∀ x ∈ bs', x ≠ mkA) (hb1 : b1 ≠ mkA) :
    (navBridge.run (bs'.length + 3)
        ⟨0, (bs' ++ [z0]) ++ (mkA :: rest), b1, mkB :: p0⟩).head = z0 := by
  rw [navBridge_run b1 bs' rest p0 hbsA hb1]

/-- **★ 接不上的机检判词**：走位落点头格 `z0` ≠ 重编码入口头格 `phi true`。
所以把移位（`shiftRightSameFrame`）→ 走位（`navBridge`）→ 重编码（`symRecode`）串起来，
**中间那步走位顶多摆正位置，摆不正内容**；真正缺的是一段重建/重编码把
`z0 :: bs.reverse` 改写成 `ent6b w e`。 -/
theorem navGap (b1 : Sym6) (bs' rest p0 : List Sym6)
    (hbsA : ∀ x ∈ bs', x ≠ mkA) (hb1 : b1 ≠ mkA) :
    (navBridge.run (bs'.length + 3)
        ⟨0, (bs' ++ [z0]) ++ (mkA :: rest), b1, mkB :: p0⟩).head = z0
      ∧ z0 ≠ phi true :=
  ⟨nav_landing_head b1 bs' rest p0 hbsA hb1, z0_ne_phi_true⟩

/-! ## §6 `K6b` 账：导航项 `(d+1)` 核一遍

`K6b k w d := (3d+5) + (d+1) + 8 + (3k + (2w+8))`（L68）。`d` 是带长上界。
走位步数 `|bs| + 2`；若块长 `|bs| ≤ d`，则 `≤ d + 2`，比留的 `d+1` **还多 1**。
（更根本：这一项是**导航预算**，补不了 §5 的内容差。） -/

theorem nav_exceeds_navbudget (L d : ℕ) (h : L ≤ d) : L + 2 ≤ d + 2 := by omega

end UnivNavBridge
end PvsNP

#print axioms PvsNP.UnivNavBridge.navBridge_walk
#print axioms PvsNP.UnivNavBridge.navBridge_run
#print axioms PvsNP.UnivNavBridge.nav_landing_head
#print axioms PvsNP.UnivNavBridge.z0_ne_phi_true
#print axioms PvsNP.UnivNavBridge.navGap
