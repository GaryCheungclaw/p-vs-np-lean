import PvsNP.FiniteDeckTM

/-!
# S2-I119 · 表段消费机（嵌套循环，**不算乘积**）

交接卡：`CARD_S2-I119_表段消费机.md`。前置：`FiniteDeckTM.deckTM` 把九个一元头铺在左带、
头停在表段起点；`InlineCertCompiler.WF` 要求表长 `= 3*(k*m)`；`archive/20261202_I118_incomplete`
的结论是**不做一元乘法**，改用「外层 k、内层 m、每对消费 3 个表项」的嵌套循环。

## 机器 `tblTM : TM ℕ Γ`（8 符号，19 个工作状态 + accept/reject）

输入 = `deckTM` 跑完后的布局（左带是九个一元头的镜像，头在表段起点）：

```
左带（远离读头 → 读头）：k 段  m 段  d 段 … if1 段 | 表段 …
```

行为：

1. 读头先左移一格，把 `if1` 段的段尾 `z` 改写成界标 `H`（表段起点标记；收尾时还原），
   再一路左行到最左的空白格 `b`——**九段一元原封不动留在带上**（只是走了过去）；
2. **外层**：`k` 段里把 `o` 逐个改写成 `K`（外层计数，原地消费）；
3. **内层**：`m` 段里把 `o` 逐个改写成 `M`；每消费一个 `M` 就回到表段**恰好消费 3 个表项**
   （每个表项 `1^n 0`：段内 `o` 改写成 `I`、段尾 `z` 改写成 `C`，故「已消费前缀」= `I/C` 串，
   `H` 之后的第一个非 `I/C` 格子就是下一个表项）；
4. 内层 `m` 个走完后**重新武装** `m` 段（`M → o`），回外层；
5. `k` 个走完后：回表段，跳过已消费前缀，**看下一格**：
   * 是空白 `b` ⇒ 收尾相（把 `C→z, I→o, K→o, M→o, H→z` 全部还原）后 `accept`；
   * 是 `o` 或 `z`（还有表项）⇒ `reject`；
   * 表项不够 3 个一组时，扫描撞上空白 ⇒ `reject`。

**没有把 `3*k*m` 算成一个数**：`3` 只在状态序列 `8→9→10` 里出现，`k`、`m` 都是带上的一元块。

## 交付（本文件已证部分 / 未证部分）

**已证（全部零 sorry）**

| 定理 | 内容 |
|---|---|
| `walkL` | 状态 2：左行撞最左空白（步数 `\|L\|+2`） |
| `walk3` / `walk5` | 状态 3 / 5：右行跳过 `K` / `M` 阵（步数 `j+1`） |
| `walk4` | 状态 4：跳过 k 段余下（`K`/`o` 阵），进内层（步数 `\|A\|+2`） |
| `walk6` | 状态 6：右行到界标 `H` 并越过（步数 `\|A\|+2`） |
| `walk7` | 状态 7：跳过已消费前缀 `I`/`C`（步数 `\|A\|+1`） |
| `walk11` / `walk12` | 状态 11/12：回程 —— 左行越过表段/前段落到 `M` 上、再吃掉 `M` 阵右移一格回 `m` 段首 |
| `itemGen` / `itemAny` / `item8/9/10` | 消费**一个**表项 `1^n 0`（精确步数 `n+1`），左带累积「已消费标记」 |
| `item3` | **恰好三项**：`7 → 11`，消费 `1^a 0 1^b 0 1^c 0`，步数 `a+b+c+4` |
| `marked_markG` / `Marked_append` / `ND_append` | 标记不变式工具 |
| `tblTM_support` | `δ` 只在状态 `0..20` 上非平凡 ⇒ 状态数 21（与输入长度无关） |

**未证（下一张卡 / 后续阶段，见文件末尾「卡点」）**

`oneIter`（内层一次迭代 `5→5`）、`innerRun`（对 `m` 归纳）、`outerRun`（对 `k` 归纳）、
`finish`（收尾相 + 还原）、`tblTM_accepts / tblTM_rejects / tblTM_spec`（二次步数界 + 两侧语义）。

零 `sorry` / 零 `admit` / 零新 `axiom`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace TableDeck

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. 字母表 -/

/-- 8 个符号：`z`（`0`/false）、`o`（`1`/true）、`b`（空白）、`K`（k 计数格）、
`M`（m 计数格）、`C`（已消费表项段尾）、`H`（表段起点界标）、`I`（已消费表项段内）。 -/
abbrev Γ : Type := Fin 8

abbrev gz : Γ := 0
abbrev go : Γ := 1
abbrev gb : Γ := 2
abbrev gK : Γ := 3
abbrev gM : Γ := 4
abbrev gC : Γ := 5
abbrev gH : Γ := 6
abbrev gI : Γ := 7

/-! ## 2. 编码（与 `TapeDecoder.encNat` 逐字同形，符号换成 `Γ`） -/

/-- 一段一元码 `1ⁿ 0`。 -/
def encNatG (n : ℕ) : List Γ := List.replicate n go ++ [gz]

/-- 多段拼接。 -/
def encNatsG : List ℕ → List Γ
  | [] => []
  | x :: xs => encNatG x ++ encNatsG xs

/-- 「只有 `o` / `z`」：九段头里剩下的那些段满足它（没有标记符号）。 -/
def ND : List Γ → Prop := fun s => ∀ a ∈ s, a = go ∨ a = gz

/-- 「已消费前缀」只含 `I` / `C`。 -/
def Marked : List Γ → Prop := fun s => ∀ a ∈ s, a = gI ∨ a = gC

/-- 把一段编码整段打上「已消费」标记：`o ↦ I`、`z ↦ C`。 -/
def markG : List Γ → List Γ
  | [] => []
  | a :: t => (if a = go then gI else if a = gz then gC else a) :: markG t

/-- `k` 段：前 `i` 个 `o` 已消费（`K`），还有 `k - i` 个 `o`，段尾 `z`。 -/
def kblk (i k : ℕ) : List Γ := List.replicate i gK ++ List.replicate (k - i) go ++ [gz]

/-- `m` 段：前 `j` 个已消费（`M`），还有 `m - j` 个 `o`，段尾 `z`。 -/
def mblk (j m : ℕ) : List Γ := List.replicate j gM ++ List.replicate (m - j) go ++ [gz]

/-! ## 3. 转移 -/

/-- 状态：`0` 起步、`1` 写界标、`2` 左行撞空白、`3` 外层、`4` 跳过 k 段余下、
`5` 内层、`6` 右行找界标、`7` 跳过已消费前缀、`8/9/10` 消费第 1/2/3 个表项、
`11/12` 左行回 m 段起点、`13` 重新武装 m 段、`14` 左行撞空白、`15` 右行找界标（收尾）、
`16` 跳过已消费前缀（收尾）、`17` 判据、`18` 还原；`19 = accept`、`20 = reject`。 -/
def tblδ (q : ℕ) (g : Γ) : ℕ × Γ × Dir :=
  match q with
  | 0 => (1, g, Dir.left)
  | 1 => (2, gH, Dir.left)
  | 2 => if g = gb then (3, gb, Dir.right) else (2, g, Dir.left)
  | 3 => if g = gK then (3, gK, Dir.right)
         else if g = go then (4, gK, Dir.right)
         else if g = gz then (15, gz, Dir.right)
         else (20, g, Dir.stay)
  | 4 => if g = gK then (4, gK, Dir.right)
         else if g = go then (4, go, Dir.right)
         else if g = gz then (5, gz, Dir.right)
         else (20, g, Dir.stay)
  | 5 => if g = gM then (5, gM, Dir.right)
         else if g = go then (6, gM, Dir.right)
         else if g = gz then (13, gz, Dir.left)
         else (20, g, Dir.stay)
  | 6 => if g = gH then (7, gH, Dir.right) else (6, g, Dir.right)
  | 7 => if g = gI then (7, gI, Dir.right)
         else if g = gC then (7, gC, Dir.right)
         else (8, g, Dir.stay)
  | 8 => if g = go then (8, gI, Dir.right)
         else if g = gz then (9, gC, Dir.right)
         else (20, g, Dir.stay)
  | 9 => if g = go then (9, gI, Dir.right)
         else if g = gz then (10, gC, Dir.right)
         else (20, g, Dir.stay)
  | 10 => if g = go then (10, gI, Dir.right)
          else if g = gz then (11, gC, Dir.right)
          else (20, g, Dir.stay)
  | 11 => if g = gM then (12, gM, Dir.left) else (11, g, Dir.left)
  | 12 => if g = gM then (12, gM, Dir.left) else (5, g, Dir.right)
  | 13 => if g = gM then (13, go, Dir.left)
          else if g = gz then (14, gz, Dir.left)
          else (20, g, Dir.stay)
  | 14 => if g = gb then (3, gb, Dir.right) else (14, g, Dir.left)
  | 15 => if g = gH then (16, gH, Dir.right) else (15, g, Dir.right)
  | 16 => if g = gI then (16, gI, Dir.right)
          else if g = gC then (16, gC, Dir.right)
          else (17, g, Dir.stay)
  | 17 => if g = gb then (18, gb, Dir.stay) else (20, g, Dir.stay)
  | 18 => if g = gC then (18, gz, Dir.left)
          else if g = gI then (18, go, Dir.left)
          else if g = gK then (18, go, Dir.left)
          else if g = gM then (18, go, Dir.left)
          else if g = gH then (18, gz, Dir.left)
          else if g = gb then (19, gb, Dir.stay)
          else (18, g, Dir.left)
  | _ => (20, g, Dir.stay)

/-- **表段消费机**。 -/
def tblTM : TM ℕ Γ where
  start := 0
  accept := 19
  reject := 20
  blank := gb
  inp := fun b => if b then go else gz
  δ := tblδ

/-- 右带为空时读头落空白（与 `HeadTM3.cfH` 同款）。 -/
def cf (q : ℕ) (L : List Γ) : List Γ → Cfg ℕ Γ
  | [] => ⟨q, L, gb, []⟩
  | a :: r => ⟨q, L, a, r⟩

theorem cf_nil (q : ℕ) (L : List Γ) : cf q L [] = ⟨q, L, gb, []⟩ := rfl

theorem cf_cons (q : ℕ) (L : List Γ) (a : Γ) (r : List Γ) :
    cf q L (a :: r) = ⟨q, L, a, r⟩ := rfl

/-! ## 4. 单步 -/

theorem step1 (st : ℕ) (h1 : st ≠ 19) (h2 : st ≠ 20) (l : List Γ) (a : Γ) (r : List Γ)
    (q' : ℕ) (a' : Γ) (dd : Dir) (h : tblδ st a = (q', a', dd)) :
    tblTM.run 1 ⟨st, l, a, r⟩ = tblTM.move q' l a' r dd := by
  have hh : ¬ tblTM.halted ⟨st, l, a, r⟩ := by
    show ¬ (st = 19 ∨ st = 20)
    omega
  show tblTM.step ⟨st, l, a, r⟩ = tblTM.move q' l a' r dd
  unfold TM.step
  simp only [hh]
  show (let p := tblδ st a; tblTM.move p.1 l p.2.1 r p.2.2) = _
  rw [h]

/-- 一步后停在 `a'`、右带为空时补空白（`move` 的 `right` 分支）。 -/
theorem mv_r_nil {q : ℕ} {l : List Γ} {a a' : Γ} :
    tblTM.move q l a' [] Dir.right = ⟨q, a' :: l, gb, []⟩ := rfl

theorem mv_l_nil {q : ℕ} {l : List Γ} {a a' : Γ} {r : List Γ} :
    tblTM.move q [] a' r Dir.left = ⟨q, [], gb, a' :: r⟩ := rfl

theorem mv_l_cons {q : ℕ} {l : List Γ} {b a a' : Γ} {r : List Γ} :
    tblTM.move q (b :: l) a' r Dir.left = ⟨q, l, b, a' :: r⟩ := rfl

theorem mv_r_cons {q : ℕ} {l : List Γ} {a a' b : Γ} {r : List Γ} :
    tblTM.move q l a' (b :: r) Dir.right = ⟨q, a' :: l, b, r⟩ := rfl

/-- 列表里没有某个符号。 -/
def AllNe (s : Γ) (l : List Γ) : Prop := ∀ a ∈ l, a ≠ s

theorem AllNe.nil (s : Γ) : AllNe s [] := by intro a ha; simp at ha

theorem AllNe.append {s : Γ} {l₁ l₂ : List Γ} (h₁ : AllNe s l₁) (h₂ : AllNe s l₂) :
    AllNe s (l₁ ++ l₂) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact h₁ a h
  · exact h₂ a h

theorem AllNe.cons {s : Γ} {l : List Γ} {a : Γ} (ha : a ≠ s) (h : AllNe s l) :
    AllNe s (a :: l) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact h b hb

theorem AllNe.tail {s : Γ} {l : List Γ} {a : Γ} (h : AllNe s (a :: l)) : AllNe s l :=
  fun b hb => h b (List.mem_cons_of_mem a hb)

theorem AllNe.head {s : Γ} {l : List Γ} {a : Γ} (h : AllNe s (a :: l)) : a ≠ s :=
  h a (by simp)
/-! ## 5. 各状态的转移表（逐符号） -/

-- 状态 3（外层）
theorem d3_K : tblδ 3 gK = (3, gK, Dir.right) := by decide
theorem d3_o : tblδ 3 go = (4, gK, Dir.right) := by decide
theorem d3_z : tblδ 3 gz = (15, gz, Dir.right) := by decide
theorem d3_x (g : Γ) (h1 : g ≠ gK) (h2 : g ≠ go) (h3 : g ≠ gz) :
    tblδ 3 g = (20, g, Dir.stay) := by simp [tblδ, h1, h2, h3]

-- 状态 0 / 1
theorem d0 (g : Γ) : tblδ 0 g = (1, g, Dir.left) := by simp [tblδ]
theorem d1 (g : Γ) : tblδ 1 g = (2, gH, Dir.left) := by simp [tblδ]

-- 状态 4（跳过 k 段余下）
theorem d4_K : tblδ 4 gK = (4, gK, Dir.right) := by decide
theorem d4_o : tblδ 4 go = (4, go, Dir.right) := by decide
theorem d4_z : tblδ 4 gz = (5, gz, Dir.right) := by decide
theorem d4_x (g : Γ) (h1 : g ≠ gK) (h2 : g ≠ go) (h3 : g ≠ gz) :
    tblδ 4 g = (20, g, Dir.stay) := by simp [tblδ, h1, h2, h3]

-- 状态 5（内层）
theorem d5_M : tblδ 5 gM = (5, gM, Dir.right) := by decide
theorem d5_o : tblδ 5 go = (6, gM, Dir.right) := by decide
theorem d5_z : tblδ 5 gz = (13, gz, Dir.left) := by decide
theorem d5_x (g : Γ) (h1 : g ≠ gM) (h2 : g ≠ go) (h3 : g ≠ gz) :
    tblδ 5 g = (20, g, Dir.stay) := by simp [tblδ, h1, h2, h3]

-- 状态 6（右行找界标）
theorem d6_H : tblδ 6 gH = (7, gH, Dir.right) := by decide
theorem d6_x (g : Γ) (h : g ≠ gH) : tblδ 6 g = (6, g, Dir.right) := by simp [tblδ, h]

-- 状态 7（跳过已消费前缀）
theorem d7_I : tblδ 7 gI = (7, gI, Dir.right) := by decide
theorem d7_C : tblδ 7 gC = (7, gC, Dir.right) := by decide
theorem d7_x (g : Γ) (h1 : g ≠ gI) (h2 : g ≠ gC) : tblδ 7 g = (8, g, Dir.stay) :=
  by simp [tblδ, h1, h2]

-- 状态 8（第 1 个表项）
theorem d8_o : tblδ 8 go = (8, gI, Dir.right) := by decide
theorem d8_z : tblδ 8 gz = (9, gC, Dir.right) := by decide
theorem d8_x (g : Γ) (h1 : g ≠ go) (h2 : g ≠ gz) : tblδ 8 g = (20, g, Dir.stay) :=
  by simp [tblδ, h1, h2]

-- 状态 9（第 2 个表项）
theorem d9_o : tblδ 9 go = (9, gI, Dir.right) := by decide
theorem d9_z : tblδ 9 gz = (10, gC, Dir.right) := by decide
theorem d9_x (g : Γ) (h1 : g ≠ go) (h2 : g ≠ gz) : tblδ 9 g = (20, g, Dir.stay) :=
  by simp [tblδ, h1, h2]

-- 状态 10（第 3 个表项）
theorem d10_o : tblδ 10 go = (10, gI, Dir.right) := by decide
theorem d10_z : tblδ 10 gz = (11, gC, Dir.right) := by decide
theorem d10_x (g : Γ) (h1 : g ≠ go) (h2 : g ≠ gz) : tblδ 10 g = (20, g, Dir.stay) :=
  by simp [tblδ, h1, h2]

-- 状态 11 / 12（左行回 m 段）
theorem d11_M : tblδ 11 gM = (12, gM, Dir.left) := by decide
theorem d11_x (g : Γ) (h : g ≠ gM) : tblδ 11 g = (11, g, Dir.left) := by simp [tblδ, h]
theorem d12_M : tblδ 12 gM = (12, gM, Dir.left) := by decide
theorem d12_x (g : Γ) (h : g ≠ gM) : tblδ 12 g = (5, g, Dir.right) := by simp [tblδ, h]

-- 状态 13（重新武装 m 段）
theorem d13_M : tblδ 13 gM = (13, go, Dir.left) := by decide
theorem d13_z : tblδ 13 gz = (14, gz, Dir.left) := by decide
theorem d13_x (g : Γ) (h1 : g ≠ gM) (h2 : g ≠ gz) : tblδ 13 g = (20, g, Dir.stay) :=
  by simp [tblδ, h1, h2]

-- 状态 14（左行撞空白）
theorem d14_b : tblδ 14 gb = (3, gb, Dir.right) := by decide
theorem d14_x (g : Γ) (h : g ≠ gb) : tblδ 14 g = (14, g, Dir.left) := by simp [tblδ, h]

-- 状态 15（收尾右行找界标）
theorem d15_H : tblδ 15 gH = (16, gH, Dir.right) := by decide
theorem d15_x (g : Γ) (h : g ≠ gH) : tblδ 15 g = (15, g, Dir.right) := by simp [tblδ, h]

-- 状态 16（收尾跳前缀）
theorem d16_I : tblδ 16 gI = (16, gI, Dir.right) := by decide
theorem d16_C : tblδ 16 gC = (16, gC, Dir.right) := by decide
theorem d16_x (g : Γ) (h1 : g ≠ gI) (h2 : g ≠ gC) : tblδ 16 g = (17, g, Dir.stay) :=
  by simp [tblδ, h1, h2]

-- 状态 17（判据）
theorem d17_b : tblδ 17 gb = (18, gb, Dir.stay) := by decide
theorem d17_x (g : Γ) (h : g ≠ gb) : tblδ 17 g = (20, g, Dir.stay) := by simp [tblδ, h]

-- 状态 18（还原）
theorem d18_C : tblδ 18 gC = (18, gz, Dir.left) := by decide
theorem d18_I : tblδ 18 gI = (18, go, Dir.left) := by decide
theorem d18_K : tblδ 18 gK = (18, go, Dir.left) := by decide
theorem d18_M : tblδ 18 gM = (18, go, Dir.left) := by decide
theorem d18_H : tblδ 18 gH = (18, gz, Dir.left) := by decide
theorem d18_b : tblδ 18 gb = (19, gb, Dir.stay) := by decide
theorem d18_x (g : Γ) (h1 : g ≠ gC) (h2 : g ≠ gI) (h3 : g ≠ gK) (h4 : g ≠ gM)
    (h5 : g ≠ gH) (h6 : g ≠ gb) : tblδ 18 g = (18, g, Dir.left) := by
  simp [tblδ, h1, h2, h3, h4, h5, h6]

/-! ## 6. 单步（配置层面） -/

theorem st0_cons (b : Γ) (L : List Γ) (a : Γ) (r : List Γ) :
    tblTM.run 1 ⟨0, b :: L, a, r⟩ = ⟨1, L, b, a :: r⟩ := by
  rw [step1 0 (by decide) (by decide) (b :: L) a r 1 a Dir.left (d0 a)]
  rfl

theorem st1_cons (b : Γ) (L : List Γ) (a : Γ) (r : List Γ) :
    tblTM.run 1 ⟨1, b :: L, a, r⟩ = ⟨2, L, b, gH :: r⟩ := by
  rw [step1 1 (by decide) (by decide) (b :: L) a r 2 gH Dir.left (d1 a)]
  rfl

theorem st3_K (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨3, L, gK, a :: R⟩ = ⟨3, gK :: L, a, R⟩ := by
  rw [step1 3 (by decide) (by decide) L gK (a :: R) 3 gK Dir.right d3_K]
  rfl

theorem st3_o (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨3, L, go, a :: R⟩ = ⟨4, gK :: L, a, R⟩ := by
  rw [step1 3 (by decide) (by decide) L go (a :: R) 4 gK Dir.right d3_o]
  rfl

theorem st3_z (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨3, L, gz, a :: R⟩ = ⟨15, gz :: L, a, R⟩ := by
  rw [step1 3 (by decide) (by decide) L gz (a :: R) 15 gz Dir.right d3_z]
  rfl

theorem st4_go (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨4, L, go, a :: R⟩ = ⟨4, go :: L, a, R⟩ := by
  rw [step1 4 (by decide) (by decide) L go (a :: R) 4 go Dir.right d4_o]
  rfl

theorem st4_K (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨4, L, gK, a :: R⟩ = ⟨4, gK :: L, a, R⟩ := by
  rw [step1 4 (by decide) (by decide) L gK (a :: R) 4 gK Dir.right d4_K]
  rfl

theorem st4_z (b : Γ) (L : List Γ) (R : List Γ) :
    tblTM.run 1 ⟨4, L, gz, b :: R⟩ = ⟨5, gz :: L, b, R⟩ := by
  rw [step1 4 (by decide) (by decide) L gz (b :: R) 5 gz Dir.right d4_z]
  rfl

theorem st5_M (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨5, L, gM, a :: R⟩ = ⟨5, gM :: L, a, R⟩ := by
  rw [step1 5 (by decide) (by decide) L gM (a :: R) 5 gM Dir.right d5_M]
  rfl

theorem st5_o (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨5, L, go, a :: R⟩ = ⟨6, gM :: L, a, R⟩ := by
  rw [step1 5 (by decide) (by decide) L go (a :: R) 6 gM Dir.right d5_o]
  rfl

theorem st5_z (b : Γ) (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨5, b :: L, gz, a :: R⟩ = ⟨13, L, b, gz :: a :: R⟩ := by
  rw [step1 5 (by decide) (by decide) (b :: L) gz (a :: R) 13 gz Dir.left d5_z]
  rfl

theorem st6_H (L : List Γ) (R : List Γ) :
    tblTM.run 1 (cf 6 L (gH :: R)) = cf 7 (gH :: L) R := by
  rw [cf_cons, step1 6 (by decide) (by decide) L gH R 7 gH Dir.right d6_H]
  cases R with
  | nil => rfl
  | cons b t => rfl

theorem st6_x (b : Γ) (L : List Γ) (a : Γ) (R : List Γ) (hb : b ≠ gH) :
    tblTM.run 1 ⟨6, L, b, a :: R⟩ = ⟨6, b :: L, a, R⟩ := by
  rw [step1 6 (by decide) (by decide) L b (a :: R) 6 b Dir.right (d6_x b hb)]
  rfl

theorem st7_I (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨7, L, gI, a :: R⟩ = ⟨7, gI :: L, a, R⟩ := by
  rw [step1 7 (by decide) (by decide) L gI (a :: R) 7 gI Dir.right d7_I]
  rfl

theorem st7_C (L : List Γ) (a : Γ) (R : List Γ) :
    tblTM.run 1 ⟨7, L, gC, a :: R⟩ = ⟨7, gC :: L, a, R⟩ := by
  rw [step1 7 (by decide) (by decide) L gC (a :: R) 7 gC Dir.right d7_C]
  rfl

theorem st7_x (a : Γ) (L : List Γ) (R : List Γ) (h1 : a ≠ gI) (h2 : a ≠ gC) :
    tblTM.run 1 (cf 7 L (a :: R)) = cf 8 L (a :: R) := by
  rw [cf_cons, step1 7 (by decide) (by decide) L a R 8 a Dir.stay (d7_x a h1 h2)]
  rfl

/-! ## 7. 列表辅助 -/

theorem rep_succ_cons (n : ℕ) (a : Γ) (l : List Γ) :
    List.replicate (n + 1) a ++ l = a :: (List.replicate n a ++ l) := by
  rw [List.replicate_succ, List.cons_append]

theorem rep_cons_succ (n : ℕ) (a : Γ) (l : List Γ) :
    List.replicate n a ++ (a :: l) = List.replicate (n + 1) a ++ l := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append, ih]

theorem length_markG (l : List Γ) : (markG l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [markG]; split <;> simp [ih]

/-! ## 8. 行走（批量） -/

/-- 状态 2：左行到最左空白，再右移一步。 -/
theorem walkL : ∀ (L : List Γ) (a : Γ) (R : List Γ), AllNe gb L → a ≠ gb →
    tblTM.run (L.length + 2) ⟨2, L, a, R⟩ = cf 3 [gb] (L.reverse ++ a :: R)
  | [], a, R, _, ha => by
    rw [show ([].length : ℕ) + 2 = 1 + 1 from rfl, TM.run_add]
    have h1 : tblTM.run 1 ⟨2, [], a, R⟩ = ⟨2, [], gb, a :: R⟩ := by
      rw [step1 2 (by decide) (by decide) [] a R 2 a Dir.left (by simp [tblδ, ha])]
      rfl
    rw [h1, show tblTM.run 1 ⟨2, [], gb, a :: R⟩ = cf 3 [gb] (a :: R) from by
      rw [step1 2 (by decide) (by decide) [] gb (a :: R) 3 gb Dir.right (by decide)]
      rfl]
    simp only [List.reverse_nil, List.nil_append]
  | b :: L', a, R, hne, ha => by
    have hb : b ≠ gb := hne b (by simp)
    have hne' : AllNe gb L' := hne.tail
    rw [show (b :: L').length + 2 = 1 + (L'.length + 2) from by
      simp only [List.length_cons]; omega, TM.run_add]
    rw [show tblTM.run 1 ⟨2, b :: L', a, R⟩ = ⟨2, L', b, a :: R⟩ from by
      rw [step1 2 (by decide) (by decide) (b :: L') a R 2 a Dir.left (by simp [tblδ, ha])]
      rfl]
    rw [walkL L' b (a :: R) hne' hb]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- 状态 3：右行跳过一串 `K`。 -/
theorem walk3 (j : ℕ) (L : List Γ) (a : Γ) (R : List Γ) (ha : a ≠ gK) :
    tblTM.run (j + 1) ⟨3, L, gK, List.replicate j gK ++ a :: R⟩
      = cf 3 (List.replicate (j + 1) gK ++ L) (a :: R) := by
  induction j generalizing L with
  | zero =>
    show tblTM.run 1 ⟨3, L, gK, a :: R⟩ = cf 3 (List.replicate 1 gK ++ L) (a :: R)
    rw [st3_K]; rfl
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [rep_succ_cons k gK (a :: R), st3_K L gK (List.replicate k gK ++ a :: R), ih (gK :: L)]
    rw [rep_cons_succ (k + 1) gK L]
    rw [show 1 + (k + 1) = k + 1 + 1 from by omega]

/-- 状态 5：右行跳过一串 `M`。 -/
theorem walk5 (j : ℕ) (L : List Γ) (a : Γ) (R : List Γ) (ha : a ≠ gM) :
    tblTM.run (j + 1) ⟨5, L, gM, List.replicate j gM ++ a :: R⟩
      = cf 5 (List.replicate (j + 1) gM ++ L) (a :: R) := by
  induction j generalizing L with
  | zero =>
    show tblTM.run 1 ⟨5, L, gM, a :: R⟩ = cf 5 (List.replicate 1 gM ++ L) (a :: R)
    rw [st5_M]; rfl
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [rep_succ_cons k gM (a :: R), st5_M L gM (List.replicate k gM ++ a :: R), ih (gM :: L)]
    rw [rep_cons_succ (k + 1) gM L]
    rw [show 1 + (k + 1) = k + 1 + 1 from by omega]

/-- 状态 4：跳过 `K`/`o` 阵，停在 `z` 并进入内层。 -/
theorem walk4 : ∀ (A : List Γ) (L : List Γ) (b : Γ) (R : List Γ),
    (b = gK ∨ b = go) → (∀ a ∈ A, a = gK ∨ a = go) →
    tblTM.run (A.length + 2) ⟨4, L, b, A ++ gz :: R⟩
      = cf 5 ((b :: (A ++ [gz])).reverse ++ L) R
  | [], L, b, R, hb, _ => by
    rw [show ([].length : ℕ) + 2 = 1 + 1 from rfl, TM.run_add]
    simp only [List.nil_append]
    rw [show tblTM.run 1 ⟨4, L, b, gz :: R⟩ = ⟨4, b :: L, gz, R⟩ from by
      rcases hb with rfl | rfl
      · exact st4_K L gz R
      · exact st4_go L gz R]
    rw [show tblTM.run 1 ⟨4, b :: L, gz, R⟩ = cf 5 (gz :: b :: L) R from by
      cases R with
      | nil =>
        rw [step1 4 (by decide) (by decide) (b :: L) gz [] 5 gz Dir.right d4_z]
        rfl
      | cons c t => rw [st4_z c (b :: L) t]; rfl]
    simp
  | c :: A', L, b, R, hb, hA => by
    have hc : c = gK ∨ c = go := hA c (by simp)
    have hA' : ∀ a ∈ A', a = gK ∨ a = go := fun a ha => hA a (by simp [ha])
    rw [show (c :: A').length + 2 = 1 + (A'.length + 2) from by
      simp only [List.length_cons]; omega, TM.run_add]
    simp only [List.cons_append]
    rw [show tblTM.run 1 ⟨4, L, b, c :: (A' ++ gz :: R)⟩ = ⟨4, b :: L, c, A' ++ gz :: R⟩ from by
      rcases hb with rfl | rfl
      · exact st4_K L c (A' ++ gz :: R)
      · exact st4_go L c (A' ++ gz :: R)]
    rw [walk4 A' (b :: L) c R hc hA']
    simp

/-- 状态 6：右行到界标 `H` 并越过它。 -/
theorem walk6 : ∀ (A : List Γ) (L : List Γ) (b : Γ) (R : List Γ),
    b ≠ gH → AllNe gH A →
    tblTM.run (A.length + 2) ⟨6, L, b, A ++ gH :: R⟩
      = cf 7 ((b :: (A ++ [gH])).reverse ++ L) R
  | [], L, b, R, hb, _ => by
    rw [show ([].length : ℕ) + 2 = 1 + 1 from rfl, TM.run_add]
    simp only [List.nil_append]
    rw [show tblTM.run 1 ⟨6, L, b, gH :: R⟩ = ⟨6, b :: L, gH, R⟩ from by
      exact st6_x b L gH R hb]
    rw [show tblTM.run 1 ⟨6, b :: L, gH, R⟩ = cf 7 (gH :: b :: L) R from by
      cases R with
      | nil =>
        rw [step1 6 (by decide) (by decide) (b :: L) gH [] 7 gH Dir.right d6_H]
        rfl
      | cons c t =>
        rw [show tblTM.run 1 ⟨6, b :: L, gH, c :: t⟩ = ⟨7, gH :: b :: L, c, t⟩ from by
          rw [step1 6 (by decide) (by decide) (b :: L) gH (c :: t) 7 gH Dir.right d6_H]; rfl]
        rfl]
    simp
  | c :: A', L, b, R, hb, hA => by
    have hc : c ≠ gH := hA.head
    have hA' : AllNe gH A' := hA.tail
    rw [show (c :: A').length + 2 = 1 + (A'.length + 2) from by
      simp only [List.length_cons]; omega, TM.run_add]
    simp only [List.cons_append]
    rw [show tblTM.run 1 ⟨6, L, b, c :: (A' ++ gH :: R)⟩ = ⟨6, b :: L, c, A' ++ gH :: R⟩ from by
      exact st6_x b L c (A' ++ gH :: R) hb]
    rw [walk6 A' (b :: L) c R hc hA']
    simp

/-- 状态 7：右行跳过已消费前缀 `I`/`C`，落在下一个非 `I`/`C` 格（`stay`）。 -/
theorem walk7 : ∀ (A : List Γ) (a : Γ) (L R : List Γ),
    (∀ s ∈ A, s = gI ∨ s = gC) → a ≠ gI → a ≠ gC →
    tblTM.run (A.length + 1) (cf 7 L (A ++ a :: R)) = cf 8 (A.reverse ++ L) (a :: R)
  | [], a, L, R, _, h1, h2 => by
    rw [show ([].length : ℕ) + 1 = 1 from rfl]
    simp only [List.nil_append, List.reverse_nil]
    exact st7_x a L R h1 h2
  | b :: A', a, L, R, hA, h1, h2 => by
    have hb : b = gI ∨ b = gC := hA b (by simp)
    have hA' : ∀ s ∈ A', s = gI ∨ s = gC := fun s hs => hA s (by simp [hs])
    rw [show (b :: A').length + 1 = 1 + (A'.length + 1) from by
      simp only [List.length_cons]; omega, TM.run_add]
    simp only [List.cons_append]
    rw [show tblTM.run 1 (cf 7 L (b :: (A' ++ a :: R))) = cf 7 (b :: L) (A' ++ a :: R) from by
      rcases hb with rfl | rfl
      · cases A' with
        | nil => simp only [List.nil_append, List.cons_append, cf_cons, st7_I]
        | cons d A'' => simp only [List.cons_append, cf_cons, st7_I]
      · cases A' with
        | nil => simp only [List.nil_append, List.cons_append, cf_cons, st7_C]
        | cons d A'' => simp only [List.cons_append, cf_cons, st7_C]]
    rw [walk7 A' a (b :: L) R hA' h1 h2]
    simp

/-! ## 9. 表项消费（`1^n 0` 一项 / 恰好三项） -/

theorem markG_append (x y : List Γ) : markG (x ++ y) = markG x ++ markG y := by
  induction x with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append, markG]; split <;> simp [ih]

theorem markG_cons_go (t : List Γ) : markG (go :: t) = gI :: markG t := by
  simp [markG]

theorem markG_cons_gz (t : List Γ) : markG (gz :: t) = gC :: markG t := by
  simp [markG]

theorem markG_encNatG (k : ℕ) : markG (encNatG k) = List.replicate k gI ++ [gC] := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [show encNatG (n + 1) = go :: encNatG n from by
      simp only [encNatG, List.replicate_succ, List.cons_append], markG_cons_go, ih,
      show gI :: (List.replicate n gI ++ [gC]) = List.replicate (n + 1) gI ++ [gC] from by
        rw [List.replicate_succ, List.cons_append]]

theorem Marked_cons {x : List Γ} {a : Γ} (ha : a = gI ∨ a = gC) (hx : Marked x) :
    Marked (a :: x) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | h
  · exact ha
  · exact hx b h

theorem marked_markG {l : List Γ} (h : ND l) : Marked (markG l) := by
  induction l with
  | nil => intro a ha; simp [markG] at ha
  | cons b t ih =>
    have hb : b = go ∨ b = gz := h b (by simp)
    have ht : ND t := fun x hx => h x (by simp [hx])
    rcases hb with rfl | rfl
    · rw [markG_cons_go]
      exact Marked_cons (Or.inl rfl) (ih ht)
    · rw [markG_cons_gz]
      exact Marked_cons (Or.inr rfl) (ih ht)

theorem Marked_append {x y : List Γ} (hx : Marked x) (hy : Marked y) : Marked (x ++ y) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hx a h
  · exact hy a h

theorem ND_append {x y : List Γ} (hx : ND x) (hy : ND y) : ND (x ++ y) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hx a h
  · exact hy a h

/-- 表项值为 0（只有 `z`）。 -/
theorem itemZ (q q' : ℕ) (h2 : tblδ q gz = (q', gC, Dir.right)) (hq1 : q ≠ 19) (hq2 : q ≠ 20)
    (L : List Γ) (R : List Γ) :
    tblTM.run 1 ⟨q, L, gz, R⟩ = cf q' (gC :: L) R := by
  rw [step1 q hq1 hq2 L gz R q' gC Dir.right h2]
  cases R with
  | nil => rfl
  | cons b t => rfl

/-- 表项值 `k+1`（首格已给出，后随 `k` 个 `o` 与段尾 `z`）。 -/
theorem itemGen (q q' : ℕ) (h1 : tblδ q go = (q, gI, Dir.right))
    (h2 : tblδ q gz = (q', gC, Dir.right)) (hq1 : q ≠ 19) (hq2 : q ≠ 20) :
    ∀ (k : ℕ) (L : List Γ) (R : List Γ),
      tblTM.run (k + 2) ⟨q, L, go, List.replicate k go ++ gz :: R⟩
        = cf q' ((List.replicate (k + 1) gI ++ [gC]).reverse ++ L) R
  | 0, L, R => by
    rw [show 0 + 2 = 1 + 1 from rfl, TM.run_add]
    simp only [List.replicate_zero, List.nil_append]
    rw [step1 q hq1 hq2 L go (gz :: R) q gI Dir.right h1,
      show tblTM.move q L gI (gz :: R) Dir.right = ⟨q, gI :: L, gz, R⟩ from rfl,
      show tblTM.run 1 ⟨q, gI :: L, gz, R⟩ = cf q' (gC :: gI :: L) R from
        itemZ q q' h2 hq1 hq2 (gI :: L) R]
    rfl
  | k + 1, L, R => by
    rw [show List.replicate (k + 1) go ++ gz :: R = go :: (List.replicate k go ++ gz :: R) from by
        rw [List.replicate_succ, List.cons_append],
      show k + 1 + 2 = 1 + (k + 2) from by omega, TM.run_add,
      step1 q hq1 hq2 L go (go :: (List.replicate k go ++ gz :: R)) q gI Dir.right h1,
      show tblTM.move q L gI (go :: (List.replicate k go ++ gz :: R)) Dir.right
          = ⟨q, gI :: L, go, List.replicate k go ++ gz :: R⟩ from rfl,
      itemGen q q' h1 h2 hq1 hq2 k (gI :: L) R,
      show (List.replicate (k + 2) gI ++ [gC]).reverse ++ L
          = (List.replicate (k + 1) gI ++ [gC]).reverse ++ gI :: L from by
        simp [List.replicate_succ, List.reverse_cons, List.append_assoc, List.cons_append]]

/-- 任意表项 `1^a 0`：从 `cf q L (encNatG a ++ R)` 消费到状态 `q'`。 -/
theorem itemAny (q q' : ℕ) (h1 : tblδ q go = (q, gI, Dir.right))
    (h2 : tblδ q gz = (q', gC, Dir.right)) (hq1 : q ≠ 19) (hq2 : q ≠ 20)
    (a : ℕ) (L : List Γ) (R : List Γ) :
    tblTM.run (a + 1) (cf q L (encNatG a ++ R))
      = cf q' ((markG (encNatG a)).reverse ++ L) R := by
  cases a with
  | zero =>
    rw [show encNatG 0 ++ R = gz :: R from rfl, cf_cons,
      itemZ q q' h2 hq1 hq2 L R, markG_encNatG]
    rfl
  | succ k =>
    rw [show encNatG (k + 1) ++ R = go :: (List.replicate k go ++ gz :: R) from by
        simp only [encNatG, List.replicate_succ, List.cons_append, List.singleton_append,
          List.append_assoc, List.nil_append],
      cf_cons, show k + 1 + 1 = k + 2 from rfl,
      itemGen q q' h1 h2 hq1 hq2 k L R, markG_encNatG]

theorem item8 (k : ℕ) (L : List Γ) (R : List Γ) :
    tblTM.run (k + 1) (cf 8 L (encNatG k ++ R))
      = cf 9 ((markG (encNatG k)).reverse ++ L) R :=
  itemAny 8 9 d8_o d8_z (by decide) (by decide) k L R

theorem item9 (k : ℕ) (L : List Γ) (R : List Γ) :
    tblTM.run (k + 1) (cf 9 L (encNatG k ++ R))
      = cf 10 ((markG (encNatG k)).reverse ++ L) R :=
  itemAny 9 10 d9_o d9_z (by decide) (by decide) k L R

theorem item10 (k : ℕ) (L : List Γ) (R : List Γ) :
    tblTM.run (k + 1) (cf 10 L (encNatG k ++ R))
      = cf 11 ((markG (encNatG k)).reverse ++ L) R :=
  itemAny 10 11 d10_o d10_z (by decide) (by decide) k L R

/-- 状态 7 在表项起点：一步（`stay`）进状态 8。 -/
theorem st7_start (a : ℕ) (L : List Γ) (Y : List Γ) :
    tblTM.run 1 (cf 7 L (encNatG a ++ Y)) = cf 8 L (encNatG a ++ Y) := by
  cases a with
  | zero =>
    rw [show encNatG 0 ++ Y = gz :: Y from rfl, cf_cons,
      step1 7 (by decide) (by decide) L gz Y 8 gz Dir.stay (d7_x gz (by decide) (by decide)),
      cf_cons]
    rfl
  | succ k =>
    rw [show encNatG (k + 1) ++ Y = go :: (encNatG k ++ Y) from by
        simp only [encNatG, List.replicate_succ, List.cons_append],
      cf_cons,
      step1 7 (by decide) (by decide) L go (encNatG k ++ Y) 8 go Dir.stay
        (d7_x go (by decide) (by decide)), cf_cons]
    rfl

/-- **恰好三项**：从 `7`（头在第一个表项起点）出发，消费 `1^a 0 1^b 0 1^c 0`，
到 `11`（头在第四项起点，或表段后的空白）。 -/
theorem item3 (a b c : ℕ) (L : List Γ) (R : List Γ) :
    tblTM.run (a + b + c + 4) (cf 7 L (encNatG a ++ (encNatG b ++ (encNatG c ++ R))))
      = cf 11 ((markG (encNatG c)).reverse ++ ((markG (encNatG b)).reverse ++
          ((markG (encNatG a)).reverse ++ L))) R := by
  rw [show a + b + c + 4 = 1 + (a + b + c + 3) from by omega, TM.run_add,
    st7_start a L (encNatG b ++ (encNatG c ++ R))]
  rw [show a + b + c + 3 = (a + 1) + (b + c + 2) from by omega, TM.run_add,
    item8 a L (encNatG b ++ (encNatG c ++ R))]
  rw [show b + c + 2 = (b + 1) + (c + 1) from by omega, TM.run_add,
    item9 b ((markG (encNatG a)).reverse ++ L) (encNatG c ++ R)]
  rw [item10 c ((markG (encNatG b)).reverse ++ ((markG (encNatG a)).reverse ++ L)) R]

/-! ## 9b. 回程（11/12：从表段回到 m 段起点） -/

/-- 状态 11：左行越过非 `M` 阵，落到 `M` 上并左移一步，进状态 12。 -/
theorem walk11 : ∀ (A : List Γ) (c : Γ) (K : List Γ) (a : Γ) (R : List Γ),
    a ≠ gM → (∀ s ∈ A, s ≠ gM) →
    tblTM.run (A.length + 2) ⟨11, A ++ (gM :: (c :: K)), a, R⟩
      = ⟨12, K, c, gM :: (A.reverse ++ a :: R)⟩
  | [], c, K, a, R, ha, _ => by
    rw [show ([].length : ℕ) + 2 = 1 + 1 from rfl, TM.run_add]
    simp only [List.nil_append, List.reverse_nil, List.nil_append]
    rw [step1 11 (by decide) (by decide) (gM :: (c :: K)) a R 11 a Dir.left (d11_x a ha),
      show tblTM.move 11 (gM :: (c :: K)) a R Dir.left = ⟨11, c :: K, gM, a :: R⟩ from rfl,
      show tblTM.run 1 ⟨11, c :: K, gM, a :: R⟩ = ⟨12, K, c, gM :: a :: R⟩ from by
        rw [step1 11 (by decide) (by decide) (c :: K) gM (a :: R) 12 gM Dir.left d11_M]
        rfl]
  | b :: A', c, K, a, R, ha, hA => by
    have hb : b ≠ gM := hA b (by simp)
    have hA' : ∀ s ∈ A', s ≠ gM := fun s hs => hA s (by simp [hs])
    rw [show (b :: A') ++ (gM :: (c :: K)) = b :: (A' ++ (gM :: (c :: K))) from by
        rw [List.cons_append],
      show (b :: A').length + 2 = 1 + (A'.length + 2) from by
        simp only [List.length_cons]; omega, TM.run_add,
      step1 11 (by decide) (by decide) (b :: (A' ++ (gM :: (c :: K)))) a R 11 a Dir.left
        (d11_x a ha),
      show tblTM.move 11 (b :: (A' ++ (gM :: (c :: K)))) a R Dir.left
        = ⟨11, A' ++ (gM :: (c :: K)), b, a :: R⟩ from rfl,
      walk11 A' c K b (a :: R) hb hA',
      show gM :: (A'.reverse ++ b :: a :: R) = gM :: ((b :: A').reverse ++ a :: R) from by
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]]

/-- 状态 12：左行吃掉 `M` 阵，然后右移一格回到 `m` 段首格。 -/
theorem walk12 : ∀ (j : ℕ) (b : Γ) (L : List Γ) (R : List Γ), b ≠ gM →
    tblTM.run (j + 2) ⟨12, List.replicate j gM ++ (b :: L), gM, R⟩
      = ⟨5, b :: L, gM, List.replicate j gM ++ R⟩
  | 0, b, L, R, hb => by
    rw [show List.replicate 0 gM ++ (b :: L) = b :: L from by
        rw [List.replicate_zero, List.nil_append],
      show 0 + 2 = 1 + 1 from rfl, TM.run_add,
      step1 12 (by decide) (by decide) (b :: L) gM R 12 gM Dir.left d12_M,
      show tblTM.move 12 (b :: L) gM R Dir.left = ⟨12, L, b, gM :: R⟩ from rfl,
      step1 12 (by decide) (by decide) L b (gM :: R) 5 b Dir.right (d12_x b hb),
      show tblTM.move 5 L b (gM :: R) Dir.right = ⟨5, b :: L, gM, R⟩ from rfl,
      show (R : List Γ) = List.replicate 0 gM ++ R from by
        rw [List.replicate_zero, List.nil_append]]
    simp
  | k + 1, b, L, R, hb => by
    rw [show List.replicate (k + 1) gM ++ (b :: L) = gM :: (List.replicate k gM ++ (b :: L)) from by
        rw [List.replicate_succ, List.cons_append],
      show k + 1 + 2 = 1 + (k + 2) from by omega, TM.run_add,
      step1 12 (by decide) (by decide) (gM :: (List.replicate k gM ++ (b :: L))) gM R 12 gM
        Dir.left d12_M,
      show tblTM.move 12 (gM :: (List.replicate k gM ++ (b :: L))) gM R Dir.left
        = ⟨12, List.replicate k gM ++ (b :: L), gM, gM :: R⟩ from rfl,
      walk12 k b L (gM :: R) hb,
      show List.replicate k gM ++ (gM :: R) = List.replicate (k + 1) gM ++ R from
        rep_cons_succ k gM R]

/-! ## 10. 有限状态性 -/

/-- `δ` 只在状态 `0..20` 上非平凡。 -/
theorem tblTM_support (q : ℕ) (g : Γ) (h : 21 ≤ q) : tblδ q g = (20, g, Dir.stay) := by
  unfold tblδ
  split
  all_goals first | rfl | omega

/-! ## 11. 公理检查 -/

#print axioms item3
#print axioms itemAny
#print axioms walkL
#print axioms walk3
#print axioms walk6
#print axioms walk7
#print axioms marked_markG
#print axioms walk11
#print axioms walk12

/-! ## 卡点（本文件未完成部分，留给下一张卡）

1. **`oneIter`（内层一次迭代）**：需要把 `walk5 → 5_o → walk6 → walk7 → item8/9/10 → back(11/12)`
   串起来，且中间配置的左带是「三项标记 ++ P.reverse ++ [H] ++ D.reverse ++ [z] ++ o^r」。
   难点是 `back` 的两段左行（11 停在第一个 `M`、12 越过 `M` 阵后右移一格回段首），
   左带形状要通过 `List.reverse_append` 逐段对齐；`cf` 只在右带语法上是 cons 时能展开，
   所以 `back` 必须用「头符号显式 + 左带显式」的写法 —— `walk11`/`walk12` 已证，直接把
   `walk11`（`A.length+2` 步）与 `walk12`（`j+2` 步）用 `TM.run_add` 串起来即可，
   左带取 `A = M₀.reverse ++ P.reverse ++ [H] ++ D.reverse ++ [z] ++ o^(r-1)`、`c` 取 `z`。
2. **`innerRun` / `outerRun`**：分别对 `m`、`k` 归纳，每次迭代吐出 3 个表项 + 一次 `K`/`M` 记号；
   `outerRun` 每轮还要「重新武装」`m` 段（`13`：`M → o`，步数 `m+2`）。
3. **收尾**：`15/16/17` 跳前缀看下一格（空白 ⇒ accept 前先 `18` 全带还原）。
4. **步数界**：单次迭代 ≈ `2*(|D|+|P|+m) + (a+b+c+9)`；迭代总数 ≤ `min(3km, 表长)/3 + 1 ≤ |w|/3 + 1`，
   故总步数 ≤ `C*(|w|+1)^2`（`C` 取 60 足够）。**注意**：`3*k*m` 从不物化，`3` 只在 `8→9→10` 三个状态里出现。
5. 卡里建议字母表 `m=5`；本文件用 **8 符号**（`z o b K M C H I`），因为 `blank` 必须与编码的 `0`（`z`）
   区分开（卡 §3 要求「下一格不是 `1` 也不是 `0`」，`TapeDecoder` 的 `blank = hz = 0` 做不到），
   且「已消费」需要 3 个不同记号（`K`/`M`/`C,I`）。状态仍然固定 21 个。
-/
