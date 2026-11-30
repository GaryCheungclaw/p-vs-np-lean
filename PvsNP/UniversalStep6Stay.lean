/-
# L143 · `step6` 的 `dir = stay` 支**总装骨架**

新文件，**不改任何已存在 `.lean`**。零 sorry / 零假定理 / **不假设帧引理已证**。

## 这一支为什么最短

`dir = stay` 时（L115 §3，机检 `stepByEntry_stay_head`）：

* 引擎末步（`wr q a (3w)`）`stay` 且写回 `(entryOf).sym` ⇒ 头格内容**已经就是**目标块首格，
  **不需要移位**、**不需要重编码**（`symIdx_f6_e3` 已证值那一半对）。
* 所以 stay 支 = **引擎相 + 补锚相** = `ea6`（L127，`PvsNP/UniversalAnchorWire.lean`），
  一步不多：`7w+3`（引擎）+ 1（切相 `stay`）+ 1（补锚 `stay`）= **`7w+3+2`**。

## 交付

| 名 | 内容 |
|---|---|
| `stayEngineLanding` | `hEngine` 的**精确形式**（`Prop`，只定义不声称成立）：引擎 `7w+3` 步落点 = `⟨haltAccept, L, f6 none, rest⟩` |
| `stayEngineLandingEntry` | 把起点钉成 `go1 0` 入口形的版本（下一棒帧引理证完直接填这一条） |
| **`stayBranch_wire`** | **stay 支主定理**：`hEngine ⇒ (ea6 U w).run (7w+3+2) ⟨inl c₀⟩ = ⟨inr 1, L, mkA, rest⟩` |
| `stayBranch_wire_tape` / `_accept` / `_halted` | 带子形 / 落点接受 / 落点停机 |
| `stayBranch_steps` | `2 + (7w+3) = 7w+5`（纯算术，`rfl`） |
| **`stayBranch_image`**（+ `_tape`） | **无条件实例**：`f6` 像带上（`ea6_image_restore` 的直接实例化） |

## 唯一的欠账（诚实记账）

`stayEngineLanding` / `stayEngineLandingEntry` **本文件不证**；它正是
`PvsNP/UniversalEngineFrameFits.lean`（另一条线）要交的帧引理。
⚠️ 不要拿 `UniversalStep6Final.EngineFrame`（`:263`）当它——那个目标形**已证假**。
-/
import PvsNP.UniversalAnchorWire

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivStep6Stay

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivStep6Final
open PvsNP.UnivAnchorWire

/-! ## §1 `hEngine`：显式前提（只定义，不证） -/

/-- **`hEngine`（抽象形）**：引擎从 `c₀` 出发 `7w+3` 步后**恰好**落在
`⟨haltAccept, L, f6 none, rest⟩`（头格是 `f6 none` 哨兵、左帧 `L`、右尾 `rest` 都还是裸 `Sym6`）。
这就是 S1 帧引理要交的东西，本文件把它当**假设**用。 -/
def stayEngineLanding {k : ℕ} (w : ℕ) (U : TM (Fin k) (Fin 3))
    (c₀ : Cfg (DSt k) Sym6) (L rest : List Sym6) : Prop :=
  (deltaEngine6 U w).run (7 * w + 3) c₀
    = ⟨(deltaEngine6 U w).accept, L, f6 none, rest⟩

/-- **`hEngine`（入口钉死形）**：起点就是布局给的 `go1 0` 入口形
（左帧 `L`、头 `f6 (some true)`、右侧 `bits.tail.map f6 ++ rest`），
落点左侧是 `((bitsList w (entryOf U q a)).map f6).reverse ++ L`。
下一棒帧引理证完**直接填这一条**（`stayBranch_entry_wire` 已备好）。 -/
def stayEngineLandingEntry {k : ℕ} (w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (L rest : List Sym6) : Prop :=
  (deltaEngine6 U w).run (7 * w + 3)
      ⟨DSt.go1 0, L, f6 (some true),
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6) ++ rest⟩
    = ⟨(deltaEngine6 U w).accept,
        ((bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 none, rest⟩

/-! ## §2 stay 支主定理（吃 `hEngine`） -/

/-- **★ stay 支总装**：`dir = stay` 不需要移位/重编码，直接吃 `ea6`。
`7w+3`（引擎）+ 2（切相 + 补锚）⇒ 落点 `⟨inr 1, L, mkA, rest⟩`：接受态、锚补回头格、
左帧 `L` 与右尾 `rest` **原样**。 -/
theorem stayBranch_wire {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (c₀ : Cfg (DSt k) Sym6) (L rest : List Sym6)
    (hEngine : stayEngineLanding w U c₀ L rest) :
    (ea6 U w).run (7 * w + 3 + 2) ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩
      = ⟨Sum.inr 1, L, mkA, rest⟩ := by
  rw [show 7 * w + 3 + 2 = 2 + (7 * w + 3) from by omega]
  exact ea6_run_restore U (7 * w + 3) c₀ L rest hEngine

/-- stay 支落点的**带子形**：`L.reverse ++ mkA :: rest`（锚回到下一入口块起点）。 -/
theorem stayBranch_wire_tape {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (c₀ : Cfg (DSt k) Sym6) (L rest : List Sym6)
    (hEngine : stayEngineLanding w U c₀ L rest) :
    PvsNP.UnivFinS4.tapeOf
        ((ea6 U w).run (7 * w + 3 + 2)
          ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩)
      = L.reverse ++ mkA :: rest := by
  rw [stayBranch_wire U c₀ L rest hEngine]
  rfl

/-- stay 支落点**状态 = 接受**。 -/
theorem stayBranch_wire_accept {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (c₀ : Cfg (DSt k) Sym6) (L rest : List Sym6)
    (hEngine : stayEngineLanding w U c₀ L rest) :
    ((ea6 U w).run (7 * w + 3 + 2)
        ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩).state
      = (ea6 U w).accept := by
  rw [stayBranch_wire U c₀ L rest hEngine]
  rfl

/-- stay 支落点**已停机**（可直接接下一入口段的 `run_of_halted`）。 -/
theorem stayBranch_wire_halted {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (c₀ : Cfg (DSt k) Sym6) (L rest : List Sym6)
    (hEngine : stayEngineLanding w U c₀ L rest) :
    (ea6 U w).halted
      ((ea6 U w).run (7 * w + 3 + 2)
        ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩) := by
  rw [stayBranch_wire U c₀ L rest hEngine]
  exact ea6_halted_inr1 U L mkA rest

/-- 步数记账：`2 + (7w+3) = 7w+5`（纯算术）。 -/
theorem stayBranch_steps (w : ℕ) : 2 + (7 * w + 3) = 7 * w + 5 := by omega

/-- 入口钉死形的 stay 支（下一棒帧引理证完 `stayEngineLandingEntry` 就能直接用）。 -/
theorem stayBranch_entry_wire {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (L rest : List Sym6)
    (h : stayEngineLandingEntry w U q a d0 L rest) :
    (ea6 U w).run (7 * w + 3 + 2)
        ⟨Sum.inl (DSt.go1 0), L, f6 (some true),
          ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6) ++ rest⟩
      = ⟨Sum.inr 1, ((bitsList w (entryOf U q a)).map f6).reverse ++ L, mkA, rest⟩ := by
  rw [show 7 * w + 3 + 2 = 2 + (7 * w + 3) from by omega]
  exact ea6_run_restore U (7 * w + 3) _ _ _ h

/-! ## §3 不需要 `hEngine` 的实例：`f6` 像带上无条件成立

`ea6_image_restore`（L127，已证）在 `f6` 像带上给逐字落点 ⇒ stay 支在这里**零假设**。 -/

/-- **★ 无条件 stay 支（像带）**：`n = 7w+3`、起点是 `f6` 像带，
则 `7w+3+2` 步后落在「接受态 + 锚补回 + 左帧/右尾原样」。**不含任何假设**。 -/
theorem stayBranch_image {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    (ea6 U w).run (7 * w + 3 + 2)
        ⟨Sum.inl (DSt.go1 0), pre.map f6, f6 (some true),
          ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post).map f6⟩
      = ⟨Sum.inr 1, ((bitsList w (entryOf U q a)).reverse ++ pre).map f6, mkA, post.map f6⟩ := by
  rw [show 7 * w + 3 + 2 = 2 + (7 * w + 3) from by omega]
  exact ea6_image_restore U q a d0 he he' hq ha pre post

/-- 无条件实例的带子形：`(bits e').reverse ++ pre` 正序在左、锚回头格。 -/
theorem stayBranch_image_tape {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    PvsNP.UnivFinS4.tapeOf
        ((ea6 U w).run (7 * w + 3 + 2)
          ⟨Sum.inl (DSt.go1 0), pre.map f6, f6 (some true),
            ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post).map f6⟩)
      = (((bitsList w (entryOf U q a)).reverse ++ pre).map f6).reverse ++ mkA :: post.map f6 := by
  rw [stayBranch_image U q a d0 he he' hq ha pre post]
  rfl

end UnivStep6Stay
end PvsNP

#print axioms PvsNP.UnivStep6Stay.stayBranch_wire
#print axioms PvsNP.UnivStep6Stay.stayBranch_wire_tape
#print axioms PvsNP.UnivStep6Stay.stayBranch_wire_accept
#print axioms PvsNP.UnivStep6Stay.stayBranch_wire_halted
#print axioms PvsNP.UnivStep6Stay.stayBranch_entry_wire
#print axioms PvsNP.UnivStep6Stay.stayBranch_image
#print axioms PvsNP.UnivStep6Stay.stayBranch_image_tape
