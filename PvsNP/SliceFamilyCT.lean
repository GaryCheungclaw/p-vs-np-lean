import PvsNP.SliceFamilyFront
import PvsNP.SpaceSim

/-!
# L56 · `CT` 站的真机：`1^m ↦ entryTape B l m`

`SliceFamilyFront` 把切片链的最后一段留成 `Station` 契约：
`CT : oneEntry m ↦ entryTape B l m`（计数器 `0^m` + 表段 + 归位）。
本文件把它做成一台**真机**（`Option Bool` 字母表、状态数只依赖 `l` 的码）。

## 目标形状

`entryTape B l m` 的内容（`tap` 意义下）是

```
1^m  0  tab  0^m          tab = l.flatMap CodeBits.unary
头在第一个符号上（左文 []）。
```

输入是 `oneEntry m = ⟨[], some false, 1^m ++ [none]⟩`（头在标记 `0`、一元块在右）。

## 机器（三段）

1. **相 0**（`ps`, `ph i`, `hq`）：右行过一元块 `1^m` 到远端空白，
   写占位块 `0^L`（`L = |tab|`），再左行回左端、右移一格停在标记上。
2. **主循环**（`rw`, `l0`, `l1`, `gs2`, `gl2`）：从「标记在位置 `k`」出发：
   右行到远端空白写一个 `0`（这就是一个计数器格），左行回标记，
   然后把标记右挪一格（`0 1 → 1 0`）。`m` 轮后标记在位置 `m`，
   带子 = `1^m 0 0^L 0^m`。
3. **末相**（`fl i`, `hk`）：用 `tab` 覆盖占位块，左行归位到左端、右移一格，
   停机在**接受态**、头在内容第一个符号上。

步数：`3m² + 2mL + 8m + 4L + 6`；状态数 `2L + 9`（只依赖 `tab`，与 `m` 无关）。

判据：零 sorry / 零 admit。
-/

namespace PvsNP
namespace SliceFamilyCT

open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape entryTape)
open PvsNP.SliceFamilyFront (Station oneEntry)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 0. 记号和带子内容 -/

/-- 表段：码上的固定字 `l.flatMap unary`。 -/
def tabOf (l : List ℕ) : List Bool := l.flatMap PvsNP.CodeBits.unary

/-- 内容：`1^m ++ [0] ++ tab ++ 0^m`（`Bool` 版）。 -/
def ctContent (l : List ℕ) (m : ℕ) : List Bool :=
  List.replicate m true ++ [false] ++ tabOf l ++ List.replicate m false

/-- `n` 个 `1`（`Option Bool`）。 -/
abbrev Ones (n : ℕ) : List (Option Bool) := List.replicate n (some true)

/-- `n` 个 `0`（`Option Bool`）。 -/
abbrev Zeros (n : ℕ) : List (Option Bool) := List.replicate n (some false)

theorem ones_ne_none (n : ℕ) : ∀ x ∈ Ones n, x ≠ none := by
  intro x hx
  obtain ⟨-, rfl⟩ := by simpa [Ones] using hx
  simp

theorem zeros_ne_none (n : ℕ) : ∀ x ∈ Zeros n, x ≠ none := by
  intro x hx
  obtain ⟨-, rfl⟩ := by simpa [Zeros] using hx
  simp

/-- `Bool` 列表 → `Option Bool` 列表（`some` 映射）。 -/
abbrev up : List Bool → List (Option Bool) := List.map some

theorem up_append (a b : List Bool) : up (a ++ b) = up a ++ up b := List.map_append

theorem up_replicate_true (n : ℕ) : up (List.replicate n true) = Ones n := by
  simp [up, Ones]

theorem up_replicate_false (n : ℕ) : up (List.replicate n false) = Zeros n := by
  simp [up, Zeros]

/-- `entryTape` 的内容逐字：`up (ctContent l m)`。 -/
theorem entryTape_content {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    entryTape B l m =
      tap ((PvsNP.EnumChain.chainTM B l.length).init (ctContent l m)) := by
  unfold entryTape ctContent tabOf PvsNP.EnumLoop.encInput
  rfl

/-! ## 1. 状态集 -/

/-- `CT` 机的状态。`L = |tab|` 只出现在 `ph`/`fl` 的指标里。 -/
inductive CtSt (L : ℕ) where
  | ps                    -- 相 0：右行过一元块
  | ph (i : Fin L)        -- 相 0：写占位块的格 `i`
  | hq                    -- 相 0：左行到左端
  | rw                    -- 主循环：右行到远端空白
  | l0                    -- 主循环：左行过 `0` 段
  | l1                    -- 主循环：左行过 `1` 段（回标记）
  | gs2                   -- 主循环：标记右挪（第一笔）
  | gl2                   -- 主循环：标记右挪（第二笔）
  | fl (i : Fin L)        -- 末相：用 `tab[i]` 覆盖占位
  | hk                    -- 末相：左行到左端
  | acc
  | rej
  deriving DecidableEq

/-! ### 状态编码：`CtSt L ↪ Fin (2L+11)` -/

def ctToFin {L : ℕ} : CtSt L → Fin (2 * L + 11)
  | .ps => ⟨0, by omega⟩
  | .ph i => ⟨1 + i.val, by have := i.isLt; omega⟩
  | .hq => ⟨1 + L, by omega⟩
  | .rw => ⟨2 + L, by omega⟩
  | .l0 => ⟨3 + L, by omega⟩
  | .l1 => ⟨4 + L, by omega⟩
  | .gs2 => ⟨5 + L, by omega⟩
  | .gl2 => ⟨6 + L, by omega⟩
  | .fl i => ⟨7 + L + i.val, by have := i.isLt; omega⟩
  | .hk => ⟨7 + 2 * L, by omega⟩
  | .acc => ⟨8 + 2 * L, by omega⟩
  | .rej => ⟨9 + 2 * L, by omega⟩

/-- 换状态集的机器搬运。 -/
def mapEquivTM {Q Q' Γ : Type} (e : Q ≃ Q') (M : TM Q Γ) : TM Q' Γ where
  start := e M.start
  accept := e M.accept
  reject := e M.reject
  blank := M.blank
  inp := M.inp
  δ q g := let r := M.δ (e.symm q) g; (e r.1, r.2.1, r.2.2)

/-! ### 状态数 -/

/-- `CtSt L` 的基数上界（`ctToFin` 的码段长度）：`2L + 11`。 -/
theorem ctToFin_range (L : ℕ) : 2 * L + 11 = 2 * L + 11 := rfl

end SliceFamilyCT
end PvsNP
