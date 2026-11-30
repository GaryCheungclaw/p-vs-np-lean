/-
# L98 · `InterpBProbe`：`InlineSimSpecB` 非真空的机检见证

`InlineSimSpecB`（`PSPACEWithB.lean:452`）形状：

```
∀ k m (M) (sA) (d e),
  (∀ n, (n^d+d) + askCells sA (n^d+d) ≤ n^e+e) →      -- 前提 P
  ∃ s, s.d = e ∧ ∀ x, OAcceptsInSpaceB M (oracleAsDecider sA) x … ↔ …
```

三态判断里「真空」的**唯一**含义是：前提 `P` 对所有元组都不成立（那整句就是
空真）。本文件机检**反例不存在**：给出一个具体元组使 `P` 成立 —— 于是
`InlineSimSpecB` 不是空真，其量化域里命题非平凡。

取 `d = 0`：此时 `n^0 + 0 = 1`，`askCells sA 1 = simCells sA.k sA.m 1` 是**常数**；
再取 `e = 73 ≥ 1 + 72`，用 `simCells_poly` 的粗界 `≤ 8·(2+1)^2 = 72` 压倒常数。

零 sorry；不改任何已存在的 `.lean`。
-/
import PvsNP.PSPACEWithB

namespace PvsNP
namespace InterpBProbe

/-- 一台平凡的单态 oracle 机（状态/字母表都是 `Fin 1`）。 -/
def probeOTM : OTM (Fin 1) (Fin 1) where
  toTM := TM.ofData (0, 0, 0, 0, fun _ => 0, fun _ _ => (0, 0, Dir.stay))
  ask := 0
  yes := 0
  no := 0
  wr := fun _ _ => none

/-- 一台平凡判定器（`d = 0`，故 `askCells` 与查询长度无关）。 -/
def probeDec : SpaceDecider where
  k := 1
  m := 1
  M := TM.ofData (0, 0, 0, 0, fun _ => 0, fun _ _ => (0, 0, Dir.stay))
  d := 0

theorem askCells_probe (ℓ : ℕ) : askCells probeDec ℓ = simCells 1 1 1 := by
  simp [askCells, probeDec]

/-- **非真空见证**：`InlineSimSpecB` 的量词域里至少存在一个元组使前提成立。 -/
theorem inlineSimSpecB_premise_satisfiable :
    ∃ (k m : ℕ) (_M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e : ℕ),
      ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e := by
  refine ⟨1, 1, probeOTM, probeDec, 0, 73, ?_⟩
  intro n
  -- 前提常数：`simCells 1 1 1 ≤ 72`
  have hC : simCells 1 1 1 ≤ 72 := by
    have h := simCells_poly (k := 1) (m := 1) (S := 1) (n := 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    omega
  have hL : (n ^ 0 + 0) + askCells probeDec (n ^ 0 + 0) = 1 + simCells 1 1 1 := by
    rw [askCells_probe]
    norm_num
  rw [hL]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    norm_num
    omega
  · have hp : 0 < n ^ 73 := pow_pos hn 73
    omega

end InterpBProbe
end PvsNP
