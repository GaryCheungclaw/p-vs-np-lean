import PvsNP.EnumLoop
import PvsNP.TapeTable
import PvsNP.LookupTM

/-!
# T7 第三批 · 第 2 件：表在带子上的字段布局（`encInput` ↔ 真表）

`EnumLoop.encInput m tab y = encM m ++ tab ++ y` 里的 `tab` 一直是抽象的。这里把它**接实**：
带上那段「表」就是 T1 层写的 `codeBits`，去掉 A 段（`headPrefix`）之后逐字剩下的位串

```
tabBits s = CodeBits.encNats (tableFlat s)        -- 每项一段一元 1^n 0
```

于是 `encInput y.length (Tape.dropHead s z S (codeBits s z S)) y` 就是「候选长度声明 +
终止符 + **真表段** + 候选段」，四段逐字写清（`encInput_realTable_segments`），
解码原样还原（`decInput_realTable`），表段能按 `k × m` 行主序读回 `tableList s`
（`tabBits_readTable`），长度账是线性的 `m + 1 + (Σentries + 3km) + m`。

## 两个不许默认成立的点

1. **`encInput` 的 `m` 是候选位数，不是表的 `s.m`**。表段自带定界（一元段 + `false`），
   解码不依赖 `s.k` / `s.m`（`decInput_candidate_len`）。
2. **符号层有偏差**：`LookupTM` 的一元段是 `o^(n+1) z`，而 `CodeBits.unary n` 实际写的是
   `1^n 0`（搬到 `ΓL` 就是 `o^n z`）——差**一个 `o`**。`CodeBits.unary` 的文档注释写的是
   `1^{n+1} 0`，与定义本身不符；`LookupTM` 头注释说「与 `CodeBits.unary` 同规约」在**字面**上
   不成立。`toΓL_unary_ne_encU` 把这条钉死（对所有 `n` 都不等），`toΓL_unary_eq_encU_pred`
   给出实际的换算：`o^n z = encU (n-1)`（`n ≥ 1`）。搬运时要么补那一个 `o`，要么换解码器。

判据：零 sorry；公理只有 `propext / Classical.choice / Quot.sound`；`#eval` 见
`scratch/probe_b3_table.lean`。
-/

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

/-! ## 1. 真表段 -/

/-- 带子上「真表」那一段（`codeBits` 去掉 A 段之后逐字剩下的位串）。 -/
def tabBits (s : SpaceDecider) : List Bool := CodeBits.encNats (tableFlat s)

/-- 段分解：一元 `m` 段 / 终止符 `false` / 表段 / 候选段。逐字。 -/
theorem encInput_segments (m : ℕ) (tab y : List Bool) :
    encInput m tab y = List.replicate m true ++ [false] ++ tab ++ y := by
  simp [encInput, encM, List.append_assoc]

/-- 真表段就是 `codeBits` 去掉 `headPrefix` 之后的那一段（逐字相等）。 -/
theorem tabBits_eq_dropHead (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    tabBits s = Tape.dropHead s z S (codeBits s z S) :=
  (Tape.dropHead_codeBits s z S).symm

/-- 一串数的编码 = 每个数一段一元串起来。 -/
theorem encNats_eq_flatMap (l : List ℕ) :
    CodeBits.encNats l = l.flatMap CodeBits.unary := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [CodeBits.encNats, ih]

/-- 表段 = 每个数一段一元串起来（`3km` 段，行主序 `(q, g) ↦ (q', g', d')`）。 -/
theorem tabBits_eq (s : SpaceDecider) :
    tabBits s = (tableFlat s).flatMap CodeBits.unary :=
  encNats_eq_flatMap _

/-- 一堆一元段的长度：`Σ(x+1)`。 -/
theorem encNats_length (l : List ℕ) : (CodeBits.encNats l).length = l.sum + l.length := by
  induction l with
  | nil => simp [CodeBits.encNats]
  | cons x xs ih =>
    simp [CodeBits.encNats, CodeBits.unary_length, ih, List.sum_cons]
    omega

/-- 表段长度：`Σentries + 3·(k·m)`（`3` 个字段 × `k` 状态 × `m` 读入符号）。 -/
theorem tabBits_length (s : SpaceDecider) :
    (tabBits s).length = (tableFlat s).sum + 3 * (s.k * s.m) := by
  rw [tabBits, encNats_length, tableFlat_length]

/-! ## 2. 四条对齐定理 -/

/-- **对齐一（逐字段拆开）**：编码后的带子 = `m` 个 `true` + 终止符 + **真表段** + 候选段。 -/
theorem encInput_realTable_segments (s : SpaceDecider) (z : List Bool) (S : ℕ) (y : List Bool) :
    encInput y.length (Tape.dropHead s z S (codeBits s z S)) y
      = List.replicate y.length true ++ [false] ++ tabBits s ++ y := by
  rw [encInput_segments, tabBits_eq_dropHead]

/-- **对齐二（解码往回读原样还原）**：中间那段就是真表的位串，最后 `m` 位就是候选。 -/
theorem decInput_realTable (s : SpaceDecider) (z : List Bool) (S : ℕ) (y : List Bool) :
    decInput (encInput y.length (Tape.dropHead s z S (codeBits s z S)) y)
      = some (y.length, tabBits s, y) := by
  rw [tabBits_eq_dropHead]
  exact decInput_encInput y.length _ y rfl

/-- **对齐三（表能读回来）**：中间那段按 `k × m` 行主序读，逐字读回真表 `tableList s`。 -/
theorem tabBits_readTable (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    Tape.readTable s.k s.m (Tape.dropHead s z S (codeBits s z S)) = some (tableList s) :=
  Tape.readTable_codeBits s z S

/-- **对齐四（长度账）**：`m + 1 + (Σentries + 3(k·m)) + m`，全是线性项（T9 步数账直接用）。 -/
theorem encInput_realTable_length (s : SpaceDecider) (z : List Bool) (S : ℕ) (y : List Bool) :
    (encInput y.length (Tape.dropHead s z S (codeBits s z S)) y).length
      = y.length + 1 + ((tableFlat s).sum + 3 * (s.k * s.m)) + y.length := by
  rw [encInput_length, ← tabBits_eq_dropHead, tabBits_length]

/-! ## 3. 候选段的位置 / 尺寸互不干扰 -/

/-- **对齐五（候选段在哪儿）**：候选段就是编码的**最后 `m` 位**（= 计数器那几格），
不用另外存一份 —— `decInput` 正是这么切的。 -/
theorem encInput_tail (m : ℕ) (tab y : List Bool) (hy : y.length = m) :
    (encInput m tab y).drop ((encInput m tab y).length - m) = y := by
  have hlen : (encInput m tab y).length - m = (encM m ++ tab).length := by
    rw [encInput, List.length_append, hy]
    simp only [encM, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega
  rw [hlen, encInput, List.drop_left]

/-- `encInput` 的头一个字段是**候选位数**，不是表自己的 `s.m` —— 表段自带定界
（一元段 + `false`），解码不依赖 `s.k` / `s.m`，两套尺寸互不干扰。 -/
theorem decInput_candidate_len (m : ℕ) (tab y : List Bool) (hy : y.length = m) :
    (decInput (encInput m tab y)).map (fun p => p.1) = some m := by
  rw [decInput_encInput m tab y hy]
  rfl

/-! ## 4. 符号层：搬到 `ΓL` 世界（一个 `o` 的偏差） -/

/-- 逐位搬到 `ΓL` 世界：`true ↦ o`、`false ↦ z`（`z` 兼作空白）。 -/
def toΓL (b : Bool) : Lookup.ΓL := if b then Lookup.o else Lookup.z

theorem toΓL_true : toΓL true = Lookup.o := rfl

theorem toΓL_false : toΓL false = Lookup.z := rfl

/-- 一元段的符号形：`1^n 0` ↦ `o^n z`。 -/
theorem toΓL_unary (n : ℕ) :
    (CodeBits.unary n).map toΓL = List.replicate n Lookup.o ++ [Lookup.z] := by
  simp [CodeBits.unary, toΓL, List.map_append]

/-- **符号层偏差（硬事实，禁止默认相等）**：`LookupTM` 的一元段是 `o^(n+1) z`，
而 `CodeBits.unary n` 实际写的是 `1^n 0`（搬到 `ΓL` 就是 `o^n z`）—— 差**一个 `o`**。
所以「bool 表段」与「`ΓL` 查表机读的表段」不是同一串，搬运时必须补那一个 `o`
（或换解码器），**不许默认相等**。 -/
theorem toΓL_unary_ne_encU (n : ℕ) :
    (CodeBits.unary n).map toΓL ≠ Lookup.encU n := by
  intro h
  have hl := congrArg List.length h
  simp [toΓL_unary, Lookup.encU] at hl

/-- 差的那一个 `o` 具体在哪儿：`o^n z = encU (n-1)`（`n ≥ 1` 时）。 -/
theorem toΓL_unary_eq_encU_pred {n : ℕ} (hn : 1 ≤ n) :
    (CodeBits.unary n).map toΓL = Lookup.encU (n - 1) := by
  rw [toΓL_unary, Lookup.encU]
  have : n - 1 + 1 = n := by omega
  rw [this]

/-! ## 5. 公理审计 -/

#print axioms tabBits
#print axioms encInput_segments
#print axioms encInput_realTable_segments
#print axioms decInput_realTable
#print axioms tabBits_readTable
#print axioms encInput_realTable_length
#print axioms encInput_tail
#print axioms decInput_candidate_len
#print axioms toΓL_unary_ne_encU
#print axioms toΓL_unary_eq_encU_pred

end EnumLoop
end PvsNP
