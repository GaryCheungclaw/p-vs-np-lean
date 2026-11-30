# L275 · `Collapse.lean` 的 `sorry` 已消除（备选方案落地）

Gary 2026-11-30 19:13 拍板：**先备选，等第一步忙完再上主选。**

## 改了什么（`PvsNP/Collapse.lean`，唯一改动的既有文件）

**改前**（第 106–108 行）：

```lean
theorem exists_slice_space_decider (j : ℕ) (q : ℕ[X]) :
    ∃ s : SpaceDecider,
      ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q := by
  sorry
```

**改后**：

```lean
def UpspaceSliceGap : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
    ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q
```

并把 `SliceGap` 作为**显式参数**穿过三条下游定理：

| 定理 | 改后签名 |
|---|---|
| `sliceLang_mem_OracleP_upspace` | `(hSlice : UpspaceSliceGap) (j q) : sliceLang j q ∈ OracleP upspaceOracle` |
| `slice_mem_OracleP_collapseA` | `(hSlice : UpspaceSliceGap) (j q) : … ∈ OracleP collapseA` |
| `bgs_collapse` | `(hSlice : UpspaceSliceGap) : ∃ A, OracleP A = OracleNP A` |

## 为什么不是「把洞变成 `P → P` 的同义反复」

L270 §4.4 的备选写法保留了 `exists_slice_space_decider` 这个名字，让它「由 `hSlice` 直接给出」。
那在本文件里等于 `P → P`（陈述与前提同义），**是个空定理** —— 违反了本工程「不写真空前提」的铁律。
所以实际做法是：**删掉那条同名占位定理**，把前提下沉到 `UpspaceSliceGap`，由 `bgs_collapse` 真正从它推出塌缩结论。

## 机检

- `lake env lean PvsNP/Collapse.lean` → **EXIT=0**（只剩 `Set.mem_setOf_eq` 弃用 warning，与本次改动无关）
- 重建 olean 后 `#print axioms`：
  - `bgs_collapse` → `[propext, Classical.choice, Quot.sound]`
  - `slice_mem_OracleP_collapseA` → 同上
  - `sliceLang_mem_OracleP_upspace` → 同上
  - **无 `sorryAx`**
- 文件内 `sorry` 字样仅出现在 docstring（第 14、93、149 行注释）

## 下一步（主选，等 Gary 说开始）

按 `NOTES_L270_COLLAPSE.md` §4.3 主选 diff：换 `codeOracle2`，引 `collapse_codeOracle2_of_slice`
（`hA : ExactGapSmallD`、`hB : ExactGapBigD`、`hSlice : SliceGapFor codeOracle2`）。
注意 `TqbfRoute` 反过来 import `Collapse`，**`SliceGapFor` 这个名字在 `Collapse.lean` 里不可见**
（会成环）——主选时必须把 `SliceGapFor` 的定义下沉，或在 `Collapse.lean` 里就地写开。
