# L66 · 前端空间账 `hPsp` 的打包

**交付**：`PvsNP/SliceFamilyPsp.lean`（443 行，`lake env lean` **EXIT=0**，零 sorry / 零 admit，
未改任何已存在 `.lean`、未碰 `SliceFamilyCT.lean` / `SliceFamilyZero.lean` / `OdoWidthMax.lean`）。

---

## 0. 一句话结论

L64（`SliceFamilyAssembly2`）的 `hPsp` 槽——「前端机 `frontTM = (HTM c₀ c₁).seq CT`
跑完 `frontSteps` 步时装进 `|x|^e`」——**机器层面真填了**，`CT` 那半只吃一个
**窄带子版**的假设。

* `hPsp` 成没成：**成**（形状 `≤ |x|^e + e`，全 `x` 真；`e` 显式，见 §2）。
* `e` 多少：`e = PspE c0 c1 csp ksp = (c₁ + csp·c₁ + 4) + (c₀ + csp·c₀ + ksp + 7)`。
* `CT` 那半要什么形状：**从 `oneEntry m` 起步**的全程界
  `∀ m j, j ≤ ctsteps m → space(CT.run j (ofTap CT.start (oneEntry m))) ≤ csp·m + ksp`。
  **不需要**它在加宽带子上的版本——本文件 §2 把加宽桥掉了（`+ (n+1)`）。

---

## 1. 三段账（逐字对 Lean）

设 `n = |x|`、`m = polyEval [c₀,c₁] n = c₀ + c₁n`（`polyEval_pair`）。

| 段 | 界 | 来源 |
|---|---|---|
| `unaryTM` | `|x| + 2` | `SliceFamilyFrontSpace2.unaryTM_space` |
| `H`（`HTM`） | `n + c₀ + c₁n + 3` | `HTM_space`（`Mark▸mul▸add▸clean`） |
| `CT` | `csp·m + ksp + (n+1)` | 假设 `hCTsp` + `run_pad_space_le`（§2 的 `+ (n+1)`） |

```lean
def PspB (c0 c1 csp ksp n : ℕ) : ℕ :=
  (n + 2) + (n + c0 + c1 * n + 3) + (csp * (c0 + c1 * n) + ksp + (n + 1))
```

三段各自全程 `≤ PspB`（`seq_space_of_parts` 两遍，见 `front2_space` / `frontTM_space`）：

```lean
theorem frontTM_space (c0 c1 csp ksp) (CT) {ctsteps}
    (hCTblank : CT.blank = none)
    (hCTsp : ∀ m j, j ≤ ctsteps m → (CT.run j (ofTap CT.start (oneEntry m))).space ≤ csp*m + ksp)
    (x : List Bool) :
    ∀ i ≤ frontSteps [c0,c1] (hHSteps c0 c1) ctsteps x,
      ((frontTM (HTM c0 c1) CT).run i ((frontTM (HTM c0 c1) CT).init x)).space
        ≤ PspB c0 c1 csp ksp x.length
```

```lean
theorem hPsp (c0 c1 csp ksp) (CT) {ctsteps} (hCTblank) (hCTsp) (x) :
    ((frontTM (HTM c0 c1) CT).run (frontSteps [c0,c1] (hHSteps c0 c1) ctsteps x)
      ((frontTM (HTM c0 c1) CT).init x)).space
      ≤ x.length ^ PspE c0 c1 csp ksp + PspE c0 c1 csp ksp
```

---

## 2. 关键新件：`CT` 从**加宽**带子起步（这条以前是暗账）

`HStation` 的出口**不是** `oneEntry m`：`HTM_run_exact` 给出的是

```
H 出口带 =  B^{n+1} Z 1^{m} ␣      （左带 n+1 格空白，见 HTM_run_exact）
oneEntry m = B^0      Z 1^{m} ␣
```

`Station.comp` 只走 `run_padded`（**形状**搬运），没人算过这 `n+1` 格空白对空间的账。
本文件补上：

```lean
theorem step_pad_gap (M) (hbl : M.blank = none) (s) (l r) (hd) (p q) :
    -- 远端多 p/q 格空白，走一步后新的空白量 p' + q' ≤ p + q（六方向全枚举）
theorem run_pad_space_le (M) (hbl) (j) :
    ∀ s l r hd p q,
      (M.run j (ofTap s ⟨l ++ none^p, hd, r ++ none^q⟩)).space
        ≤ (M.run j (ofTap s ⟨l, hd, r⟩)).space + p + q
```

直观：机器走到远端空白时，`t` 那台要多占一格、`t'` 那台只是把已有空白走掉 ⇒
差额只减不增。所以 `CT` 那半**只需证窄带子版**（也就是 `SliceFamilyCT` 线在做的事）。

---

## 3. 显式的 `e` 与 `D`

```lean
def PspC  (c1 csp)        : ℕ := c1 + csp * c1 + 4          -- 线性系数
def PspC' (c0 csp ksp)    : ℕ := c0 + csp * c0 + ksp + 7    -- 常数项
def PspE  (c0 c1 csp ksp) : ℕ := PspC c1 csp + PspC' c0 csp ksp
```

链条（全 Lean，零 sorry）：

1. `PspB_le : PspB c0 c1 csp ksp n ≤ PspC·n + PspC'`（`ring` + `omega`）；
2. `mul_le_pow_self : 2 ≤ n → C·n ≤ n^C`（归纳）；
3. `linear_le_pow_add : 1 ≤ C → C·n + C' ≤ n^(C+C') + (C+C')`（`n ≤ 1` 由 `+C+C'` 兜住）；
4. 于是 `hPsp : space ≤ |x|^PspE + PspE`。

**`D`**（和链段拼的时候）：`sliceMachineForAll_space` 的算术前提是 `e + 2 ≤ D`，
`chain_total_bound` 的是 `dT5 + 1 ≤ D`、`e + 1 ≤ D`。所以安全取

```
D = max (T5.dT5 + 1) (PspE c0 c1 csp ksp + 2)
```

（比任务卡的 `e+1` 多 1：`sliceMachineForAll_space` 里 `3·n^e ≤ n^D + D` 要 `e+2 ≤ D`。）

**接法**：`wholeChain_space_le_max_psp`（本文件 §8）逐字调 L64 的
`wholeChain_space_le_max`，`hPsp` 那一槽由 `frontTM_space` 自动封，只剩 `hCsp`（链段，
L59 的 handoff 版里也会自动填）+ `hideal`。

---

## 4. ⚠️ 两个诚实的边界（不许当已消）

**（a）L64 字面的 `hPsp` 形状是 `≤ |x|^e`（无 `+e`）—— 它在 `|x| ≤ 1` 可证伪。**
`space = |left| + 1 + |right| ≥ 1` 恒成立，而 `0^e = 0`（`e ≥ 1`），
所以 `x = []` 时 `space ≤ |x|^e` 恒假；`|x| = 1` 时右侧 `= 1`，一般也假。
不是证不出来，是**命题本身假**。三条出路：

1. 把 `sliceMachineForAll_space` 的 `hPsp` 改成 `≤ |x|^e + e`（本文件正好供给；要动那边文件）；
2. 加侧条件 `2 ≤ |x|`，用 `hPsp_pow : space ≤ |x|^(PspE+1)`（本文件已给，`e` 加 1）；
3. `x ∈ {[], [b]}` 两个输入单独处理（枚举短路）。

**（b）`hCTsp` 只从 `oneEntry m` 起**。如果 `SliceFamilyCT` 交的是**别的起点**（比如
`tap (chainTM.init (encInput …))` 那种整段入口），要重述；加宽起点由本文件 §2 桥，
但**更宽的起点**（例如已经带表段的带子）不在桥的范围内。

---

## 5. 没做的（不假装）

* `CT` 自身的 `space` 定理：**不在本文件**（`SliceFamilyCT` 线）；本文件只吃假设。
* `hCsp`（链段）：L59/L64 已有 handoff 版自动填，本文件不重复。
* `sliceMachineForAll_space` 那边的 `hPsp` **语句**没改（那是 L64/Space 的文件），
  所以「字面形状」那条（§4a）留给他们改。

---

## 6. 公理审计

`#print axioms`（文件末尾，`lake env lean` 输出）：

```
'PvsNP.SliceFamilyPsp.HTM_run_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyPsp.step_pad_gap' ... [propext, Quot.sound]
'PvsNP.SliceFamilyPsp.run_pad_space_le' ... [propext, Quot.sound]
'PvsNP.SliceFamilyPsp.PspB_le' ... [propext, Quot.sound]
'PvsNP.SliceFamilyPsp.linear_le_pow_add' ... [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyPsp.front2_space' ... [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyPsp.frontTM_space' ... [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyPsp.hPsp' ... [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyPsp.hPsp_pow' ... [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyPsp.wholeChain_space_le_max_psp' ... [propext, Classical.choice, Quot.sound]
```

零 `sorryAx`。
