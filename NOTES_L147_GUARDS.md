# L147 · 相 3b 两条守卫（左/右）——无条件 `engineFrameGenFits_proof`

新文件 `PvsNP/UniversalEngineGuards.lean`（562 行），不改任何已存在 `.lean`。
**零 `sorry` / 零 `admit` / 零 `native_decide` / 零假定理**；`#print axioms` 全部 ⊆
`[propext, Classical.choice, Quot.sound]`。

## 结论

1. **左守卫 `guard_left` 证出来了**：`i ≤ 7w`、左长回到帧长 ⇒ 方向不是 `left`。
2. **右守卫 `guard_right` 证出来了**（而且是更强的「空真」）：`7w` 步内右长**永不**等于帧长
   （窗口位置 `p ≤ 3w-2`，右帧总还剩 ≥1 格），故 `right.length = 帧长` 假设不成立。
3. **无条件 `engineFrameGenFits_proof` 证出来了**：`EngineFrameGenFits` 不再需要 `hgl`/`hgr`
   作为假设——路线是 `engineFrameGenFits_of_guards` + 本轮证出的两条守卫。

## 怎么证的（位置账，非新数学）

`B := bitsList w ⟨q,a,d0⟩`（长 `3w`，六段定宽：`true^(q+1) false^(w-q-1) true^(a+1) false^(w-a-1) true^(d0+1) false^(w-d0-1)`）。

主引理 `trace`（对 `i ≤ 7w` 归纳，状态分相）断言每一步配置都是

```
⟨st, Lr, B.getD p none, B.drop (p+1) ++ Rp⟩,   |Lr| = p + |l|
```

且 `(st, p)` 随相：

| 相 | 步数 | `st` | `p` |
|---|---|---|---|
| go1 | `≤ q+1` | `go1 i` | `i` |
| skip1 | `≤ w` | `skip1 q` | `i` |
| go2 | `≤ w+a+1` | `go2 (i-w)` | `i` |
| skip2 | `≤ 2w` | `skip2 a` | `i` |
| back | `≤ 4w+1` | `back (4w+1-i)` | `4w+1-i` |
| wr | `≤ 7w` | `wr (i-4w-2)` | `i-4w-2` |

`i ≤ 4w+1` 时另记左栈**内容** `Lr = (B.take p).reverse ++ l`（相 1–3 只移动不写符号；
`wr` 相会写 `bitAt` 符号，故只保留长度；`back` 相回左要用内容取回头的符号 `B.getD (p-1)`）。

由此：
- `δ = left` 只在 `back r` 且 `r ≠ 0`，那时 `p = r ≥ 1` ⇒ 左守卫。
- `p ≤ 3w-2` 处处成立 ⇒ 右长 `= (3w-1-p) + |Rp| > |Rp|` ⇒ 右守卫「前件为假」。

## 技术点（坑）

- `++` 是**左结合**；`bitsList_eq`+`map_append` 出来的分组是 `(A++B) ++ ((C++D) ++ (E++F))`，
  必须 `simp only [List.append_assoc]` 归一成右嵌套后，`getD_replicate_append_lt/ge` 才匹配。
- `Bof_getD_w` / `Bof_getD_2w` 的**下标**要改写但块长里也有 `w`，得用
  `conv_lhs => arg 2` 只改下标，直接 `rw` 会连带改块长。
- `subst hp`（`hp : p = n`）会**消去归纳变量 `n`**；改用 `rw [hp] at hrun hlen hAtake`。
- `rw [.. , hhd, hnq]` 若 `hnq : n = q+1` 会把下标一起换掉；改成只重写**状态**
  （`show DSt.go1 n = DSt.go1 (q+1)`）。
- `congr 1; omega` 在两侧定义相等时会「已无目标」；用 `congr 1 <;> omega`。

## gate（原始输出）

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/UniversalEngineGuards.lean
EXIT=0
#print axioms trace                    → [propext, Classical.choice, Quot.sound]
#print axioms guard_left               → [propext, Classical.choice, Quot.sound]
#print axioms guard_right              → [propext, Classical.choice, Quot.sound]
#print axioms engineFrameGenFits_proof → [propext, Classical.choice, Quot.sound]
```
（编译前先 `lake env lean -o .lake/build/lib/lean/PvsNP/UniversalEngineFrameFits.olean PvsNP/UniversalEngineFrameFits.lean`，
因 L138 的 olean 未落盘。）
