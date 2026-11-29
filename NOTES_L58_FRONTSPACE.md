# L58 · 前端空间界（`H` / `unary` / 三段拼接）

**交付**：`PvsNP/SliceFamilyFrontSpace2.lean`（334 行，`lake env lean` EXIT=0，零 sorry / 零 admit，
未改任何已存在 `.lean`）。

---

## 0. 一句话结论

`SliceFamilySpace.sliceMachineForAll_space` 的两条机器前提里，**前端那条 `hPsp`** 的
机器层内容原来是「`unaryTM` / `H` / `CT` 三块都没有空间定理」（`NOTES_L54_SPACE.md` §1.3），
现在变成「**只剩 `CT` 一块**」——`unaryTM` 与站 `H`（四段 `mark ▸ mul ▸ add ▸ clean`）
的全程空间都成了定理，并且有了**任意起始带子**的两段拼接引理（原
`seq_space_le_of_end` 只认 `TM.init x`，喂不到从 `ofTap` 起步的前端各站）。

⚠️ `hPsp` **本身没消**：仓库里没有 `CT` 的机器，也没有 `frontTM` 的装配定理。下面
"前提消掉几条" 那节逐条写清楚。

---

## 1. 三条式子（逐字对 Lean）

设 `n` 是站 `H` 的输入一元块长度（前端里 `n = |x|`），`c₀ / c₁` 是系数
（`polyEval [c₀,c₁] n = c₀ + c₁·n`）。

```
(1) unaryTM_space (x) :
      ∀ i ≤ 2|x| + 4, (unaryTM.run i (unaryTM.init x)).space ≤ |x| + 2

(2) HTM_space_le (c0 c1 n) :
      ∀ i ≤ hHSteps c0 c1 n,
        ((HTM c0 c1).run i (ofTap (HTM c0 c1).start (oneEntry n))).space
          ≤ polyEval [c0,c1] n + n + 3                  -- = |polyEval| + O(n)

(3) HTM_run_end_space (c0 c1 n) :
      ((HTM c0 c1).run (hHSteps c0 c1 n)
        (ofTap (HTM c0 c1).start (oneEntry n))).space
        = n + c0 + c1 * n + 3
```

（3）是**精确值**，不是上界：`H` 的出口带是 `B^{n+1} Z 1^{c₀+c₁n} ␣`
（左带那 `n+1` 个空白在 `Cfg.space` 里是要算的），所以 `n + c₀ + c₁n + 3`。
注意它比「`oneEntry (polyEval)` 的 `space`」大 `n+1` —— 那是 `PaddedTape` 允许的远端空白，
**不是漏账**。

---

## 2. 每段的终点空间（全部从各自的精确 `run` 直接读出）

| 段 | 定理 | 精确终点带 | `Cfg.space` |
|---|---|---|---|
| `mark` | `markTM_space` | `1^n Z`，头在 `Z` | `n + 2` |
| `mul c₁` | `mulTM_space` | `B^n Z 1^{c₁n} Z` | `n + c₁n + 3` |
| `add c₀` | `addTM_space` | `L Z 1^{p+c₀} Z` | `|L| + p + c₀ + 2` |
| `clean` | `cleanTM_space` | `B^{n+1} Z 1^k ␣` | `n + k + 3` |
| `mul ▸ add` | `hTM_space` | `B^n Z 1^{c₀+c₁n} Z` | `n + c₁n + c₀ + 3` |
| `mark ▸ mul ▸ add ▸ clean` | `HTM_space` / `HTM_run_end_space` | `B^{n+1} Z 1^{c₀+c₁n} ␣` | `n + c₀ + c₁n + 3` |

每条的步数用仓库已有的精确值（`mulSteps` / `hSteps` / `hHSteps` / `unarySteps`），
空间用「终点装得下 ⇒ 全程装得下」：

```lean
PvsNP.run_space_le_of_final   -- 空间沿 run 单调（SpaceBoundTM.run_space_le_run）
```

所以**每条只有一个时刻的义务**（终点），中间几百步零记账。

---

## 3. 拼接：`seq_space_of_parts`（本轮新加的通用件）

```lean
theorem seq_space_of_parts
    (M : TM Q₁ (Option Bool)) (N : TM Q₂ (Option Bool)) (hbl : M.blank = N.blank)
    (In : Triple) (ml ma mr)                -- 交接带（M 的精确出口）
    (hMrun : M.run P (ofTap M.start In) = ⟨M.accept, ml, ma, mr⟩)
    (hMsafe : ∀ j < P, ¬ M.halted (M.run j (ofTap M.start In)))
    (hMsp  : ∀ i ≤ P, (M.run i (ofTap M.start In)).space ≤ B)
    (hNsp  : ∀ j ≤ S, (N.run j ⟨N.start, ml, ma, mr⟩).space ≤ B) :
    ∀ i ≤ P + 1 + S, ((M.seq N).run i (ofTap (M.seq N).start In)).space ≤ B
```

与 `SliceFamilySpace.seq_space_le_of_end` 的两点差别（都是本轮必须的）：

1. **任意起始带子**：`In : Triple`，不是 `TM.init x`。前端三站是从 `ofTap` 的带子起步的。
2. **左半要全程界**（不是「终点 + 单调」）——因为左右两段的界要取 `max`，直接喂单段定理。

三段就是用它**两遍**（`HTM_space` 的结构：先 `mark ▸ hTM`，再 `▸ clean`）。
`not_halted_comp`（从 `SliceFamilyFront.comp_safe` 转一手）负责给两层拼接的「停机前 ≠ 接受/拒绝」。

`markHM_run_exact` 是唯一**新证**的精确终点（`mark ▸ hTM` 的出口带 `B^n Z 1^{c₀+c₁n} Z`，
走 `TM.seq_run_append_cfg_free`），因为外层拼接要用它当 `hMrun`。

---

## 4. 前提消掉几条

`sliceMachineForAll_space` 的机器层前提就两条（`hPsp` 前端末端、`hCsp` 链末端），
按 `NOTES_L54_SPACE.md` §1.3 拆开共 **4 条**机器事实：

| # | 机器事实 | L54 | 本轮 L58 |
|---|---|---|---|
| 1 | `unaryTM` 终点空间 `|x|+2` | ✗（只说「`simp` 的活」） | ✅ `unaryTM_space` |
| 2 | 站 `H`（`Hof`）的空间 | ✗（说「`Station` 不带空间字段，要另立 `SpaceStation`」） | ✅ `HTM_space` / `HTM_space_le` / `HTM_run_end_space`（不需要 `SpaceStation`，见 §3） |
| 3 | 计数器 `CT` 的空间 | ✗ | ✗ **仍缺**（仓库无此机器） |
| 4 | 链从**交接带**搬运（`padded_space_run` + 空白格数） | ✗ | ✗ 不归本轮 |

⇒ 四条里 **2 条变定理**；`hPsp` 从「缺 3 块」缩到「缺 1 块（`CT`）+ 装配」。
`hCsp` 侧没动。

---

## 5. `hPsp` 还差什么（写清楚，不假装）

`hPsp` 要的是

```
space(frontTM 跑完 x) ≤ |x|^e        -- frontTM = unaryTM ▸ (H ▸ CT)
```

按 §3 的拼接，它等价于「三块各自全程装进 `|x|^e`」+ 一条算术：

```
| x | + 2                 ≤ |x|^e     ← 已证（1），只用算术
polyEval [c₀,c₁] |x| + |x| + 3 ≤ |x|^e  ← 已证（2），只用算术（e 取得够大即可）
B_CT x                    ≤ |x|^e     ← ❌ 缺：CT 的全程空间
```

前两条是**真的能消**（`unaryTM_space` + `HTM_space_le` 已经给了被界定的量，剩下纯算术）；
第三条要 `CT` 的机器（它还没落），所以 `hPsp` 本轮**不能**变成定理。本轮不写假定理、
不留真空前提：`SliceFamilyFrontSpace2.lean` 里没有一条定理以 `hPsp` 为结论。

---

## 6. 给后面的人（接口位置）

* 单段空间：`markTM_space` / `mulTM_space` / `addTM_space` / `cleanTM_space`
* 站级：`hTM_space`、`HTM_space`、`HTM_space_le`（`polyEval` 形状）、`HTM_run_end_space`（精确值）
* `unaryTM_space`
* 拼接：`seq_space_of_parts`（任意起始带子）、`not_halted_comp`、`not_halted_of_station`
* 兼容件：`space_mk`（`Cfg.space` 的 `rfl` 展开，`rw` 用）

`CT` 落地后，做法：给 `CT` 一条 `∀ j ≤ ctsteps m, … space ≤ B_CT`，然后用
`seq_space_of_parts` 两遍 + `three_mul_pow_le_of_le`（`SliceFamilySpace` 已有）收口到 `|x|^D + D`。

---

## 7. 编译

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/SliceFamilyFrontSpace2.lean    # EXIT=0，无 warning（mathlib 本地改动提示除外）
```

依赖 olean：`SliceFamilyH` / `SliceFamilySpace` 原缺 olean，先按规矩编了
（`lake env lean -o .lake/build/lib/lean/PvsNP/X.olean PvsNP/X.lean`）。
