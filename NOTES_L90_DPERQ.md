# L90 · `d` 逐 `q`（`sliceMachineForAllD`）+ 空间槽的逐 `q` 指数

**状态**：绿。`lake env lean PvsNP/SliceFamilyPerQ.lean` → **EXIT=0**（仅 mathlib 本地改动 warning）。
新文件 `PvsNP/SliceFamilyPerQ.lean`（259 行），未改任何已存在 `.lean`。
四条主定理 `#print axioms` 全部 `[propext, Classical.choice, Quot.sound]` —— 零 sorry / 零 sorryAx。

## 0. 为什么要这么改（接 L86）

`NOTES_L86_NORM.md` 机检的 `no_uniform_norm`：**不存在全局 `E`** 对所有 `q` 够用
（反例 `q = X^(d+1)`、`n = 2`）。但 `SliceMachine.d` 本来就是**每台机一个字段**，
`sel W q` 逐 `q` 选机 ⇒ `d` 该逐 `q` 变。V3 把 `(d : ℕ)` 提到 `sliceMachineForAll` 外面当
全局常数，这才是错位处。

## 1. 新签名

```lean
noncomputable def sliceMachineForAllD
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (D : ℕ[X] → ℕ) : ℕ[X] → SliceMachine :=
  fun q => SliceFamilyFront.sliceMachineFront B l (Hof (coeffsOf q)) CT (D q)
```

即 `sliceMachineForAll B l Hof CT (D q) q`（`sliceMachineForAllD_eq`，`rfl`）。
配套 `_k / _m / _d / _S / _T` 全 `rfl`：

| 名 | 内容 |
|---|---|
| `sliceMachineForAllD_d` | `.d = D q` |
| `sliceMachineForAllD_S` | `.S n = n ^ (D q) + D q` |
| `sliceMachineForAllD_T` | `.T n = configCount (card FrontState + 1) 3 (n ^ (D q) + D q)` |
| `sliceMachineForAllD_OAccepts_iff` | 逐 `q` 摊平桥（`simpa` 自 L52 全局版，`d := D q`） |

**语言半白送**：`sliceMachineForAll_accepts_iff`（L52）的陈述里根本没有 `d`
（它只说前端▸链能跑到 accept ⟺ `x ∈ sliceOf W q`），所以逐 `q` 版本不需要重证 ——
`d` 只在 `S`/`T` 里出现。⇒ **L86 的均匀性障碍只卡空间/步数预算，不卡语言。**

## 2. `normE` 的显式式子（沿用 L86）

```
normE cs tab = normE_of (cs.sum + 1) cs.length tab.length
normE_of B L t = (2*B + 2 + t) ^ ((L + 1) * dT5) + (L + 1) * dT5 + dT5
```

取 `D := fun q => normE (coeffsOf q) (l.flatMap CodeBits.unary)`
（`tab = l.flatMap CodeBits.unary` 就是 `encInput` 用的那张码表）。

## 3. 已证：链槽（理想入口）逐 `q` 指数 —— **无槽**

`chainTM_space_le_normE_restricted`：
`Witness B b m` + `hb : b + 2m + 7 ≤ C·m^E0` + `m = q.eval n` + `1 ≤ m, 1 ≤ n`
+ `htab : l.flatMap CodeBits.unary = a :: as` ⇒

```
∀ i ≤ (m+1) + (l.sum + l.length) + 1 + ((2m+2) + 1 + 2^m·(C·m^E0)),
  (chainTM B l.length).run i (init (encInput m tab 0^m)).space
    ≤ n ^ normE (coeffsOf q) tab + normE (coeffsOf q) tab
```

证明是两段已经有的东西接起来：L80 `chainTM_space_le_dT5_restricted`
（`space ≤ |encInput m tab 0^m|^dT5 + dT5`）▸ L86 `q_encInput_le`
（`|encInput (q.eval n) tab 0^m|^dT5 + dT5 ≤ n^normE + normE`）。中间只用 `rw [hmeq]`。

## 4. 已证装配：`hspace` 逐 `q` 指数（`hspace_perQ_pad` / `hspace_normE`）

`SliceFamilySpace.sliceMachineForAll_frontChain_space` 吃**任意** `Bsp`
（`hPsp`/`hCsp` 都只要 `≤ Bsp`），所以 `Bsp := |x|^(D q) + D q` 一塞，
再用 `pow_add_le_pow_add`（`1 ≤ e`、`e+2 ≤ D ⇒ x^e + e ≤ x^D + D`）把 `+e` 吸掉，
最后 `space_all_steps_of_halted` 冻结到任意 `T` 步。
结论逐字就是 `hspace` 的右端（`S x.length = x.length^(Dq q) + Dq q`），但 `d` 逐 `q`。

⚠️ **诚实边界**：这**不是**「hspace 全填完」。它只剩三条**命名槽**（与 V2 §4 同构）：

1. `hPsp`：前端跑完 `frontSteps` 步带子 `≤ |x|^e + e`；
2. `hCsp`：枚举链从**交接带**跑 `s` 步 `≤ |x|^e + e`；
3. `hhalt`：整链在 `frontSteps + 1 + s` 步已停机。

（`handoffCfg` / `fullTM` 是把这两条槽写短的两个 `def`；`handoffCfg` 就是
「链起点 + 前端最后带子」的四元组，类型里链状态是
`Fin (l.length+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))`。）

## 5. 还差什么（下一棒的活，按重要性）

1. **`hPsp`（泛 `q` 前端空间）—— 真缺口，L90 没碰**。
   L66 `SliceFamilyPsp.hPsp` 只覆盖 `Hof` 的**两系数版**（`c₀ + c₁n`）；
   `coeffsOf q` 的 Horner 站是任意系数表，空间账没有。
   这一步需要「Horner 站空间 = 带子长 + 常数」，与 L86 的指数无关 —— 是纯前端段的活。
2. **`hCsp`（交接带 → 链）**。L59 `ChainSpace` 已有
   `chainTM_space_padded_entry` + `chainTM_handoff_space_Bpar_pow`
   （预算 `n^D + D`，需 `PaddedTape` 与 `|交接带| ≤ Bf`）。把它接到本文件的
   `Dq q = normE` 上，还需：
   - 前端 `ChainFront` 的 `export : PaddedTape` 实例（`frontChain_hCsp` 那类），
   - `e` 的取值要使 `e + 2 ≤ normE …`（数值上显然，需一条 omega）。
   注意 L59 的 Bpar 理想预算用的是 `dT5`，与 §3 的 `normE` 指数不同 ——
   两处都用 `pow_add_le_pow_add` 类算术吸并即可，但**这次没做**，不算已填。
3. `hhalt`：来自 L76 `hih`（`Witness` ⇒ 整链 `frontSteps+1+s` 内停机），
   接口形状已对上，实例化是机械活。

## 6. 一句话

**`d` 逐 `q` 的落点已机检成立**（定义 + 语言半 + 链槽 + hspace 装配，全部零 sorry）；
剩下的是前端两段的空间账（`hPsp` 泛 `q` + `hCsp` 接线）与停机实例化 ——
**那两块是本文件明确没做的**，不是已填的槽。
