# NOTES_T5_SELFREF · 自指接线：ask 设备 → `SliceGap` / `VerifierSimulation`

文件：`PvsNP/SelfRef.lean`（新）。验证：`lake env lean PvsNP/SelfRef.lean` → **EXIT=0**。
零 sorry / 零 admit；`#print axioms` ⊆ `{propext, Quot.sound}`（引用 `sliceGap_of_simulation` 那一条含 `Classical.choice`）。

## 1. 对面要什么（逐字）

`Collapse.lean:109` 的 `SliceGap j q`（`CollapseFinal` 里逐字抄、`sliceGap_verbatim` 机器核对）：

```
∃ s : SpaceDecider, ∀ x, acceptsInSpace s.M x (|x|^s.d + s.d) = true ↔ x ∈ sliceLang j q
```

`CollapseFinal` 把它降成一个束 `VerifierSimulation j q`（`sliceGap_of_simulation` 已证「束 ⇒ 陈述」）：

| 字段 | 内容 |
|---|---|
| `M : TM (Fin k) (Fin K)`，`hk : 1≤k`，`hK : 1≤K` | 机器本体 + Fin 形态 |
| `sp tp : ℕ[X]` | 空间/步数多项式 |
| `T : List Bool → ℕ` | 停机时刻 |
| `hspace : ∀ x, ∀ i ≤ T x, space ≤ sp.eval |x|` | 空间界 |
| `hstep : ∀ x, T x ≤ tp.eval |x|` | 步数界 |
| `hhalt : ∀ x, halted (run (T x))` | 停机 |
| `hsem : ∀ x, ((run (T x)).state = accept) ↔ x ∈ sliceLang j q` | 语义 |

`SelfRef.lean` 里两条 `example` 用 Lean 自己核对这两件事（`Iff.rfl` + 引用 `sliceGap_of_simulation`），
所以「我在对着哪个接口」是有机器保证的。

## 2. 我们的 `askRoundBK_from_init` 差在哪（逐条）

设备结论（`AskRoundKStart`）：

```
(askRoundBK k M ask S nout v i0).run (t + k + b + 7) (init x)
  = ⟨Sum.inr (i, Sum.inr Ctl.pending), (S.run b (c0 M S z)).left, v i, (S.run b (c0 M S z)).right⟩
```

| 账 | 状态 | 差什么 |
|---|---|---|
| `hhalt` | ✅ | `HangKRej.askRoundBK_from_init_halts`（接受支）/ `_halts_rej`（拒绝支）。接受态恰是 `inr (i0, inr pending)`，`Or.inl rfl`。 |
| `hstep` | ❌ | 设备给的是**数字** `t+k+b+7`，但 `t`、`b` 是**随 `x` 变的函数**。要 `tp` 得先有「`t ≤ poly`、`b ≤ poly`」（内层判机 + 子机各自的步数界）。 |
| `hspace` | ⚠️ 半 | `AskSpace` 有**合成数值**不等式（`space_bound`/`askSpace_poly`）与出口格数 `1+|z|`（`askAnswer_space`），但「**每个中间步** `i ≤ T x` 都在 `sp.eval n` 内」是逐相位装配，还没写成一条。 |
| `hsem` | ❌ | **真数学内容**：设备「接受」= 到达答案条入口 `inr (i0, inr pending)`，判定内容在「哪条 lane（`i0`）+ 写回符号 `v i0`」；`hsem` 要「状态 = accept ⇔ `x ∈ sliceLang j q`」，中间隔着「枚举 `2^{q.eval n}` 个候选 × 每个候选模拟 `enumDecider j` × lane 的含义」。 |
| `Fin k`/`Fin 3` | ⚠️ 机械 | `SpaceDecider` 要 `TM (Fin k) (Fin m)`；本机建在 `(Q⊕Ctl k Qs) ⊕ (Fin k × (Q⊕Ctl k Qs))` / 任意 `Γ`。照 `exists_fin_form` 的 `reindex`+`mapSym` 搬即可（`exists_fin_form` 只做 `EnumLoop.loopTM`）。 |

**所以不是一条桥，至少三条。**

## 3. `|z|` 界：设备单独给不出，但「空间界 ⇒ `|z|` 界」是真定理

```
zOf M x t = (M.run t (M.init x)).content        -- zOf_eq_content（rfl）
|z| = space                                     -- zOf_length_eq_space（Cfg.length_content，零假设）
space ≤ m      ⇒ |z| ≤ m                        -- zOf_length_le
space ≤ n^e+e  ⇒ |z| ≤ n^e+e                    -- zOf_length_poly        ← AskSpace 里那个 e 的来处
|z| = |left| + 1 + |right|                      -- zOf_length_explicit（没偷偷裁空白格）
```

**精确判死**：「`|z| ≤ n^e + e`」**不能**由设备单独给出——它等价于**内层判机在第 `t` 步的空间界**。
这是任何「枚举 + 模拟」路线都躲不开的一条（`AskSpace` 的 `e` 就是它）。框架为什么可以接受：

1. `sp` 是 `VerifierSimulation` 的**字段**（数据），不是被证对象；
2. 内层机空间界是调用方**无论如何都要证**的（它同时是外层 `hspace` 的第一段），放在这里是
   「不重复证两遍」，不是「藏起来」；
3. 真正需要证的那一跳（`space ≤ n^e+e ⇒ |z| ≤ n^e+e`）已写成定理，缺口里没有多余东西。

## 4. 真桥一：设备出口 = 整机**接受态**

`askRoundBK` 的 `accept` 按 `seqBranchK` 定义 = `Sum.inr (i0, (ansLane i0).accept)`，
而 `ansLane.accept = Sum.inr Ctl.pending` ⇒ 与 `askRoundBK_from_init` 在 `i = i0` 时的结论状态
**逐字相同**。所以「设备出口即接受」零新内容：

* `askRoundBK_accept : askRoundBK ….accept = inr (i0, inr pending)`（rfl）
* `askRoundBK_from_init_state_accept`：设备假设 + `i = i0` ⇒ 跑 `t+k+b+7` 步后 `state = accept`
* `askRoundBK_from_init_accept_and_halted`：同时给 `halted`（= `acceptsInSpace_of_run_accept`
  要的 `hrun`/`hhalt`/`hacc` 三条前提）

这条一通，`hsem` 的**左半边**（`state = accept`）就从「跑完之后再判断」变成「到点就是」，
`TM.acceptsInSpace_of_run_accept` 那头直接接得上；剩下的纯粹是语义（lane `i0` 的含义）。

## 5. `ask_to_sliceGap` 成没成

**没成，也不该现在成**：它等价于直接证 `SliceGap`（即 P≠NP 方向那一步），
写成一条定理就等于把真缺口藏进名字里。按优先级，剩下 ≤3 条：

1. **`hsem`（语义）** —— 枚举 `2^{q.eval n}` + 每候选跑 `enumDecider j` + `nout` 分 lane +
   lane `i0` = 「是」。入口是 `EnumLoop` 与 `routeOut`/`nout` 的语义引理（T4 已给
   `noutHaltK_hnA`/`_hnR` 的形状），**不是**新加一笔账。
2. **`hstep`（多项式步数）** —— 内层 `t ≤ poly`、子机 `b ≤ poly`；有了就 `tp := poly_t + poly_b + 7`
   （`Polynomial.add`，`exists_plan_two` 吃得下）。
3. **`hspace`（逐相位空间）** —— 把 `AskSpace` 三段（判机 `n^d+d`、扫描 `k+2`、子机
   `(n^e+e)^D+D`）拼成「每个 `i ≤ T x` 都 ≤ 合成多项式」；数值部分已有，缺相位带子单调拼接。
4. （机械）`Fin k`/`Fin 3` 形态 reindex。

## 6. 踩坑记录（给下一个我）

* `CollapseFinal` 导入后，**`PvsNP.c0` 这个名字被占了**（类型是某个 `Γ`），
  `open PvsNP.AskRoundKStart` 之后 `c0` 仍解析到 `PvsNP.c0`。必须写
  `PvsNP.AskRoundKStart.c0`。同理 `Ctl` 要 `open PvsNP.SeqBranchK.OutWire`。
* `ℕ[X]` 要 `open Polynomial`，否则 `SliceGap j q` 的 `q : ℕ[X]` 直接报「index is valid」怪错。
* `zOf` 的真实参数只有 `{Q Γ} [DecidableEq Q] (M) (x) (t)`（`k/ask/S/nout` 没用到，被省略）；
  想显式传参就会撞「unknown identifier」。
* `hs ▸ Or.inl rfl` 在 `halted`（`∨`）上不展开，要 `show … = _ ∨ _ = reject` 再 `Or.inl hs`。
