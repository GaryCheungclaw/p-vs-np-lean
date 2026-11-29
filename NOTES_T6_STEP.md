# T6 · `VerifierSimulation` 的 `hstep` + `Fin` 形态（+ `hspace` 意外免费）

仓库 `frontier/p-vs-np-lean`，起点 HEAD `d0a9d85`（T5）。
新文件：`PvsNP/SelfRefStep.lean`（**不改任何已有 .lean**）。
验证：`lake env lean PvsNP/SelfRefStep.lean` → **EXIT=0**，零 `sorry`/`admit`，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（每条 `#print axioms` 已核对）。

> 补 olean：`PvsNP/SelfRef.olean` 原先缺失，用
> `lake env lean -o .lake/build/lib/lean/PvsNP/SelfRef.olean PvsNP/SelfRef.lean` 补齐（EXIT=0）。

## 1. `hstep` —— 成了

设备步数 `t + k + b + 7`，其中
`t` = 内层判机跑到 `ask` 的时刻、`b` = 子机给出答案的时刻。
把两者各自的多项式时间界 **当数据收进来**（这本来就是调用方要证的东西，
`sp`/`tp` 是 `VerifierSimulation` 的字段，不是被证对象）：

* `hstep_of_poly_bounds (k) {pt pb} {t b} (ht) (hb)`：
  `∀ x, t x + k + b x + 7 ≤ (pt + pb + C (k+7)).eval |x|`
  —— **逐字就是 `VerifierSimulation.hstep` 的字段形状**。
* `exists_tp_device_steps (k) (ht) (hb)`：
  `∃ tp : ℕ[X], ∀ x, t x + k + b x + 7 ≤ tp.eval |x|`（`tp := pt + pb + C (k+7)`）。

`k` 是缓冲区长度（`hlen : left.length = k`），`7` 是固定开销
（`t + 1 + (k+2)` 检测段 + `b + 4` 挂机段，见 `askRoundBK_from_init`）。
`pt`/`pb` 一旦给出，`hstep` 就**不再是缺口**。

## 2. `hspace` —— 意外发现它免费（`hstep` ⇒ `hspace`）

`AskSpace.run_cells_le`（**零假设**，对任何机器）：
`space ≤ init.space + n`。配 `init_space_le : (M.init x).space ≤ |x| + 1`（本文件新证，零假设）：

* `hspace_of_step_bound (M) (hstep)`：
  `∀ i ≤ T x, (M.run i (M.init x)).space ≤ (C 1 + X + tp).eval |x|`
  其中 `tp` 是 `hstep` 用的同一条多项式。→ **`sp := C 1 + X + tp` 直接可取**。
* `hspace_field {k K} (M : TM (Fin k) (Fin K)) (hstep)`：同上，`Fin` 形态逐字版。

**结论：`hspace` 不需要三相位拼接。** `AskSpace` 的三段账
（判机 `n^d+d` / 扫描 `k+2` / 子机 `(n^e+e)^D+D`）只在要 **`|z|` 界**时用
（`SelfRef.zOf_length_poly`），不是 `hspace` 的前提。

顺手把三段账也装成了真多项式对象（备用）：

* `zero_pow_le_one m : 0 ^ m ≤ 1`
* `askSp d e D : ℕ[X] := C (spaceCoef d e D) * X ^ (spaceDeg d e D) + C (1 + d + (1+e)^D + D)`
  （常数项吸收 `n = 0` 那一格；`spaceCoef/spaceDeg` 直接取 `AskSpace`）
* `askSp_eval`、`askSp_bound (hD) : ∀ n, (n^d+d) + ((n^e+e)^D+D) ≤ (askSp d e D).eval n`
  —— **对全部 `n`（含 `n=0`）**成立（`AskSpace.space_bound` 只给 `1 ≤ n`）。
* `hspace_of_phase_bound (M) (d e D) (hD) (hph)`：
  每步 ≤ 三段数值界 ⇒ 每步 ≤ `(askSp d e D).eval |x|`（逐相位拼接）。

## 3. `Fin k` / `Fin m` 形态 —— 成了（通用版，比 `exists_fin_form` 宽）

`CollapseFinal.exists_fin_form` 只搬 `EnumLoop.loopTM`。本文件给**任意** `TM Q Γ`：

* `exists_fin_form_general (M : TM Q Γ)` `[Fintype/DecidableEq Q Γ] [Nonempty Q Γ]`：
  `∃ k m N, 0 < k ∧ 0 < m ∧ ∀ x S, acceptsInSpace N x S = M.acceptsInSpaceBound x S (configCount k m S)`
  证法：`k := card Q`、`m := card Γ`，
  `N := (M.reindex (Fintype.equivFin Q)).mapSym (Fintype.equivFin Γ)`；
  链 `acceptsInSpace N x S = …acceptsInSpaceBound … (configCount k m S)`
  （`mapSym_acceptsInSpaceBound`）`= M.acceptsInSpaceBound … （configCount k m S）`
  （`acceptsInSpaceBound_reindex`）。**判定结果与空间/步数上限全逐字不变。**
* `exists_spaceDecider_of_device (D) (d)`：
  `∃ s : SpaceDecider, s.d = d ∧ ∀ x, acceptsInSpace s.M x (|x|^d+d) = D.acceptsInSpaceBound x (|x|^d+d) (configCount s.k s.m (|x|^d+d))`
  —— **一台设备直接变 `SpaceDecider`**（`SpaceDecider` 就是 `SliceGap` 要的形状）。
* `askRoundBK_fin_form (k) [Fintype (Ctl k Qs)] (D : TM ((Q ⊕ Ctl k Qs) ⊕ (Fin k × (Q ⊕ Ctl k Qs))) Γ)`：
  设备专用（状态集逐字写出来），`∃ s : SpaceDecider, ∀ x S, acceptsInSpace s.M x S = D.acceptsInSpaceBound x S (configCount s.k s.m S)`。

⚠️ 唯一的**外部机械件**：`Fintype (PvsNP.SeqBranchK.Ctl k Qs)`。
`SeqBranchKClose.lean:158` 的 `Ctl` 只 `deriving DecidableEq`，没有 `Fintype`。
仓库已有先例 `deriving instance Fintype for AskHang.Ctl`（`AskDecider.lean:39`）/
`AskSingle.Ctl`（`AskLoop.lean:24`）。**因为不许改已有文件**，本文件把它写成一条
显式假设 `[Fintype (Ctl k Qs)]`；将来谁在 `SeqBranchKClose.lean` 加
`deriving instance Fintype for Ctl`（或在任意新文件里加），这条就自动免假设。

## 4. 四条账现状（更新 T5 的判词）

| 账 | T5 判 | T6 判 |
|---|---|---|
| `hhalt` | ✅ T4 | ✅ 不变 |
| `hstep` | ❌ 差 | ✅ **成了**（`pt`/`pb` 当数据，`tp := pt+pb+C(k+7)`） |
| `hspace` | ⚠️ 半个 | ✅ **成了，且是 `hstep` 的推论**（`sp := C 1 + X + tp`，所有 `n` 成立） |
| `hsem` | ❌ 真数学 | ❌ **唯一剩余**（枚举 `2^{q.eval n}` × 每候选跑 `enumDecider j` × lane `i0` 语义） |
| `Fin k`/`Fin m` | ⚠️ 机械 | ✅ **成了**（`exists_fin_form_general` + `exists_spaceDecider_of_device`） |

**所以 `VerifierSimulation` 现在只剩 `hsem` 一道真门。** 四条账里三条 + `Fin` 形态已清零。

## 5. 下一步（给 T7）

1. `hsem`：唯一真内容。入口是 `EnumLoop` 语义 + `routeOut`/`nout` 的 lane 含义
   （T4 已给 `noutHaltK_hnA`/`_hnR` 形状）。要点：设备停下来的**状态**
   `inr (i0, inr pending)` 只说明「停在了 lane `i0`」，判定内容在**写回符号 `v i0`**
   和「`i0` 是第几个候选」上；`hsem` 的右半边（`x ∈ sliceLang` ⇒ 接受）与
   左半边（接受 ⇒ `x ∈ sliceLang`）分别要对 `EnumLoop` 的计数器做归纳。
2. 若想让 `askRoundBK_fin_form` 免掉 `[Fintype (Ctl k Qs)]`：在任意**新**文件里
   `deriving instance Fintype for PvsNP.SeqBranchK.Ctl`（一行，不动旧文件）。
   注意确认没有第二个文件重复声明同一 instance。

## 6. 踩坑记录

* `lake`/`lean` 不在 PATH：要 `export PATH="$HOME/.elan/bin:$PATH"`。
* `PvsNP/SelfRef.olean` 缺失（T5 只跑过单文件验证没落 olean）→
  `lake env lean -o .lake/build/lib/lean/PvsNP/SelfRef.olean PvsNP/SelfRef.lean` 补。
* `Polynomial.C c * X ^ k + …` 的 `+` 在 `ℕ[X]` 上是 `noncomputable`（`instAdd`）⇒
  `def askSp` 必须写 `noncomputable def`。
* 定理里**显式 binder 必须在使用它的 instance binder 之前**
  （`[Fintype (Ctl k Qs)]` 写在 `(k : ℕ)` 前面 → Lean 静默把 `k` 变成隐式变量，
  报 `synthInstanceFailed`）。
* `0 ^ 0 = 1`（Lean 的 `Nat.pow_zero`）：`n = 0` 那一格的 `n^d + d` 会变成 `1 + d`，
  所以 `askSp` 的常数项要按 `1 + d + (1+e)^D + D` 给，而不是 `1 + d + e^D + D`；
  且 `(0^e + e)^D ≤ (1+e)^D`（`Nat.pow_le_pow_left`），不能直接写成 `e^D`。
* `cases x` 的每个分支里如果 `simp` 没闭目标，`omega` 必须**缩进到同一分支内**
  （顶格 `omega` 会报 `unexpected identifier`）。
