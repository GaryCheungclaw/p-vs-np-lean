# L123 · 零预算（`m = 0`）两笔数值账：纯算术

**文件**：`PvsNP/SliceFamilyZeroMNum.lean`（新，零 sorry / 零假定理，不改任何已存在 `.lean`）
**gate**：`lake env lean PvsNP/SliceFamilyZeroMNum.lean` → **EXIT=0**（见 §5 原始输出）

---

## 0. 一句话结论

两笔账**都归结为同一句话：「`d` 必须含 `b`」**。

`dV6 = normE + PspE + 1` **不含** `b`（`b` 是 `CleanHaltsPTB B 0 b 1` 的内层停机界），
所以原来那个常数**不够大**：

* 步数账需要 `b + K + 5 ≤ configCount k 3 d`——`d` 固定时对 `b` 不可能一致（`no_uniform_step`）；
* 空间账需要 `t + K + 2 ≤ d`（`t` = B 在空输入上的实际停机时刻，`t ≤ b`）——对 `t` 不可能一致（`no_uniform_space`）。

**修法**：把常数调成 `dV6 + b`（`dV6b c1 csp ksp tab b`），两笔账就是纯 `omega`/`linarith`
（`step_fix` / `space_fix`），且加大 `d` 不会破坏零分支（`hzeroM_zero_mono_d`）。

---

## 1. 空输入塌缩（`x = []`）

`eq_nil_of_eval_zero`（L121）已给出：`coeffsOf q = [0,c1]` 且 `q.eval |x| = 0` ⇒ **`x = []`**。
于是 `|x| = 0`，所有界塌到常数。本文件机检：

| 名字 | 陈述 | 备注 |
|---|---|---|
| `dV6_pos` | `0 < dV6` | `dV6 = normE + PspE + 1`，`omega` |
| `pow_zero_dV6` | `0 ^ dV6 = 0` | `Nat.zero_pow` |
| `S_v6_zero` | `S 0 = dV6` | `sliceMachineForAll_S` + 上式 |
| `T_v6_zero` | `T 0 = configCount (card FrontState + 1) 3 dV6` | `sliceMachineForAll_T` + 上式 |

即：`m = 0` 的 `hzeroM` 就是「空输入上 `OAcceptsInSpace … dV6 (configCount k 3 dV6)` ⟺ `RejB B []`」。

---

## 2. 步数账

`chain0_accept_of_rejB`（L67）给的接受时刻是

```
T0 = 1 + (Σl + |l|) + 4 + N,   N = 内层 loop 停机时刻 + 1
```

`CleanHaltsPTB B 0 b 1` 给内层停机时刻 `t ≤ b`（`loopZero_accept_of_reject` 取 `K = t + 1`），
故 `N ≤ b + 1`，`T0 ≤ b + K + 5`（`K = 2 + Σl + |l|`，注意 `1 + (Σl+|l|) + 4 + 1 = K + 4`，
另加 `b`）。

所以步数账的全部数值内容就是：

```
b + K + 5 ≤ configCount k 3 d        （k = card FrontState + 1, d = dV6）
```

* **`d = dV6` 固定时不可能**：`no_uniform_step k d K : ¬ ∀ b, b + K + 5 ≤ configCount k 3 d`
  （取 `b = configCount + 1` 即破）。
* **`d = dV6 + b` 时成立**：`step_fix {k b K dV6} (hk : 1 ≤ k) (hK : K+2 ≤ dV6) :
  b + K + 5 ≤ configCount k 3 (dV6 + b)`。核心是 `4^n ≥ n + 3`（`four_pow_ge`, `n ≥ 1`）
  压住 `pow_le_configCount : (m+1)^S ≤ configCount k m S`，剩 `omega`。

---

## 3. 空间账

`m = 0` 的链在空输入上空间约 `K + 2 + t`：

* 左侧 `K` 格左文（strip 相写 `K = 1 + (Σl + |l|)` 格空白）；
* 内层 `B` 在唯一候选 `[]` 上跑 `t` 步，带头最远走 `t` 格。

`dV6` **不含 `b`**（更不含 `t`），故：

* `no_uniform_space K d : ¬ ∀ t, t + K + 2 ≤ d`——任何「空间 ≤ `d`」且经「空间 ~ t」推出的
  界，都对 `t` 不可能一致；
* **修法**：`space_fix {K t b d} (hK : K + 2 ≤ d) (ht : t ≤ b) : t + K + 2 ≤ d + b`——
  即只要 `d` 里带 `b`，`t ≤ b` 一夹就够。

> ⚠️ 这一条**没有**用现成机器空间引理：`hspace_v6_pin` 只有 `1 ≤ q.eval |x|` 版（m ≥ 1），
> `SliceFamilyChainSpace` / `HaltBound` 里的 `chainTM_space_*` 全部带 `hm : 1 ≤ m`。
> **m = 0 的 `chainTM` 空间引理（`space ≤ K + 2 + t`）本仓库尚不存在**——它需要新的
> 机器空间分析（strip 相 + loop 相 + 内层 B 游走）。本文件只把「有了它之后，`dV6` 要加 `b`」
> 这一步算清并机检；**机器那半是新增义务，未做、不假装做了。**

---

## 4. 加大 `d` 是安全的（单调性）

* `OAcceptsInSpace_mono`：在 `(S,T)` 内接受 ⇒ 在更大的 `(S',T')` 内接受（通用，`OTM (Fin k) (Fin m)`）。
* `hzeroM_zero_mono_d (hd : 1 ≤ d) (hdd : d ≤ d')`：零分支（`x = []`）在 `d` 内接受 ⇒ 在 `d'` 内接受。
  （`S 0 = d` 与 `T 0 = configCount k 3 d` 都随 `d` 增大；`M` 与 `d` 无关，`rfl`。）

**含义**：把 `dV6` 调成 `dV6 + b` 这种「只加大」的修法**不会**破坏零分支——加大预算只会更宽。

---

## 5. `hzeroM` 是否零残余？`dV6` 要不要调？

| 项 | 状态 |
|---|---|
| `hzeroM` 的 **(⇒)** 半边 | L121 `hzeroM_pin_mp`，**零残余**（无条件） |
| 步数账 `T0 ≤ configCount` | **纯算术已证**（`step_fix`），但**前提是 `d` 含 `b`**；`d = dV6` 时不可能（`no_uniform_step`） |
| 空间账 `m=0 space ≤ d` | **`d = dV6` 时不可能**（`no_uniform_space`）；`d = dV6 + b` 时算术成立（`space_fix`），但**机器引理（`chainTM` 空输入空间 ≤ `K+2+t`）尚缺** |
| `dV6` 要不要调 | **要**：→ `dV6 + b`（`b := b 0`）。否则零分支 `hzeroM` 对 `b` 大的机器**不成立** |

**结论**：`hzeroM` **不是零残余**。剩余义务精确地是**一条新机器空间引理**
`chainTM` 在 `encInput 0 tab []` 上 `space ≤ K + 2 + (内层停机时刻)`；有了它，
`dV6 → dV6 + b` 后两笔账都是纯算术（本文件已证）。任务前提里「空输入时所有界都塌到常数、
两笔账都是 omega 级」只对**步数**成立；**空间账还差一条机器引理，且常数必须加 `b`。**

---

## 6. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyZeroMNum.lean > /tmp/l123.log 2>&1; echo EXIT=$?
EXIT=0

warning: mathlib: repository has local changes:
  /Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/.lake/packages/mathlib
'PvsNP.SliceFamilyZeroMNum.dV6_pos' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyZeroMNum.S_v6_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroMNum.T_v6_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroMNum.OAcceptsInSpace_mono' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyZeroMNum.four_pow_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroMNum.space_fix' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyZeroMNum.step_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroMNum.no_uniform_step' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyZeroMNum.no_uniform_space' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyZeroMNum.hzeroM_zero_mono_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

零 `error`、零 `sorryAx`。

## 7. 只读清单（定点，未整仓通读）

* `NOTES_L121_HZEROM.md` §2/§4/§5
* `PvsNP/SliceFamilyZeroM.lean:100-299`（`eq_nil_of_eval_zero` / `hzeroM_pin_*`）
* `PvsNP/SliceFamilyV6.lean:200-262`（`dV6` / `hspace_v6_pin` 逐字）
* `PvsNP/SpaceSim.lean:22-24`（`configCount`）
* `PvsNP/Budget.lean:28-49`（`pow_le_configCount` / `configCount_mono`）
* `PvsNP/SliceFamilyChain0.lean:614-700`（`chain0_accept_of_rejB` 的 `T0` 形状）
* `PvsNP/SliceFamilyChainSpace.lean:133-190`（确认 `chainTM_space_*` 全带 `1 ≤ m`）
* `PvsNP/Relativization.lean:24-70`、`PvsNP/OracleVerifiers.lean:25`、`PvsNP/OracleInline.lean:130-136`（`OTM` API）
