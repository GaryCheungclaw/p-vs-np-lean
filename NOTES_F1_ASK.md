# F1 · ask 应答设备：三段接口 + 自指空间账（第一段已落地）

> 对应 `NOTES_COLLAPSE_FINAL.md` §1 表格第 6 行 / §2 Q2 第 3 条。
> 本文件只写「接口契约」，不写进度。代码：`PvsNP/AskDevice.lean`（零 sorry / 零 admit，
> 公理 ⊆ `{propext, Quot.sound, Classical.choice}`）。

## 0. 一句话

ask 应答设备 = **检测**（这台机现在要问 oracle）→ **跑子机**（在子预算里算 `A(z)`）→
**写回**（把答案塞回固定一格）。本棒只交第一段 + 第三段的接口声明。

## 1. 三段拆解（精确接口）

### 第一段：检测 + 派发（**已落地**）

```
detect (M : TM Q Γ) (ask : Q) : TM (Q ⊕ Ctl) Γ
inductive Ctl | scan | pending
```

- 状态 `Sum.inl q`（`q ≠ ask`）：**逐字直通**内层机 —— `step_inl` 证明「同一格同一方向」，
  `run_mirror` 证明前 `t` 步带子**逐字相同**（不加格、不改字母表：`detect` 的 `Γ` 与内层同型）。
- 状态 `Sum.inl ask`：一步（`stay`）切到 `Sum.inr Ctl.scan`。
- 状态 `Sum.inr Ctl.scan`：头格是空白 ⇒ 切 `Ctl.pending`；否则左移一格。
  于是「查询块」= 进 `ask` 那一刻的**左带**，扫描步数 = `k + 2`（`k = 查询块长`，
  `move .left` 在左带空时自动补空白，所以 `k = 0` 也统一）。
- 状态 `Sum.inr Ctl.pending`：**不动点** `δ pending c = (pending, c, stay)`。
  它既不停机（`pending_noHalt`）也不改带，是留给子机的挂接点。

主定理：

```
askDetect_run (M) (ask) (x) (t) (k)
  (h : ∀ i < t, 第 i 步 state ≠ ask ∧ ¬ halted)     -- 首次进 ask 在第 t 步
  (hask : 第 t 步 state = ask)
  (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
  (hbuf : 第 t 步的左带全非空白)                     -- 查询块干净
  (hlen : 第 t 步左带长 = k)
  (hhead : 第 t 步头格 ≠ 空白)                       -- k = 0 时也要
  : ∃ r', run (t + 1 + (k + 2)) (init x) = ⟨pending, [], blank, r'⟩
```

步数账是**线性**的：`t`（直通）+ 1（切 scan）+ `k + 2`（扫完查询块）。

### 第二段：跑子机（**未做**）

契约：把 `δ pending` 从「不动点」改成「启动子机」，子机吃**当前左带**（= 查询块 `z`，长度 `k`），
跑完后**答案位**必须落在 `pending` 时刻头所在那一格（今天这台机停的那格，`head = blank`，
右带 `r'` 的第一格是查询块原头）。

需要的定理形状（下一棒）：

```
subRun : ∃ (steps : ℕ), steps ≤ c₁ * (k + 1)^c₂ + c₃ ∧
         run steps ⟨pending, [], blank, r'⟩ = ⟨ans 0 / ans 1 的哑态, [], blank, r'⟩
```

即：子机是**同一台外层带**上的空间有界模拟，不进 `ask`（否则自指）。

### 第三段：写回（**未做**，接口已写）

```
SubAnswerSpec (A : List Bool → Bool) (D : ℕ) : Prop :=
  ∃ s : SpaceDecider, ∀ z, acceptsInSpace s.M z (z.length ^ D + D) = A z
```

- 这是**存在性**规格：`A` 有某个 `SpaceDecider` 在 `|z|^D + D` 格内判定。
- 它对应 `SpaceBound3.boundedOracle` / `spaceLangBD_mem_OracleP` 的「相对 P 机」那半，
  但**语义不同**：那边给的是 `∈ OracleP A_D`（关系），这边给的是**真 `SpaceDecider`**，
  也就是 `exists_slice_space_decider` 要的 `s.M`。所以这不是重复，是补上另一半。
- 写回目标格：`pending` 时刻的**头格**（空白）改成 `ans` 字母；查询块不动 ⇒ 子机可重入。

## 2. 自指空间账该怎么记（这一棒只写规则）

外层机 `M` 自身空间预算 `S_out(n)`、`ask` 次数上界 `q(n)`、每次查询长上界 `k(n)`。
递归深度 1（子机不许再 `ask`）时：

```
总空间 ≤ S_out(n) + max_z [ k(n) + 子机空间(|z|) ]
       ≤ S_out(n) + k(n) + k(n)^D + D
```

要点三条（写进下一棒的证明义务）：

1. **子机与外层同带**：不能叠加两份带子，否则 `k(n) + k(n)^D` 会变 `· (q(n)+1)` 份 —— 那就不是多项式。
2. **查询块在写回后必须原样留在带上**（子机只读、答案只占一格），否则第二次 `ask` 无法复用，
   账要乘 `q(n)`。
3. **`D` 与 `d` 的关系**：外层 `s.d` 取 `max(deg S_out, D + deg k)`，`|x|^d` 吸收
   `k(n)^D`；`k(n)` 是多项式（候选长 `q.eval |x|`），所以 `d` 仍是**一个**自然数（`exists_plan_two` 吃得下）。

自指禁区：子机若也 `ask`，`k(n)^D` 变成 `k(k(n))^D`，深度不受控 ⇒ 必须由 `SubAnswerSpec`
的「`D` 固定、不再问」把递归截断（这正是 `NP^PSPACE ⊆ PSPACE` 的内容）。

## 3. 本棒边界（不许含糊）

- ✅ `detect` + `askDetect_run`（逐字 + 线性步数 + `noHalt` + 6 条 `decide` 小例）
- ✅ `SubAnswerSpec`（规格，不是实现）
- ❌ 子机真的跑起来（第二段）
- ❌ 写回（第三段）
- ❌ 空间账定理（只有上面第 2 节的**规则**，没有 Lean 定理）
- ❌ 与 `SliceGap` / `CollapseFinal` 的接线（要等第二、三段）

## 4. 名字清单（给下一棒 grep）

`PvsNP.AskDevice.detect` · `Ctl` · `step_inl` · `run_mirror` · `run_to_scan` · `scan_run` ·
`askDetect_run` · `pending_noHalt` · `SubAnswerSpec` · `Smoke.noAsk` / `oneAsk` / `twoAsk`
