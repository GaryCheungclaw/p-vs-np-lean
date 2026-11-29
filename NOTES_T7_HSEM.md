# T7 · `hsem` 语义（框架最后一条账）

文件：`PvsNP/SelfRefSem.lean`（新增，约 470 行）· HEAD 5d12b9f 之上 · 分支同主分支
验证：`lake env lean PvsNP/SelfRefSem.lean` → **EXIT=0**，零 `sorry`/`admit`，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（§7 有 17 条 `#print axioms`）。

## 一、做了什么（一句话）

`hsem` **没证出来**。但把它拆成 4 块：3 块证死/引熟定理、1 块带形式化反例；
并证明 `hsem` **不能由 `hspace`/`hstep`/`hhalt` 推出**（独立性反例机）。
所以现在 `VerifierSimulation` 的剩余 = **两件机器工程**（算 `m`、忠实子机），
数学骨架不再有黑箱。

## 二、`hsem` 逐字（`CollapseFinal.lean:221`）

```
hsem : ∀ x, ((M.run (T x) (M.init x)).state = M.accept) ↔ x ∈ sliceLang j q
```

## 三、拆 4 块

| 块 | 定理 | 内容 | 状态 |
|---|---|---|---|
| §1 | `hsem_iff_enumSem` | `hsem` ⟺ 「接受 ⟺ `∃ y, |y| = q.eval|x| ∧` 内层 OTM 接受 `y`」 | ✅ 双向 |
| §2 | `incN_complete` / `exists_candidate_iff` | 每个 `|y| = m` 都是某个 `k < 2^m` 的第 `k` 个候选（以前没这条） | ✅ 新证 |
| §3 | `loopSem_iff_exists_otm`、`hsem_of_loop_layer` | `loop_decides`（引）→ 把「第 `k` 个候选」换成「所有 `y`」，符号翻转 → `hsem` | ✅ 引 + 拼 |
| §4 | `askRoundBK_run_accept_iff_lane`、`..._laneYes`、`..._oracle`、`askRoundBK_run_head_eq` | 设备接受 ⟺ 子机退出 lane 恰为 `i0`；写回符号 = `v i0`；+忠实子机 ⇒ 接受 ⟺ 真答案 | ✅ 证 |

§1 用的是 `Collapse.mem_sliceLang_iff_exists_relative` + `mem_relativeLang_iff`（不重证）。
§2 用 `Count.b2n_lt` / `enum_candidates` / `b2n_inj`。
§3 用 `EnumLoop.loop_decides` / `InnerOK`（不重证）。
§4 用 `AskRoundKStart.askRoundBK_from_init` + `SelfRef.askRoundBK_accept`（不重证）。

**装配定理 `hsem_of_loop_layer`** 是这张账的准确剩余形式：

```
(H1) ∀ x, 设备接受 ⟺ LoopSem B (q.eval |x|)      -- 算 m + 接线
(H2) ∀ m, ∃ b, InnerOK B m b                     -- 内层机每候选干净停机有界
(H3) 逐候选符号翻转：B 拒绝 ⟺ 内层 OTM 接受
⇒ HSem j q M T
```

## 四、缺件（精确，不是「不知道」）

### 缺件 ①：`m = q.eval |x|` 上台

* 写成 `def ComputesMLayer (q) : Prop`（机器 + 步数多项式 + 带子上出现 `m` 份 `some true`）。
* **形式化反例**：`no_free_init`（= `EnumLoop.init_ne_home`）——`TM.init` 左文恒 `[]`，
  枚举起点要求左文 `[none]`，所以「枚举初值免费」是错的，必须另做前置机。
* **精确缺件**：`EvalPolyTM.lean` 文件头自陈「机器本体未绿」，卡点是
  「把一元块 materialize 成 `k` 份」的机器本仓不存在（`tabTM`/`mulTM` 都是消耗式读段机，
  `DupTM` 只能倍增）。语义（`polyEval`）与步数/空间闭式（`polyEvalSteps`/`polyEvalSpace`）都有。
* 附带：`enum_starts_at_zero`（全 `false` = 候选 0）。

### 缺件 ②：lane 语义 = 忠实 oracle 答案

* 写成 `def LaneYes` / `def AskFaithful`（`LaneYes k M S nout i0 w ↔ O w = true`）。
* **形式化反例 A**：`trunc_not_faithful`（= `OracleAsk.upspaceOracleTrunc_ne`）——
  把子机指数截到常数 `D` 得到的是**另一个 oracle**（换掉了 `collapseA`）。
* **形式化反例 B**：`no_fixed_budget_faithful`（= `query_space_unbounded` 的「子机自己预算」写法）：
  `∀ D, ∃ s z, |z| ≥ 2 ∧ |z|^D + D < |z|^s.d + s.d`。
* **推论**：`no_single_D_suffices`：`¬ ∃ D, ∀ s z, |z| ≥ 2 → |z|^s.d+s.d ≤ |z|^D+D`。
  ⇒ **任何单一固定预算的子机都不可能忠实回答全部 tag**。这一条是硬的（已证），
  所以缺件 ② 不是「还没写」，而是**现行「一台子机」路线需要换设计**（要么子机预算随 tag 变，
  要么不经过 oracle 而直接内联各 `enumSpaceDecider`）。

## 五、独立性：`hsem` 不是其余三条的推论

`hsem_not_implied`：取 `acceptTM`（1 状态 1 字母，`start = accept`，不动就停）与
`enumDecider j = ⟨2, 3, rejectOTM, 0⟩`（一律拒绝）。

* `hspace`：`sp := C 1 + X`（`init.space ≤ |x|+1`，自己证的）；
* `hstep`：`tp := 0`、`T := 0`；
* `hhalt`：✅；
* `hsem`：假（`sliceLang j q = ∅`，`[]` 是反例；`sliceLang_reject_eq_empty`）。

⇒ T6 的「三条账清零」不能顺带清掉 `hsem`，它是独立内容。这条也说明
`VerifierSimulation` 里不能靠 `sp`/`tp` 的宽松取值把 `hsem` 糊过去。

## 六、下一步（≤3 条，按性价比）

1. **先干掉缺件 ②的一半**：不走「一台通用子机」，而是把 `enumSpaceDecider i` 按
   `tagDecode` 的 `i` 分派（有限多台里选一台按需内联）——若 `k`/`m` 随 `i` 变，
   需要 `SpaceDecider` 层的「一族机器按 tag 索引」定理（目前无）。
2. **缺件 ①**：先补「materialize `k` 份一元块」这台机器（`EvalPolyTM.lean` 卡点原文），
   有了它 `polyEval` 三相位就能拼，`ComputesMLayer` 就成了。
3. §3/§4 的接线：把 `LoopSem`、`LaneYes` 与 `askRoundBK` 的 `B`（内层机 = `askRoundBK`
   把 accept 当「拒绝=见证」的翻转版）真正对上一次 run 等式；`hsem_of_loop_layer` 的
   H1/H3 就是这一步的两半。

## 七、踩坑

* `ℕ[X]` 记法要 `open Polynomial`，否则报「failed to prove index is valid」（假报错）。
* `AskRoundKStart.c0` / `zOf` / `askRoundBK_from_init` **必须在 `open` 后仍写全名**
  （本文件里 `c0` 单写会被 `autoImplicit` 抓成隐式变量，报「Function expected at c0」）。
* `LaneYes`/`AskFaithful` 要带 `[DecidableEq Q] [DecidableEq Qs]`（`TM.run` 需要）。
* 用 `injection` 拆 `Sum.inr (i,c) = Sum.inr (i0,c)` 时会「No goals to be solved」，
  改用 `simp only [Sum.inr.injEq, Prod.mk.injEq, and_true]`。
* `rw [hi]`（`hi : i = i0`）在目标已是 `some i0` 时 `does nothing`，要 `rw [← hi]`。
* `omega` 不认 `2^D < 2^d` 这类非线性原子对加法不等式的作用，`Nat.add_lt_add` 直接拼。
* 追加内容到文件末尾时注意 `end SelfRefSem` 之后（第一次踩，定义落到 namespace 外）。
