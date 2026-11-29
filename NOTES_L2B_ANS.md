# NOTES_L2B_ANS · `AnsMachine.lean` 交接说明

**文件**：`PvsNP/AnsMachine.lean`（新文件，373 行）
**gate**：`lake env lean PvsNP/AnsMachine.lean` → **EXIT=0，0 error，0 sorry/admit**
**公理**：`SliceGapStrictForOP / ansOTM_time / ansOTM_space / ansOTM_accept_iff /
oracleP_of_witness / bgs_collapse_of_pspace_and_sliceOP / sliceGapStrictForOP_codeOracle2 /
bgs_collapse_of_pspace_and_sliceOP_codeOracle2` 全部只用
`propext / Quot.sound / Classical.choice`。

> ⚠️ 前置：`PvsNP/OSliceGlue.olean` 在 `.lake/build` 里**不存在**（该文件提交了但没编译过）。
> 我用 `lake env lean -o .lake/build/lib/lean/PvsNP/OSliceGlue.olean PvsNP/OSliceGlue.lean`
> 单模块补了 olean（3.6 s，没跑 `lake build`）。**没有改任何已存在的 `.lean`。**

---

## 一、六条交付到哪了

| # | 交付 | 位置 | 状态 |
|---|---|---|---|
| 1 | `def SliceGapStrictForOP (A) : Prop`（逐字按 20:44 口径） | `:53` | ✅ 无条件 |
| 2 | `ansOTM : OTM (Fin 64) (Fin m)`，相位 `lay ▸ core ▸ count ▸ verdict` | `:71` | ✅ 定义（`core/count` 是结构占位，见 G1/G2） |
| 3 | `ansOTM_time`：`|x|^3+3` 步内 halted（**e = 3 显式**） | `:270`（`ansOTM_halt_at` `:261` 是任意 `T ≥ 3` 的强形式） | ✅ 无条件 |
| 4 | `ansOTM_space`：每步 `≤ |x|^1+1`（**d = 1**） | `:172`；强形式 `ansOTM_space_all` `:161`：**所有** `t` 都 `≤ |x|+1` | ✅ 无条件 |
| 5 | `ansOTM_accept_iff`：接受 ⇔ `x ∈ oracleSliceLang A j q` | `:283` | ⚠️ **靠显式前提 `hCore`（缺口 G1）**；给了 `hCore` 后语言侧展开是机械的 |
| 6 | `sliceGapStrictForOP_codeOracle2` | `:352` | ⚠️ **靠显式前提 `AnsCore`（G1/G2/G3）**；证明本身完整：`k=64, d=1`，`e` 由 `AnsCore` 给且 `≥3` |

**时间指数 e 给了没有？给了。** 骨架机显式 `e = 3`、`d = 1`，而且是**无条件**证的
（`ansOTM_time` / `ansOTM_space`，不带任何前提）。`|x|^e+e` 落进 `OracleP` 的方式是
`oracleP_of_witness`（`:308`）里取多项式 `X^e + C e`（`eval_pow_add_const` 给出点值等式）。

**顺带真证的（口径收益）**：
* `oracleP_of_witness`（`:308`）：任意机 + 三条（空间 / `|x|^e+e` 停机 / 接受↔语言）⇒ 语言 `∈ OracleP A`。
* `bgs_collapse_of_pspace_and_sliceOP`（`:332`）：`PSPACE ⊆ P^A` + `SliceGapStrictForOP A` ⇒ BGS 坍缩
  （接 `OSliceGlue.bgs_collapse_of_pspace_and_sliceO` 的切片格）。
* `bgs_collapse_of_pspace_and_sliceOP_codeOracle2`（`:366`）：`codeOracle2` 版最终装配。

---

## 二、缺口（**3 条**，全部写成显式前提）

### G1 — `core` 相位无语义（`ansOTM_accept_iff` 的 `hCore` / `AnsCore`）
`ansOTM` 的 `core` 相位是空转（`16 → 32` 直接走），没有「枚举所有 `|y| = q.eval |x|` 的证书、
跑 `enumDecider j` 预算 `p.eval |y|` 步」。`AnsCore A j q`（`:341`）把这个语义逐字写出来：
`∃ m hm e, 3 ≤ e ∧ (ansOTM 的判决 ⇔ ∃y, |y| = q.eval|x| ∧ enumDecider j 在预算内接受 y)`。
**缺的东西**：把 `(j, q)` 解码 + `enumDecider j` 的转义表内联进 64 状态机（等价于
`UniformStepWire` 那套「转义表 → 相位拼接」，但这里是 OTM 且状态预算 64）。
**估计**：~800–1500 行（含 `SpaceEnum`/`Enumeration` 的解码、`CountedChain` 式的步数账）。

### G2 — `core/count` 是结构占位
64 状态里只有 `0/16/32/48` 四个入口有真语义（`lay` 一步、两个占位块、`verdict` 即 accept），
`1..15 / 17..31 / 33..47 / 49..63` 的转移全走 `else (q, g, stay)`。要真做，得给每块排 16 个状态。
**估计**：与 G1 同一笔工作量，不单独计。

### G3 — **`AnsCore` 可能根本不可满足**（这条最要紧）
`core` 若按字面实现（枚举 `2^(q.eval |x|)` 个证书 + 逐个跑判定器），时间是**指数**，
`∃ e, 时间 ≤ |x|^e+e` 就是假的。所以 `AnsCore` 不是「工程没做完」，而是
**等价于**「该切片本来就能多项式时间判定」。三条出路，各自要单独写：
1. 切片退化（`q = 0`，或 `enumDecider j` 的判决不依赖 `y` 的指数位）——可以真证，例如
   `q = 0` 时语言是常数，`e = 1` 足够；**没做**（需要 `enumDecider` 的 `p.eval 0` 具体化）。
2. 换口径：把 `SliceGapStrictForOP` 的 `∃e` 换成 `∃p, 时间 ≤ p.eval |x|`，且承认
   `hSliceP` 是前提（即退回 `OSliceGlue.bgs_collapse_of_pspace_and_sliceO_of_time` 的形状）。
3. 承认这是 BGS 那条老矛盾的重现：`SliceGapStrictForOP codeOracle2` + `PSPACE ⊆ P^codeOracle2`
   ⇒ 坍缩；而 BGS 说「相对任意 oracle 的坍缩」不是 ZFC 定理，所以 `hCore` 至少和它同强。
   **这是我认为的实情**，也是我没硬把 `hCore` 证成定理的原因（不许假定理）。

---

## 三、诚实性检查表

- [x] 零 `sorry` / 零 `admit`（`grep -n "sorry\|admit"` 只命中注释）
- [x] 没改任何已存在的 `.lean`（只新增 `PvsNP/AnsMachine.lean` + 本文件 + 一个 `OSliceGlue.olean`）
- [x] 没跑 `lake build` / `tools/gate.sh`
- [x] 公理只有 `propext / Quot.sound / Classical.choice`
- [x] 缺口全部是显式前提，不是 `axiom`、不是 `opaque`、不是自欺的 `True`
