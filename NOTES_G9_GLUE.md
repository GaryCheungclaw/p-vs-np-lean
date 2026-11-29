# NOTES_G9_GLUE — 把「带 oracle 的空间判定」接成 `OracleP` 成员

文件：`PvsNP/OSliceGlue.lean`（188 行，`lake env lean` EXIT=0，零 sorry/admit，
公理只 propext / Quot.sound / Classical.choice，逐个 `#print axioms` 验过）。

## 核心结论：任务书第 1 条是**假的**

`configCount k m S = k*(S+1)*(m+1)^S + 1`（`SpaceSim.lean:27`）。代入 `S = n^d + d`：

* `configCount ≥ 2^(n^d+d)`（`Budget.two_pow_le_configCount`），而 `n^d+d ≥ n+1`（`d ≥ 1`）；
* 已证 **`not_oconfigCount_poly`**：`1 ≤ k, 1 ≤ m, 1 ≤ d` 时
  `¬ ∃ p : ℕ[X], ∀ n, configCount k m (n^d+d) ≤ p.eval n`
  （用 `PolyBound.poly_lt_two_pow_infinitely_often`：取 `p.eval n < 2^n < 2^(n^d+d) ≤ configCount`）。

所以「空间 `n^d+d` ⇒ **多项式**步数」这条转写**不存在**。空间界给的最强结论是
**指数时间**：`oAccepts_to_ODecidesInTime_self`，同一台机、预算
`configCount k m (|x|^d+d)`，无额外时间前提。

## 第 2 条：桥的前提（逐条，4 条）

`oAccepts_to_ODecidesInTime`（把 `configCount` 预算换成多项式 `p.eval`）：
1. `hTime : ∀ n, configCount k m (n^d+d) ≤ p.eval n` —— **不可满足**（见上），条件式；
2. `hAcc : ∀ x, OAcceptsInSpace M A x (|x|^d+d) (configCount ...) ↔ x ∈ L`
   —— `SliceGapStrictForO` 恰给这一条；
3. `hSpace : ∀ x, ∀ t ≤ configCount ..., (M.orun A t (oinit x)).cfg.space ≤ |x|^d+d`
   —— `SliceGapStrictForO` **没写**（它只带接受侧的带长界），但见证机实际满足；
   缺它则「停在 accept ⇒ x ∈ L」证不出来（`accept_iff_of_oAccepts_space` 说明为什么）；
4. `hHalt : ∀ x, halted (orun A (configCount ...) (oinit x)).cfg` ——
   判负侧停机。空间界**推不出**（有界空间只保证「若停则不再动」，不保证会停）。

`oAccepts_to_ODecidesInTime_self` 只要 ②③④（口径 = 指数时间），已证、无 sorry。

## 第 3/4 条：切片与装配

* `slice_mem_oracleP_of_witness`：显式 `k m M d p` + 上述 ①②③④ ⇒ 切片 ∈ `OracleP A`。
* `bgs_collapse_of_pspace_and_sliceO`：`PSPACE ⊆ OracleP A` +
  `hSliceP : ∀ j q, oracleSliceLang A j q ∈ OracleP A` ⇒ `∃ A', P^A' = NP^A'`。
  证明照 `TqbfRoute.bgs_collapse_of_pspace_and_slice` 逐字搬，只把「切片由无 oracle 的
  `SpaceDecider` 判」换成 `hSliceP`。`hPS` 保留同形，`hSliceP` 到手后其实用不到
  （binder 改 `_hPS` 消警告）。
* `bgs_collapse_of_pspace_and_sliceO_of_time`：把 `hSliceP` 展开成逐切片 4 前提 ⇒ 坍缩
  （这是「真接上」的形状）。

## 还剩什么（精确）

`SliceGapStrictForO A` 只给指数时间的 `OAcceptsInSpace` 见证；要拿到 `hSliceP` 需要
**逐切片**：①`hTime`（多项式压 `configCount`）、③`hSpace`、④`hHalt` 三者，
而 ① 与 `m ≥ 1` 矛盾（`not_oconfigCount_poly`）。⇒ **新的口径缺口 = 逐切片多项式时间
见证**，不是「差不多能接」。可选的下一步：把 `SliceGapStrictForO` 改成带
`ODecidesInTime` 见证的口径（`SpaceDeciderWith` 加 `p : ℕ[X]` + 空间/停机三条件），
然后装配直接吃 `hSliceP`；或者证明该类对象在多大范围内可满足（需非平凡 oracle）。
