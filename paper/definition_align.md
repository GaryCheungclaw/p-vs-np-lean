# 口径对齐：我们的 `cap3(n)` 与文献的 `P_3^2(n−1,1)`

日期：2026-12-05 · 分支：definition-align · 证据文件：`paper/definition_align_evidence.json`、`paper/definition_align_obstruction.json`

## 0 一句话结论

**判定 (a)：两个量不是同一个量。** 正确关系是**包含 + 不等式**

> `cap3(n) ≤ P_3^2(n−1, 1)`

而不是等号。n = 8 处「我们 47 / 文献 48」的差 1 **两边都没错**：
48 是文献那一类（3 重 1-填充，或其等价的偶重量形式）在长度 7/8 上的**精确值且可达**（本文给出显式 48 点集，每个半径 1 球恰装 3 个，整数验证）；47 是对**严格更小的一类**（3-CNF 可定义的奇点集）的机检上界。
n ≤ 7 时两类的最优值恰好一致（6, 8, 16, 24），n = 8 才分开——这正是「差 1」的来源，也是这条线唯一真正有内容的地方。

---

## 1 文献定义（逐字，带出处）

来源：D. S. Krotov, V. N. Potapov, "On Multifold Packings of Radius-1 Balls in Hamming Graphs," *IEEE Trans. Inform. Theory* 67(6):3585–3598, 2021. DOI 10.1109/TIT.2020.3046260. PDF：`paper/_refs/krotov_potapov.pdf`。

### 1.1 多重填充的定义（p. 1, Introduction）

> "We will say that a **multiset** $C$ of vertices of $H(n,q)$ is an $\lambda$-**fold $r$-packing** (of length $n$) if for every vertex $x$ of $H(n,q)$ the number of elements of $C$ at distance at most $r$ from $x$ does not exceed $\lambda$."

> "A packing is called **simple** if it has no multiple elements and can be treated as an ordinary set, without multiplicities."

> "The only reason why we consider multisets is seeking generality …"

> "… on the maximum cardinality $P_\lambda^q(n,r)$ of a $\lambda$-fold $r$-packing in $H(n,q)$, where $B_r$ is a radius-$r$ ball in $H(n,q)$."

要点（逐条，都是口径差异的来源）：
1. **对象是多重集**，允许同一顶点出现多次；最优值按**计重数**计。
2. **中心跑遍所有顶点**（不只偶点、不只某一奇偶类）。
3. **球是闭球** $B_r$（"at distance at most $r$"，中心距 0 计入；r = 1 ⇒ $|B_1| = n+1$）。
4. **不限制 C 落在某个奇偶类**。

### 1.2 球填充界 式 (1)（p. 1）

> "The sphere-packing bound for error-correcting codes is generalized to the obvious bound
> $$P_\lambda^q(n,r)\le \left\lfloor \lambda q^n/|B_r|\right\rfloor \qquad (1)$$"

### 1.3 Theorem 4（p. 5, Sec. IV-A，$\lambda\equiv\sigma \bmod 2,\ \sigma\in\{0,1\}$）

> (a) $P_\lambda^2(n,1)\le \dfrac{2^n(\lambda n+3\lambda-4+\sigma)}{n(n+4)}$ if $n\equiv0\bmod4$,
> (b) $P_\lambda^2(n,1)\le \dfrac{2^n(\lambda n+\lambda-2)}{(n-1)(n+3)}$ if $n\equiv1\bmod4$,
> (c) $P_\lambda^2(n,1)\le \dfrac{2^n(\lambda n+\lambda-2+\sigma)}{n(n+2)}$ if $n\equiv2\bmod4$,
> (d) $P_\lambda^2(n,1)\le \dfrac{2^n\lambda}{n+1}$ if $n\equiv3\bmod4$.

### 1.4 Theorem 5（p. 5）——偶重量版本，**这条才是直接压在我们对象上的那条**

> "**Theorem 5.** Every **even-weight** $\lambda$-fold $1$-packing $C$ of length $n$, where $\lambda\equiv\sigma\pmod 2$, satisfy
> (a) $|C|\le \dfrac{2^{n-1}(\lambda n+2\lambda-4+\sigma)}{(n-1)(n+3)}$ if $n\equiv1\bmod4$,
> (b) $|C|\le \dfrac{2^{n-1}(\lambda n-2)}{(n-2)(n+2)}$ if $n\equiv2\bmod4$,
> (c) $|C|\le \dfrac{2^{n-1}(\lambda n-2+\sigma)}{(n-1)(n+1)}$ if $n\equiv3\bmod4$,
> (d) $|C|\le \dfrac{2^{n-1}\lambda}{n}$ if $n\equiv0\bmod4$."

### 1.5 Proposition 1（p. 2）——长度平移的桥

> "**Proposition 1.** A multiset $C$ of binary words is a $\lambda$-fold $r$-packing of length $n$ if and only if its extension $\overline{C}$ is an even-weight $\lambda$-fold $r$-packing of length $n+1$."

⇒ Theorem 5 在长度 $n$ 的 (d) 支（$n\equiv0$）与 Theorem 4 在长度 $n-1$ 的 (d) 支是同一条：$2^{n-1}\lambda/n$。**n = 8, λ = 3 代入都是 48。** 这就是我们 n = 8 那一格的文献上界。

### 1.6 Table I（p. 8）与「上界 80/149/273/512/896」的真相

Table I 只列 λ = 2：$P_2^2(n,1)=2,4,5,10,16,32,48,96$（n = 2…9）。表题原文管的是 $N(n)$、$N^*(n+1)$（**等价类个数**）。

🔴 **更正**：`novelty_check.md` 里 n = 9…13 的 80/149/273/512/896 **不是文献表里的数字**，是我们把 Theorem 4 以 λ = 3 逐格代入算出来的**上界**（novelty_check §6 自己也写了「我按 Thm 4 逐格代入」）。对外必须写成「由 Theorem 4 得到的上界」，不能写成「文献表中给出的值」。

另（p. 10, Problem 3）：

> "**Problem 3.** Find more examples of $\lambda$-fold $1$-packings attaining the bound in Theorem 4. In particular, does there exist a $3$-fold $1$-packing of length $8$ and cardinality $80$, lying on bound (a)?"

——即 **λ = 3 的表他们没做**，n = 8 的 80 是否可达是**他们公开提出的问题**。

---

## 2 我们的定义（逐字）

### 2.1 论文口径（`paper/CAPACITY_SECTION.md` §1）

> 取 n 位立方体 $\{0,1\}^n$ 中的点，按 0/1 串的汉明重量分成偶重量点与奇重量点，各 $2^{n-1}$ 个。宽 3 子立方指固定至多 3 个坐标、其余坐标自由的全部点。问题是：选一族宽 3 子立方，要求覆盖全部偶重量点，同时让被覆盖的奇重量点尽量少。记这个最小值为 m(n)，容量定义为
> $$\mathrm{cap}_3(n) = 2^{n-1} - m(n).$$
> 等价说法：找最大的奇重量点集 A，使 A 之外每个点都被一条不碰 A 的宽 3 子立方隔开。

### 2.2 Lean 里真正被机检的对象（`PvsNP/EvenCovered.lean`，一般 n）

```lean
def bitN (k i : Nat) : Nat := (k / 2 ^ i) % 2
def weightN (n k : Nat) : Nat := ∑ i ∈ Finset.range n, bitN k i
def OddSetN (n : Nat) : Finset Nat :=
  (Finset.range (2 ^ n)).filter (fun x => weightN n x % 2 = 1)
def agreeN (a x : Nat) (S : Finset Nat) : Prop := ∀ i ∈ S, bitN a i = bitN x i
def SubcubesN (n : Nat) : Finset (Finset Nat) :=
  (Finset.range n).powerset.filter (fun S => S.card ≤ 3)
def CoveredN (n : Nat) (A : Finset Nat) (x : Nat) : Prop :=
  ∃ T ∈ SubcubesN n, ∀ a ∈ A, ¬ agreeN a x T
def Definable3N (n : Nat) (A : Finset Nat) : Prop :=
  ∀ x ∈ Finset.range (2 ^ n), x ∉ A → CoveredN n A x
```

两条主定理的**逐字陈述**（本次远端 `#check` 输出）：

```
PvsNP.Width3Capacity8Face47.cap8_le_47 :
  ∀ (A : Finset Nat), A ⊆ OddSetN 8 → Definable3N 8 A → A.card ≤ 47

PvsNP.Width3Capacity8Face.cap8_le_48 :
  ∀ (A : Finset Nat), A ⊆ OddSetN 8 → Definable3N 8 A → A.card ≤ 48
```

关键点（和文献逐条对着差）：
1. **A 必须是奇重量点集**（`A ⊆ OddSetN n`）——文献不要求。
2. **`Definable3N` 量词跑遍所有 $x\notin A$**（奇点、偶点都要），每个都要被一条**不碰 A 的 codim ≤ 3 子立方**隔开。这正是「A 恰是某个宽 ≤ 3 CNF 的模型集」。
3. 由此**只在偶点上**才有「A-邻居 ≤ 3」（`nbN_le_three`，机检）；对奇点自动 ≤ 1。

`Definable3N` 与「宽 ≤ 3 CNF 的模型集」等价（两行，值得写进论文）：
(⇒) 对每个 $x\notin A$ 取一条避开 A 的子立方 $T_x$，对应 clause「不在 $T_x$ 上与 $x$ 一致」；它被 $A$ 满足、且只在含 $x$ 的子立方上为假。
(⇐) 若 $x$ 违反某条宽 ≤ 3 的 clause，则该 clause 的伪解集就是过 $x$、避开全部模型（= A）的子立方。
4. 球口径相同（翻一位 = 半径 1，闭球），λ = 3 相同，**但索引差 1**：我们的 n 对应文献的 n−1（理由见 §4）。

---

## 3 参数对照表

| 参数 | 文献 `P_λ^q(n',r)` | 我们 `cap3(n)` | 是否一致 |
|---|---|---|---|
| 底空间 | $H(n',2)=Q_{n'}$ | $Q_n$ | 差 1 位：$n' = n-1$ |
| 对象 | **多重集** C ⊆ 任意顶点 | **集合** A ⊆ **奇重量**顶点 | ❌ |
| 约束（球心） | **所有顶点** | 偶点用「A-邻居 ≤ 3」；奇点自动 ≤ 1 | 弱化但等价（见 §4） |
| 额外约束 | 无 | **每个 $x\notin A$ 被 codim ≤ 3 子立方隔开**（= 宽 3 CNF 模型集） | ❌ 这是严格更强的条件 |
| 半径 | r = 1（闭球，$|B_1|=n'+1$） | 1（翻一位，$n$ 个邻居 + 中心） | ✅ |
| 重数 λ | λ = 3 | 3（宽 3 ⇒ 每点局部密度 3） | ✅ |
| 取值方向 | 上界（Theorem 4/5） | 上界（`cap*_le_*`）+ 构造下界 | — |

---

## 4 桥：`cap3(n) ≤ P_3^2(n−1,1)`（为什么是 ≤ 而不是 =）

**第一步（Lean 已机检）**：`nbN_le_three`（`PvsNP/PigeonholeN.lean`）

```
∀ n A, A ⊆ OddSetN n → Definable3N n A → ∀ u < 2^n, u ∉ A → nbN n A u ≤ 3
```

即：可定义 ⇒ 每个非 A 点（含全部偶点）的 A-邻居 ≤ 3。

**第二步（手证，未形式化）**：把奇点投影到前 $n-1$ 位。奇点 $(z,b)$ 与 $z\in Q_{n-1}$ 一一对应；反方向取

$$L(z) = \bigl(z,\ 1 - w(z)\bmod 2\bigr)\in Q_n \quad(\text{重量必为奇}).$$

对偶点 $u=(z,b)$，逐个坐标验证：
* 翻前 $n-1$ 位中第 $i$ 位：$u\oplus e_i = L(z\oplus e_i)$（因为 $b \equiv w(z)\bmod 2$）；
* 翻最后一位：$u\oplus e_{\text{last}} = (z,1-b) = L(z)$。

所以 **$u$ 的 A-邻居 ↔ $B_1(z)\cap A'$**，其中 $A'=\{z : L(z)\in A\}$ 是投影。于是「每个偶点 A-邻居 ≤ 3」$\iff$「$A'$ 是 $Q_{n-1}$ 上的 3 重半径 1 填充」。数值验证：拿 n = 7 的 24 点见证投影到 $Q_6$，球负载多重集与偶点邻居数多重集**逐项相同**（脚本已跑，`sorted(loads)==sorted(nb)`，最大值都是 3）。

**第三步**：`Definable3N ⇒` 第一步 ⇒ 第二步，故 `cap3(n) ≤ P_3^2(n−1,1)`。**反向不成立**：填充只约束「每个球里的点数」，不约束「每个非 A 点能否被一条 codim ≤ 3 子立方整体隔开」——后者还要管距离 3、5、… 的点（见 §7）。

⚠️ 另有一条更弱的直连：可定义的 A（全奇）本身也是 $Q_n$ 上的 3 重填充（偶点中心 ≤ 3，奇点中心 ≤ 1），故也有 `cap3(n) ≤ P_3^2(n,1)`（n=8 时 = 80，太松）。**真正对齐的是 $n-1$ 那条**（等价于文献 Theorem 5 的偶重量形式，长度 n）。

---

## 5 小 n 对齐（决定性证据）

`P_3^2(k,1)` 的独立计算：把定义直译成整数规划（变量 $m_v\in\{0,1\}$ 或 $\{0,1,2,3\}$，约束「每个闭球负载 ≤ 3」，最大化 $\sum m_v$；HiGHS，`mip_rel_gap=0`），脚本 `scripts/packing_milp.py`、`scripts/packing_multiset.py`，结果落 `paper/definition_align_evidence.json`。

| n（我们） | k = n−1（文献） | cap3(n) | `P_3^2(k,1)` | 证据强度 |
|---|---|---|---|---|
| 4 | 3 | **6**（`maxCapacity3_4_eq`，精确） | **6**：Thm 4(d) $2^3\cdot3/4=6$，且被我们 6 点见证达到 ⇒ 严格 = 6 | 双侧严格 |
| 5 | 4 | **8**（`maxCapacity3_5_eq`，精确） | 8 ≤ P ≤ 9：Thm 4(a) 给 $16\cdot18/32=9$；我们的 8 ⇒ P ≥ 8；MILP 给 8（HiGHS 报 optimal） | 等式依赖 MILP |
| 6 | 5 | **16**（`maxCapacity3_6_eq`，精确） | **16**：Thm 4(b) $32\cdot16/32=16$，被我们 16 点见证达到 ⇒ = 16 | 双侧严格 |
| 7 | 6 | **24**（`maxCapacity3_7_ge` 给 ≥24；`tools/n7_audit.py` 完整枚举给 ≤24） | 24 ≤ P ≤ 26：Thm 4(c) 给 $\lfloor 64\cdot20/48\rfloor=26$；我们 24 ⇒ P ≥ 24；MILP 给 24 | 等式依赖 MILP |
| 8 | 7 | **36 ≤ cap3 ≤ 47**（`cap8_le_47` 机检；下界 36 为显式构造） | **48 精确**：Thm 4(d)/Thm 5(d) 给 $2^7\cdot3/8=48$，且**存在显式 48 点集，每球恰 3**（见 §6）⇒ P = 48 | 双侧严格 |
| 9 | 8 | ≤ 84（`cap9_le_84`） | ≤ 80（Thm 4(a)，即文献 Problem 3 的 80） | 我们更松 |
| 10 | 9 | ≤ 152 | ≤ 149（Thm 4(b)） | 我们更松 |
| 11 | 10 | ≤ 278 | ≤ 273（Thm 4(c)） | 我们更松 |
| 12 | 11 | ≤ 512 | ≤ 512（Thm 4(d)） | 平 |
| 13 | 12 | ≤ 944 | ≤ 896（Thm 4(a)） | 我们更松 |

读法：
* **n ≤ 7 五个值全部对齐**（6, 8, 16, 24；其中 n=4、6 是严格等式，n=5、7 的等式只差 MILP 的最优性证书）。
* **n = 8 是唯一分离点**：我们的类 ≤ 47，文献类 = 48。
* n = 9…13：我们的类更小、但方法更松，被文献上界压过——这两件事不矛盾。

⚠️ 一个容易误读的点：MILP 找到的**具体**最优解不一定可定义（n=5、6、7 的解就不是，JSON 里 `lift_into_Q*_definable` 均为 false）。这不影响上表——表比的是**最大值**。n=5、6、7 的「可定义侧」最优点是 Lean 见证（`maxCapacity3_5_eq` / `_6_eq` / `_7_ge`，同为 8/16/24），所以两类在最大值上重合；只是极值对象不同。

### 5.1 多重集 vs 集合：不影响上面的数字

文献用多重集定义，我按两种口径都算了（`paper/definition_align_evidence.json` 的 `multiset_n=*`）：

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| 集合版最大值 | 2 | 4 | 6 | 8 | 16 | 24 | **48** |
| 多重集版最大值 | 3 | 4 | 6 | 8 | 16 | 24 | **48** |

只有 k = 1 时多重集更松（3 > 2，且 Theorem 4 在 n=1 时 (b) 支分母为 0，本来就不适用）。**k = 3…7 两版相同**，所以 §5 的对照不受这个口径影响。
附带观察（k = 7）：多重集最优解是退化的「16 个点各取 3 份」，其底层 16 点集每球 ≤ 1，正是 $Q_7$ 的完美 1-码（Hamming 码）——48 = 3×16 只是把完美码乘 3。而集合版最优解是 48 个**互不相同**的点、每球恰 3（见 §6）。所以「48」这个数字两种口径都对，但极值对象很不一样。

---

## 6 n = 8 的差 1：精确解释（不是谁算错）

### 6.1 文献的 48 是对的，而且是紧的

* 上界：Theorem 4(d)（或等价的 Theorem 5(d)）$P_3^2(7,1)\le 2^7\cdot3/8 = 48$。
* 下界（**显式见证，本文给出**）：MILP 解出 48 个互不相同的点（`paper/definition_align_evidence.json` → `rows."n=7".solution`），用**整数算术**逐球复核：128 个球的负载**全部恰为 3**（`min_slack = 0`），48 个点互异。不需要相信求解器的「optimal」字样就能验这半边。
* ⇒ `P_3^2(7,1) = 48`，且是**完美** 3 重 1-填充。

所以「我们证了 47」**不是推翻 48**：48 是另一个类（填充）里的真值。

### 6.2 我们的 47 是严格更小类上的界

* Lean：`A ⊆ OddSetN 8 ∧ Definable3N 8 A ⇒ |A| ≤ 47`（kernel 通过，axioms = `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`；见 `paper/cap8_audit.md` 与本次远端 build 日志）。
* 因此**不存在** 48 点的「宽 3 CNF 可定义」奇点集；而 48 点的 3 重填充**存在**。
  ⇒ 这是一个**机检过的类分离**：「填充」⊋「宽 3 CNF 模型集」，在 n = 8、势 48 处分开。

### 6.3 具体障碍（为什么恰好是「差 1」）

把 48 点集按 §4 的 $L$ 提升到 $Q_8$ 的奇点集 $\mathcal{A}$（48 个点），检查 `Definable3N 8`：**208 个非 A 点全部失败**（256−48 = 208，无一例外）。

以 $x=0$ 为例（坐标 0…7）：
* $x=0$ 的 A-邻居恰 3 个，坐标 $T_0=\{1,2,4\}$ ⇒ 任何可行的隔离集 $T$ 必须 **$T_0 \subseteq T$**，配额已用满 3；
* 但 $\mathcal{A}$ 里还有 **9 个距离 2 的点**（投影坐标对：$\{0,2\},\{0,5\},\{0,6\},\{1,3\},\{1,6\},\{2,5\},\{3,4\},\{3,6\},\{4,5\}$），它们对应 $Q_8$ 中距 0 为 3 的 A 点，会落进任何「固定 $T$ 且 $T$ 不含这对坐标」的子立方；
* 要同时打中这 9 对，并包含 $T_0$，**最小 $|T| = 5$**（脚本穷举：`min |T| = 5`）。
⇒ 宽度 3 的 clause 在 $x=0$ 处不可能隔开 A。这就是「差 1」的机制：**48 点完美填充的局部结构（每球满 3）与「宽度 3 的全局可定义性」不相容**。

注：n ≤ 7 时最优填充刚好都能写成宽 3 CNF 的模型集（n=7 有 Lean 见证 `maxCapacity3_7_ge` + `witness_models7`，24 点、12 条 clause），所以两边数值一致。n = 8 是第一个「填充最优解不可定义」的维数。

---

## 7 判定与依据

### 判定：(a) 不是同一个量

依据（按强度排序）：
1. **定义层面**：文献允许任意重数、任意顶点、球心跑遍所有顶点；我们强制单奇偶类、禁止重数、并且要求**每个非 A 点**都被 codim ≤ 3 子立方整体隔开（`Definable3N`）。后者比「每球 ≤ 3」严格更强——它还要管距离 3、5、… 的点（§6.3 的 9 个距离 2 对就是这种约束）。
2. **数值层面**：n = 8 处两个数分开（47 < 48），且两边都有独立证据（Lean kernel 一侧、显式 48 点集 + 已发表定理另一侧）。若两个量相同，这两个事实不可能同时成立。
3. **小 n 层面**：n = 4, 6 严格相等，n = 5, 7 在 MILP 最优性成立时相等，n = 8 分开——这与「包含关系 + 恰好在 n=8 变为严格」完全吻合，不像测量误差。

### 为什么不是 (b)「我们更紧」

只有在**同一个量**上说「47 < 48」才是 (b)。现在 48 属于更大的类并且是**可达的**（我们亲手构造了 48 点集），所以不能说「我们把文献的界收紧了 1」。
可以说的是（更准确，也更有意思）：**在 n = 8，把「3 重填充」加强为「宽 3 CNF 可定义」会让最大值至少掉 1**。这是类分离，不是界的改进。

### 为什么不是 (c)「我们有 bug」

(c) 的形态是「`cap8_le_47` 实际证的比想的弱」。逐条排除：
1. 陈述逐字就是 `A ⊆ OddSetN 8 → Definable3N 8 A → A.card ≤ 47`，没有附加前提、没有把 `≤ 47` 换成别的东西（`#check` 输出见 §2.2）。
2. 它 ⇒「不存在 48 点的可定义集」（对 `hcard : A.card = 48` 直接反证/取反）。
3. kernel 复检通过：本次远端 `lake build PvsNP.Width3Capacity8Face47` 全绿（3144 jobs），`#print axioms` 只有 `propext, Classical.choice, Quot.sound`，**无 `sorryAx`、无自定义 axiom**（`paper/axiom_align.lean`；独立佐证 `paper/cap8_audit.md` §0）。
4. 关键引理 `nbN_le_three` 的陈述也逐字核对过（§4 第一步），与「可定义 ⇒ 每点邻居 ≤ 3」一致，没有偷换「邻居」到别的量。
5. 数值自洽：把 24 点可定义见证当作填充检查，最大球负载 3 ✓；把 48 点填充提升后检查可定义性，208/208 全失败 ✓——两者方向相反、互相印证，说明程序与定义都按预期工作。

⇒ 没有发现 (c) 形态的缺陷。

---

## 8 对 `novelty_check.md` 的两处更正（建议同步改）

1. **§6 表格里的 80/149/273/512/896 不是「文献表」**，是 Theorem 4 代入 λ=3 算出的上界（Table I 只有 λ=2）。对外措辞必须改。
2. **§6 末句「只有 n = 8 的 47 是文献公式没覆盖的一格」需要改写**：更准确的说法是——文献的 48 覆盖的是**填充类**，且在该类里是紧的；我们的 47 是**可定义类**上的界。所以 n = 8 不是「公式没覆盖」，而是「两类在此分离」。
   顺带：`novelty_check.md` §5 写的 `cap3(n) ≤ P_3^2(n−1,1)` 是对的；但下文把它当「同一个量」来比较（「我们在重算」）会误导，建议改成「我们算的是该类的一个真子类」。

建议的对外一句话：

> `cap3(n)` is the maximum size of a width-3-CNF-definable set of odd-weight vertices in $Q_n$; projecting to $Q_{n-1}$ embeds it into the class of 3-fold radius-1 packings, so `cap3(n) ≤ P_3^2(n−1,1)`. The two optima coincide for $n\le7$ (6, 8, 16, 24) and separate at $n=8$: $P_3^2(7,1)=48$ is attained by an explicit perfect packing, while machine-checked Lean shows no 48-point definable set exists (`cap8_le_47`).

---

## 9 复现与文件清单

| 文件 | 内容 |
|---|---|
| `scripts/packing_milp.py` | 集合版 $P_3^2(k,1)$ MILP + 提升可定义性测试 |
| `scripts/packing_multiset.py` | 多重集版（文献口径）MILP |
| `scripts/packing_evidence.py` | 全表计算 + 48 点集与整数复核 + 写入证据 JSON |
| `scripts/definability_obstruction.py` | 48 点集提升后逐点检查 + x=0 结构 |
| `paper/definition_align_evidence.json` | 所有数值、48 点集、每球负载、多重集解 |
| `paper/definition_align_obstruction.json` | 208/208 失败点、$T_0$、9 个距离 2 对 |
| `paper/axiom_align.lean` | `#check` + `#print axioms`（远端跑，见下） |

复现命令：

```bash
# 1) 数值（本机，Python venv）
projects/quant/.venv/bin/python scripts/packing_evidence.py
projects/quant/.venv/bin/python scripts/packing_multiset.py
projects/quant/.venv/bin/python scripts/definability_obstruction.py
# 2) kernel + 公理（远端 Actions，本机禁 lake/lean）
bash tools/ghci.sh "lake build PvsNP.Width3Capacity8Face47 && lake env lean paper/axiom_align.lean" 4 40
```

远端实测输出（节选）：

```
✔ [3144/3144] Built PvsNP.Width3Capacity8Face47 (2.0s)
'PvsNP.Width3Capacity8Face47.cap8_le_47' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Width3Capacity8Face.cap8_le_48' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 10 仍未闭合 / 诚实记账

1. **~~§4 第二步（投影双射）是手证，未 Lean 化~~ → 已机检（2026-12-05）**：`PvsNP/PackingBridge.lean` 给了
   `packing3_image_projN : Definable3N n A → A ⊆ OddSetN n → Packing3 (n−1) (A.image projN)`
   （`Packing3 k B := ∀ z < 2^k, |B ∩ B_1(z)| ≤ 3`，闭球口径；`projN x = x/2`），
   公理依赖仅 `propext, Classical.choice, Quot.sound`，零 `sorry`/零新 `axiom`。
   同一文件里 `card_le_of_packing_bound` 把它包成「**若**文献界 `Packing3 (n−1) B → |B| ≤ M` **则** `|A| ≤ M`」——
   现在**只剩一条外部信条**：Krotov–Potapov 的 `P_3^2(n−1,1)` 数值界本身仍未形式化。
   具体验算（同文件 `Concrete`）：n=5 → 8 点、max 负载 3、Σ负载 40；n=6 → 16 点、32 个球全长 3、Σ 96；
   n=7 → 24 点、max 负载 3、Σ 168（均 = n·|A|）。
2. **n = 5、7 的 `P` 值（8、24）依赖 MILP 的 optimal 声明**，没有独立证书；n = 4、6、8 的 `P` 值有已发表定理 + 显式见证，属于严格。
3. **cap3(8) 的真值未定**：只有 36 ≤ cap3(8) ≤ 47。本文只断言「≤ 47」与「48 不可定义」，不断言 cap3(8) = 47。
4. **n = 9…13 我们仍被文献上界压过**；这部分不因本文改变。
5. 文献 Theorem 5 的公式我按 PDF 原文抄录；个别上下标由 OCR/排版恢复（例如 $\overline{C}$ 的记号），但 (d) 支 $2^{n-1}\lambda/n$ 与 n=8, λ=3 的 48 与 Theorem 4 在 n=7 的 48 自洽，可用 Proposition 1 交叉验证。
6. **文献检索只做了 Krotov–Potapov 这一条线**（`novelty_check.md` 的 OpenAlex 检索）。是否有别的工作专门给过「宽 3 CNF 可定义点集」的上界（例如 proof-complexity / 编码论里对 model set 的界），本次没查；若论文要声称 n=8 的 47 有新颖性，这一条仍需人工检索。
