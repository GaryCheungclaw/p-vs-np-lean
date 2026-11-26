# G4 结案：路线 B 的纯算术（`PvsNP/PolyRouteB.lean`）

**一句话**：`2^m` 塞得进 `configCount` 这件纯算术做完了，`d` 有显式数值：
`d = routeBd Cs Ds C1 D1 = 2^(Cs+Ds) + 2(Cs+Ds) + 2^(C1+D1) + 2(C1+D1) + 4`。
零 sorry / 零 admit；公理只有 `propext / Classical.choice / Quot.sound`（11 条主轴逐条 `#print axioms` 过）。

---

## 1. 为什么只能走路线 B（复述，不是新结论）

`rounds = 2^m` 不是多项式（`routeA_unavailable_for_enum_loop` = `not_polyStep_enum_loop`），
所以路线 A（步数多项式）对枚举循环死路。路线 B 只要求**空间**多项式，时间只要塞进

```
configCount k K S = k * (S + 1) * (K + 1) ^ S + 1
```

`(K+1)^S` 是指数预算（`K` = **字母表大小**，`k` = 状态数）。G4 要证的就是
`2^m · perRound ≤ configCount k K S`。

## 2. 核心不等式（第 1 块）

| 定理 | 内容 |
|---|---|
| `two_pow_le_pow_of_two_mul_le` | `1 ≤ M`、`2*m ≤ S` ⇒ `2^m ≤ (M+1)^S` |
| `self_le_two_pow` | `C ≤ 2^C` |
| `mul_pow_le_pow_add` | `2(C+D) ≤ d`、`2^(C+D) ≤ d` ⇒ `C*(n+1)^D ≤ n^d + d`（**多项式因子不需要 k ≥ C 这类假设**，被 `S` 吞掉） |
| `two_mul_le_pow_add` | `2 ≤ d` ⇒ `2n ≤ n^d + d`（这就是「`S ≥ 2m` 自动成立」：`m ≤ n` ⇒ `2m ≤ S`） |
| `two_pow_mul_le_configCount` | `1 ≤ k`、`1 ≤ K`、`2m ≤ S`、`P ≤ S` ⇒ `2^m · P ≤ configCount k K S` ← **任务书要的那条合并式** |
| `enumSteps_le_configCount_pow` | `m ≤ n`、`P ≤ C1(n+1)^D1`、`d` 满足两条吸收条件 ⇒ `2^m·P ≤ configCount k K (n^d+d)` |

核心不等式证明：`2 ≤ (M+1)^2` ⇒ `2^m ≤ ((M+1)^2)^m = (M+1)^(2m) ≤ (M+1)^S`。无 `native_decide`，对任意 `m, S`。

## 3. 显式 `d`（第 2 块）

```
def routeBd (Cs Ds C1 D1 : ℕ) : ℕ :=
  2 ^ (Cs + Ds) + 2 * (Cs + Ds) + (2 ^ (C1 + D1) + 2 * (C1 + D1) + 4)
```

* `Cs, Ds`：空间多项式 `space n ≤ Cs*(n+1)^Ds` 的系数与次数；
* `C1, D1`：每趟步数多项式 `perRound n ≤ C1*(n+1)^D1` 的系数与次数；
* 数值例：`routeBd 1 1 1 1 = 20`、`routeBd 2 2 6 2 = 300`、`routeBd 0 0 0 0 = 6`（`#eval` 实测）。

配套：`two_le_routeBd`、`two_mul_le_routeBd_left/right`、`two_pow_le_routeBd_left/right`（五条纯不等式，`omega` 证不了那种含 `2^(…)` 原子的，改成显式 `Nat.le_add_*` 链）。

`S` 的两个取法都给了 `PolyStep`：`polyStep_two_mul`（`S = 2·m(n)`）、`polyStep_pow_add`（`S = n^d + d`）。

**为什么真正用的是 `n^d + d` 而不是 `2m`**：`S = 2m` 只解决指数那一半；`perRound`（每趟步数）是
`n` 的多项式，`m` 只是候选数，`perRound` 一般 **不** ≤ `2m`。所以 `S` 必须同时压住两个多项式，
`n^d + d`（`d` 取 `routeBd`）才做得到。这是个小坑，任务书里 `S = 2m` 那句只够「指数那半边」。

## 4. 收口（第 3 块）

| 定理 | 内容 |
|---|---|
| `exists_d_enumSteps_fit` | `m ≤ n` + `PolyStep perRound` ⇒ `∃ d, ∀ n, 2^(m n)·perRound n ≤ configCount k K (n^d+d)` |
| `enumSteps_fit_of_le_routeBd` | **任意** `d ≥ routeBd Cs Ds C1 D1` 都满足上面的 fit —— 这正是 `spaceDecider_d_of_configFit` 吃的 `hfit` 义务 |
| `spaceDecider_d_of_enumSteps_aux` | 参数化 `d`：空间 ≤ `Cs(n+1)^Ds`、每趟 ≤ `C1(n+1)^D1`、`2^m` 趟、`m ≤ n` ⇒ `acceptsInSpace M x (n^d+d) = decide(是否 accept)` |
| `spaceDecider_d_of_enumSteps` | 同上，`d := routeBd Cs Ds C1 D1`（**显式**） |
| `spaceDecider_d_of_enumSteps_polyStep` | 两个多项式界换成 `PolyStep`（`d` 由给出的 `(C,D)` 现算） |

结论形状与 `SpaceDecider.d` 的语义逐字对上：`acceptsInSpace s.M x (x.length ^ s.d + s.d)`。

## 5. 老实说的三件事（别哄）

1. **`spaceDecider_d_of_configFit` 的 `d` 不可控**。它的 `d` 由**空间多项式**经
   `Growth.exists_plan_two` 定死（≈ 空间多项式次数），而枚举循环需要 `d ≥ routeBd …`
   （通常远大于空间次数，比如 `2^8` 级）。所以那个入口的 `hfit` 义务对**它自己给出的 d**
   一般不成立 —— 本文件因此给的是**显式 `d` 版本**（`spaceDecider_d_of_enumSteps`），
   并另给 `enumSteps_fit_of_le_routeBd` 说明「只要 `d ≥ routeBd`，hfit 就成立」。
   要把两者拼成一句「用那个入口」，正确做法是把 `d` 从入口里拿出来（本文件的写法）；
   想不动入口就得证明「空间多项式的 `d` 已经 ≥ `routeBd`」，那不真（构造反例容易）。
2. **`K ≥ 1`（字母表非空）不能去**：`configCount` 的指数因子是 `(K+1)^S`，`K = 0` 时退化成
   `k(S+1)`，指数级步数塞不进。真实 TM 的 `blank : Fin K` 本身就要求 `K ≥ 1`，不苛刻。
3. **`d` 数值很浪费**：`~2^(Cs+Ds) + 2^(C1+D1)`，因为吸收系数用的是 `C ≤ 2^C` 这种粗法。
   存在性够用（PSPACE 口径本来就不要紧），要小 `d` 是另一件事。

## 6. 还不是「整趟真机器」（G2 仍空）

本文件给的是**给定 `perRound`、`space`、`m` 三个函数**之后的算术收口。要真填 `SpaceDecider.d`，还缺：

* 真实 decider 机的 `space n ≤ Cs(n+1)^Ds`（每步空间多项式）—— 机器层的活（G2/装配）；
* 真实 decider 机「在 `2^(m n)·perRound n` 步内停机」—— 同上；
* `m n`（候选个数）与 `n` 的关系 —— G1 已给 `m ≤ |x|`（`candLen_le_input`）。

也就是说：**路线 B 的算术缺口（G4）已无残留**，剩下的都在机器层。
