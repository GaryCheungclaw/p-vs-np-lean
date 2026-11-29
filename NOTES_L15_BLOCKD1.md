# L15 · 精确 `n^d + d` 块（`d = 1` 切片）—— 交接卡

一句话：**`d = 1` 时，`PrintsExactQueryAt s (fun n => n + 1)` 已经造出来且零 sorry**，
于是 `s.d = 1` 的那一片 PSPACE 无条件落进 `P^codeOracle2`。`d ≥ 2` 仍未做（缺什么见 §6）。

文件：`PvsNP/ExactBlockD1.lean`（约 1150 行，`leanprover/lean4:v4.35.0`）

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/ExactBlockD1.lean   # → EXIT=0，零 error，零 sorry
```

公理：`#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`（见文件末尾）。

---

## §1 交付清单（对 L15b 的 6 条）

| # | 要求 | 交付的名字 | 状态 |
|---|---|---|---|
| 1 | 左带遍历一遍每格发一个符号 | `traverseEmit` 的角色由 `core_tail_run` 的 B/C/D/E 四段承担（每段都是「左/右带遍历 + 每格发一位」） | ✅ |
| 2 | `exactBlockTM`：接在 `unary|x| ++ x` 之后发 `1^{|x|+K}`，出口带形逐字给 | `exactBlockOTM s := OTM.oseq exactBlockCore (codeEmitOTM (codeTail s))`；出口带形由 `exactBlock_run` / `exactBlockOTM_run` 逐字给出 | ✅ |
| 3 | `exactBlock_run` / `exactBlock_space` / 空输入守卫 | `exactBlock_run`（核整段，含空输入分支）、`core_run_nil`（空输入守卫，`10` 步、缓冲 `[false,true,false]`） | ✅ 两个；`exactBlock_space` **未做**（见 §6） |
| 4 | `printsExactQueryAt_one`：`s.d = 1` 时 `PrintsExactQueryAt s g` | `printsExactQueryAt_succ : PrintsExactQueryAt s (fun n => n + 1)`（**无条件**，不带任何前提）+ `printsExactQuery_of_one` | ✅ |
| 5 | `pspace_subset_oracleP_codeOracle2_d1`：接条件版，`s.d = 1` 时无条件 | `pspace_subset_oracleP_codeOracle2_d1 (h : ∀ s, s.d = 1) : PSPACE ⊆ OracleP codeOracle2`；加强版 `pspace_d1_slice_subset_oracleP_codeOracle2`（集合口径，前提只有「存在 `s.d = 1` 的判定机」） | ✅ |
| 6 | 本文件 | `NOTES_L15_BLOCKD1.md` | ✅ |

第 5 条的口径说明：唯一前提就是 `s.d = 1` 这个**显式参数**，没有「每个语言都有打印机」之类的义务；
集合口径那条更直白：`{L | ∃ s, s.d = 1 ∧ L = {x | acceptsInSpace s.M x (|x|+1)}} ⊆ OracleP codeOracle2`。

## §2 机器（`exactBlockCore : OTM (Fin 23) Γ₅`，`Γ₅ = Fin 5`）

状态表：

```
0   检查：非空 → 1（右移、发 true）；空 → 12（发 false）
1   第一遍（A）：块内右走，每格发 true；撞空白 → 2（发 false）
2   回卷① kick（左移，不发）
3   回卷①（B）：块内左走（不发）；撞空白 → 4
4   第二遍 kick（右移）
5   第二遍（C）：块内右走，每格发 bitOf；撞空白 → 6
6   回卷② kick（左移）
7   回卷②（D）：块内左走（不发）；撞空白 → 8
8   第三遍 kick（右移）
9   第三遍（E）：块内右走，每格发 true；撞空白 → 10（再发一个 true）
10  尾部 false → 11
11  询问态 ask
12/13 空输入：发 true、false → 14
14..20 常数延迟 7 步 → 11
21/22 接受 / 拒绝
```

效果（`n = |x|`）：缓冲 `unary n ++ x ++ unary (n+1)`，带子是「块 + 一个右空白」，停在 `ask`。

## §3 步数（精确，非「≤」）

| 段 | 步数 |
|---|---|
| 检查 | `1` |
| A（第一遍） | `n + 1` |
| B / C / D | 各 `n + 2` |
| E + 尾部 `false` | `n + 3` |
| **核整段** | **`5n + 10`**（`n = 0` 时空输入支路也是 `10`，两式吻合） |
| 交接 | `1` |
| 尾串 `codeTail s` | `|codeTail s|` |
| **复合机** | **`5|x| + 11 + |codeTail s|`** |

`PolyBoundedSteps` 见证：`C = 5 + |codeTail s| + 11`、`D = 1`（`5n+11+k ≤ (5+k+11)(n+1)`）。

## §4 证明骨架（文件地图）

| 节 | 内容 |
|---|---|
| §1 | 机器定义（`Fin 23` 状态表） |
| §2–§3 | 停机/询问态小事实；`orun 1 = plain` 的单步分解 |
| §4–§6 | `δ`/`wr` 逐状态 `rfl` 表、三个移动模板、常数延迟 7 步 |
| §7 | **逐段 run**：`A_run` / `B_run` / `C_run` / `D_run` / `E_run`（对左/右表归纳） |
| §8 | **整段 core**：`core_tail_run`（B+C+D+E = `4|L|+9`）、`core_run_cons`、`core_run_nil` |
| §9 | 输入编码：`d1Enc : Bool → Γ₅`、`d1Encs`、`map_true_d1Encs`、`map_bitOf_d1Encs`、非空白性 |
| §10 | `exactBlock_run`：`5n+10` 步、缓冲 `unary n ++ x ++ unary (n+1)`、终点在 `ask` |
| §11 | 复合机 + `exactBlockOTM_run`（`oseq` 的 `run_oseq` + `codeEmit_run`） |
| §12 | 接口条件（`ask ≠ accept/reject`、`accept ≠ reject`）+ 步数多项式 |
| §13 | `printsExactQueryAt_succ` → `printsExactQuery_of_one` → `exactQueryPrinter_of_one` → `pspace_subset_oracleP_codeOracle2_d1` |

本棒（L15b）新增的就是 §7 的「末端四段」与 §8：把 §7 的单段引理串成
`core_tail_run`（`4|L|+9`），再用「检查 + A 段」拼出 `core_run_cons`（`5n+10`）与 `core_run_nil`。
关键技巧（都是为了让 `rw` 的语法形状对得上，而不是靠 `simp` 碰运气）：

* 单步引理直接产出 `l.tail / l.headD 0 / r.headD 0 / r.tail`，**下一步的引理按同样形状陈述**，
  于是「一步之后接归纳假设」是**语法相等**，不需要归一化；
* 归约 `[].headD 0 → 0`、`[].tail → []`、`(a :: t).headD 0 → a` 一律用 `show … from rfl`
  （`Fin.val` 数字重写会炸 `motive is not type correct`，见 L9b 记录）；
* 跨段的列表等式（`(a ++ b).headD`、`(a ++ b).tail`、`l.headD d :: l.tail = l`）
  用三条一次性小引理 `core_headD_append` / `core_tail_append` / `core_cons_headD_tail`（`cases` 即 `rfl`）；
* 拼接步数用 `core_run_add`，最后一步 `rw [hN]`（`hN : 4|L|+9 = 各段之和`，`omega` 配
  `List.length_tail`、`List.length_reverse`）——**绝不**用数字 `show` 直接改写嵌套 `orun` 的步数。

## §5 与 L9b 接口的接线

`PrintsExactQueryAt s g` 的四条接口条件 `ask ≠ accept / ask ≠ reject / yes = accept / no = reject`
都来自 `core` 与 `codeEmitOTM` 的 `rfl` 事实，经 `OTM.oseq` 与 `OTM.reindex` 搬运；
「前缀无害」用 `OTM.good_of_endpoint_ask`（只需终点在 `ask`，不需要逐状态的轨迹分析）。

## §6 还差什么

1. **`exactBlock_space`（没做）**：`PrintsExactQueryAt` 不含空间口径，本条不影响第 4/5 条；
   真要做，需要 `TM.runInSpace` 的逐步记账（或对 §7 每段再加一条「窗口 ≤ |x|+2」的不变式）。
   目前能从 `exactBlock_run` 直接读出**终点**带形（块倒序 + 一个空白，右带空），即空间 `≤ |x|+2`。
2. **`d ≥ 2`（没做）**：缺口是把 `unary n` 变成 `unary (n^d)`。
   * 现成的算术件只到「数值身份」层：`MulU.mulU_run`（精确乘积**块**）、`HornerIter.accK`（`1·n^d` 的闭式，
     见 `ExactPrinter.accK_pow_one`）——它们给的是**块**，不是 `unary` 串；
   * 需要的新砖：**嵌套循环的「乘方到一元」机** `unary n ↦ unary (n^d)`（时间 `O(n^{d+1})`，空间 `O(n^d)`，
     预算 `n^d + d` 刚好够）：外层扫 `n` 个格子，内层把 `unary n` 复制一遍，重复 `d−1` 轮；
   * 然后本文件的 E 段把尾巴换成 `d` 个 `true` + `false`（现在硬编码 1 个），再接 `codeEmitOTM`；
   * `d = 0` 不需要新机器：预算 `n^0 + 0 = 1`，只要发 `unary 1 = [true,false]`（本文件的空输入支路已经会发这一对）。
   所以 `d ≥ 2` 的工作量集中在**一台嵌套循环机**（约 300–500 行，含步数账），核机器其余部分可原样复用。

## 5. 追加：集合口径的 `d = 1` 切片

`pspace_d1_slice_subset_oracleP_codeOracle2`：

```
{L | ∃ s, s.d = 1 ∧ ∀ x, x ∈ L ↔ acceptsInSpace s.M x (|x|+1) = true} ⊆ OracleP codeOracle2
```

证明是 `exactPrinter.exactQueryPrinterAt_of_prints` 直接套
`exactQueryPrinter_of_one`（不经 `PSPACE` 这个集合，也不需要 `∀ s`）。同样只用
`propext / Classical.choice / Quot.sound`。

文件末尾 `#print axioms` 覆盖：`core_tail_run`、`core_run_cons`、`core_run_nil`、
`exactBlock_run`、`exactBlockOTM_run`、`printsExactQueryAt_succ`、
`exactQueryPrinter_of_one`、`printsExactQuery_of_one`、
`pspace_subset_oracleP_codeOracle2_d1`、`pspace_d1_slice_subset_oracleP_codeOracle2`。
