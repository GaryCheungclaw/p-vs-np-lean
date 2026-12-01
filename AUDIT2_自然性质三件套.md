# AUDIT2_自然性质三件套 —— `Large` / `UsefulAgainstPPoly` / `ConstructiveWeak` 逐件扰动

日期：2026-12-01 13:19　执行：S2-N57-audit2（只查账；仓库零改动，探针全在 `/tmp` 已删）
头条：`PvsNP/BridgeWeak.lean:155 no_natural_property_dag_closed_weak`（`BarrierFinal.lean` 不存在）
三件套出处：`PvsNP/NaturalProofs.lean:121 Large`、`:125 UsefulAgainstPPoly`、`PvsNP/BridgeWeak.lean:120 ConstructiveWeak`

**方法**：和第一轮一样——把头条连同证明原样抄到 `/tmp/a2_*.lean`，只把 `hNat` 三元组里的**一件**换成 `True`，
`lake env lean` 看还能不能过。基线（一字不改的抄写）先跑，exit 0。

## 0. 总表

| 三件套 | 是否承重 | 在头条流水线里被用的位置 | 扰动（→`True`）结果 |
|---|---|---|---|
| `ConstructiveWeak C` | **承重** | `BridgeWeak.lean:157` 拆出 `⟨L,k,m,M,p,hdec,hC⟩` → `:158 polyTimeBridge_closed_exists_weak` | ❌ 失败：`a2_con.lean:16`（`obtain … := hNat.1`，`True` 无字段；`:17` 起连锁） |
| `Large C` | **承重**（但只吃一层） | `BridgeWeak.lean:159` → `:166 large_at_bigger_c` → `NaturalFinal.lean:188` → `NaturalSecureDag.lean:66 prU_lower_of_large` | ❌ 失败：`a2_large.lean:18`（`obtain ⟨c₀,n₀,hL₀⟩ := hNat.2.1`；`:19-27` 连锁） |
| `UsefulAgainstPPoly C` | **承重**（但只用一次） | `BridgeWeak.lean:172` `hNat.2.2` → `NaturalFinal.lean:185 eventually_out` → `:189` 见证层 `F (max N n₀)` | ❌ 失败：`a2_useful.lean:30`（`no_natural_proof_dag … hNat.2.2` 类型不符） |

三件**都承重**；但后两张表的"承重"比第一轮 `hNat→True` 更细：它们各自都比现在写的**弱得多也能过**。
（`hNat → True` 第一轮已知在 `:599` 失败，这里不重复。）

## §A `Large` 的 ∀ 能不能弱化成「存在无穷多个 n」

**结论：能。而且这是实质改进，不是修饰。**

两项机检（都在 `/tmp/a2_inf.lean` / `a2_inf2.lean`，均 exit 0）：

1. **单层版屏障**（`barrier_dag_one`）：把 `NaturalSecureDag.lean:53 natural_barrier_secure_dag` 的
   `hL : ∀ n ≥ n₀, …` 换成**只在给定那一层 `m` 上**的一条不等式，证明原样照抄即过。
   证据：原证明里 `hL` 只在 `NaturalSecureDag.lean:66`（`prU_lower_of_large C hL m hm`）出现，
   而该引理的 `hC` 也只在它自己的 `:54` 用一次。**∀ 是整个 C 文件里最"浪费"的假设。**
2. **完整头条的无穷多版**（`headline_inf`）：`Large` 换成
   `LargeInf C := ∃ c, ∀ N, ∃ n ≥ N, 2^(2^n) ≤ |C n| · 2^(c·n)`（`c` 固定、层不用连续），
   其余一字不动，`no_natural_property_dag_closed_weak` 的同一个证明照走，exit 0。

**为什么行**：见证层本来就是**自由的**。`NaturalFinal.lean:185` 拿到的 `hN` 是
`∀ n ≥ N, F n ∉ C n`（整条尾巴），`:189` 随手挑了 `max N n₀`。既然尾巴上**每一层**都逃得出去，
就改成从"无穷多个 large 层"里挑一个 `n ≥ max N n₀`——`a2_inf.lean` 的 `inf_large_chain` 就是这么过的
（`obtain ⟨n, hnN, hnL⟩ := hinf (max N 1)`，常数 `c₀` 再用 `le_trans` 抬到 `max c₀ (K+1)`）。
**没有失败行。** 唯一要注意：`c` 必须固定（不同层换不同的 `c` 抬不到统一的 `c*`，见 §C-2）。

## §B `UsefulAgainstPPoly` 到底要求了 `F` 的什么

**结论：什么形状都不要求。证明只吃两样：`F ∈ PPoly`，和"存在一层 `n ≥ n₀` 使 `F n ∉ C n`"。**

- 现行 `UsefulAgainstPPoly`（`NaturalProofs.lean:125`）= `∀ f, (∀ N, ∃ n ≥ N, f n ∈ C n) → f ∉ PPoly`，
  它的全部用法就是 `NaturalFinal.lean:185 eventually_out`（`NaturalDensity.lean:72 ppoly_eventually_out`，
  证明只有 `by_contra; push Not at h; exact (hC f h) hf`）。→ 得到的是**整条尾巴** `∃ N, ∀ n ≥ N, f n ∉ C n`。
- 机检 1（`a2_inf.lean:useful_one_layer_chain`，exit 0）：把 `hU` 换成
  `∀ f, f ∈ PPoly → ∃ n, n₀ ≤ n ∧ f n ∉ C n`（**只要求一层**，不要尾巴、不要 `∀ N`）照样过。
- 机检 2（`a2_inf.lean:useful_exists_chain`，exit 0）：连 `F` 都不用点名——
  `∃ f, f ∈ PPoly ∧ ∃ n, n₀ ≤ n ∧ f n ∉ C n` 就够（结论里不再出现 `F`）。
- 对照：`NaturalDensity.lean:84 useful_not_pointwise` 已证 `Useful` **不**蕴含逐层排除；
  这里的发现方向相反——`Useful` 的**全称强度在证明里根本没被消费**。
- ⚠️ 但别把这读成"屏障空了"：真正干活的是 `hsec`（`SecureAgainstSmallDag`）。机检 2 里那条
  存在性假设其实近乎真空（只禁止 `C` 在尾巴上铺满全部层），它弱不代表定理弱。

## §C 不确定的 / 做不了的（如实写）

- **C-1 两条弱化不能同时上。** 「无穷多 large 层」+「只有一层 escape」凑不到**同一层**：
  `Useful` 给的层可以固定在 `n₁`，而 large 层可以全在 `n₁` 以下（`C` 只在 `n=0` 层 large、
  `F` 只在 `n=1` 层逃出即可反例）。这是**推理，未机检**（反例要造 `C` 与 `F ∈ PPoly`，不是扰动试验）。
  要两者同时弱，得把 `Useful` 弱成"**尾**上 escape"（即 `ppoly_eventually_out` 的结论形状），
  那样与无穷多 large 层必然相交——这个组合我**没试**，留给下一轮。
- **C-2 `LargeInf` 里 `c` 必须固定。** 若写成"每层各自有某个 `c`"，抬到统一 `c*` 的那步
  （`a2_inf.lean` 里 `le_trans hnL (Nat.mul_le_mul le_rfl (pow_le_pow_right' …))`）就断了。未机检这种写法。
- **C-3 没法在仓库里做"文本替换"。** `Large` 是 `NaturalProofs.lean:121` 的 `def`，头条吃的是
  `NaturalAgainstPPolyWeak`（`BridgeWeak.lean:126`）这个封装；不改仓库就不能把封装里的 `Large` 抠出来。
  所以我的做法是**把三件拆成独立参数重新陈述**（`a2_inf2.lean` 的 `NaturalWeakInf` 紧贴原三元组形状），
  等价性靠"参数逐个对得上"保证，不是"原文件里把那一个 def 换掉"。这点别当成直接证据。
- **C-4 `hsec` 不在本卡范围。** `SecureAgainstSmallDag` 对 `c` 不单调（`NaturalFinal.lean:224-228` 注释），
  第一轮 §C-2 已讨论，本轮没碰。
- **C-5 本轮没测 `ConstructiveWeak` 能否再弱。** 它只用来喂 `polyTimeBridge_closed_exists_weak`，
  但那是 N56 的活；本卡只测"换成 `True` 会挂"（会挂，见表）。

## 附录：探针（全部 `/tmp`，已删）

`export PATH="$HOME/.elan/bin:$PATH"` 后 `lake env lean /tmp/<名>`。
- `a2_base`：头条逐字抄写，**exit 0**（基线）
- `a2_large` / `a2_useful` / `a2_con`：三件逐个换 `True`，分别挂在 `:18` / `:30` / `:16`
- `a2_inf`：`prU_lower_one`（单层比例下界）+ `barrier_dag_one`（单层屏障）+ `inf_large_chain`（§A 主线）
  + `useful_one_layer_chain`、`useful_exists_chain`（§B），**exit 0**
- `a2_inf2`：`LargeInf` / `NaturalWeakInf` / `headline_inf`（def 形状对齐版），**exit 0**
未写任何仓库内 `.lean`，未 `lake build`，未动 `.lake/build`。
