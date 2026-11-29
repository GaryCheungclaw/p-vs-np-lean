# L36 · 切片链换成有限状态打印机（`Fin K`）

**文件**：`PvsNP/SliceFamilyFin.lean`（新文件，**不改任何已存在 `.lean`**）
**依赖**：`PvsNP.SliceFamilyAssembly`（`rejectedCandLang` / `sliceChainTM`）+ `PvsNP.UnaryPrinterFin2`
（`encInputTMF` / `unaryPrinterFin_chain_accept_iff`）+ `PvsNP.SumFin` + `PvsNP.Reindex`
+ `PvsNP.CountedChainFin`（`OTM.reindex`）+ `PvsNP.SymMap`
**gate**：`lake env lean PvsNP/SliceFamilyFin.lean` → **EXIT=0**（615 行，零 sorry / 零 admit）
**公理**：`propext` / `Classical.choice` / `Quot.sound`

> ⚠️ **先记一条环境事实**：`SliceFamilyAssembly.lean` 与 `UnaryPrinterFin2.lean` 在
> `.lake/build/lib/lean/PvsNP/` 里**没有 `.olean`**（它们是 `lake env lean` 直接 check 的，
> 不产出 olean）。要 `import` 它们必须先补：
> ```
> lake env lean -o .lake/build/lib/lean/PvsNP/UnaryPrinterFin2.olean PvsNP/UnaryPrinterFin2.lean
> lake env lean -o .lake/build/lib/lean/PvsNP/SliceFamilyAssembly.olean PvsNP/SliceFamilyAssembly.lean
> ```
> 两条都 EXIT=0（已跑）。这两个 olean 就是 `lake build` 会给同一模块产出的产物，
> 没有改任何源文件。**以后凡是 `import` 一个「只 check 过、没 build 过」的模块，都要先补这一步。**

---

## 0. 交付对照

| # | 要求 | 结果 |
|---|---|---|
| 1 | `sliceChainTMF` 用 `encInputTMF`，状态集 `Fin K` 显式 | **成**：`sliceChainTMF B l m : TM (Fin (stateCard …)) (Option Bool)` |
| 2 | `sliceChainTMF_accepts_iff` 逐字等于 `sliceChain_accepts_iff` | **成**（陈述同一串假设、同一右端 `x ∈ rejectedCandLang B m`）|
| 3 | `sliceChainTMF_run` / `_space` | **成**（`firstTime + 1 + s`；`≤ |encWord| + |x| + 2 + Bspace`）|
| 4 | `sliceMachineFin` 填 `FinalBGS.SliceMachine` | **结构全填**（`k = K+1`、`m = 3`、`M` 显式、`d` 由调用方给），`k/m/d` 三条 `rfl` 引理 |
| 5 | 本 NOTES | 就是这份 |

## 1. `K` 的显式值

`tab = l.flatMap CodeBits.unary`，`T = l.length`，`Qb` = 内层验证器 `B` 的状态型：

```
|encWord m tab| = 2m + 1 + |tab|                        (UnaryPrinterFin2.encWord_length)
stateCard Qb m tab T
  = (2|encWord m tab| + 6) + ((T + 6) + (4 + (|Qb| + 6)))      (定义)
  = 4m + 2|tab| + T + 24 + |Qb|                                (stateCard_eq，机检)
```

各块的来源（与 `SliceFamilyAssembly.sliceChainTM` 的状态类型逐块对应）：

| 块 | 状态型 | 基数 |
|---|---|---|
| 打印半 | `Fin (2|encWord| + 6)`（`encInputTMF`）| `4m + 2|tab| + 8` |
| 剥段半 | `Fin (T + 6)`（`stripTM T`）| `T + 6` |
| 桥接半 | `Fin 4`（`stripTM ▸ closeTM` 的交接）| `4` |
| 验证器半 | `Qb ⊕ Fin 6`（`loopTM B`）| `|Qb| + 6` |

`stateEquiv`（`Fin A ⊕ (Fin (T+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) ≃ Fin (stateCard …)`）
是逐层 `Equiv.sumCongr` + `sumFinEquiv`（`Fin a ⊕ Fin b ≃ Fin (a+b)`），四段拆成
`stateEquivIn1/2/3`，避免一个巨型嵌套表达式（第一版就是那么写的，括号错位）。

**与 L35 `certChainTMF` 的 `K` 差在哪**：`certChainTMF` 的第二段只有 `loopTM B`
（`Qb ⊕ Fin 6`，`K_L35 = 4m + 2|tab| + 8 + |Qb| + 6`）。本文件必须用
`EnumChain.chainTM B l.length`（剥段 ▸ 补空白 ▸ 枚举循环），**否则第 2 条不可能逐字**：
`sliceChain_accepts_iff` 说的就是这条链；`loopTM B` 从打印机的出口带子（`encWord` 的剩余）
起步并不是那台机，`chainTM` 才是。所以 `K` 多出 `T + 10`（剥段 `T+6` 与 `Fin 4`）。
**注**：任务书写的是「用 `certChainTMF` 换掉」；那样只能拿到「打印机 ▸ loopTM」的接受性，
与 `sliceChainTM` 的语言陈述对不上（`loopTM` 少了剥段/补空白两相），故按 L35 NOTES §5
的表述取 `encInputTMF ▸ chainTM`。两者的**打印半完全相同**，换的只是第二段。

## 2. 第 1、2 条是怎么成的

* `sliceChainTMRaw := (encInputTMF m tab).seq (chainTM B l.length)`（`⊕` 形状态）。
* `sliceChainTMF := sliceChainTMRaw.reindex stateEquiv`（`Fin K` 形）。
* `reindex_run_accept_iff`：`M.reindex e` 能到接受态 ⟺ `M` 能到接受态（`e.injective`）。
* `sliceChainTMF_accepts_iff` = `reindex_run_accept_iff` ∘ **L35 的
  `unaryPrinterFin_chain_accept_iff`** ∘ `x ∈ rejectedCandLang B m ↔ ∃ t s, …`（`simp`）。
  假设串与 `sliceChain_accepts_iff` 一字不差，只多一个 `[Fintype Qb]`
  ——**多出来的正是本轮的目的**（状态集必须有限）。

## 3. 第 3 条：步数与空间

`handoff m tab x : Triple = ([none], hdOf (encWord m tab), (encWord m tab).tail.map some ++ 0^padQ)`
—— 打印机 `firstTime` 步后的三元组（`encInputTMF_run` 的右端）。

```
sliceChainTMF_run  : 停在 firstTime + 1 + s 时 = ⟨e (Sum.inr (chainTM 第 s 步的状态)), 带子⟩
sliceChainTMF_space: ∀ i ≤ firstTime + 1 + s, space ≤ |encWord m tab| + |x| + 2 + Bspace
```

* 步数：`TM.seq_run_accept`（`M` 跑 `firstTime` 步接受、`1` 步交接、`N` 再 `s` 步）。
* 空间：两段**共用一条带子**，`seq_space_run_inl` / `seq_space_run_inr` 给的是**等号**，
  所以整链空间 = max(打印段, 枚举段) ≤ (打印界) + (枚举界)。打印界直接用
  `encInputTMF_space`：`≤ |encWord m tab| + |x| + 2`（与旧机同一条界）。
  `Bspace` 是「`chainTM` 从 `handoff` 起步全程的空间界」——本文件把它作为**假设** `hsp`。

## 4. 第 4 条：`d` 怎么定、`SliceMachine` 还差什么

`sliceMachineFin B l m d`（`FinalBGS.SliceMachine`）：

```
k := stateCard Qb m tab l.length + 1      -- +1 是 otmOfTM 的「问」态（永不进）
m := 3                                    -- 字母表 Option Bool ≅ Fin 3
M := (otmOfTM (sliceChainTMF.mapSym gammaEquiv)).reindex (sumFinEquiv K 1)
d := d
```

* `gammaEquiv : Option Bool ≃ Fin 3`（`Fintype.equivFin` + `finCongr`，`by simp` 证基数 3）。
* `otmOfTM : TM Q Γ → OTM (Q ⊕ Fin 1) Γ`：问态 `Sum.inr 0` 从起点不可达，`wr` 恒 `none`。
  `otmOfTM_orun`：`orun = run`（带子逐字同步、缓冲区恒空）。
* `sliceMachineFin_OAccepts_iff`（**没留 sorry**）：
  `OAcceptsInSpace (sliceMachineFin …).M A x S T ↔ (整链跑 T 步到接受 ∧ 全程空间 ≤ S)`。
  两步搬运：`Fin` 重标（`reindexFin_OAccepts_iff` / 展开版）+ `mapSym`（`Cfg.mapSym` 保状态、`Cfg.space`）。

### `d` 怎么定（第 4 条的「d 给显式」）

`SliceMachine.S n = n^d + d`、`T n = configCount k m (n^d + d)`。要同时盖住：

1. **空间**：`|encWord m tab| + |x| + 2 + Bspace ≤ n^d + d`。
   `|encWord| = 2m + 1 + |tab|`（`m = q.eval n`，`|tab|` 是常数），`Bspace` 也要 `≤ n^d + d`
   （`EnumChainTM` 那条 `chainTM_space_le`，本身是多项式）。
   ⚠️ 两项相加是 **2 倍**量级：`(n^D + D) + (n^D + D) ≤ n^(D+1) + (D+1)`（`n ≥ 2`）需要
   显式做一次「加倍吸收」；`n ∈ {0,1}` 靠 `d` 再抬一档。这一步**没写**（见 §5 缺口 3）。
2. **步数**：`firstTime + 1 + s ≤ configCount k m (n^d + d)`。
   `SliceFamilyAssembly.enum_budget_fits` 已经给了「取 `d` 使 `2^(3q.eval n + b + 8) ≤
   configCount k m (n^d + d)`」的存在性（`k ≥ 1`、`m ≥ 1` 时要带上）。

所以「`d` 给显式」的正确定位是：**`d` = `enum_budget_fits` 给出的 `D` 再抬一档**
（抬档是为了 §1 的加倍）；本文件把 `d` 留成参数，因为 §5 的三件没做完之前，
写出一个「能用的 `d`」也只是空转。

## 5. 离 `SliceFamilyCorrect` 还差哪几件（精确陈述）

现有：`S`（`n^d+d`）/`T`（`configCount`）的**机器侧**全通；`M` 的 `OAcceptsInSpace`
已经摊成「整链跑 `T` 步到接受 ∧ 没超空间」。

差：

1. **G-F 前端机**（`m = q.eval |x|`）。本文件的 `m` 是常数参数。要的是
   `mOf : List Bool → ℕ` 由机器物化（`LenPrinter` 那类），并把
   `sliceChainTMF_accepts_iff` 里的 `m` 换成 `q.eval x.length`。
   `SliceFamilyAssembly.no_fixed_m_slice_chain_for_nil_slice` 已机检「常数 `m` 必不够」。
2. **G-O 带 oracle 的枚举**：`B` 现在是纯 `TM Qb (Option Bool)`，而 `W ∈ OracleP A`
   的内层验证器要查 `A`（`OTM`）。要一台 `OTM` 版枚举循环，且验证器那一半的
   状态集仍有限（现有 `Qb` 已有限，问题只在「问」）。
3. **空间半的实例化 + 加倍算术**：把 `hsp` 填成 `EnumChainTM` 的 `chainTM_space_le`
   （注意起点是 `handoff` 带子，与 `chainTM.init (encInput …)` 只差远端空白
   —— `EnumChainTM` §2 的 `Padded`/`padded_space_run` 正是干这个的），再补
   「`n^D + D` 加倍 ≤ `n^(D+1) + (D+1)`」那一步（`n ≤ 1` 抬档）。
4. **语言半的最后一步**：`x ∈ rejectedCandLang B m ↔ x ∈ sliceOf W q`
   （`m = q.eval |x|`、`B` 是 `W` 的验证器、`CleanHaltsPTB` 的干净停机假设一起用）。
   这一步在 L26 的 §1 分解里是 `SliceFamilyLang`，本文件只把它摊到「跑/空间」层面。
5. **`T` 的步数侧**：`firstTime + 1 + s ≤ configCount k m (n^d+d)`（`s` 是枚举整链的步数，
   由 `EnumChainTM` 的 `stripClose_run` 步数账 + `CertEnum.certEnum_halts_space` 供给，
   `SliceFamilyAssembly.enum_budget_fits` 已把 `2^(3m+b+8)` 塞进 `configCount`）。

## 6. 坑（给后续）

* `OAcceptsInSpace` 的定义域是 `OTM (Fin k) (Fin m)`（**只认 `Fin`**），所以任何
  「不改 `OAcceptsInSpace`」的搬运都必须在 `Fin`/`Fin` 之间做；
  `otmOfTM M : OTM (Fin k ⊕ Fin 1) (Fin m)` 不能直接喂 `OAcceptsInSpace`，
  要先 `reindex (sumFinEquiv k 1)`，再在**展开后**用 `OTMProof.reindex_orun` 搬。
  先证一个 `∀ t, orun = OCfg.reindex (…) (orun …)` 的 `key` 引理再 `rw [key t]`，
  比「一次 `rw [reindex_oinit, reindex_orun]` 到底」稳（后者在 `.cfg.space` 下面不一定触发）。
* `⟨a, b, c, d⟩` 遇到 `OCfg`（2 个字段）会就地展开成 `OCfg.mk a b c d` 报错；
  写 `OCfg.mk (Cfg.mk …) []` / `Cfg.mk …` 显式构造。
* `TM.run 0` 不是 simp 引理（本项目没定义 `run_zero`），本文件补了
  `@[simp] run_zero`；`simpa only [hex, handoff, Nat.add_zero]` 少了它不会闭。
* `TM.mapSym` 的三条（`mapSym_init` / `mapSym_run` / `mapSym_space`）在 `PvsNP` 根命名空间，
  **不在 `TM` 命名空间**；`mapSym_run` 的第二个参数必须是 `c.mapSym e`（先 `mapSym_init` 再 `mapSym_run`）。
