# C10 差异报告：`fetch3H` 出口带形 ≠ `ctrSeg q K`（**语义差，非搬运**）

- 仓库 `projects/frontier/p-vs-np-lean`，起点 `240b850`（C9）
- 相关：`PvsNP/FetchToCtr.lean`（本轮新文件）、`NOTES_P31_FETCHCTR.md`
- 结论：C9 前提清单第 1 条（「读表出口带形 → `ctrSeg q K`」）**不是接线/搬运缺口**，
  是**编码差**；那个等式在 `ho ∉ L0` 时是**假命题**，已形式化证伪。
  故本轮按任务约定**停手**，不硬接；改为交付「证伪 + 把整链改成不需要它」。

## 1. 两边的字面形

真实读表出口（`UniformStepFetch.fetch3H_reads`；本文件 `fetchToCtr_run` 逐字重述）：

```
read3TM.run R (skipMulTM.run S ⟨1, cntRev q m g ++ hctr :: L0, hz, segsH (pre ++ [q',g',dcode]) ++ rest⟩)
  = cfH 3 (out3 q' g' dcode (fetchExitRest pre s L0)) rest
        s = |cntRev q m g| + 1 = (g+1) + q·(m+1) + 1
        fetchExitRest pre s L0 = (segsH pre).reverse ++ (hx^s ++ hctr :: L0)
```

C9 的 `hf` 要求落点：

```
⟨fetchHalt, out3 q' g' dcode (ctrSeg q K), hs, x :: R₀⟩
        ctrSeg q K = hz :: (o^(q+1) ++ x^K)
```

即 `hf` 成立 ⟺ `fetchExitRest pre s L0 = ctrSeg q K`（`out3` 对最后一格单射，`out3_inj`）。

## 2. 差在哪（逐项）

| 维度 | 真实出口 `fetchExitRest` | C9 要的 `ctrSeg q K` |
|---|---|---|
| 主符号 | `hw` 块（`hw`=8）、`hz`(=0)、`hx`(=3)、`hctr`(=7) | `ho`(=1) 块 |
| 有 `ho` 吗 | **没有**（只可能来自远端 `L0`） | **必有**（`q+1 ≥ 1`，`ho_mem_ctrSeg`） |
| `hctr` 位置 | 区**中间**：`hx^s` 之后、`L0` 之前 | 区内**没有**（C9 让删格机在末尾补） |
| 内容 | 被跳过的**表项前缀**（`q·m+g` 个 `hw` 格，倒序）+ `s` 个 `hx` 标记 | 旧状态块 `q+1` 格 + `K` 个续行标记 |
| 怎么来的 | `read3TM` 把擦痕/前缀留在左带 | 由**参数** `q`、`K` 决定 |

形式化（`PvsNP/FetchToCtr.lean`）：

* `ho_notMem_fetchExitRest`：`ho ∉ fetchExitRest pre s L0`（前提 `ho ∉ L0`；`L0 = []` 自动）；
* `ho_mem_ctrSeg`：`ho ∈ ctrSeg q K`（`q+1 ≥ 1`）；
* `fetchExitRest_ne_ctrSeg`：`fetchExitRest pre s L0 ≠ ctrSeg q K`（任意 `q K s`，`ho ∉ L0`）；
* `fetchExitRest_ne_ctrSeg_nil`：`≠ ctrSeg q K`（`L0 = []`，**无条件**）；
* `fetch3H_exit_ne_ctrSeg` / `_nil`：**那一次真实运行的出口配置** ≠
  `⟨fetchHalt, out3 q' g' dcode (ctrSeg q K), hs, x :: R₀⟩`。

⚠️ 所以：C9 的 `stepRTM_full_run` 的 `hf` 前提在真管线上**不可能被满足**
（除非远端 `L0` 里恰好藏着 `o` 块，那是把结论塞进前提）。C9 那句话
（「本文件没做（是数据面/接线面的事，不是机器的事）」）应改成「**做不了：是语义/编码差**」。

## 3. 它不是搬运机的三个理由

1. **改符号表**：`hw` → `ho`。搬运机（`SegTransport*` 那族）只搬不换编码；
   换编码是重写机（`Reemit*`/`ReemitSegsH` 那一族存在，但按「整段原样 `hw`↔`ho` 互转」
   做，不带「只保留 `q+1` 格」的截断）。
2. **要算数**：`ctrSeg` 的 `q`、`K` 是**参数**；带子上只有 `q·m+g` 个 `hw` 格（`m` 是参数、
   而 `q` 要由机器**数**出来）。所以需要一台**计数器/解码机**（数 `hw` → 输出 `o^(q+1)`），
   不是搬运。
3. **`hctr` 要跨区**：真实出口 `hctr` 在区中间（后面还有 `L0`）；删格入口要求
   `hctr` 在剩余区**末尾**、后面只有 `hz^p₀`。这需要「跨过 `hctr` 继续写」的动作
   （`segOut3`/`dropTM` 都只在 `hctr` 之前干活）。

## 4. 好消息：三个 `o` 块已经在位（机器只须动「剩余区」）

`out3_split`：`out3 q' g' dcode T = hz :: (delBlk dcode g' ++ o^q' ++ T)`，而删格入口是

```
(dropEntry q q' g' dcode K p₀ x r).left
  = hz :: (delBlk dcode g' ++ (o^q' ++ (ctrSeg q K ++ hctr :: hz^p₀)))   -- dropEntry_neck
```

即：`delBlk`、`o^q'` 两段与真实出口**逐字相同**，唯一要换的只有 `T`：
`fetchExitRest pre s L0 ↦ ctrSeg q K ++ hctr :: hz^p₀`。

而且「剩下的碎料」可以**留成 `hz`**（单带机格数只增不减，`cellCount_run_mono`），
让它们并进深端 pad `hz^p₀`（`p₀` 是自由的）——所以在物理上**可做**：
就是一台「数 `hw` 格 → 写 `o^(q+1)` + `x^K` → 补 `hctr` → 其余覆 `hz`」的
计数改写机。规模估计：要数 `q·m+g` 格（C5 的 `skipMul` 已有「数着走」的骨架可复用），
再用计数器吐 `o` 块（`CntRefillH` / `ReemitH` 有现成件）——**百来行到两三百行**，
属于「新机器」，不属于接线。

## 5. 本轮的处理

`PvsNP/FetchToCtr.lean`：

* §1 `fetchToCtr_run`（真出口，逐字）+ `fetchToCtr_tape`（带子口径）+ `fetchToCtr_noHalt`
  （C5 闸门重述）；
* §2 上述证伪链（`ho` 计数）；
* §3 `stepRTM_full_run'`：读表段**是定理**（不再假设），`hR₀` 内联，只留一台
  `Mtr` 的 `TransportHyp`（缺失机器的 run 规格）+ 不等式前提；
  `chainSteps'` / `chainSteps'_closed` 给总步数闭式。

所以 C9 → C10 的前提账：`hf`、`hR₀` **两条显式前提消失**（一条变定理、一条内联），
但**新增**一条 `TransportHyp`（那台改写机的规格）。净效果不是「清掉一条」，
而是**把黑盒换成「已证的读表 + 一台明确规格的机器」**，并且证明了
「这台机器不可能像 C9 ① 那样用零步接口糊过去」。
