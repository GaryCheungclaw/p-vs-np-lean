# NOTES_L64_ASSEMBLY · 整链装配：`H` 站 ▸ `CT` 站 ▸ 枚举链

**一句话**：`H` 段真机（L42 `HStation`）已接进前端站；`CT` 段留**一个明写的待填槽**；
整链判定、步数合成（相加）、空间 `max` 账（外加 L59 的更强 `hCsp` 自动填版）全部落成。

文件：`PvsNP/SliceFamilyAssembly2.lean`（348 行），`lake env lean` **EXIT=0**，
零 sorry / 零 admit，`#print axioms` 只出 `propext / Classical.choice / Quot.sound`。
不改任何已存在 `.lean`（唯一例外：把已提交的 `SliceFamilyChainSpace.lean` 编出了 olean，
源码零改动）。

---

## 1. 装配树

```
wholeChain = (frontTM).seq (chainTM B l.length)          -- 整链
frontTM    = unaryTM.seq (H.seq CT)                     -- 前端（K' = 6 + |QH| + |QCT|）
unaryTM    : x      ↦ oneEntry |x|                      -- ChainFrontUnary（已绿）
H          = markTM.seq (hTM).seq cleanTM               -- L42 SliceFamilyH（已绿）
   hTM     = (mulTM c₁).seq (addTM c₀)
CT         : oneEntry m ↦ entryTape B l m               -- ★ 待填槽
chainTM    : entryTape-like 入口 ↦ 接受/拒绝             -- L31 枚举链（已绿）
```

`oneEntry n = ⟨[], some false, 1^n ++ [none]⟩`；`entryTape B l m = tap (chainTM.init (encInput m tab 0^m))`。

## 2. 已落成的定理（逐条对任务）

| 任务 | 定理 | 内容 |
|---|---|---|
| ① `frontStation` | `frontStation` | `Station (HTM ▸ CT) oneEntry (λn. entryTape B l (c₀+c₁n)) (λn. hHSteps n + 1 + ctsteps (c₀+c₁n))`。`H` 半真填（`HStation c0 c1`），`CT` 半是参数 `hCT`，经 `Station.pre (λn. polyEval [c₀,c₁] n)` 预复合后 `Station.comp` 拼起来。 |
| ① 出口 | `frontStation_run` | 精确出口：`(+1+)` 步后 `accept`，带子 = `entryTape` 的空白加宽版（`PaddedTape`）。 |
| ② 从 `x` 起 | `frontInitStation` | `InitStation (frontTM) (λn. entryTape B l (c₀+c₁n)) frontSteps`——`In x = 1^{|x|}` 那一半**已真填**（`unaryInitStation` ▸ `frontStation`）。 |
| ② 从 `x` 起（轨迹） | `frontInitStation_run` | 从真 `TM.init x` 的整前端轨迹 + 交接前不停机。 |
| ② `ChainFront` | `frontChainFront` | `ChainFront B l (λx. polyEval [c₀,c₁] |x|) (λ_ => True) frontTM (frontSteps [c₀,c₁] …)`——直接喂 `sliceChainFront`，`CT` 槽原样传出。**一交即可插。** |
| ② 整链判定 | `wholeChain_accepts_iff` | 整链从 `TM.init x` 到接受 ⟺ 存在长度 `c₀+c₁|x|` 的候选被 `B` 拒绝。 |
| ③ 步数合成 | `wholeChain_run_steps` / `'` | `frontSteps x + 1 + s`；逐字展开成 `2|x|+4 + 1 + hHSteps + 1 + ctsteps + 1 + s`。**`p` 是相加**（`Station.comp` / `TM.seq` 都给 `p n + 1 + q n`，不是 max）。 |
| ④ 空间 max 账 | `frontChain_space_le_max` | 通用：前端 `≤ A`、链段 `≤ C` ⇒ 整链 `p x + 1 + s` 步内 `≤ max A C`（`frontChain_space_le` 实例化 `Bsp := max A C`）。 |
| ④ 套装配 | `wholeChain_space_le_max` | 上一行套到 `frontChainFront`：两个空间槽 `hPsp` / `hCsp` 明写。 |
| ④ 更强版 | `wholeChain_space_le_handoff` | 用 L59 `frontChain_space_le_handoff`：**`hCsp` 自动填**，只剩 `hPsp` + `hideal`（链自身理想空间界），结论 `space ≤ Bsp0 + Bf`。 |
| ⑤ `K'` | `frontCard_HTM` | `frontCard (HTM-state) QCT = (c₀+c₁+35) + (6 + |QCT|)`，即 `K' = 6 + (c₀+c₁+35) + |QCT|`。 |
| 空白 | `frontTM_blank` | `(frontTM …).blank = none`（交接用）。 |

另有一个 `local instance` 段：`HTM`/`frontTM` 的状态类型是 4–5 层嵌套 `Sum`，
类搜索在深层嵌套上超限（`synthInstanceFailed`，叶子实例都在也不行），
故把中间层 `DecidableEq` 显式登记，搜索只再看一层。

## 3. 三个待填槽（**都不许当成已填**）

1. **`ctStation`（站 C+T 的 `Station`）— 本文件所有整链定理的显式参数 `hCT`**
   ```
   hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps
   ```
   缺什么：`SliceFamilyCT.lean`（L56 线）已有 `ctTM (tabOf l) hL : TM (Fin (2·|tab|+11))`、
   `ctTM_run_map`、`ctSteps`、`#eval` 数值校验；缺的就是把这台机包装成上面的 `Station`
   （入口 `⟨[], some false, 1^m++[none]⟩` 恰好就是 `oneEntry m`，出口要 `PaddedTape (entryTape …)`）。
   交接：`CT := ctTM (tabOf l) hL`、`ctsteps := ctSteps (tabOf l).length` 一插即通。
   注意 `hL : 0 < (tabOf l).length`——`l ≠ []` 且 `CodeBits.unary` 非空即可供给
   （`EnumChainFull.flatMap_unary_ne_nil`）。
2. **`hPsp`（前端空间账）**：`(frontTM …).run (frontSteps …) (init x)).space ≤ Bf`。
   缺什么：`H` 三段（mark/mul/add/clean）的逐段空间账没有单独打包；`CT` 的更是随槽走。
   现状可先用 `SliceFamilySpace`/`SliceFamilyChainSpace` 的口径（`|x|^d + d`）估，
   但那是「若已给界」的形式，不是本文件的定理。
3. **`hCsp`（链段空间账）**：**在 `wholeChain_space_le_handoff` 里已自动填**（L59）；
   只在 `wholeChain_space_le_max` 里还留着这个参数（想看 `max` 形式时用）。

## 4. 自检

* `§6` 的 `example`：`frontStation` 的返回类型逐字对 `sliceChainFront` 内部 `hinner` 的形状
  （`H` 真填、`CT` 槽原样）——编译器只做实例项的差别检查。
* gate：`lake env lean PvsNP/SliceFamilyAssembly2.lean` → `EXIT=0`；
  用户要求的 `#print axioms` 六条全绿（见文件末尾）。

## 5. 下一棒

1. `SliceFamilyCT` 线交 `ctStation` ⇒ 在本文件把 `hCT := ctStation` 实例化，
   `frontChainFront` / `wholeChain_accepts_iff` 立刻变成无条件定理（不需要改本文件结构，
   只需新增三个 `theorem … := frontChainFront … ctStation`）。
2. 前端空间账（`hPsp`）：需要 `H` 的 `mark/mul/add/clean` 每段带子宽度的上界
   （现有 `Station` 只管「带形」，不管「格数」），这是 `hPsp` 的真空缺。
3. 若 `hPsp` 用 `|x|^d + d` 口径，`SliceFamilyChainSpace.chain_total_bound`
   可直接给 `Bsp0 + Bf ≤ |x|^(d+2) + (d+2)` 那一跳（已有 `three_mul_pow_le`）。
