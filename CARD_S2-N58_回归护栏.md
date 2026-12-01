# CARD_S2-N58 —— 回归护栏：把 12 条头条的签名钉住

日期：2026-12-01 13:23
性质：工程卡。**只加一个文件，不加定理，不证新东西。**

---

## 0. 为什么

这一块现在有十几个模块，改名/改签名会让下游悄悄坏掉。
今天已经出现过一次「弱版把 `m = 0` 补丁悄悄带回来」的回归，
靠人读代码发现的，不是靠机器。

要一条机器护栏：**任何头条的签名一变，`Regression.lean` 就编不过。**

## 1. 硬规则

1. 零 `sorry` / 新 `axiom`。**这个文件里不许有定理声明**，只允许 `example`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/Regression.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. `git add` 只加新文件。预算 ≤ 180 行。

## 2. 要钉住的 12 条（**签名照抄，一个字不许改**）

从这些文件里把**准确签名**抄出来，用 `example` 重述：

1. `PvsNP.BridgeClosed.polyTimeBridge_closed`
2. `PvsNP.BridgeClosed.polyTimeBridge_closed_exists`
3. `PvsNP.BridgeClosed.no_natural_property_dag_closed`
4. `PvsNP.Natural.no_natural_property_dag_closed_ge1`（`NaturalNoPatch`）
5. `PvsNP.BarrierFinal.no_natural_property_dag_closed_final`
6. `PvsNP.BarrierFinal.natural_barrier_secure_dag_layer_weak`
7. `PvsNP.BridgeOpen.weakDecidesInTime_of_decidesInTime`
8. `PvsNP.algOracle_congruent_clean`（`AlgClean`）
9. `PvsNP.OrcaleMono.otm_congruent` → **实际名字先 grep**（`OracleMono.lean`）
10. `PvsNP.P_subset_AlgP`（`AlgContainsP`）
11. `PvsNP.sharp_not_imply_weak`（`AlgSharpCounter`）
12. `PvsNP.Natural.mulExt_unique`（`AlgModel`）与 `PvsNP.Natural.extPoly_eval_sum`（`AlgExtFormula`）—— 两条选一条，优先 `mulExt_unique`

`example` 的写法：

```lean
example : ∀ (C : Property) (hNat : NaturalAgainstPPoly C) …, False :=
  PvsNP.BridgeClosed.no_natural_property_dag_closed
```

**注意**：`example` 里的类型必须与真定理**完全一致**（隐式参数可以留 `_`，但显式参数和结论一个字不能改）。
**抄的时候先 `#check` 一遍，把输出对齐。**

## 3. 交付

文件本身 + 一段文件头注释，写清：
1. 这个文件的用途（签名护栏，不是证明）
2. **更新规则**：以后谁改了签名，必须同步改这里，并在 commit 里说明为什么改

## 4. 做不到怎么办

- 某条 `#check` 输出太复杂（隐式参数一大堆）→ 允许只钉「结论那一半」，
  但必须在注释里标「弱钉」
- **不许为了让它过而改上游**

## 5. 汇报

行数 + commit + **12 条里钉住了几条、哪几条是弱钉** + `lake env lean` 输出 + token
