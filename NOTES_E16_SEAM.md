# E16 · 跨线接缝：E 侧整趟出口 ↔ D 侧 Horner 入口

文件：`PvsNP/CrossSeam.lean`（新，`namespace PvsNP.CrossSeam`；**没改任何已存在的 .lean**）
验证：`lake env lean PvsNP/CrossSeam.lean` 全绿。零 sorry / 零 admit。
公理（`#print axioms`，文件尾）：`embSym_inj` / `eExit_shape` / `crossSeam_gap` /
`crossSeam_ne` / `bridgeThenEval_run` / `bridgeThenEval_run_seam` 全部 ⊆
`[propext, Classical.choice, Quot.sound]`。

> 环境注记：本文件必须 `set_option synthInstance.maxSize 4000`，否则
> `DecidableEq`（`whole2` 的 10 层 `Sum` 状态空间）合成不出来 —— 和
> `BridgeFull`/`BridgeWhole` 里的 2000 同款问题，这里更深所以给 4000。

## 1. 两边形对不对得上：**对不上**，差在两处硬东西

| | E 侧（`whole2_run_aligned` 出口） | D 侧（`roundIn a n L` 入口） |
|---|---|---|
| 字母表 | `ΓL = Fin 7` | `ΓH = Fin 10` |
| 状态型 | `Fin 3 ⊕ (…) ⊕ Fin 4`（6 层和） | `ℕ` |
| 状态值 | `Sum.inr⁵ (2 : Fin 4)`（bridge 的 accept 相） | `0` |
| 读头 | `z` | `hw` |
| 左带 | `o^{mb+1} ++ s :: L` | 任意 `L'`（**不设限**） |
| 右带 | `w^{W-mb-2} ++ z^{mb+3} ++ (w^{W-mb-2} ++ s :: encCellW W mn ++ …)` | `hw^a ++ hx :: hw^n ++ [hz]` |

左带那条是**好消息**：D 侧左带是任意的，所以 E 侧左带（连同 `s :: L` 记账）可以直接丢过去，
不用改写。

## 2. 逐字比（最有利符号嵌入下）：差 **一个标记 + 一块符号**

符号嵌入 `embSym`（`embSym_inj` 证了单射）：

```
z↦hz(0)  o↦1  s↦hx(3)  x↦4  w↦hw(8)  y↦5  t↦6
```

`s ↦ hx` 是**最有利**的取法（把 E 的分隔符直接当 D 的 `hx`）。即使这样：

* **`crossSeam_gap`**：取 `a = W - mb - 2`，两条右带在偏移 `a` 上
  E 侧是 `hz`、D 侧是 `hx`；
* **`crossSeam_ne`**：所以两条带 **不相等**（`hz ≠ hx`，`by decide` 收尾）。

也就是说：E 侧 `w^{W-mb-2}` 这一段**正好**是 D 的 `hw^a`（第一段对上了！），
差的是紧跟的那一块 `z^{mb+3}` —— D 要的是 `hx :: hw^n ++ [hz]`。

**最小补法**（长度账）：

```
E 侧块: z^{mb+3}           长 mb+3
D 侧块: hx :: hw^{mb+1} ++ [hz]   长 1 + (mb+1) + 1 = mb+3
```

**同长**。所以补法是一台**定宽原地改写机**（不动长度、不挪格）：
扫 `mb+3` 格，第一格写 `hx`，中间 `mb+1` 格写 `hw`，最后一格写 `hz`；
显式步数 `2·(mb+3) + O(1)`。这台 `sh` 就是 §4 里 `bridgeThenEval_run` 的 `hsh`。
另外还要顺手把读头从 `z` 挪到改写块之后回退到块首（`hw`）——同一次扫描能做完。

## 3. 形状钉死（两边摆在一起）

* `eExit_shape` —— E 侧整趟出口，用 `eExitLeft` / `eExitRight` 记名字写出来
  （= `whole2_run_aligned`，`exact` 靠定义相等，**不是**重证）；
* `dEntry_shape` —— `roundIn a n L = cfH 0 L (dEntryRight a n)`，`rfl`；
* `seamIn` —— E 出口搬进 `ΓH`、状态归 0 的具体起点（左带按「最近优先」反转）。

## 4. `bridgeThenEval_run`：**成了**（条件式闭环）

```
theorem bridgeThenEval_run (n cs a) (L') (sh : TM ℕ ΓH) (shSteps) (c) 
  (hsh : sh.run shSteps c = roundIn a n L') :
    streamEnd.run (accFK n cs a + n + 3) (runFK n cs a (sh.run shSteps c))
      = cfH 9 (hz :: (hw^n ++ (hx :: (hw^{accFK} ++ (hzPrefixFK n cs a ++ L')))))
  ∧ streamEnd.halted (…)
  ∧ arbSteps n cs a + shSteps = shSteps + arbSteps n cs a
```

* 出口带子 + 自动 accept 都是 D 侧现成定理（`runFK_streamEnd`、`polyEvalArbitrary_run`）；
* **名义总步数 = `shSteps + arbSteps n cs a`**（E 侧 `whole2Steps` 不变，垫片只动入口右文）；
* `bridgeThenEval_run_seam` 是它在 `c = seamIn …` 上的具体版（只交 halted）。

## 5. `decide` 小例

| 参数 | 断言 |
|---|---|
| `W=4, mb=2`（偏移 0） | `embList (w^0 ++ z^5 ++ []) = hz^5` |
| `W=4, mb=2` | 该带 `[0]? = some hz`；`dEntryRight 0 1 [0]? = some hx` |
| `W=5, mb=2`（偏移 1） | 该带 `[1]? = some hz`；`dEntryRight 1 3 [1]? = some hx` |

## 6. 还剩什么

1. **`seamSh`（补法机本体）**：`ΓH` 上、状态型 `ℕ`、扫 `mb+3` 格原地改写
   `hz^{mb+3} → hx :: hw^{mb+1} ++ [hz]`，并处理读头定位；显式 `2(mb+3)+O(1)` 步，
   证 `seamSh.run _ (seamIn …) = roundIn (W-mb-2) (mb+1) L'` → 直接喂进 `bridgeThenEval_run`。
2. 状态型 `Fin-和 → ℕ` 的搬迁本身（`seamIn` 已把状态定成 0，物理上要靠「新机从 0 起」
   而不是「同一台机降型」，所以 `seamSh` 必须是**另起的机**，串接方式是 `seq`）。
3. 左带 `s :: L` 那段在当前 `hsh` 口径里是 `L'` 的一部分，没被用上 —— 若下游要
   精确到「不许多记账」，要在 `seamSh` 里加一次 `skipW`/清理。
