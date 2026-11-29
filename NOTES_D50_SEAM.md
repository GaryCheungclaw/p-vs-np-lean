# D50 · 接缝 `sh` 的假设消掉（E 出口 ▸ D 总装，无条件）

仓库 `frontier/p-vs-np-lean`，HEAD `7f1b016`（D49）之后。新文件 `PvsNP/SeamBridge.lean`（381 行）。
验证：`lake env lean PvsNP/SeamBridge.lean` EXIT=0；零 sorry/admit；
公理 ⊆ `{propext, Quot.sound, Classical.choice}`（见文件末 `#print axioms`）。
**未改任何已存在 `.lean`**。

---

## 1. 形差到底是什么（先说结论）

`CrossSeam.seamIn`（E 侧整趟出口，搬进 `ΓH`，状态 `0`、读头 `hz`）：

```
右带 = hw^{W-mb-2} ++ hz^{mb+3} ++ ( hw^{W-mb-2} ++ hx :: enc… 尾巴 )
```

D 侧入口 `roundIn a n L'`（`a = W-mb-2`）：

```
左带 L'  读头 hw  右带 = hw^{a} ++ hx :: hw^{n} ++ [hz]      ← 到此为止
```

三处差（`SeamBridge.seamIn_right` / `emb_eExitRight` 逐字钉死）：

1. **读头**：`hz` ↦ `hw`（1 格改写）；
2. **块**：`hz^{mb+3}` → `hx :: hw^{mb+1} ++ [hz]`（**同长** `mb+3`，定宽原地改写，
   `n = mb+1`；`SeamShift.seamSh` 已证这台机，`n + 2·mb + 9` 步，前提是块右要紧跟一个
   非空白哨兵 —— E 侧 `eExitRight` 里紧跟的 `hw^{W-mb-2}` 恰好就是它，**要求 `a ≥ 1`**）；
3. **尾巴（真差，不是嵌不嵌的问题）**：E 侧块后面还接着**整段数据**
   （`hw^{a} ++ hx :: encCell…`），D 侧 `roundIn` 的右带**恰好在 `[hz]` 收尾**。

> 第 3 条为什么不能靠 TM 补：本仓库的带子就是 `List`（`TM.move` 只有「格子进左带」或
> 「长出空白」两种），**没有压缩/删除**。单带机不能把格子从带上抹掉，所以
> 「`seamIn` 精确搬到 `roundIn a n L'`」不是一台（乃至一族）TM 能做的事。
> 与 `NOTES_E17_SEAMSH.md` §3、`CrossSeam` §4 的判词一致 —— `hsh` 不可能被证出来，
> 硬拼只会造假。

**正确补法**：D 侧已经有尾巴容忍入口 `EvalTail.roundInT a n L' T`
（右带 `hw^a ++ hx :: hw^n ++ [hz] ++ T`），所以缺口不是「删」，而是**抹白**：
把块右边整段数据变成 `hz^k`，然后走 `BlankContract.polyEvalFull_run`（`hIter` 已消，任意 `k`）。

---

## 2. 抹白相（本文件的核心新机器）

* `bkR`：读 `a` 写 `hz`、右移；`chR` / `chL`：原样右扫 / 左走（都取 `ℕ` 状态族，
  状态 `0` 是工作态，`accept = reject = 7` 永不进 → 可以和 `seamSh` 的出口状态 `0` 直接串）。
* **关键洞察**：`ΓH` 的空白就是 `hz`，所以「抹过头」写进去的也是 `hz`，**无害**。
  只要外部给的 `b ≥ 尾巴长度`，抹完必成 `hz^b`，多抹的部分只是让尾巴更长（`polyEvalFull_run`
  对任意 `k` 成立）。机器不需要「猜」长度 —— `b` 是外部计数器（和 `ferryTM a` 同口径的族参数）。
* 步数：右扫 `mb+4` ▸ 抹白 `b` ▸ 左走 `b` ▸ 左走 `mb+4` = **`2b + 2·mb + 8`**。

逐字律（全部无前提且有 `decide` 小例）：

| 定理 | 内容 |
|---|---|
| `chR_run` | `p ++ (b :: rest)` 右扫 `p.length+1` 步落 `b` |
| `bkR_run` | `rest.length < b`（且 `b > 0`）→ 抹白 `b` 格后 `hz^b ++ L`、右带 `[]` |
| `chL_run_hz` | 读头 `hz`、左带 `hz^b ++ L` → 左走 `b` 步，右带 `hz^b ++ rest` |
| `chL_run_gen` | 左带 `q ++ (a :: L)` → 左走 `q.length+1` 步回 `a` |
| `blankPhase_run` | 整段拼好：`⟨0,L,hw, p ++ (t₀::T)⟩` → `roundInT 1 (mb+1) L (hz^{b+1})` |

---

## 3. 三棒接缝（`hsh` 消掉）

```
seamIn ──① seamSh──▶ blankIn ──② 抹白──▶ roundInT 1 (mb+1) L' (hz^{b+1}) ──③ runFK,streamEnd──▶ accept
```

| 定理 | 内容 |
|---|---|
| `sh_run` | **`seamSh` 从 `seamIn` 出发**，`(W-mb-3) + 2·mb + 9` 步，出口逐字（块已改写、读头 `hw`、左侧归位） |
| `blankIn_eq` | `blankIn` = 抹白相入口形（`L' = hw^{a-1} ++ hz :: L0`，尾巴 `hw :: 尾巴`） |
| `seamBridge_run` | ①② 合起来 = `roundInT 1 (mb+1) L' (hz^{b+1})` |
| **`bridgeThenEval_run'`** | **无条件**：`.state = 9 ∧ streamEnd.halted`（接上 `polyEvalFull_accept`） |

`bridgeThenEval_run'` 的假设只有两条（**不是** `hsh`）：

* `ha : 1 ≤ W - mb - 2`（E 侧块右确实有 `hw` 哨兵；等价 `mb + 3 ≤ W`）；
* `hb : (尾巴长度) < b`（外部计数器够大；机器不猜长度）。

总步数 = `(W-mb-3 + 2·mb + 9) + (2b + 2·mb + 8) + (accFK (mb+1) cs 1 + (mb+1) + 3)`。

---

## 4. 坑（下一轮直接用）

1. `SeamShift.seamSh` 的 `accept = reject = 12`，出口状态 `0` —— 所以续接的机器
   **不能**把 `0` 当停机态（本文件三台机都用 `7`）。
2. 抹白机的「写 hz + 右移」必须**先写后移**，所以 `rest.length < b` 要留 1 格余量；
   否则最后一格没抹到（`b = |T|` 会漏掉尾格，`b ≥ |T|+1` 才行 —— 写成 `T.length < b`）。
3. `chL` 左走会把**原读头内容**推进右带（不是 `hz`），所以「走回来」的律必须
   **只用头 = `hz` 的版本**（`chL_run_hz`）；头不是 `hz` 时要写成 `replicate (b-1) hz ++ (h :: rest)`。
4. `List.replicate (k+1) g ++ L ≠ List.replicate k g ++ (g :: L)` 定义上不等 ——
   要用 `PvsNP.FerryCoef.rep_append_cons`。
5. 方程编译器里 `∀ b, 0 < b → ∀ L a rest, rest.length < b → ...` 的 **pattern 要写全 6 个**，
   少一个 hypothesis 会变成 target 里的箭头（`show` 会失配）。
6. `embList` 是 `List.map embSym`：`simp only [embList, List.map_append, List.map_replicate, embSym_w, embSym_z]`
   比手数 `embList_append`/`embList_replicate` 的个数可靠。

## 5. 剩什么

* **D/E 合流本条闭环了**（`seamIn` → accept，无条件 + 步数显式）。
* 真要「零参数」还需要：抹白宽度 `b` 由 E 侧结构给出（`b := 尾巴长度 + 1`，纯簿记），
  以及 `ha` 的来源（E 侧若 `W = mb + 2` 恰好无哨兵，得换 `seamSh` 的哨兵约定 ——
  这是 E 侧参数约束，不是 D 侧缺口）。
* `NOTES_E*` 那条「任意尾巴的 `hIter`」仍不必证：本路线用抹白绕开了它。
