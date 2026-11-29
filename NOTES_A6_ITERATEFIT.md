# NOTES_A6_ITERATEFIT —— A6 线交付（P33）：族槽位塞进 `RoundIterate` + `K` 圈真机整段

日期：2026-11-29 · 文件：`PvsNP/RoundIterateFit.lean`（260 行）· 提交前缀 `feat(P33):`
验证：只跑 `export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/RoundIterateFit.lean`
（EXIT=0，零 error / 零 sorry / 零 admit）

前置：`PvsNP/RoundRegionReset.olean` 本 checkout 里**没有**，我用
`lake env lean -o .lake/build/lib/lean/PvsNP/RoundRegionReset.olean PvsNP/RoundRegionReset.lean`
单独重建了那一个模块（5 秒，`reset_run`/`trip2_run`/`loopK_family_run` 全绿），未跑 `lake build`。

---

## 0. 一句话

`RoundIterate.roundIterate_run` 的槽位是**固定右带**（`reg : List ΓH` 一个常量共用所有圈），
真回合不可能满足；本文件把槽位换成 **D 型族槽位**（`reg : ℕ → List ΓH`，逐圈给），
然后用 `RoundRegionReset.loop2TM` / `trip2_run` 实例化，交出 **`K` 圈真机的整段主定理**：
入口形 → `K` 圈后出口形逐字，步数 `K * trip2Steps W nL = K*(4·nL+6·W+19)`，右带按族给。

## 1. 接口对账：`RoundIterate.lean` 容不容得下族？——容不下，差在两处

`RoundIterate.roundIterate_run`：

```
(R : TM Q ΓH) (s : Q) (reg : List ΓH) (n q k : ℕ) (cost : ℕ → ℕ)
(h : ∀ r, R.run (cost r) (wallEntry s (roundIterate r (n,q,k)) reg)
  = wallEntry s (roundIterate (r+1) (n,q,k)) reg)
→ R.run (costSum cost K) (wallEntry s (n,q,k) reg) = wallEntry s (roundIterate K (n,q,k)) reg
```

`reg` 是**字面常量**，在 `h` 里出现 2 次、结论里 2 次，**推不出族版**（常量不能随 `r` 变）。
而且 `RoundIterate.lean` 里**没有**族版（`loopK_family_run` 在 `RoundRegionReset.lean`，不在那儿）。

**最小改动（没改那个文件）**：把

```
(reg : List ΓH)                                   →   (reg : ℕ → List ΓH)
h : ... (wallEntry s (roundIterate r p) reg) ...  →   ... (wallEntry s (roundIterate r p) (reg r)) ...
      ... (wallEntry s (roundIterate (r+1) p) reg) → ... (wallEntry s (roundIterate (r+1) p) (reg (r+1)))
结论里 2 处 reg                                     →   reg 0 / reg K
```

即 5 处替换、`s` 若也要逐圈变再加一处。**本次不改**：族版在 `RoundIterateFit.lean` §1 独立证出，
骨架直接吃 `RoundRegionReset.loopK_family_run`（同一条 `costSum` 记账，纯 `TM.run_add`），
并把旧固定右带版作为族版的特例钉回去（`roundIterate_run_of_family`）——所以「容不下」这件事
现在是**可交接的事实**，不是缺口。

## 2. 交付清单

| # | 内容 | 定理 |
|---|---|---|
| 0 | 常成本步数 `costSum (fun _ => c) K = K*c` | `costSum_const` |
| 1 | **族槽位主定理**（`st : ℕ→Q`、`reg : ℕ→List ΓH` 都逐圈给） | `roundIterate_family_run` |
| 1′ | 族版闭式（`K ≥ 1` ⇒ 左带 `stateIn (n+q-k) k k`、右带 `reg K`） | `roundIterate_family_run_closed` |
| 1″ | 不动点版（三元组已在正规形 `p.2.1 = p.2.2`，`roundIterate r p = p`） | `roundIterate_family_run_fixed` |
| 2 | 旧固定右带版 = 族版取常函数（接口对账） | `roundIterate_run_of_family` |
| 3 | `loop2TM` 逐圈事实（吃 `trip2_run`，三元组 `(n,k,k)` 原样不动） | `loop2TM_family_step` |
| 3′ | **`K` 圈真机整段主定理**：入口 → `wallEntry scan (roundIterate K (n,k,k)) 右带` | `loop2TM_K_iterate` |
| 3″ | **闭式**：`K ≥ 1` 圈后带子逐字回入口形，步数 `K * trip2Steps` | `loop2TM_K_closed` |
| 3‴ | 步数显式 `K*(4·nL+6·W+19)` | `loop2TM_K_closed_explicit` |
| 3⁗ | 接参数区（`pRegionC ↦ pRegion`，同 `rounds_full_shape`） | `loop2TM_K_shape` |
| 4 | `decide` 小例 `W=2,K=2`：62 步真跑 | `loop2TM_demo_two` |
| 4′ | 同一条从主定理出（不靠 62 步 `decide`） | `loop2TM_demo_two_raw` |

## 3. `K` 圈真机的主定理长什么样（重点）

```
theorem loop2TM_K_iterate (W a b n k) (ha : a+2 ≤ W) (hb : b+2 ≤ W) (vsL) (rest) (K) :
  loop2TM.run (costSum (fun _ => trip2Steps W nL) K)
    (wallEntry scan (n,k,k) (cellsOf W vsL ++ cell W a ++ headcell W b ++ rest))
  = wallEntry scan (roundIterate K (n,k,k)) (cellsOf W vsL ++ … ++ rest)
```

* **逐圈右带按族给**：`reg : ℕ → List ΓH`。本机是空间中性的区域复位机，所以真机取常函数
  （`fun _ => 右带`）——这不是偷懒，是 `trip2_run` 的结论（带子逐字不动）；
  族槽位的**严格更宽**由 §1 的抽象定理保证，任何「每圈右带不同」的机器都能直接套。
* **三元组按圈记账**：`roundIterate K (n,k,k)`，其中 `(n,k,k)` 是正规形（第二=第三），
  于是 `roundIterate r (n,k,k) = (n,k,k)`（`roundIterate_canonical`）——这正是
  `RoundIterate` 那套 `(n,q,q') ↦ (n+q-q'', q'', q'')` 滚动在本机上的取值：不动。
* **步数**：`K * trip2Steps W nL`（`costSum_const` 把 `costSum` 拍成乘法），
  显式 `K*(4·nL + 6·W + 19)`（`trip2Steps_eq`）。

## 4. 为什么本机的「滚动」是不动点（如实交代）

`loop2TM` = 一回合（`swapRigTM`：`cell a ++ headcell b ↦ headcell a ++ cell b`）+ 区域复位
（`rstTM`：反向搬回）。净效果 = **带子逐字回入口形**。所以「`K` 圈」在**带形**上是幂等的，
在**步数**上是线性的（`K·一圈`）——这台机本质是一个**计步泵**（burn steps，带子不动），
正是时间受限构造要的「钟」。所以：

* 左带三元组的滚动 `realStep` 只是**账本**（`stateIn` 三段在这里不滚动，`n+q-k = n`）；
* 真带上「每圈都变」的东西（标记位、参数区）由 `reg : ℕ → List ΓH` 这个族承接 ——
  本机恰好是常函数，别的机器（比如每圈标记位 `a` 递推的）直接填非常函数，**不用改定理**。

## 5. 步数账（复用 `RoundRegionReset` 的闭式，无新几何）

| 量 | 闭式 |
|---|---|
| 一圈 | `trip2Steps W nL = rigSteps + 1 + rstSteps + 1 = 4·nL + 6·W + 19` |
| `K` 圈 | `K · trip2Steps W nL = K·(4·nL + 6·W + 19)` |
| `decide` 小例 | `W=2, nL=0 ⇒ 一圈 31 步；K=2 ⇒ 62 步`（真跑，带子 `[hz,ho,hhd,ho]` 回原样） |

## 6. 公理核对（文件末尾 `#print axioms`）

```
costSum_const                → [propext]
roundIterate_family_run      → [propext, Quot.sound]
roundIterate_family_run_closed → [propext, Classical.choice, Quot.sound]
roundIterate_family_run_fixed  → [propext, Classical.choice, Quot.sound]
roundIterate_run_of_family   → [propext, Quot.sound]
loop2TM_family_step          → [propext, Classical.choice, Quot.sound]
loop2TM_K_iterate            → [propext, Classical.choice, Quot.sound]
loop2TM_K_closed             → [propext, Classical.choice, Quot.sound]
loop2TM_K_closed_explicit    → [propext, Classical.choice, Quot.sound]
loop2TM_K_shape              → [propext, Classical.choice, Quot.sound]
loop2TM_demo_two             → [propext]
loop2TM_demo_two_raw         → [propext, Classical.choice, Quot.sound]
```

**没有** `sorryAx`；`Classical.choice` 来自 `decide`/库引理（仓库允许）。

## 7. 还剩什么

1. **`RoundIterate.roundIterate_run` 本体仍是固定右带**（本线不许改那个文件）。要合并的话，
   最小改动见 §1 的 5 处替换；合并后本文件的 `roundIterate_family_run` 可退化成一行。
2. 真机 `loop2TM` 的「每圈右带不同」版本还得有**真机**才行 —— 现在的 `swapRig+rst` 净效果是恒等，
   所以右带族在真机上只能是常函数。真正会让右带递推的是「每圈标记位 `a` 往前挪一格」那类机
   （`RoundRegionReset` NOTES §8.2 第 2 条指过），要么新造一台不回位的泵，要么接受「泵 = 带子不动」。
   **本文件把接口铺好了，缺的是那台机器，不是定理。**
3. `PvsNP/RoundRegionReset.olean` 是我本地 `-o` 重建的（不在 git 里）。别人 clone 后要先重建这一个模块，
   或等一次正式 `lake build`。
