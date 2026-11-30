# L259 · `driver_run`：`m` 轮归纳（已机检）+ 收尾缺口的诚实定位

**新文件**：`PvsNP/MvFrontCompactDriverRun.lean`（不改任何已存在 `.lean`）。
**gate**：`lake env lean PvsNP/MvFrontCompactDriverRun.lean` → `EXIT=0`，零 `sorry`。
**commit**：`8bd0e62`（driver_run/cost/not_halted）、`7741629`（drv_halted_iff）。

公理账（`#print axioms`）：
- `drv_halted_iff`：无
- `driver_run` / `driver_run_not_halted` / `driver_cost`：`[propext, Classical.choice, Quot.sound]`

---

## 1. 交付（全部机检）

| 名字 | 内容 |
|---|---|
| **`driver_run`** | **`m` 轮归纳**：行 `r` 全非空白、`|r| = 3m+1`，`3m²+9m` 步后相位回 `pre`、左带空、整行压成空白、读头停在最后保留格 |
| `driver_run_not_halted` | 出口态 ≠ 哨兵 ⇒ 不停机 |
| **`driver_cost`** | `3m²+9m ≤ (3m+2)²`（`L = 3m+1` ⇒ `≤ (L+1)²`，常数 1） |
| **`drv_halted_iff`** | `halted c ↔ c.state = sentinel`（=「哨兵外不停机」） |

`driver_run` 的精确陈述：

```
compactDriver.run (3m²+9m) ⟨pre, [], r.head!, r.tail ++ none :: P⟩
  = ⟨pre, [], (r.drop (3m)).head!, replicate (3m) none ++ none :: P⟩
```

## 2. 🔴 重要更正：空白段每轮 **+3**，不是 L253 §3 写的 +4

L253 NOTES §3 写「第 k 轮入口 `none^(4k+1)`」，**错了**。由 `drv_round` 本身可算出：
入口尾部是 `none :: P`（1 个空白），出口是 `none⁴ ++ P`，而下一轮入口要求 `… ++ none :: P'`
⇒ `P' = none³ ++ P`。所以空白段是 `1, 4, 7, … = 3k+1`（**每轮 +3**），行 `drop 3`。
（总带长守恒：3 + 3 = 6 格占用不变，与「行 −3、空白 +3」自洽。）
`driver_run` 的出口 `replicate (3m) none ++ none :: P` = `3m+1` 个空白，与 `|r| = 3m+1` 对平 —— 机检过，可当下游依据。

## 3. 没做的（诚实的硬缺口）

### 3.1 收尾修正（`next` 右看 3 格）——本卡**没做**，且发现它要求**换机**

任务原计划把 `done` 相改成 `chk`/`chkdec`/`back3`（每轮 +7）。实际上这需要**新增 3 个相位**，
而相位是 `CSt` 的字段 ⇒ 状态类型从 `CSt` 变成别的类型 ⇒

- `Cfg CSt Γ` 的所有等式不再是同一个类型，L253 的 7 条单步引理 + `drv_up`/`drv_scan`/`drv_round`
  **全部要按新类型重证**（不是 `rw` 能搬的：`MvFrontCompact.δ` 的类型是 `CPh → …`，喂不进 `CPhE`）。

代价估计（给下一位）：新状态类型 + 9 分支 `δ`（~10 行）+ 7 条单步（每条 ~8 行，`simp [driverE]` 即可）
+ `drv_up`/`drv_scan` 重证（各 ~15 行，证明脚本可逐字复制）+ `drv_round` 重证（~80 行，可逐字复制）
+ 收尾 `chk` 相 7 步闭式 + `driver_run` 换成每轮 `2|T|+18` + 收尾停机引理。约 1.5–2 小时。

**省事的路**：把新机的 `δ` 写成 `match st.ph with | CPhE.done => … | CPhE.chk => … | … | ph => 对应的 compactTM 分支`，
证明脚本可 `sed` 搬迁（`compactDriver→driverE`、`CPh→CPhE`、`CSt→CStE`），我评估这是最省力的。

### 3.2 逐相位 `Station.safe`（∀ j ≤ n 不停机）——**没做**

`drv_halted_iff` 把「哨兵外不停机」化到「状态 ≠ sentinel」。但要对**每个** `k` 断言
`(run k c).st ≠ sentinel`，必须知道第 `k` 步的相位（`done` 且读头空白才进哨兵，而一轮内
`done` 只在最末尾出现一次、且读头 = 行内格非空白）⇒ 需要沿轨迹的相位归纳。
**建议**：跟收尾机一起做 —— 收尾机里 `done` 只有 7 步寿命，相位账更好写。

### 3.3 接 `decIn`（`encBlk` 4 格布局）——L247 §3 缺口 3，本卡未碰。

## 4. 给下一位的结论

- **「一轮闭合 + m 轮迭代 + 步数 O(L²)」这部分已经全机检了**（L253 + L259）。
- 剩下的全部工作量集中在**「正确的停机语义」**：需要新状态类型的新机（§3.1）。
  一旦新机到手，`driver_run` 的形状不用改，只需把每轮成本 `2|T|+12` 换成 `2|T|+18`、
  步数总账换成 `4m²+12m` 一类（同一套 `nlinarith` 收尾）。
- 也就是说：**这条链的数学内容已经齐了，缺的是「换机」这件工程活。**
