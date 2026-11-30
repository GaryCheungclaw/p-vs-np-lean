# L265 · 收尾新机 `driverE`：`done` 右看 4 格（正确停机语义）

**新文件**：`PvsNP/MvFrontCompactEnd.lean`（不改任何已存在 `.lean`）。
**gate**：`lake env lean PvsNP/MvFrontCompactEnd.lean` → `EXIT=0`，零 `sorry` / `admit`。
**commit**：`f5b274e`（1+2+3）+ 本节补 `drvE_cycle`（同一 commit 号见 `git log`）。

公理账（`#print axioms`，全部机检）：
- `drvE_not_halted` / `drvE_run_two`：**无公理**
- 其余全部：`[propext]`；`drvE_round` / `drvE_cycle`：`[propext, Quot.sound]`；
  `drvE_cycle_cost`：`[propext, Classical.choice, Quot.sound]`

---

## 1. 交付（全部机检）

| 名字 | 内容 |
|---|---|
| `CPhE` / `CStE` / `sentinelE` / `driverE` | 新状态类型（原 6 相 + `chk` / `chkdec` / `back3`），δ 用 `if` 链分派；`pre..scan` 与 `compactDriver` **逐字相同** |
| `drvE_not_halted` | 非哨兵不停机 |
| `drvE_pre / up0 / up_right / up_stop / back / scan_right / scan_stop` | **旧相搬迁版**（`sed` 改名 + `rw [hδ]; rfl`，未重证思路） |
| `drvE_up` / `drvE_scan` / `drvE_pre_up0` / **`drvE_round`** | 旧相 run 闭式，**逐字搬迁**（`drvE_round` 80 行也原样过） |
| `drvE_done_chk` / `drvE_done_halt` | `done` 两种出口 |
| `drvE_chk_halt` / `drvE_chk_next` | `chk`：读本格，空白 ⇒ 哨兵；否则右移、`d0 ← some true` |
| `drvE_chkdec_halt` / `drvE_chkdec_right1` / `drvE_chkdec_right2` / `drvE_chkdec_back3` | `chkdec`：读一格、右移、计数器 `some true → some false → none` |
| `drvE_back3_left1` / `drvE_back3_left2` / `drvE_back3_go` | `back3`：左移 3 格回行首 ⇒ `pre`（**零写**） |
| **`drvE_chk_go`** | 四格全非空白 ⇒ **8 步回 `pre`**，读头回行首、带不动、延迟线清空 |
| **`drvE_end_halt`** | 四格（本格 + 右 3 格）**任一空白 ⇒ 5 步内 `halted`**（= 正确停机，不再起非法压实轮） |
| **`drvE_end_not_halted`** | 四格全非空白 ⇒ 8 步后**不停机** |
| **`drvE_cycle`** | **可迭代整轮**：`T = T'' ++ [z,y,x]` ⇒ `2|T|+19` 步回 `pre`，行左移 3 格、尾补 `none⁴` |
| `drvE_cycle_cost` | `2n+19 ≤ 2(n+10)²` |

## 2. 相位账（收尾 8 步，`driverE` 的核心）

`done`(读 `g0`) ─非空白→ `chk`(再读 `g0`) ─→ `chkdec@idx1`(读 `g1`) ─→ `chkdec@idx2`(读 `g2`)
─→ `chkdec@idx3`(读 `g3`) ─→ `back3@idx2` ─→ `back3@idx1` ─→ `back3@idx0` ─→ `pre`。
三步右移、三步左移、**零写**（检查是完全无损的）⇒ 出口带与入口带**逐格相同**。
计数器只用延迟线 `d0`（三个值即三个状态），不占额外字母表。

停机步数：`g0` 空白 1 步、`g1` 3 步、`g2` 4 步、`g3` 5 步 ⇒ **`run 5` 一网打尽**（`drvE_end_halt`）。
（`chk` 重复读 `g0` 是刻意的：让 5 步均匀覆盖 4 个位置、省掉一个相位。）

## 3. 与 L259 的接口（下一张卡直接用）

`drvE_round`（`2|T|+11` 步到 `done`）+ `drvE_chk_go`（8 步）= **`drvE_cycle`：`2|T|+19` 步闭环**，
出口形状 `⟨pre, [], d, T.reverse ++ none⁴ ++ P⟩` 与 L259 `driver_run` 的每轮入口**同一形状**
（L259 的入口是 `T.reverse ++ none :: P`，出口是 `none⁴` ⇒ 下一轮 `P' = none³ ++ P`，即「空白每轮 +3」，本卡不变）。

⇒ **`driver_run` 的 `m` 轮归纳可以整段搬**：把每轮成本 `2|T|+12` 换成 `2|T|+19`，
总账 `2·Σ|T_k| + 19m`（`|T_k| = 3(m−k)`，`Σ = 3m(m+1)/2`）⇒ `3m²+3m+19m = 3m²+22m`，
仍是 `≤ C·L²` 同型 `nlinarith` 收尾。**这一步没做**（本卡到 `drvE_cycle` 为止）。

## 4. 没做的 / 给下一位

1. **`driver_runE`**（`m` 轮归纳）：直接用 `drvE_cycle`，成本 `3m²+22m`；注意**每一轮都要求
   `|T_k| ≥ 3`**（4 格检查），而 `|T_k| = 3(m−k)` ⇒ 最后一轮恰为 3，**边界刚好**（`|r| = 3m+1` 才行）。
   `|r| = 3m+2 / 3m+3 / 3m+4` 的剩余行，`drvE_end_halt` 保证**正确停机**但行内有 1–3 格残留
   （未压成空白）——若下游要求「全空白」，需要再补「残留擦除」的语义讨论（**当前语义只保证停机正确**）。
2. **逐相位 `Station.safe`**（L259 §3.2）：本机的相位寿命已明确（`done` 1 步、`chk` 1 步、
   `chkdec` ≤ 3 步、`back3` ≤ 3 步），沿轨迹归纳比 L253 好写。
3. **接 `decIn`（`encBlk` 4 格布局）**：L247 §3 缺口 3，仍未碰。

## 5. 工程教训（省时间用）

- 🔴 **不要用「8 层 `driverE.step` 嵌套 `show` + 多引理 `rw`」**：2M heartbeats 直接超时
  （`whnf` 超时）。可行写法：`rw [show k = 1 + (k−1), TM.run_add, r1, 引理]` 逐层剥
  （`run 1` 唯一出现 ⇒ 无歧义），最后两步用 `drvE_run_two`（`run 2 c = step (step c)`，`rfl`）收尾。
- `run 2 = 1 + 1` 的 `run_add` 会产生 `run 1 (run 1 c)`，`r1` 会改写**外层** ⇒ 歧义；用上面的 `drvE_run_two` 绕开。
- 带 `hg : g ≠ none` 前提的单步引理，`rw` 时**必须给全参数**（否则 `rw` 把前提变成新目标）。
