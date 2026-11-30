# L178 · `InlineSimSpecB_weak` 段 2b：带内搬运（原语 + 三条义务）

交付：`PvsNP/InterpBSeg2b.lean`。**不改任何已存在的 `.lean`。**
上游：`InterpBSeg2`（`encCells`/`decCells`/`encCfg`/`space_encCfg`）、
`InterpBSlack`（`peak_space_poly_slack`）、`InterpBStep1`（`budget_absorb`）、
`SpaceSim`（`Cfg.space`、`TM.move`）。

---

## §0 接口（照 L173 的段 2 拆分）

| 子块 | 内容 | 本轮 |
|---|---|---|
| 2a | 状态/字母表/带/配置编码桥 | ✅ L173（`InterpBSeg2.lean`） |
| **2b** | **带区间搬运原语：块级交换 + 单格推进 + 交换图 + 空间/步数账** | **本文件** |
| 2c | `simCells` 位打包 ↔ `Blk4` 块（下游件） | 不在本卡 |
| 2d | 完整搬运机的 `δ`（双指针 + 区界标记 + 相位） | 不在本卡 |

---

## §1 块级搬运（`List α`，零机器假设）

* `transport w s = s ++ w`：把相邻两段 `w ++ s` 交换成 `s ++ w`
  （被模拟机一步里要挪走的那段 `w`，越过目标段 `s`）。
* `rot1 x s = s ++ [x]`：**单格搬运**（一格推到段尾），`transport` 的最小单位。
* `pushThrough`：逐格推的实现；**`pushThrough_eq : pushThrough w s = transport w s`**
  ⇒ 整段搬运可以拆成 `|w|` 次单格推进（这是步数账的语义依据，不是空话）。
* `transport_length : (transport w s).length = (w ++ s).length`（**块数不变**）。
* `rot1_length : (rot1 x s).length = (x :: s).length`。
* `transportSteps L = L`；**`transportSteps_le : |w| ≤ 2·(|transport w s| + 1)`**
  ⇒ 步数多项式（线性）界，形状对齐段 1 的 `budget_absorb`。

## §2 交换图：`decode` 与搬运交换（吃 2a 的编码）

* `encCells_append`：`encCells` 与 `++` 交换（`List.map`）。
* **`transport_enc`**：编码后搬运 = 搬运后编码。
* **`decode_commutes_transport`**：
  `decCells (transport (encCells u) (encCells v)) = some (transport u v)`
  —— 搬运**不解错**（行为保持）。这是「`decode` 交换图」的列表版。
* `decode_commutes_rot1`：单格版本，`some (t ++ [a])`。
* `transport_enc_blocks`：块数不变，编码后形态。

## §3 机检的带内扫（zipper 语义 + 空间账）

见下（本轮第二批）。

## §4 汇总

见下。
