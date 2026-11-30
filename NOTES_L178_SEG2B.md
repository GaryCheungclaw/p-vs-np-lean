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

`Sweep` 段。把 §1 的「推一格」落到真纸带上：**head 右移一格，旧 head 格并入左侧段**。

* `sweepRight blank c`：右邻格成为新 head；右邻为空时写 `blank`（**唯一**会涨空间的分支）。
* **`sweepRight_eq_move`**：`sweepRight M.blank c = M.move c.state c.left c.head c.right Dir.right`
  —— 一条 `rfl`，它就是库里 `TM.move` 的右移（**零公理**）。
* `sweepRight_space_interior`：右邻非空时 `space` **逐字相等**。
* `sweepRight_space_step`：每步 `space ≤ space + 1`。
* `sweepRight_left_length(_of_ne)`：每扫一格左侧段 `+1`（**内容真的搬了**）。
* `sweepRunR`（`n` 步右扫）+ 三条：
  - `sweepRunR_space_le : space ≤ space c + n`；
  - **`sweepRunR_space_eq`：带内（每步右邻非空）时 `space` 逐字不变** ⇒ 搬运期间
    **编码块数不变**（空间账的核心）；
  - `sweepRunR_left_length : left.length = left.length + n`（块数守恒的另一面）。

## §3b 一台**具体**的右扫机（回应「这台机器」）

* `sweepTM blank inp : TM (Fin 3) Γ`：状态 `Fin 3`（`0` 走子、`1/2` 不可达标桩），
  `δ = fun _ g => (0, g, .right)`。**不改字母表、不新建状态类型**。
* `sweepTM_step`（`c.state = 0` 时）`: step c = sweepRight blank c`（公理只 `propext`）。
* **`sweepTM_run : run n c = sweepRunR blank n c`** ⇒ §3 的扫不是抽象模型，
  一台真 `TM` 已经能执行它。
* ⚠️ 这台只是「单方向推进」；真正的搬运机要**双指针 + 区界标记 + 相位**（右扫到界再左扫回、
  把内层内容从 `buf` 搬进内层区），那是 2d。

## §4 汇总：两条义务一处分发

* **`seg2b_space_budget`**：`∃ e, ∀ n, (n^d+d) + askCells sA (n^d+d) + C ≤ n^e + e`
  —— 直接调 `peak_space_poly_slack`（义务 ①：空间吸收）。`C` = 布局的交界/控制常数（`B=6`）。
* **`seg2b_block_obligations`**：解码交换 + 块数不变 + 步数界（义务 ② 的列表层）。
* **`seg2b_sweep_obligations`**：扫的 +n 界 / 带内不变 / 内容 +n（义务 ② 的纸带层）。
* **`seg2b_summary`**：上面全打包，段 2d 造 `δ` 时直接吃，**不必重证空间与解码**。

---

## gate（原始）

```
export PATH="$HOME/.elan/bin:$PATH"; nice -n 10 lake env lean PvsNP/InterpBSeg2b.lean
EXIT=0
```

`#print axioms`（全部）：`transport_length [propext]` · `pushThrough_eq [propext]` ·
`transportSteps_le [propext,Quot.sound]` · `encCells_append` / `transport_enc` /
`decode_commutes_transport` / `decode_commutes_rot1` / `transport_enc_blocks`
`[propext,Quot.sound]` · **`sweepRight_eq_move` 零公理** · `sweepRight_space_interior` /
`_space_step` / `sweepRunR_space_le` / `_space_eq` / `_left_length` `[propext,Quot.sound]` ·
`sweepTM_step` / `sweepTM_run` `[propext]` · `seg2b_space_budget` /
`seg2b_summary` `[propext,Classical.choice,Quot.sound]` · `seg2b_block_obligations` /
`seg2b_sweep_obligations` `[propext,Quot.sound]`。

**零 `sorry` / 零 `admit`**；公理只有 `propext / Classical.choice / Quot.sound`（标准）。
唯一 warning：`TM.step` 展开里 `if_neg` 已弃用（建议 `ite_eq_right`），**不影响正确性**。

---

## 诚实边界 / 下一步（2d）

已交：块级搬运 + 单格推进 + **一条 `rfl` 接 `TM.move`** + 一台具体右扫机 + 空间/步数账 + 交换图。

**未交（2d，不在本卡）**：
1. **双指针搬运机**：右扫到区界标记 → 左扫回，把 `buf` 逐格写进内层区（相位要挂在 §2a 的 `ctrl` 区）。
2. **`copyIn/copyOut` 的边界条件**：`buf` 长度 ≤ `askCells`（L20 已给查询长 ≤ `S`），
   搬进内层区不越界 —— 这是 2c（`simCells` 打包）的下游，得先有 2c。
3. **步数进 `budget_absorb`**：本文件给的形状是 `|w| ≤ 2·(blocks+1)`，与
   `budget_absorb` 的 `T*(C+1)` 直接乘得进去（`C := 2*(blocks+1)`），但**真正的带入**
   要等 2d 的具体搬运机（那时 `blocks` 与外层步数同时受 `S` 约束）。

**没有假定理**：本文件不宣称任何 `∃ TM` 除 `sweepTM`（已具体给出且 `δ` 可检验），
所有机器层结论都是对 `TM.move`/`sweepTM` 的**已验证语义事实**。
