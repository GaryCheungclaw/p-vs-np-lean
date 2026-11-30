# L173 · `InlineSimSpecB_weak` 段 2 · 布局 + 字母表/状态桥接（第一块）

交付：`PvsNP/InterpBSeg2.lean`（402 行，`EXIT=0`，零 sorry；
`#print axioms` 只有 `propext / Classical.choice / Quot.sound`）。
**不改任何已存在的 `.lean`。**

---

## §0 上游接口（L170 已锁，本轮复核）

```lean
obtain ⟨e, he⟩ := peak_space_poly_slack sA d C   -- (n^d+d) + askCells + C ≤ n^e + e
hSim : InlineSimSpecB_weak                        -- ∃ s, ∀ x, 等价（s.d 完全不约束）
exact spaceInterpB_of_memPSPACE_weak hA hSim
```
⇒ 段 2/3/4 只需要造「空间 `≤ n^e+e` 的模拟机」，**不需要把 `s.d` 凑成恰好 `e`**，
也不需要「空间垫高」引理。段 6 退化成一行动词对齐（见 §4 行数表）。

---

## §1 判定：`Fin k → Fin K` 是**嵌入**，而 `Fin K` 本身是**分格**

结论（逐条，已机检）：

| 问题 | 答案 |
|---|---|
| `Fin k → Fin K` 是同构吗 | **不是**。外层状态集只是 `Fin K` 的一个子块 |
| 是嵌入还是分格 | **两者都是**：`Fin K` 被**打标签分成互不相交的三区**（分格）；`Fin k ↪ Fin K` 是射入**第 0 区某一相位列**的单射（嵌入） |
| 第 0 区内部结构 | 网格 `相位 × 外层状态`：下标 `q + k*p`（`q` 在低位 ⇒ `/k` 还原相位、`%k` 还原状态） |
| 字母表 | 同样是打标签不交并：`Γ = m + 2 + B`（原生 / 两位打包 / 交界+控制标记），三像两两不交 |

**为什么必须是分格而不是直和/同构**：模拟器在「跑内层 `sA`」时必须**同时**记住
① 内层机走到哪一状态（`Fin sA.k`），② 外层机停在哪个状态（要恢复），
③ 自己处在哪个搬运相位。这三样在 `TM` 里只能挤进**同一个** `Fin K`，
所以只能是 `Fin K = Fin (k*P) ⊔ Fin ki ⊔ Fin ctrl` 这种**标签不交并**；
外层状态在相位 `p` 下的像 `q + k*p` 只覆盖第一区。

**与仓库既有 gadget 的关系（重要，省工）**：
`PvsNP/MulVarBlockSim.lean:71` 的 `BState Q Γ`（`Ph` 相位网格 × `Q` × 局部缓存）
就是这套「分格」的**类型级**版本，`blockSimFin`（L167）已经是可停机的块模拟器。
`InterpBSeg2` 补的正是它们与 `InlineSimSpecB` 之间缺的那一层：`SpaceDecider.M`
必须是 `TM (Fin K) (Fin Γ')`，**不许任意类型**，所以要把 `BState` 那套分格
**摊平成 `Fin` 数值编码**并证明往返。下游段 3/4 应直接用 `blockSimFin` 的语义，
本文件的 `outerState/stateDecode` 只负责「进/出 `Fin K` 的那道门」。

---

## §2 布局设计（带的分区，段 3/4 要按此切）

外层带在模拟器纸带上的排布（左→右，`|` 是 `markEmbed` 标记格）：

```
[左端标记] 外层带区（原生格，逐格 symEmbed，长度 = 原带 left）
   |  (head 格用原生格)
   外层带区（原带 right）  [状态寄存器标记 + 相位]  |  内层工作区（位打包格，长 ≤ askCells）
   [右端标记]
```

- **外层带区**：`encCells` 逐格 `symEmbed`，**一格对一格** ⇒ `space` 逐字相等
  （§4 `space_encCfg` 已证：布局在带区**零开销**，不需要 §四-① 的零开销布局补丁）。
- **内层工作区**：`sA.M` 的 `simCells` 打包格，用 `bitEmbed`（`false ↦ m`，`true ↦ m+1`）
  写位；它的**存在性**由 `askCells` 的预算给，具体搬运留给段 3/4。
- **交界标记**：`markEmbed j`（`j : Fin B`）。`B` 至少 4：左端、右端、状态寄存器、区界。
  建议 `B = 6`（多留：内层区左/右界、接受/拒绝标桩）。
- **外层状态寄存器**：跑内层时把外层状态 `q` 写成 `B` 个标记格里的一格
  （`markEmbed ⟨q, ·⟩`，需 `k ≤ B`；否则与 `ki` 并存时用第 0 区的相位列，
  两种都行 —— 段 3 只需其中一种，本文件两样都允许，因为解码是三区的）。

尺寸建议（段 3 落实）：
`P = 11`（对齐 `Ph` 的 11 个相位）、`ki = sA.k`、`ctrl = 4`（停机后的收尾态）、
`Γ = m + 2 + 6`。

---

## §3 已证的第一块（`InterpBSeg2.lean`，全部机检）

状态侧：
1. `stateCount k P ki ctrl = k*P + ki + ctrl`
2. `outerState p q`（下标 `q + k*p`，带越界证明 `outerState_val_lt`）
3. `innerState j`、`ctrlState c`（第 1/2 区）
4. `stateDecode`（三区分派，`hk : 0 < k` 只用于第一区的 `/`、`%`）
5. **往返**：`stateDecode_outerState / stateDecode_innerState / stateDecode_ctrlState`
   —— `stateDecode hk (outerState p q) = Sum.inl (p,q)` 等三条
6. `outerState_injective`（第一区单射，由往返直接得）
7. `innerState_injective`、`ctrlState_injective`
8. **三区两两不交**：`outerState_ne_inner / outerState_ne_ctrl / innerState_ne_ctrl`

字母表侧：
9. `altCount m B = m + 2 + B`；`symEmbed / bitEmbed / markEmbed`
10. `cellDecode`（`Fin Γ → Option (Fin m ⊕ Bool ⊕ Fin B)`）
11. **往返**：`cellDecode_symEmbed / cellDecode_bitEmbed / cellDecode_markEmbed`
12. 单射 + 两两不交：`symEmbed_injective / bitEmbed_injective /
    symEmbed_ne_bitEmbed / symEmbed_ne_markEmbed / bitEmbed_ne_markEmbed`

带与配置：
13. `encCells`（保长 `encCells_length`、单射 `encCells_injective`、
    **可解回** `decCells_encCells : decCells (encCells t) = some t`；
    `decCells` 遇到非原生格就 `none` —— 这正是「这里是内层区」的探测器）
14. `encCfg`（状态入相位列 + 三部分逐格编码）
15. **`space_encCfg`：`(encCfg p c).space = c.space`（外层带零开销）**
16. `encCfg_state`（编码后状态可解回）
17. **`bridge_bundle`**：上面 7 条（单射 / 三不交 / 状态往返 / 空间不涨 / 带解回）一处汇总，
    段 2 第二块与段 3 直接吃这一条。

gate（原始输出）：
```
export PATH="$HOME/.elan/bin:$PATH"; nice -n 10 lake env lean PvsNP/InterpBSeg2.lean
EXIT=0
PvsNP.InterpBSeg2.stateDecode_outerState  → [propext, Quot.sound]
PvsNP.InterpBSeg2.bridge_bundle           → [propext, Quot.sound]
（cellDecode_bitEmbed 多一个 Classical.choice：来自 decide 的 Bool 判定，标准公理）
```

---

## §4 段 2 总行数（修正）

原估（L168）800–1500。修正后：

| 子块 | 内容 | 本轮 | 剩余估行 |
|---|---|---|---|
| 2a | 状态/字母表/带/配置编码桥（本文） | **402（已 0 剩余）** | 0 |
| 2b | 带区间搬运原语：`copyIn/copyOut`（外层 `buf` ↔ 内层区），带内左右扫 | — | 350–600 |
| 2c | 内层区「块布局」：`simCells` 打包 ↔ `Blk4`/`blockSimFin` 的接口（**前置件**，见下） | — | 250–450 |
| **段 2 合计** | | 402 | **约 1000–1450（原估 800–1500，基本一致，但已无 `s.d=e`/松量风险）** |

**⚠️ 前置件（先判后做的结论）**：2c 不是凭空能跳过的。`simCells` 是**位级**打包
（`S*(log(m+1)+1) + log(configCount)+1 + log(k+1)+1 + 4`），而 `blockSimFin` 用的是
**4 格块**（`Blk4`，单符号扩成 4 格）。两者不是同一个 packing。桥接要么
(a) 证明「4 格块可编码进 `simCells` 的位数预算」（约 250–450 行，纯算术 + 2 条注入/投射），
要么 (b) 段 3/4 完全放弃 `blockSimFin`、直接用 `simCells` 位级语义（则要把
`blockSimFin` 的 11 相位重写一遍，约 +600 行）。
**建议 (a)**：本轮已达成的字母表桥（`m+2+B`）与 `Blk4 = Option Bool`（3 符号）**形状一致**，
2c 只需证「`Blk4` 的 4 格 ↔ `simCells` 的位串」互译，不需要重写相位机。

---

## §5 剩余与风险

- 段 2b：`copyIn` 要用「带内左扫 + 内层区右扫」的双指针；`space` 增量为 0（复用外层带格），
  但**步数**要进段 1 的 `budget_absorb` 记账（`O(askCells)`）。
- 段 2c 前置件见上；**不做 2c 就直接做段 3 会卡在「内层区放不下 `sA` 配置」**。
- `k = 0`：`TM (Fin 0)` 不可居留 ⇒ `InlineSimSpecB*` 空真，本文件解码带 `hk : 0 < k`，
  下游遇到 `k = 0` 直接 `Fin.elim0`/`isEmpty` 收尾，不要试图造解码。
- `ki = 0`（`sA.k = 0`）：`sA.M : TM (Fin 0)` 不可居留 ⇒ 该分支也空真。
