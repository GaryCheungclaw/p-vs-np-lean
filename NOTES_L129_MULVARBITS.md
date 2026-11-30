# L129 · `mulVar` 的 `Option Bool` 分格编码（第一段：编码 + 单块读/写）

- 文件：`PvsNP/MulVarBits.lean`（**新文件，未改任何已存在 `.lean`**），373 行
- gate：`lake env lean PvsNP/MulVarBits.lean` → **EXIT=0**（只有一条 `if_neg` 弃用 *warning*，
  与 `MulU.lean` 同款写法）
- 公理审计（`#print axioms`）：
  - `enc10_injective` → `[propext]`
  - `encList_injective` → `[propext]`
  - `readBlk_run_enc10` → `[propext, Classical.choice, Quot.sound]`（`decide` 生成的 `∃` 见证）
  - `writeBlk_run_enc10` → `[propext]`
  - **无 `sorryAx`**；零 sorry / 零 admit

## 1. 这一段交了什么（全部机检）

| # | 内容 | 名字 |
|---|---|---|
| 1 | 定长 4 格编码 `ΓH → (Option Bool)^4`（`e4` 表，10 项；`none` 不出现于块内） | `enc10`, `e4`, `bit` |
| 2 | 解码 + 回读 + 单射 | `val4`, `dec10`, `dec10_enc10`, `enc10_injective` |
| 3 | 整带编码、字数账 `4·|w|`、整带单射 | `encList`, `encList_length`, `encList_injective` |
| 4 | **单块读回机**：6 步把 4 格读进状态，带子不动、读头回块首 | `readBlk`, `readBlk_run`, `readBlk_run_enc10` |
| 5 | **单块写入机**：6 步把 `enc10 g` 摊回带上，带子其余不动、读头回块首 | `writeBlk`, `writeBlk_run`, `writeBlk_run_enc10` |

关键事实（后面拼 `mulVarBits` 直接要用）：

- `readBlk_run : readBlk.run 6 (块首, 4 格 a b c d) = (相位 6, 2*v3 a b c + bit d)`，
  且 `val4 (enc10 g) = g.val`、`2 * v3 a b c + bit d = val4 [a,b,c,d]`（`val4_cons`）。
- `writeBlk_run_enc10 : writeBlk.run 6 (块首, 状态 g, 任意 4 格) = (相位 6, 状态 g, enc10 g ++ R)`。
- 两个引理的结论都是 `cfB/cfBw` 同 L、R 的形态 ⇒ **可串联**（读 g → 按 `mulU.δ` 算 → 写 g'），
  这就是「一个 `mulU` 步 = 读块(6) + 写块(6) + 跨块移动」的全部零件。

## 2. 没撞墙（结构性障碍一条也没有），但有一段真活：**块边界只能靠相位计数**

`enc10` 是定长 4，且块内全是 `some _` —— 意味着**相邻块之间没有任何分隔符号**（不能插 `none`，
否则带子变成「按 `none` 切块」，而 `none` 同时是空白，无法区分「块内空白」与「块外空白」）。
后果（这是本段最值钱的判断，别绕）：

1. **块边界在带上不可见** ⇒ 模拟器的状态必须自己数格：`col : Fin 4` 跟着 `Dir` 走，
   且只能在「已知自己在 col 0 / col 3」时跨块。TM 每步只移动 ±1 格，所以状态里的 `col`
   永不失效 —— **不需要扫带找边界**（这是选定长 4 而不是变长前缀码的全部理由）。
2. 跨块 = 4 次 `Dir`（col 3 → 下一块 col 0 走 4 步 right；反向 4 步 left），
   这 4 步里可以顺带做「写新符号的 4 格」⇒ 不必额外往返。
3. 因此 `Q' = (mulU 的状态) × 相位(Fin 8) × col(Fin 4) × 需要的暂存(ΓH)`：
   有限。`mulU` 的 `ℕ` 状态只当标号（L125 已判），换成 `Fin 13` 白送。

**结论：没有硬障碍**，只是「一个 `mulU` 步 → 15~18 个二值步」的重写账；`O(1)` 倍放慢（常数 ~18）。

## 3. 还剩多少行（诚实估算）

| 段 | 内容 | 估行数 |
|---|---|---|
| S2 | 通用块模拟引理 `blockSim`：任意 `M : TM Q Γ` + 单射 `enc : Γ → (Option Bool)^{k}`（`k` 固定）⇒ `TM (Q × Fin 8 × Fin k × Γ) (Option Bool)`，`step` 语义 = 读块 → `M.δ` → 写块 → 跨块；主定理 `blockSim_run : M.run t c = 投影 (sim.run (K·t) (编码 c))` | **300–500** |
| S3 | 用 `enc10` 实例化到 `mulU`（`k=4`，`Q = Fin 13`），把 `mulU_run` 的 `hw^a hx hw^b ↦ hw^{a·b}` 抬到编码带 | 100–200 |
| S4 | 单轮 `mulVar` = 编码版 `mulU` + `addTM` 的编码版（`addTM` 是仿射块，可直接用现有 `AddU` 系，或多格化） | 150–250 |
| S5 | Horner 串联（`mark/clean` 的编码版）+ `Station` 契约（`oneEntry` 入口 → 编码带入口的 `In` 桥） | 200–300 |

合计 **≈ 750–1250 行**，2 个完整会话内（S2 是大头，且是一次性投资：`k` 通用后所有一元块机器都能复用）。

## 4. 一条必须写进下游契约的细节（否则 S3 会白做）

`TM.inp : Bool → Γ` 只能映射**单个**符号。`mulVarBits` 的输入带必须已经是 `encList w`
（每 4 格一个符号块），所以：

- `mulVarBits.inp := fun b => some b` 只负责把 `Bool` 词铺成 `some` 格；
- 正确性定理**不能**用 `TM.init` 表述，必须表述在 `Cfg` 层并带前提「带子 = `encList w`」
  （与 `mulU_run` 用 `cfH` 表述同一惯例）；
- 上游若坚持 `In = oneEntry n`（L125 §4 C 条），还要在 `oneEntry` 与 `encList` 之间加一层
  「一元计数器 → 编码带」的翻译（`1^n ↦ encList (hw^n …)`），这是 S5 里的 `In` 桥。

## 5. 复现

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/MulVarBits.lean          # EXIT=0
lake env lean -o .lake/build/lib/lean/PvsNP/MulVarBits.olean PvsNP/MulVarBits.lean  # olean 已建
```
