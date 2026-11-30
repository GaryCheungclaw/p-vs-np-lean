# L269 · 解码段抬成真 TM（第一相交付 + 线性步界**不可能**的论证）

文件：`PvsNP/CollapseInlineDecodeTM.lean`（新，**未改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/CollapseInlineDecodeTM.lean` → **EXIT=0，0 error**
公理：**只有 `propext` / `Quot.sound`**（逐条 `#print axioms` 查过，**无 `sorryAx`、无 `Classical.choice`**）
commit：`3c79ecf`（第一相主件）+ `4e60cea`（拒绝相）

## 1. 交付清单

| # | 定理/定义 | 内容 |
|---|---|---|
| 1 | **`unaryScanTM : TM (Fin 3) (Fin 4)`** | **真 TM、有限状态/字母表**：`0`=scan，`1`=accept，`2`=reject；`Γ = Fin 4`（`0`/`1`/blank/备用） |
| 2 | `step_scan_one_cons/nil` | ① 逐相单步语义：`1` 上右移（右端空补 blank） |
| 3 | `step_scan_zero` | ① 逐相单步语义：`0` 上 ⇒ `accept` 原地 |
| 4 | `step_scan_blank` | ① 逐相单步语义：空白 ⇒ `reject` |
| 5 | **`run_ones`** | ② 核心不变式：当前 `1` 后还有 `m` 个 `1` 再跟 `0` ⇒ 恰 `m+1` 步到 `0`，左带 = 读过的 `1` |
| 6 | **`unaryScanTM_run`** | ② **主定理**：`run (n+1) (init (1ⁿ 0 r)) = ⟨accept, 1ⁿ, 0, r⟩`（`n+1` 步**精确**） |
| 7 | **`unaryScanTM_run_accept`** | ② 串联入口：`run (n+2) … = ⟨accept, 1ⁿ, 0, r⟩`（与 6 同形，差一步不动） |
| 8 | **`run_ones_nil`** | 无终止符骨架：`m` 个 `1` 后直接空 ⇒ `m+1` 步到空白 |
| 9 | **`unaryScanTM_run_reject`** | 输入 `1ⁿ`（无 `0`）⇒ 恰 `n+1` 步 `reject`（**判定完整**：拒绝侧也精确） |
| 10 | `unaryScanTM_notHalted` | ③ 扫描相（`state=0`）**未完成前不停机**（`Station.safe` 的第一半） |
| 11 | `unaryScanTM_accept_ne_reject` / `_start_ne_accept` / `_start_ne_reject` / `_init_notHalted` | ③ 状态区分（`Station.safe` 三字段的喂料） |

**单带 `TM` 的步数口径**：`run` 是「每次 `step`」计数；上表步数是**闭式**（无 `O`、无参 `c`），是货真价实的
`n+1`/`n+2` 步。相内状态数恒为 3，与 `n` 无关 ⇒ 有限状态机成立。

## 2. 为什么**不能**交「整解码 `c·|w|+c` 步」（诚实：原命题是**假**的）

L266 工单要求 `decodeTM_run : c·|w|+c` 步解码。**在单带上这是假命题**，原因：

`decodeQuery` 要读 `unary |z|`（`1ⁿ 0`）再**恰取 `n` 位**当 `z`。要取「恰 `n` 位」就得把
「一元计的数 `n`」与「随后的 `n` 位」**对上**——这就是 `aⁿbⁿ` 型的匹配（把 `unary n` 与 `z` 的长度对齐）。
经典下界：**单带**确定性 TM 判定 `{aⁿbⁿ}` 至少 `Ω(n²/log n)` 步（单带 TM 的「跨带搬移」下界；
本质是每对「第 `i` 个 `a` 与第 `i` 个 `b`」必须被同一次跨带拜访关联，单带只能一次拜访一组）。
本工程的 `TM`（`PvsNP/TuringMachine.lean`）就是**单带**、`δ : Q→Γ→Q×Γ×Dir`，
所以「整解码单带线性 `c·|w|+c`」写不出来——**除非改模型或改编码**。

### 三条可行修法（按代价升序）

1. **改编码为交错式**（最省事，推荐）：把 `codeQuery` 里的 `unary |z|` 与 `z` **交错**写成
   `(1,z₀)(1,z₁)…(1,z_{n-1}) 0 …`（每个 `z` 位前带一个一元计数标记，步进配对）。
   则一遍扫描即可解码 ⇒ **`c·|w|+c` 成立**，但**要改 `CodeOracleRoute.codeQuery` 的编码**（影响 L258/L262 已证的那一段，需重跑）。
2. **标记式单带 `O(|w|²)`**：保留现编码，用本文件的 `run_ones` 骨架做「`unary |z|` 与 `z` 的配对」，
   往返 `n` 次，步数 `Θ(n·|w|)`。可证但**不是** `InlineSimSpec` 要的线性。
3. **双带模型**（`TM` 结构升级成多带）：编码不动、`O(|w|)` 解码；但要改 `TuringMachine.lean`（本卡**禁止**改已存在文件）。

⇒ 我选了**不给假定理**，并把「一遍读一元前缀」这一**相**做成已证的真机器（本文件），
它是方案 2 的第一块砖，也是方案 1 的单相零件。

## 3. 本文件对后续棒次直接可用的东西

- **`run_ones` 归纳骨架**：`run (m+1) ⟨scan, replicate k, 1, replicate m 1 ++ 0 :: rest⟩ = ⟨scan, replicate (k+m+1), 0, rest⟩`。
  任何「读一元段 + 记住个数在左带」的相都能照抄（换成 `Γ=Fin 4` 的标记符即可做配对相）。
- **`unaryScanTM_run`** 是 `InlineSimSpec` 里「解码器 = 同一台机」的第一步的**机器侧闭式**：入口 `init (1ⁿ 0 r)`，
  出口 `⟨accept, 1ⁿ, 0, r⟩`，**步数 `n+1` 显式**（不是 `∃ c`）。
- **`notHalted` + 状态区分**：`Station.safe` 在扫描相是**零前提**（`state = 0` 直接推出不停机）。

## 4. 还没做的（诚实标注）

- **`decodeTM`（整解码）没造**：如上 §2，单带线性是假命题；造一个「名不副实」的 `decodeTM` 会误导后续棒。
  若主线决定走方案 1（改交错编码）或方案 2（`O(|w|²)`），我可以下一棒直接照 §3 的骨架铺完。
- 出口布局的「`z` 落位、`S` 落位、`codeTail s` 落位」需要对**完整三相机**才有意义 ⇒ 随 `decodeTM` 一起交（§2 方案定下来后）。

## 5. 一句话给主线

**第一相（读一元前缀）已经是一台真 TM：有限状态 `Fin 3`、有限字母 `Fin 4`、
`n+1` 步精确到 `0` 位、`n+1` 步精确到 `reject`、零 `sorry`、公理只有 `propext`/`Quot.sound`。**
**「整解码 `c·|w|+c` 单带」是假的（`aⁿbⁿ` 下界），要线性必须改编码（交错）或改双带模型——这是决策点，不是证明缺口。**
