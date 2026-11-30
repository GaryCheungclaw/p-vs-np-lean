# L198 · 入口形状对账：4′ 的 `entryTape` vs 5′ 的 `stepPhaseIn`

> 新文件 `PvsNP/InterpBEntryBridge.lean`；**未改任何已存在 `.lean`**，未动 lakefile。
> gate：`lake env lean PvsNP/InterpBEntryBridge.lean` → **EXIT=0**，零 `sorry` / 零 `admit`。
> `#print axioms`：14 条全部 ⊆ `[propext, Classical.choice, Quot.sound]`（见文件尾）。
> 前置 olean 缺失，已补编 `InterpBMachineInit.olean` / `InterpBMachineStep.olean`（EXIT=0，未 `lake build`）。

---

## 0. 一句话判定（这是本卡最重要的产出）

**不是同一形状，而且不是「差一点」——是类型不同。** 所以
`entryBridge : IsStepEntry γ ↔ ∃ c i j, γ = stepPhaseIn M e c i j` **写不出来**：
两边 `Cfg` 的 `Q`、`Γ` 两个参数都不同，等式在 Lean 里根本不合式。
**正确的结论是：4′ 与 5′ 之间必须插一族过渡步（4.5′ 转写相）**，规格见 §4。

- 4′ 出口：`Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))`
- 5′ 入口：`Cfg (BState Q Γ) (Option Bool)`

---

## 1. 逐字段对账表（**本卡的实质**，比定理更重）

| 字段 | 4′ 出口 `entryTape x N sep cnt qcnt`（L192） | 5′ 入口 `stepPhaseIn M e c i j`（L196） | 是否相同 |
|---|---|---|---|
| 状态类型 | `Fin (stateCount k P ki ctrl) = Fin (k*P+ki+ctrl)`：扁平三区**和** | `BState Q Γ`：记录 `⟨q, ph, a, d, c0, c1, c2⟩`（含 11 个相位 × 3 格暂存） | ❌ 类型不同（状态空间大小也不同：扁平 `k*P+ki+ctrl` vs `891·|Q|·|Γ|`） |
| 状态值 | `ctrlState qcnt`（控制区下标 `k*P+ki+qcnt`） | `⟨c.state, Ph.r0, M.blank, Dir.stay, none, none, none⟩` | ❌ |
| 相位 `ph` | **没有这个字段** | 必须是 `Ph.r0`（入口判据） | ❌ |
| `q` | 无独立 `q`（被模拟机状态按 `outerState p q` 摊在 `Fin` 里） | `q = c.state`（显式记录字段） | ❌ 载体不同 |
| 左带 | `N` 个一元计数标记 `cnt` ++ `sep` :: `reverse(encCells (x.map inp))`；**1 符号 / 格** | `encLeft4 e (c.left ++ blank^i)`；**4 格 / 符号**、块内倒序 | ❌ 长度、元素类型、含义都不同 |
| 头 | `blankSym M` —— **空白**，位于所有已写格右边一格 | `(e c.head).c0` —— 当前符号块**首格** | ❌ |
| 右带 | `[]`（**恒空**，`rfl`） | `c1 :: c2 :: c3 :: encList4 e (c.right ++ blank^j)`（**恒 ≥ 3 格**） | ❌ 直接冲突 |
| 补白 / 预算口径 | 预算 `N` 以**一元计数标记写在带上**（占 `N` 格，`entryTape_left_length`） | 两侧 `i`/`j` 格**空白补白**，预算**不进带**（步数 `11·k` 隐含预算） | ❌ 架构不同 |
| 空间（同内容） | `|x| + N + 2` | `4*(|c.left|+i) + 4*(|c.right|+j) + 4`（`stepPhaseIn_space`） | ❌ 差 **4 倍展开因子** |
| 字母表 | `Fin (altCount m B) = Fin (m+2+B)` | `Option Bool`（**3 个符号**） | ❌ 基数不同 ⇒ `no_alphabet_equiv` |

### 1.1 已在 Lean 里落地的证据（不是口头判断）

| 定理 | 内容 |
|---|---|
| `entryTape_right_eq_nil` | 4′ 出口 `right = []`（`rfl`） |
| `entryTape_head_eq_blank` | 4′ 出口 `head = blankSym M`（`rfl`） |
| `entryTape_left_length` | 4′ 出口左栈 `= N + 1 + |x|`（一元计数器占 `N` 格） |
| `entryTape_space_eq` | 4′ 出口空间 `= |x| + N + 2` |
| `isStepEntry_right_nil` | `IsStepEntry … γ ⇒ γ.right = []` |
| `stepPhaseIn_right_eq` / `_left_eq` / `_head_eq` / `_state_eq` | 5′ 入口四个分量的逐字形状（`rfl`） |
| `stepPhaseIn_right_len_ge_three` | 5′ 入口 `3 ≤ right.length`（与 4′ 的 `= 0` 冲突） |
| `encList4_length` / `encLeft4_length` | 块编码 **4 格 / 符号** |
| `stepPhaseIn_space` | 5′ 入口空间 `= 4(|l|+i) + 4(|r|+j) + 4` |
| `card_option_bool` / `card_altCount` / `no_alphabet_equiv` | **`altCount m B ≠ 3` 时两侧字母表之间不存在双射**（连逐符号比较都不行） |
| `entry_shapes_differ` | 判定汇总（右带 0 vs ≥3、字母表 3 vs `m+2+B`） |
| `oinit_cfg_space_cons` / `space_gap` / `space_gap_concrete` | 同一内容下两侧空间**恒不等**（除 `N = 3|x|-2` 的退化点；`x=[true],N=0` 时 4′ 只占 3 格、5′ 要 4 格） |

> 注意 `altCount m B ≥ 3` 是常态（`m+2+B`，`m ≥ 1` 时 ≥ 3，等等：`m=0,B=1` 时 =3）。
> 也就是说**只有极窄的参数角落**（`m+2+B = 3`）两侧字母表才同基数，此时也仍然不是同一形状
> （右带/头/相位三项照旧不同）。

---

## 2. 为什么「桥引理」不能写（不是懒惰，是类型不合式）

要写 `γ = stepPhaseIn M e c i j`，`γ` 的类型必须是 `Cfg (BState Q Γ) (Option Bool)`。
而 4′ 的产物 `entryTape …` 的类型是 `Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))`。
`Cfg` 是 `structure Cfg (Q Γ : Type)`，两个参数都是**类型**；除非先证明
`Fin (stateCount …) = BState Q Γ` 且 `Fin (altCount m B) = Option Bool`（后者被 `no_alphabet_equiv` 否掉），
否则等式项根本不能构造。**任何"桥定理"都只能是假定理**（用 `Eq.mp` 硬铸类型会立刻违背铁律）。

⇒ 三条诚实的出路：
1. **重做 4′ 于块字母表**（把 `initPhaseTM` 重写在 `Option Bool` / 4 格块上）；
2. **重做 5′ 于 `Fin (altCount m B)`**（把 `blockSim` 的 `TM (BState Q Γ) (Option Bool)` 泛化）；
3. **保留两台机，中间插过渡相（4.5′）**——见 §4。本卡选 3（对既有 L192/L196 零改动）。

---

## 3. `hinp : ∀ b, M.inp b ≠ M.blank` 评估（任务 4）

**结论：不是 `TM` 结构的公理，但两侧各自的表现都是良性的，不需要额外预处理相。**

1. **`TM` 结构不管它**：`TM.inp : Bool → Γ`，`blank : Γ`，两者无任何约束（`TuringMachine.lean:31–38`）。
   所以 `hinp` 是**编码假设**，不是模型公理。
2. **5′ 侧恒成立（定义级）**：`blockSim` 有 `inp = fun b => some b`、`blank = none`，
   `Option` 构造子不交 ⇒ `blockSim_hinp : ∀ b, (blockSim M e dec).inp b ≠ (blockSim M e dec).blank`
   （`exact Option.some_ne_none b`）。**5′ 不需要这条假设。**
3. **4′ 侧与 `M` 逐字等价**：`initPhaseTM` 的 `inp = symEmbed ∘ M.inp`、`blank = symEmbed M.blank`，
   `symEmbed` 单射 ⇒ `initPhaseTM_hinp_iff : (∀ b, s.inp b ≠ s.blank) ↔ (∀ b, M.inp b ≠ M.blank)`。
   **4′ 既不加码也不放松这条假设。**
4. **标准写法满足它**：通常定义 `blank ∉ range inp`（输入字母表与空白不交），这正是 `hinp`。
   `Fin m` 侧的唯一硬要求是 `m ≥ 2`（`Bool` 两个输入字母要落在两个不同的非空白符号上）；
   `m ≤ 1` 时输入本身就是有损的，**任何**模拟器都无法忠实——那不是「补一个预处理相」能修的。
5. **因此**：`hinp` 应当继续作为 L192 式的**显式前提**保留（诚实且最小），
   **不需要**为它单独设一个前置相；把「`m ≥ 2`」写进最终接口的字母表条件即可。

---

## 4. 过渡相（4.5′）的规格（`TranscribeSpec`，本文件只给规格，**不声称成立**）

```lean
def lift5 (ι : Option Bool → Fin (altCount m B)) (qc : Fin ctrl)
    (γ : Cfg (BState Qs Γs) (Option Bool)) : Cfg (Q k P ki ctrl) (G m B)
-- 状态 := ctrlState qc；left/head/right := 逐格 ι 的像

def TranscribeSpec : Prop :=
  ∀ k m P ki ctrl B (M : OTM (Fin k) (Fin m)) (p : Fin P) (sep cnt : Fin B)
    (qc : Fin ctrl) (e : Fin m → Blk4),
    ∃ ι, Function.Injective ι ∧ ∃ tr : TM (Q k P ki ctrl) (G m B),
      tr.start = scanState p M
      ∧ ∀ x N, ∃ bd,
          (∀ t, t ≤ bd → ¬ tr.halted (tr.run t (tr.init x)))       -- 不停机
          ∧ tr.run bd (tr.init x)
              = lift5 ι qc (stepPhaseIn M.toTM e (M.oinit x).cfg 0 0)  -- 到达 5′ 入口的 ι-像
```

### 4.1 为什么它必须存在（三条都已在 Lean 里坐实）

1. **类型不通**（§2）：4′ 产物与 5′ 入口不在同一个 `Cfg` 类型里 ⇒ 必须有一步"换成另一台机的语言"。
2. **带长恒不等**（§1 表 + `space_gap`）：同一内容下 4′ 占 `|x|+N+2` 格、5′ 要 `4·|x|` 格
   （补白 0），除 `N = 3|x|-2` 的退化点外**恒不等**。所以转写**必须改带长**：
   删 `N+1` 格（计数区）、再把每符号 1 格展开成 4 格（**净 4 倍**）。一个"同形状直通"的相在数学上不存在。
3. **语义不同**：4′ 把**预算 `N` 写在带上**（一元计数标记）；5′ 把预算隐含在"跑 `11·k` 步 + 两侧补白"里，
   带上**没有**计数器。这不是排版差异，是两台机对"预算"的表示不同 ⇒ 必须有一相做"表示转换"。

### 4.2 代价（诚实口径，未形式化）

单带、逐格搬家的展开/删除至少 `Ω(L²)`（`L` = 带长：每个符号块要右移/扩写，遇到邻块就得让路）；
若允许两趟扫描（先右移腾空间、再回来扩写）实际是 `Θ(L²)` 级别，不是 `O(L)`。
这不是"缺口"，是**5′ 的补白口径决定的固有成本**——它落在 `budget_absorb` 的指数级步数预算里
（L190 §3 理由 3），**不影响接口**；但**不能**声称"转写是 O(L)"。

### 4.3 若要消掉这一相，代价最小的两条路

* **路 A（推荐）**：把 5′ 的 `blockSim` 泛化到 `Γ' = Fin (altCount m B)`（块 4 格、每格一个 alt 符号），
  则 4′ 出口与 5′ 入口同字母表，只剩"删计数区 + 换状态表示"，转写退化成 `O(L)` 的一次右扫；
* **路 B**：把 4′ 直接重写在 `Option Bool` 上（`initPhaseTM` 的 `symEmbed` 改成"每符号一块"），
  代价是重证 L192 的 `initPhase_run`（`|x|+1+N` 的闭式要乘 4）。

两条路都**不改**本卡结论：现状（L192 + L196 原样）之间**必须**有 4.5′。

---

## 5. 交接给主线（下一步建议）

1. **不要再尝试写 `entryBridge` 等式**——类型不合式，写出来必是假定理。
2. 若整机 `Seg2MachinePending` 要继续拼：先定 5′ 的字母表（路 A 或路 B），
   再把 `Residual` 的"一台机"拆成"4′ 机 + 转写机 + 5′ 机 + 6′ 机"四台（或统一字母表后合回一台）。
   **统一字母表是最省的**：路 A 只需泛化 `blockSim`（已有的 `encLeft4`/`encList4` 全是 `Γ` 泛型的，
   唯一硬编码是 `TM (BState Q Γ) (Option Bool)` 与 `δ` 里的 `none`）。
3. `hinp` 保持为显式前提 + 字母表条件 `m ≥ 2`；5′ 侧无需任何处理。
