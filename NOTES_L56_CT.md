# NOTES_L56_CT · `CT` 站：`1^m ↦ entryTape B l m` 的真机设计（2026-11-30）

**一句话**：`PvsNP/SliceFamilyCT.lean` 把 `CT` 站做成一台 `Option Bool` 上的**具体机器**（转移函数逐条写出、零 sorry），
并给出 `entryTape` 内容的逐字对应（`entryTape_content`）。**run / space / noHalt / Station 四条尚未证完**（见 §6）。

## 1. 目标形状（已核对定义）

- `entryTape B l m = tap ((EnumChain.chainTM B l.length).init (encInput m tab (replicate m false)))`，
  `encInput m tab y = encM m ++ tab ++ y`，`encM m = replicate m true ++ [false]`，`tab = l.flatMap CodeBits.unary`。
- 所以目标内容（`Bool` 列表）= `1^m ++ [0] ++ tab ++ 0^m`，**头在第一个符号上、左文为空**。
  `SliceFamilyCT.entryTape_content` 把它钉成 `tap (… .init (ctContent l m))`，`ctContent l m := replicate m true ++ [false] ++ tabOf l ++ replicate m false`。
- `chainTM` 的 `inp = some`、`blank = none`（`Bool` 字母表 + `Option Bool` 带子），所以 `init` 直接吃 `List Bool`。
- 输入（`SliceFamilyFront.oneEntry m`）= `⟨[], some false, 1^m ++ [none]⟩`——**`m` 只以一元块形式出现，`l`/`B` 的码不进带子**，
  这正是「状态数不依赖 `m`」的资格条件。

## 2. 字母表只有 3 个符号时怎么数 `m`

`Γ = Option Bool = {none, 0, 1}`，**没有多余符号当标记**。可用的「计数器」只有两种：

1. **一元块本身**（长度 = 剩余量）；
2. **标记 `0` 的位置**（`1^k 0 1^{m-k}` 里 `k` = 已挪过的格数）。

设计取 (2)：主循环每轮把标记右挪一格（`0 1 → 1 0`，两笔写）并**在远端空白写一个 `0`**，
`m` 轮后带子 = `1^m 0 0^m`。

**关键坑（本文件 §5 记录了备选方案）**：回程「找标记」不能用「左行遇到 `0` 停」——
标记和计数 `0` 同符号。真实做法：**左行穿过 `0` 段 → 再穿过 `1` 段 → 遇到的第一个 `0` 才是标记**
（因为标记的左邻是 `1` 块、而 `0` 段的左邻是 `1` 块尾……末轮 `1` 段可能为空，故取下面的「先定位到左端」方案）。

**采用的方案**（状态最少、每轮步数与 `k` 无关）：

- 每轮 = ① 从标记右行到远端空白、写 `0`；② 左行回**左端空白**；③ 右移一格、右行过 `1` 块到标记（首个 `0`）；
- 每轮 `2m + 2L + 6` 步（`L = |tab|`），**与 `k` 无关**，所以总步数是干净的二次式。

## 3. 状态表（`CtSt L`，共 `2L + 11` 个）

| 状态 | 作用 |
|---|---|
| `ps` | 相 0：右行过一元块 `1^m`（也吃起点那个标记 `0`） |
| `ph i` (`i : Fin L`) | 相 0：在远端写占位块 `0^L` 的第 `i` 格（末格写完后左移） |
| `hq` | 相 0：左行到左端空白；在空白上右移一格 → `rw`（停在标记上） |
| `rw` | 主循环：右行到远端空白（过 `1`/`0` 都走），在空白上写 `0` 并左移 → `l0` |
| `l0` | 左行过 `0` 段（占位块 + 已发计数），遇 `1` → `l1` |
| `l1` | 左行过 `1` 段；遇 `0`（= 标记）→ 右移 → `gs2` |
| `gs2` | 标记右挪第一笔：把标记右侧那格写成 `0`、左移 → `gl2` |
| `gl2` | 标记右挪第二笔：把原标记格写成 `1`、右移 → `rw`（新的标记位置） |
| `fl i` | 末相：用 `tab[i]` 覆盖占位块第 `i` 格（末格写完后左移） |
| `hk` | 末相：左行到左端空白；在空白上右移一格 → `acc`（头正好落在内容首符号） |
| `acc` / `rej` | 停机态（`rej` 从不进入） |

编码：`ctToFin : CtSt L → Fin (2L+11)`，`ps↦0, ph i↦1+i, hq↦1+L, rw↦2+L, l0↦3+L, l1↦4+L, gs2↦5+L, gl2↦6+L,
fl i↦7+L+i, hk↦7+2L, acc↦8+2L, rej↦9+2L`（`ctToFin` 已实现；单射/满射 12×12 分支待补，见 §6）。

## 4. 步数（推好的精确式，待证）

| 段 | 步数 |
|---|---|
| 相 0（`ps`,`ph`,`hq`） | `2m + 2L + 4` |
| 主循环（`m` 轮 × `2m+2L+5`） | `2m² + 2mL + 5m` |
| 末相（`fl`,`hk`,`acc`）+ 出口测试 | `m + 2L + 3` |
| **合计** | `3m² + 2mL + 8m + 4L + 6` |

`m=0, L=1` 手算校验：相 0 = 6、循环 0、末相 = 4 → 10，与公式 `0+0+0+4+6=10` 一致。
`m=1, L=1` 手算校验：8 + 10 + 5 = 23，与公式 `3+2+8+4+6=23` 一致（含 `tab=[0]`，终带 `1 0 0 0`）。
空间：整机只在「内容 ± 1 格」内走，`space ≤ 2m + L + 3 = |out| + 2`（`|out| = 2m+L+1`）。

## 5. 被否掉的两个备选（省得后人重走）

1. **占位块改成空白间隙、末相再填 `tab`**：要在 `0` 段里「跳 `L` 个空白」，需要 `L` 个计数器状态，
   且 `L=0` 时行为要另开分支 → 状态数与分母都更脏。**改用 `0^L` 占位、末相顺序覆盖**（`fl i` 只写不读，`L` 个状态即够）。
2. **占位块直接写正序 `tab`**：循环出口测试（标记右邻是不是 `1`）会与 `tab[0]` 撞车（`l=[0]` 时 `tab=[0]`）。
   写 `tab` **反序**可以绕开（`unary n` 末尾必是 `0`），但要额外引理 `unary` 末符号；**用 `0^L` 占位最省**。

## 6. 本文件当前状态（诚实账）

- ✅ 已完成、编译通过：`tabOf` / `ctContent` / `entryTape_content`（内容逐字对应）、
  `CtSt`（12 个构造子、`DecidableEq`）、`ctδ`（转移函数逐条、全函数、零 sorry）、
  `ctStTM : TM (CtSt |tab|) (Option Bool)`、`ctToFin : CtSt L → Fin (2L+11)`、`KCT l = 2|tab| + 11`。
- ❌ **未完成**：
  1. `ctToFin` 的单射/满射（12×12 分支，机械但需 `Fin` 算术）；`ctEquiv : CtSt L ≃ Fin (KCT l)`；
     以及由它把 `ctStTM` 搬成 **`ctTM : TM (Fin KCT) (Option Bool)`**（`mapEquivTM` 已写好，缺 `mapEquivTM_run`）。
  2. `ctTM_run`（精确 `ctSteps`）、`ctTM_space`、`ctTM_noHalt`、`ctStation : Station ctTM …`。
     §2/§4 已把算法、状态表、每段步数全部推平，接下来是纯「walk 引理 + 轮次归纳」的机械工作
     （模板看 `ChainFrontUnary.lean` 的 `rewrite_run`/`return_run`）。
- 接 `sliceChainFront`：`Station ctTM (fun m => oneEntry m) (fun m => entryTape B l m) ctSteps`，
  `ctSteps m := 3*m*m + 2*m*L + 8*m + 4*L + 6`（§4；`L = (tabOf l).length`，需 `0 < L`，即 `l ≠ []`，这是 `sliceChainFront` 的既有前提）。

---

## 7. 收口进度（L56d，2026-11-30 上午）

`lake env lean PvsNP/SliceFamilyCT.lean` → **EXIT=0**（全绿，无 sorry）。

### 已完成（全部可复用、已提交）
| 引理 | 结论（关键形状） |
|---|---|
| `phase0` | `run (2m+2L+3) (startCfg m) = cfgLoop m 0` |
| `rw2_phase` | `run (2+(m+L)) (cfgLoop m k) = ⟨l0, Zeros (k+L-1) ++ (Ones (m-k) ++ (F :: Ones k ++ [none])), F, [F]⟩`（`k<m`） |
| `l0_phase` | `run (N+1) ⟨l0, Zeros N ++ T :: l, F, r⟩ = ⟨l0, l, T, Zeros (N+1) ++ r⟩` |
| `l1_phase` | `run (M+2) ⟨l1, Ones M ++ F :: l, T, r⟩ = ⟨gl, T :: l, T, Ones M ++ r⟩` |
| `l1_last` | `run 2 ⟨l1, l, F, b :: r⟩ = ⟨rw, T :: l, F, r⟩` |
| `l1_gl` | `run (M+3) ⟨l1, Ones M ++ (F :: l), T, T :: r⟩ = ⟨rw, T :: l, F, Ones M ++ (T :: r)⟩` |
| `return_phase` | `run (m+L+2) ⟨l0, Zeros (k+L-1) ++ (Ones (m-k) ++ (F :: Ones k ++ [none])), F, [F]⟩ = cfgLoop m (k+1)`（`k<m`，按 `m-k-1=0` 双分支） |
| `iter_phase` | `run (2m+2L+4) (cfgLoop m k) = cfgLoop m (k+1)`（`k<m`） |
| `loop_phase` | `∀ k ≤ m, run (k*(2m+2L+4)) (cfgLoop m 0) = cfgLoop m k` |
| `loop_phase_full` | `run (m*(2m+2L+4)) (cfgLoop m 0) = cfgLoop m m` |
| 工具 | `Zeros_add`、`Ones_Zeros_shape`、`Zeros_cons_append`、`Ones_cons_append`、`Zeros_cons`、`Ones_cons`、`rest_rev`、`run_one` |

### `ctSteps` 已数值核对（`/tmp/ctsim.py`，逐字对拍）
`ctSteps L m = 2m² + 2mL + 7m + 4L + 6`，与真机步数完全一致（L=1,m=0..3 → 10/21/36/55；L=2,m=1 → 27；L=3,m=3 → 75）。终态带子核对：`m=1,tab=[F] → "_1000"`（头在第一个 `1`，左文一格空白）。

### 还差的四块（下一棒从这里接）
1. **末相 `fl` 走带**：`cfgLoop m m = ⟨rw, Ones m ++ [none], F, F :: (Zeros (L-1) ++ Zeros m)⟩`（`hL` 给 `L≥1`）。
   - `rw` 一步 → `⟨ck, F :: (Ones m ++ [none]), F, Zeros (L-1) ++ Zeros m⟩`
   - `ck` 遇 `F` → `fl ⟨0,hL⟩`（δ_ck_false）
   - **`fl_walk`**（待写，按 `L-1-i` 归纳）：
     `run (L-1-i) ⟨fl ⟨i,hi⟩, l, some (tab.get ⟨i,hi⟩), Zeros (L-1-i) ++ R⟩ = ⟨fl ⟨L-1,·⟩, ((tab.map some).take i).reverse ++ l, some (tab.get ⟨L-1,·⟩), R⟩`
   - `δ_fl_last` → `⟨hk, ((tab.map some).take (L-1)).reverse ++ (F :: (Ones m ++ [none])), some (tab.get ⟨L-1,·⟩), Zeros m⟩`
   - **`hk_phase`**（待写）：`run (l.length+1) ⟨hk, l ++ [none], g, r⟩ = ⟨acc, [none], (l.reverse ++ (g::r)).head!, (l.reverse ++ (g::r)).tail⟩`，配 `∀ y ∈ l, y ≠ none`
   - 末相步数合计 `1 + 1 + L + (m+L+1) = m+2L+3`（**注意**：核算 `hk` 的左表长度 = `(L-1)+1+m+1 = m+L+1`，实际步数请以真机对拍为准，m=2,L=1 末相 7 步）
2. **`ctTM_run`**：`2m+2L+3` + `m*(2m+2L+4)` + `m+2L+3 = ctSteps`，接 `phase0 → loop_phase_full → final_phase`；
   终点 `⟨acc, [none], (outOf tab m).head, (outOf tab m).right⟩`（`outOf` 的 head 是 `↑((contentOf tab m).head!)`，right = `(contentOf tab m).tail.map some`，可用 `up_*` 系列换形）。
3. **`ctTM_space`**：`≤ 2m+L+2`，照 `SliceFamilyFrontSpace2.run_space_le_of_final`；末态 `space = 2m+L+2 = |out|+1`。
4. **`ctTM_noHalt` + `ctStation`**：需按段给 partial 形状（`run j` 停在段中某态）+ `Station.safe` 的 `∀ j < p n` 级联（`acc` 只从 `hk`+none、`rej` 只从 `l0`/`l1`+none 进）。
   `Station`：`In m = 1^m`、`Out m = entryTape B l m`、`p m = ctSteps (tab.length) m`、`exit` 用 `p=1,q=0`。

### 踩过的坑（务必别再踩）
- **`++` 左结合**：`A ++ B ++ C` = `(A++B)++C`，而 `x :: Y` 比 `++` 紧。所有涉及三段的形状都要**显式加括号**，否则 `rw` 匹配不上（本文件已在多处显式右嵌套）。
- `simp [Ones, List.replicate_succ]` 会 **recursion depth 爆**；一律 `ONes_cons` / `Zeros_cons` + 显式 `rw`，`simp only [TM.move, blank_none]`。
- `rw [← List.singleton_append]` 会重写**所有** cons，改用 `show` 定点。
- `List.reverse_cons` 的参数名是 `a`/`as`（不是 `l`）。
- 段的 LHS 必须与 h 结论**同一棵树**：先 `TM.run_add` 再按序 rw，别先改写段的输入（否则 `hl0` 之类匹配不上）。
- `run 0 x` 不是 `rfl`（`0*X` 更不是），要 `rw [Nat.zero_mul]; rfl`。
