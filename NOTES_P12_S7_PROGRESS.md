# P12 第三段（MulOnTapeH 外层收尾）— 2026-11-28 夜

起点 `b46db33`（17 条错）。**本轮全部清零并已并回主体**，`lake build PvsNP` = 3444 jobs 全绿。

## 1. 修掉的 17 条错（根因，务必记住）

| 处 | 根因 | 修法 |
|---|---|---|
| `round_s3`（759） | **步数差 1**：`walkL` 的 `pre.length+1` 里那个 `+1` 是「处理当前头格」的一步，所以 `s5_back` 之后还要再 `step_S` 一次；定理写成 `jb+a+P+3`，应为 **`+4`**（`e` 的 RHS 也 `+3`） | 索引 +1 |
| `final_phase` e3（972/986） | 同款差 1：`e` 的 RHS 应为 `a*b+a+b+3`（`∃ n ≤ ...+3+1` 原本就对） | `e` RHS +1 |
| `round_step` jb=0 支（827） | `round_s3` 给 `0+a+P+4`/`b-0-1`/`Bblk b (0+1)`，目标写的人形 | `simpa using round_s3 ...` |
| jb≥1 支（864/872） | e3 的**输入**必须写成 e2 的**输出**形（`[hz]` 在里层），再 `rw [← hconv]` 换 s5 形；原来 e3 直接写 s5 形 ⇒ hconv 用不上、`run_le_trans'` 也拼不上 | 改 e3 语句 + `simp [List.append_assoc, List.cons_append]` |
| 二次界（835/878/1037） | `quad_le` 的隐式 `n` 由 `hprod` 合一，但 `hprod` 只证到 `6X²+6X`（calc 末步没接上）；`omega` 又把 `6*X*X`/`10*X*X` 原子化 ⇒ 推不动 | `have hstep : n ≤ 10X²+10X+20 := by nlinarith [hbn]`；`quad_le hX hstep` |
| `chain` k≥1（1040） | `k*a ≤ a*b` 是乘性，`omega` 不行 | `calc k*a ≤ b*a := Nat.mul_le_mul_right a (by omega) _ = a*b := Nat.mul_comm b a` |
| `chain` k=0（1033） | 目标是 `n ≤ (0+1)*T` | `simpa [Nat.one_mul] using quad_le hX hstep` |
| `chain` 调用（1040/1055/1076） | `chain` 的两个前提顺序是 `1 ≤ k` 在前、`k ≤ b` 在后 | `chain a b ha hb T b hb le_rfl` |
| `mulTape_run/steps`（1052/1065） | `rw [TM.run_add, ...]` 留元变量 | 显式 `TM.run_add mulTape n1 (n2+n3) (entry a b T)` 的 calc |

## 2. `mulTape_space`（**新做法，比原计划简单得多**）

关键观察：**`cellCount` 对任何 TM 都单调不减**（`move` 只在贴边新开一格，其余长度守恒）。
于是全程最大值 = 出口带长：

* `cellCount_move_ge`（`s`/`s'` 状态无关，`hd` 头符号与 `w` 写入符号分开——`TM.step` 的
  `move` 传的是**写入符号**当新头，这点卡过一次）；
* `cellCount_step_ge` / `cellCount_run_ge` / `cellCount_run_mono`（`i ≤ n` ⇒ 第 i 步带长 ≤ 第 n 步，用 `TM.run_add mulTape i (n-i) c`）；
* `exit_cellCount : cellCount (exit a b T) = a*b+a+b+|T|+4`；
* **`mulTape_space`**：`∃ N, run N entry = exit ∧ ∀ i ≤ N, cellCount (run i entry) ≤ 3*(a*b+a+b+2+|T|)`。
  完全不需要「增长步计数」，也不需要 `Safe`/`BoundedRun`。

## 3. 唯一剩下：`mulTape_noHalt`

需要的不是空间那套，而是**状态跟踪**：`halted ⟺ state = 0`，而 δ 表里只有
`mulδ 8 hz = (0, hz, stay)` 一个入口，且状态 8 只由状态 4「撞到 `ho`」（`mδ4_other`）进入，
状态 4 由状态 6 撞 `ho` 进入。推荐做法（~1.5h）：

1. 给 `walkR`/`walkL` 各加**伴生引理** `walkR_nh`/`walkL_nh`：走段中状态恒为 `q ≠ 0` ⇒ `¬ halted`（walk 里状态不变，归纳很短）；
2. 每个相位段（`init_s0..s6`、`round_s1/s2a/s2b/s3`、`s4_hw`、`s4_scan`、`s5_back`、`s8_back`）
   各加一条 `_nh`（单步段的直接由 `mδ` 表给 `q' ≠ 0`）；
3. `run_nh_add` 组合器：`∀ j < n1, ¬halted (run j c)` + `run n1 c = c'` + `∀ j < n2, ¬halted (run j c')` ⇒ `∀ j < n1+n2`；
4. 逐层拼 `init_nh` / `inner_loop_le_nh`（内层要对 `k` 归纳）/ `round_nh` / `chain_nh` / `final_nh`，
   最终 `mulTape_noHalt : ∀ j < N, ¬ mulTape.halted (run j (entry a b T))`。

**注意**：目前仓库里没有任何文件引用 `mulTape`，所以 `noHalt` 不是下游硬需求，可以先放着。

## 4. 状态

* 主体 `PvsNP/MulOnTapeH.lean`：§1–§8 全绿零 sorry（`entry → exit` + `≤100X⁴` 步 + `≤3(X+|T|)` 空间）；
* `PvsNP.lean` 已 `import PvsNP.MulOnTapeH`（默认构建 3444 jobs）；
* `scratch/MulOnTapeH_s7_wip.lean` 已删（内容即主体）。

---
# P12 第二段（MulOnTapeH 外层）进度与交接 — 2026-11-28 晚

起点 commit `9a24468`（全绿 3442 jobs）。本轮**未落新 commit 到主体文件**：
`PvsNP/MulOnTapeH.lean` 保持 `9a24468` 原样（`lake build PvsNP` 已验证仍全绿）。

写好的草稿在 **`scratch/MulOnTapeH_s7_wip.lean`**（不在 lake lib 里，不影响 build）。
草稿里 inner_step / inner_loop / Bblk / 走段件已成形，**剩 ~15 条错误**，第一条错误附近
的全部几何已在本文件推导完毕，照抄即可。

---

## 1. 已在草稿里证成的部分（可直接搬回主体）

| 引理 | 内容 | 状态 |
|---|---|---|
| `inner_step`（改版，带界） | `∃ N ≤ 2*P+2*j+6, inner P j a B → inner (P+1) (j+1) a B` | ✅ 草稿里已绿 |
| `inner_loop_le` | `∃ N ≤ k*(2*(P+k)+2*j+6), inner P j a B → inner (P+k) (j+k) a B` | ⚠️ 差 `omega`/`ring` 细节（错误 1、2） |
| `inner_loop`（原，无界） | 改成 `obtain ⟨n1, _, e1⟩` 即可继续用 | ✅ 已改 |
| `Bblk` + `Bblk_zero/one/succ/split` | b 块「前 jb 格已数」的四种拆法 | ✅ 绿（但注意 `Bblk_succ` 里 `← rep_cons_rep` 的用法要复核） |
| `le_cube` / `quad_le` | 线性量 / 二次量 → `100*X^3`（`X≥1`） | ✅ 绿 |
| `run_le_trans`（改版） | **必须显式给目标界**：`run_le_trans h1 h2 (K := ...) (by omega)` | ✅ 绿 |

**关键教训（务必保留）**
1. `run_le_trans` 的目标界 `K` 若靠合一推，`omega` 会在元变量上炸 ⇒ **每次都写 `(K := 显式)`**。
2. `refine ⟨_, by omega, ?_⟩` 里 `_` 是洞，`by omega` 推不出来 ⇒ **步数界必须给显式项**
   （如 `(List.replicate P hm ++ hx :: List.replicate j hs).length + 1`，界用 `simp only [...]; omega`）。
3. `show ... = _` 只有当目标配置**语法上**匹配时才成立；否则先 `unfold inner fr`、
   `rw [hB]`（Bblk 拆法）再 `simp`。
4. `hpre : ∀ x ∈ pre, x ≠ hz` 风格的证明用
   `simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto`
   然后 `rcases h with rfl | ... <;> decide`（`decide` 能判具体 `Fin 10` 的 `≠`；
   但 `rcases` 分支里若出现 `⟨-, rfl⟩` 形式会 `synthInstanceFailed`，改用 `tauto` +
   先 `have h : x = A ∨ x = B ...` 再 `rcases`）。

## 2. 几何（已逐字推导，直接照抄）

记 `X := a*b+a+b+2`，`Bblk b jb T = hy^jb ++ (hw^(b-jb) ++ ho :: T)`。
`inner P j a B = ⟨6, [], hz, hm^P ++ hx :: hs^j ++ hw^(a-j) ++ ho :: B⟩`。

### 2.1 init_phase：`entry a b T → inner 0 0 a (Bblk b 1 T)`（需 `1≤a`、`1≤b`）

入口 `⟨1,[],hw, hw^(a-1) ++ (ho :: hw^b ++ ho :: T)⟩`，7 段（总步数 `2a+10`）：

1. `step_L_nil 1 2`（`mδ1 hw`）→ `⟨2,[],hz, hw^a ++ (ho :: hw^b ++ ho :: T)⟩`
   （列表改写 `hw :: hw^(a-1) = hw^a`，用 `List.cons_append` + `rep_cons_self` + `omega`）
2. `step_L_nil 2 3`（`mδ2 hz`）→ `⟨3,[],hz, hx :: (hw^a ++ …)⟩`
3. `walkR 3`，`pre = hx :: hw^a`，`g = ho`，`post = hw^b ++ ho :: T`，`L=[]`
   → `⟨3, hw^a ++ (hx :: hz :: []), ho, hw^b ++ ho :: T⟩`（步数 `a+2`）
   `hall3` 用 `mδ3_skip`（`x ≠ ho`）
4. `step_R 3 4`（`mδ3_ho`，`p = hw`；先把 `hw^b` 拆成 `hw :: hw^(b-1)`）
   → `⟨4, ho :: (hw^a ++ hx :: hz :: []), hw, hw^(b-1) ++ ho :: T⟩`
5. `s4_hw`（`mδ4_hw`）→ 同左带、`hy`、进状态 5
6. `s5_back (ho :: (hw^a ++ hx)) R`（`pre` 无 `hz`）步数 `a+3`
   → `⟨5, [], hz, hx :: (hw^a ++ (ho :: hy :: hw^(b-1) ++ ho :: T))⟩`
7. `step_S 5 6`（`mδ5_hz`）→ `inner 0 0 a (Bblk b 1 T)`（`Bblk_one` 展开后 `simp`）

界：`2a+10 ≤ 12X` ⇒ `le_cube`。

### 2.2 round_step：`inner P a a (Bblk b jb T) → inner (P+a) a a (Bblk b (jb+1) T)`（`jb<b`）

四段（记 `LL := hs^a ++ (hx :: hm^P ++ [hz])`）：

1. `round_s1 P a (Bblk b jb T)`：`walkR 6` 扫 `pre = hm^P ++ (hx :: hs^a)`，`g = ho`
   → `⟨6, hs^a ++ (hx :: (hm^P ++ [hz])), ho, Bblk b jb T⟩`，步数 `P+a+2`
2. 过 `ho` 分两支（**状态 4 从 b 块首格开始扫**）：
   * `jb = 0`：`step_R 6 4`（`mδ6_ho`，`p = hw`，用 `Bblk_split b 0`）→ `⟨4, ho::LL, hw, hw^(b-1) ++ ho::T⟩`
     → `s4_hw` → `⟨5, ho::LL, hy, hw^(b-1) ++ ho::T⟩`（共 2 步）
   * `jb = jb'+1`：`step_R 6 4`（`p = hy`，用 `Bblk_succ`/`Bblk_split` 拆出 `hy :: hy^(jb'-1) :: …`）
     → `s4_scan (jb'+1)` → `⟨5, hy^(jb'+1) ++ (ho :: LL), hy, hw^(b-jb'-2) ++ ho :: T⟩`（共 `jb'+2` 步）
     ⚠️ 左带是 `hy^j ++ (ho :: LL)`（`hy` 在前），**不是** `ho :: (hy^j ++ LL)`
3. `round_s3 a b P jb`：`s5_back (hy^jb ++ (ho :: (hs^a ++ (hx :: hm^P)))) R` 步数 `jb+a+P+2`，
   再 `step_S 5 6`（`mδ5_hz`）；结果左带
   `hm^P ++ hx :: (hw^a ++ (ho :: hy^(jb+1) ++ R))`（`hy^jb ++ hy :: R = hy^(jb+1) ++ R` 用 `rep_cons_rep`）
   → `inner P 0 a (Bblk b (jb+1) T)`（`Bblk_succ`）
4. `inner_loop_le P 0 a a`：`∃ N ≤ a*(2*(P+a)+6)` → `inner (P+a) a a (Bblk b (jb+1) T)`

界：`(P+a+2)+2+(a+P+3)+a*(2*(P+a)+6)`，用 `hP : P ≤ a*b`、`a ≤ X` 把
`a*(2*(P+a)+6) ≤ 4X²+6X`（`Nat.mul_le_mul` + `ring`），再 `omega` 到 `10X²+10X+20`，`quad_le`。
（注意 `Nat.mul_le_mul` 给出的乘法式再用 `ring` 收尾时需要 `maxRecDepth` 已调大——文件头已有。）

### 2.3 final_phase：`inner (a*b) a a (Bblk b b T) → exit a b T`

`Bblk b b T = hy^b ++ (ho :: T)`。三段：

1. `round_s1 (a*b) a (Bblk b b T)` → `⟨6, hs^a ++ (hx :: (hm^(a*b) ++ [hz])), ho, Bblk b b T⟩`
2. `step_R 6 4`（`p = hy`，`hy^b = hy :: hy^(b-1)`）+ `walkR 4`（`pre = hy^(b-1)`，`g = ho`，`post = T`）
   + `step_S 4 8`（`mδ4_other ho`）
   → `⟨8, hy^b ++ (ho :: (hs^a ++ (hx :: (hm^(a*b) ++ [hz])))), ho, T⟩`（共 `b+2` 步）
3. `s8_back (hy^b ++ (ho :: (hs^a ++ (hx :: hm^(a*b))))) ho T`（`f8`：`hy/hs/hm ↦ hw`）
   步数 `a*b+a+b+2`，再 `step_S 8 0`（`mδ8_hz`）
   → tape `hw^(a*b) ++ hx :: hw^a ++ ho :: hw^b ++ ho :: T` = **`exit a b T`** ✅

界：`(a*b+a+2)+(b+2)+(a*b+a+b+3)` ≤ `12X` ⇒ `le_cube`。
（草稿里这段的 `run_le_trans` 组装还在用旧的隐式写法，要改成 `(K := ...)`。）

### 2.4 chain / mulTape_run / mulTape_steps

```
theorem chain (a b) (ha) (hb) (T) : ∀ k, 1 ≤ k → k ≤ b →
    ∃ N, N ≤ k * (100*X^3) ∧ run N (inner 0 0 a (Bblk b 0 T)) = inner (k*a) a a (Bblk b k T)
```
* `k = 1` 用 `round_step a b 0 0`（`hP : 0 ≤ a*b`），结论 `inner (0+a) …` 与
  `inner (1*a) …` 用 `Nat.one_mul`/`zero_add` 对齐；
* 步进用 `round_step a b (k*a) k`（`hP : k*a ≤ a*b` 由 `k ≤ b` + `Nat.mul_comm`），
  目标 `inner (k*a + a) …` 与 `inner ((k+1)*a) …` 用 `Nat.succ_mul`（`(k+1)*m = k*m + m`）；
* 界：`k*B + B ≤ (k+1)*B`（`Nat.succ_mul` 反向 + `omega`，**不要**指望 `omega` 自己分配）。

```
mulTape_run  : ∃ N, run N (entry a b T) = exit a b T            (1≤a,1≤b)
mulTape_steps: ∃ N ≤ 100*(a*b+a+b+2)^4, run N (entry a b T) = exit a b T
```
组成：`init_phase`（≤100X³）+ `chain b`（≤ b·100X³）+ `final_phase`（≤100X³）
⇒ `(b+2)*100X³ ≤ 100X⁴`（`b+2 ≤ X`）。

**未做**：`mulTape_space`（点式 `∀ i ≤ N, space ≤ 3*(…)`）、`mulTape_noHalt`。
* space 的思路：走段不改带长（`walkR`/`walkL` 步内），单步只 +1（状态 1、2 各一次左移、
  状态 7 每次冲压 +1），故全程 `space ≤ 入口带长 + 2 + a*b ≤ 3X`；实现需要
  「走段内带长不变」的伴生引理 + `Safe`/`BoundedRun` 组合器。
* noHalt 的思路：停机只看 `mulδ 8 hz`；非 8 状态任意符号下一步状态必非 0
  （`step_state_ne_zero_of_ne`），状态 8 只在终相、且走到 `hz` 前 `head ≠ hz`
  （`s8_back` 型归纳）⇒ 组成 `Safe` 链即可。

## 3. 草稿当前头 3 条错误

```
scratch/MulOnTapeH_s7_wip.lean:403:6  omega could not prove the goal      -- inner_loop_le 末步界
scratch/MulOnTapeH_s7_wip.lean:431:87 unsolved goals                      -- inner_loop_le 等式末步
scratch/MulOnTapeH_s7_wip.lean:440:4  Type mismatch: After simplification -- (同上，simp 形状)
```
后面 12 条都是 7.1/7.2 的「`show` 模式不匹配 / rewrite 找不到 / `synthInstanceFailed`」，
按第 1 节「关键教训」4 条逐条改即可，无需新数学。

## 4. 建议下一步（顺序）

1. `inner_loop_le` 收尾（错误 1–3）：把 `hsum` 的 `ring` 换成 `Nat.succ_mul` 反向 + `omega`，
   等式末步用 `simp only [hP, hj, Nat.add_assoc]`。
2. 按第 2.1–2.3 的配置逐条把 7.1/7.2 的 `show`/`rw` 修对（几何无误，纯 syntax 工）。
3. `chain` + `mulTape_run` + `mulTape_steps`（第 2.4 节）。
4. 再补 `mulTape_space` / `mulTape_noHalt`（第 2.4 节末的思路）。

---

# 第二棒（2026-11-28 深夜）：40+ 错 → 17 错，§1–§7.2 全绿

起点 `30ed062`；**只改 `scratch/MulOnTapeH_s7_wip.lean`**（主体 `PvsNP/MulOnTapeH.lean`
零改动，仍是 `9a24468` 全绿）。

已绿（零 sorry）：`run1`（新）、`s4_hw`、`s4_scan`、`s5_back`、`s8_back`、`f5/f8` 逐符号引理、
`init_s0…init_s6`、`init_phase`（含 `run_le_trans'` 新版界）、`round_s1`、`round_s2a`、
`round_s2b`、`round_s3`。

剩 17 条，全部在 `round_step` 之后（位置：759, 827, 831, 835, 850, 861, 863, 869, 871,
972, 977, 986, 1037, 1040, 1052, 1065 + 1）。

## 8 条硬规矩（下一棒直接照做）

1. **列表一律右嵌套** `A ++ (x :: (B ++ (y :: rest)))`：`a ++ b :: c ++ d` 解析成
   `a ++ ((b :: c) ++ d)`。`entry`/`exit`/`inner` 三个 def 已改成规范形（语义等价）。
2. **`walkR`/`walkL` 一律 `simpa [bigset] using …`**，别 `rw`。`bigset` =
   `[List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
     List.reverse_cons, List.reverse_append, List.reverse_replicate,
     List.map_cons, List.map_append, List.map_replicate, f5_*]`
3. **`show mulTape.step _ = _` 对字面 `run 1` 会失败** ⇒ 用 `run1`（已加）。
4. **`TM.run_add` 应用要给全**：`TM.run_add mulTape m n c`；`TM.run_add _ 1 _` 报参数类型不符
   （= 1052/1065 的错）。
5. **`run_le_trans'`（界 = K1+K2，本轮新增）** 优于 `run_le_trans`：后者隐式 `K2` 会留元变量，
   `by omega` 在元变量上炸。`⟨n, by omega, lemma⟩` 里的界要么 `le_refl`，要么用新引理。
6. **`f5`/`f8` 要逐符号引理**（已加 `f5_hw`/`f8_hm`…）；单独 `simp [f5]` 会留
   `ho = hs → hw = ho`，写法：`by simp [f5] <;> decide`。
7. **步数等式**：`have e : (l).length + 1 = N := by simp <;> omega`（`simp` 常自己关掉目标，
   必须 `<;>` 不能 `;`）。
8. **`round_s2b` 要 `1 ≤ jb`**（已加 `hjb1`）：`(jb-1)+1 = jb` 在 `jb=0` 时假。

## 剩余 17 条的定位与改法

* **759**：`round_s2b` 的 `hrep`/`b - (jb+1) = b - jb - 1` 类算术，需 `1 ≤ jb` / `jb < b`
  同时可见（`omega` 缺 `b - jb ≥ 1`）。
* **827/831/835（round_step, jb=0 支）**：`e2` 的 RHS 要**逐字**等于 `round_s2a` 输出
  `⟨5, ho :: (replicate a hs ++ (hx :: (replicate P hm ++ [hz]))), hy, …⟩`；
  `e3` 的 `hconv : (replicate 0 hy ++ (ho :: Z)) ++ [hz] = ho :: (Z ++ [hz])` 按
  round_s3 语句原样写，`simp [List.append_assoc, List.cons_append]` 收。
* **850/861/863（jb≥1 支）**：同理；`hconv` 换成 `(replicate (jb'+1) hy ++ (ho :: Z)) ++ [hz]`。
  `round_s3` 调用（869/871）步数写成 `jb' + 1 + a + P + 3` 与语句同形，否则参数不匹配。
* **972/977/986（chain k=1 支）**：目标 `n ≤ (0+1) * (100 * X^3)`；`quad_le` 结论是
  `n ≤ 100 * X^3`。`exact quad_le hX (by omega)` 前先 `show n ≤ 100 * (a*b+a+b+2)^3`
  （不行就 `simp only [Nat.zero_add, Nat.one_mul]`）。`hstep` 已写好。
* **1037/1040（mulTape_run 界）**：`hn1' : n1 ≤ 100 * X^3` 的 `set X` 顺序敏感；
  若 `set X` 在 `obtain` 之后会拿不到 `X` 形，需在 `set` 之后 `obtain`。
* **1052/1065（mulTape_run/steps 等式）**：`rw [TM.run_add, …]` 换成
  `TM.run_add mulTape n1 (n2+n3) (entry a b T)` 显式三段 calc。

## 完全没动的（第三棒）

`mulTape_space`（需「走段不改带长」伴生引理 + `Safe`/`BoundedRun`；全程 `space ≤ 3X`）、
`mulTape_noHalt`（`step_state_ne_zero_of_ne` + 状态 8 的 `head ≠ hz` 归纳）、
最后并回 `PvsNP/MulOnTapeH.lean`（以 scratch 的 def 为准）、删 scratch、`lake build` 全绿。
