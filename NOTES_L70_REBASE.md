# NOTES_L70_REBASE — 把搬运段重基到 `Sym6`（`copySpan6n`）

日期：2026-11-30 · 交付：`PvsNP/UniversalRebase.lean`（431 行，`EXIT=0`，零 sorry / 零 admit / 零新 axiom）

---

## 0. 一句话结论

**L68 的「像里没锚」不是 `copySpanTM` 的问题，是「`mapTM` 抬升」这个动作的问题。**
`mapTM` 的 `δ` **无条件**把结果写成 `f6 (…)`，所以「原地写回」的原语一过 `mapTM` 就变成
「写一个像里的符号」⇒ 锚被抹平。**修法只有一行**：写回时若「新值 = 旧值的解码」就
**保留原格**（`writeBack`）。这样：
* 纯区（全像带子）行为**逐字不变**（⇒ 五趟搬运的闭式结论原样继承，**步数不变**）；
* 带锚带子上，`copySpanTM` 的「原地写回」状态**保住锚**。

**不需要重写 894 行引擎。** 需要重基的只有**搬运段（`copySpan`）**和**它在布局里跨锚的那一小段**；
`deltaEngine6`（纯区）沿用 `mapTM` 版，**只要它的行程不跨过第一个 `mkA`**（§4 给判据）。

---

## 1. 交付的定理（全部机器级、零 sorry）

| 定理 | 内容 | 文件行 |
|---|---|---|
| `tapeOf_move` | `M.move` 不改符号多重集（只把 `M.blank` 添到一端） | `:63` |
| `mapTM_delta_snd` | `mapTM` 的 `δ` 只写 `f _` | `:91` |
| `mapTM_step_no_anchor` | 无锚带子 ⇒ `mapTM` **一步**后仍无锚 | `:96` |
| **`mapTM_run_no_anchor`** | 无锚带子 ⇒ `mapTM` **任意 `n` 步**后仍无锚 | `:139` |
| **`mapTM_never_layOf6`** | **任意** `mapTM f6 _` 机器、**任意** `n`，从 `cfgSym f6 c` 出发都**落不到布局** | `:162` |
| `writeBack` / `writeBack_f6` | 保守写回；在像格上与无条件写 `f6 _` **完全一致** | `:187` |
| `copySpan6n` | 重基搬运机（`δ : Sym6 → Sym6` 直接定义，状态/步数同 `copySpan6`） | `:203` |
| `copySpan6n_delta_image` | 像格上 `δ` 与 `copySpan6` 相等 | `:233` |
| `copySpan6n_run_image` | **全像起始 ⇒ 两机 `run n` 逐字相等**（任意 `n`） | `:311` |
| **`copySpan6n_run`** | 重基后搬运段在纯区落点 = 原五趟闭式（原样继承） | `:331` |
| **`copyD6_mkA_iff`** | **锚存活 ⟺ `q ∉ {2+d, 2+2d}`**（划界核心） | `:397` |
| `copySpan6n_anchor_iff` | 机器级版：`((copySpan6n d).δ q mkA).2.1 = mkA ↔ q ≠ 写目标状态` | `:416` |
| `K6_rebase_unchanged` | `K6b ≤ 11d+23` 原样成立 | `:426` |

### 1.1 `mapTM_never_layOf6` 是对 L68 的**严格加强**

L68 的 `copySpan6_not_layOf6` 只是「**这一台**搬运机、**这一个**固定步数 `p*roundSteps`」。
本文件把它升成：

> 对**任何** `M : TM Q (Option Bool)` 和**任何** `n`，
> `tapeOf ((mapTM f6 dec6 M).run n (cfgSym f6 c)) ≠ layOf6 w d e L R`。

理由链（都不依赖具体机器）：
1. `mapTM` 的 `δ` 只写 `f6 _`（`mapTM_delta_snd`）；
2. `move` 只会搬动/添空白（`tapeOf_move`）；
3. `f6` 的像不含 `mkA`（`f6_ne_mkA`），`f6 none ≠ mkA`。
⇒ 无锚带子永远无锚；而 `layOf6` 必含 `mkA`（`mkA_mem_layOf6`）。

**这直接判死了「靠 `mapTM` 抬升把段机焊进布局」这一整条路**，不只是 `copySpan6`。

---

## 2. 重基构造：`copySpan6n`（唯一改动 = 一行写回策略）

```lean
def writeBack (a : Sym6) (o : Option Bool) : Sym6 := if o = dec6 a then a else f6 o

def copyD6 (d i) (a : Sym6) :=
  let r := copyD d i (dec6 a)          -- 原来的转移，只是看 a 的「解码」
  (r.1, writeBack a r.2.1, r.2.2)      -- 写回：能原地保留就保留

def copySpan6n (d : ℕ) : TM (Fin (3*d+5)) Sym6 :=
  { start := ⟨0⟩, accept := ⟨1⟩, reject := ⟨2⟩, blank := f6 none,
    inp := fun b => f6 (some b), δ := fun q a => copyD6 d (q:ℕ) a }
```

对照 `mapTM` 版（`copySpan6`，病根）：

```lean
δ := fun q a' => let r := M.δ q (g a'); (r.1, f r.2.1, r.2.2)   -- 永远写 f6 _，锚被抹平
```

两者在**像格**上完全一致（`writeBack_f6`：`writeBack (f6 o) o' = f6 o'`），
所以 `copySpan6n` 在纯区**免费继承** `copySpan4`/`copySpan6` 的五趟闭式：

```
(copySpan6n d).run (p * roundSteps w d) (cfgSym f6 ⟨0, l, some b, bs.map some ++ (replicate d none ++ after)⟩)
  = cfgSym f6 ⟨0, (srcBlock b bs).reverse ++ l, none, replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩
```

**步数一分不多**（`copySpan6n_run_image` 是 `∀ n` 的等式，不是「≤」）。

---

## 3. 划界（本文件的主结论）：锚在**哪两个状态**被踩碎

`copySpanTM` 一回合的状态表（`d ≥ 1`）：

| 段 | 状态号 | 动作 |
|---|---|---|
| `S`（回合起点） | `0` | 读源符号，转 `R`；`none` ⇒ accept |
| accept / reject | `1` / `2` | 停 |
| `R k`（持 `false`） | `3 … 2+d` | 前 `d` 步右移（**写回原值**）；`2+d` **写目标格** |
| `R k`（持 `true`） | `3+d … 2+2d` | 前 `d` 步右移（**写回原值**）；`2+2d` **写目标格** |
| `L k`（回程） | `3+2d … 2+3d` | 左移（**写回原值**）；末步回 `S` |

**定理 `copyD6_mkA_iff`**（`hd : 1 ≤ d`）：

> `(copyD6 d i mkA).2.1 = mkA  ⟺  i ≠ 2+d  ∧  i ≠ 2+2d`

即：**除 `2+d` / `2+2d` 两个「写目标格」状态外，所有状态都是原地写回，`mkA` 原样存活。**

把它翻成布局语言：

* **只有「写目标格」会吞锚**。写目标格 = 源格右侧 `d` 格（`copySpan` 把源块往右搬 `d`）。
* 布局 `layOf6` 的目标区是 `ent6b ++ replicate (d-5w) (f6 none)`，**没有任何锚**
  （锚只在段界：`mkA`/`mkB`，而段界不在目标区里）。
* ⇒ **段界上的 `mkA`/`mkB` 必然存活**；一段都「不用重写引擎」，只要把 `δ` 换成 `copyD6`
  （= `mapTM` 版 + `writeBack`）。

### 3.1 「哪些段必须重基 / 哪些能沿用 `mapTM` 版」

| 段 | 是否必经锚 | 结论 |
|---|---|---|
| `copySpan`（五趟搬运） | **是**（源块在 `mkA` 右侧、目标在 `mkA` 左侧） | **必须重基** → `copySpan6n`（本文件已交，纯区行为不变） |
| `shiftLeft` / `shiftTM` | **是**（用标记当终止判据） | **已经是对的**：`shiftTM6 = mapTM emb5 dec65 shiftTM5`，基底 `Sym4 ⊇ mk4 ↦ mkA`，标记**保守**（L53 §6 的样板）。**不用改** |
| `deltaEngine6` | 否（只在入口区/间隙跑，那里是 `f6` 的像） | **可沿用 `mapTM` 版**，条件见 §4 |
| `navTM` | 否（只右走，不写符号） | 可沿用（它本来就是 `Sym6` 原生，`navTM_run` 已对 `Sym6` 陈述） |

**这张表就是「划界」的交付**：要重基的是 `copySpan` 一族（本文已做），
`shift` 一族 L53 已用正确基底做过，`deltaEngine6`/`navTM` 在纯区/只走不写，沿用即可。

---

## 4. `K6` 新式子：**没有新式子**

重基不改状态数（`Fintype.card (Fin (3*d+5)) = 3*d+5`，`copySpan6n_states`），
不改步数（`copySpan6n_run_image` 是等式），**也不为「绕锚」付任何额外步数**
（`copyD6` 的控制流与 `copyD` 逐字相同，只改「写什么」不改「转哪个状态」）。

⇒ `K6` 沿用 L68 的账：

```
K6b k w d = (3d+5) + (d+1) + 8 + (3k + (2w+8))
K6b ≤ 11d + 23        (k ≤ d, w ≤ d)          -- K6_rebase_unchanged
```

`deltaEngine6` 若沿用 `mapTM` 版，它的行程 `7w+3` 步必须**不越过第一个 `mkA`**；
这是唯一的附加前提，形式化成一个「reach < 第一个锚的绝对下标」的引理即可（约 20 行，本文件未做，
因为 L68 已把 `deltaEngine6_run` 的落点固定成 `pre.reverse ++ …`，接上 reach 界即可）。

---

## 5. 没做的（诚实标注）+ 最小重基方案与行数估计

**没做 1：`copySpan6n_run_on_layout`（在「字面含锚的带子」上跑）**。
本文件只证到**局部**判据（`copyD6_mkA_iff`：哪个状态吞锚）+ **全局**纯区等式
（`copySpan6n_run_image`）。要把它拼成「带子 `p` 位有 `mkA`，跑完 `mkA` 还在 `p` 位」，
需要**追踪锚位置穿过整个 `run`**。两条可选路线，行数估计：

* **路线 A（`tapeOf` 打洞定位）**：定义一个「带一个洞 `★` 的带子」表示
  `tapeOfWithHole c p`，证 `move` 对它只把洞平移一格、`δ` 不碰洞 ⇔ 状态非写目标状态；
  再用 §3 的判据排除写目标状态落在洞上。**≈ 120–180 行**（主要是 `List` 下标簿记 + `drop/take` 引理）。
* **路线 B（装饰 `run` 等式）**：证 `∀ n, run n (cfg ⊕★@p) = (run n cfg) ⊕★@(p 平移)`，
  前提是「每步若头在 `p` 侧则状态非写目标」。需要「头位置」的显式追踪（`left.length`），
  **≈ 100–150 行**。

**没做 2：`mkB` 的对应判据**。同一套证明，只需先证 `dec6_mkB = none`（5 行）
+ `copyD6_mkB_iff`（10 行，把 `mkA` 换 `mkB`）。**≈ 15 行**。

**没做 3：最终总装 `step6TM_run`**。把
`deltaEngine6`（纯区）+ `copySpan6n`（带锚搬运）+ `shiftTM6`（已有）用 `run_add` 拼起来，
再套 `decLay6_shape` 出配置。**≈ 80–120 行**（主项是 K6 账对齐 + 两个 reach 界）。

**最小重基总成本估计：≈ 220–330 行**（不含已交的 431 行）。
—— 相对「重写 894 行引擎」是两个数量级之差，且**引擎一行都不用碰**。

---

## 6. Gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/UniversalRebase.lean > /tmp/l70.log 2>&1; echo EXIT=$?
EXIT=0
```

日志仅含 `if_pos/if_neg/dif_pos/dif_neg` 的**弃用警告**（Lean 4.35 起改名 `ite_eq_*`/`dite_eq_*`），
无 error、无 sorry、无 axiom。
