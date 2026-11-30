# L174 · `step6` 选择段：判据 + 帧引理 + 右支接线

**文件**：`PvsNP/UniversalStep6Select.lean`（新文件，不改任何已存在 `.lean`）
**门**：`nice -n 10 lake env lean PvsNP/UniversalStep6Select.lean` → **EXIT=0**
（`#print axioms` 全条只有 `propext, Classical.choice, Quot.sound`；零 sorry/admit/新 axiom）

依赖：`PvsNP/UniversalStep6AssembleL169.lean`（先补了它的 olean：
`lean -o .lake/build/lib/lean/PvsNP/UniversalStep6AssembleL169.olean PvsNP/UniversalStep6AssembleL169.lean`，EXIT=0）。

---

## §1 判据的**精确形式**（这是本卡的核心结论）

### 先说结论

> **选择不可能由带子局部决定；必须由 δ 引擎算出的方向标签（状态空间里的 summand）决定。**
> 带子侧只需要**帧保持**，不需要判据。

### 精确陈述

三条 `_run` 的入口（L169，逐字）：

| 支 | 入口状态 | 入口带子 |
|---|---|---|
| 右 | `Sum.inl (Sum.inl (Sum.inl ⟨0⟩))` | `⟨bs ++ (mkA :: rest), b, mkB :: p0⟩` |
| 左 | `Sum.inr (Sum.inl (Sum.inl (Sum.inl ⟨0⟩)))` | `⟨mkA :: p0, b, bs ++ (mkB :: rest)⟩` |
| stay | `Sum.inr (Sum.inr (Sum.inl (DSt.go1 0)))` | `⟨pre.map f6, f6 (some true), (bits…).tail.map f6 ++ f6 none :: post.map f6⟩` |

**候选判据（局部版 `nearTag`，只看头格左右各一格，右邻优先）**：
右邻 = `mkB` ⇒ 右；否则左邻 = `mkA` ⇒ 左；否则 stay。

### 机检结果

* `nearTag_right_entry`：右支入口带形（`bs` 任意）⇒ 恒返回 `rightT`。✔（右邻就是 `mkB`）
* `nearTag_stay_entry`：stay 入口带形 ⇒ 恒返回 `stayT`。✔（带子全是 `f6` 像，`f6` 像 ≠ `mkA/mkB`，
  `map_f6_head_ne_mkA/mkB` + `f6_ne_mkB`）
* **`nearTag_left_misfire`：左支入口且 `bs = []` ⇒ 返回 `rightT`（判错）。** ✘
* **`select_tape_ambiguous`：两支入口带形族在 `bs = []` 时是同一个三元组**
  `⟨mkA :: p0, b, mkB :: rest⟩`（右支取 `rest := p0`，左支取 `p0 := p0`）。✘

⇒ **局部判据被证否**（不是「还没证」，是「不可能对」）：`bs = []` 时左右入口**带子逐字相同**，
任何只读带子的机器都会在这一点上无从区分。因此：

**判据 = `Step6Dir`（δ 引擎的 dst 分量），写在状态里；带子只负责帧。**
这也解释了为什么 L169 把三支放在**状态空间的三个 summand**——那个 summand 就是判据的载体。

### 推论（对上游的接口要求）

δ 引擎的输出必须**多带一个 3 值方向标签**（或直接落在三个 summand 之一）。若上游只给「解码后的
整步配置」而不带标签，则选择段**不可实现**（上面的证否定理）。这不是实现细节，是硬约束。

---

## §2 帧引理（L129 老账：块边界在带上不可见，靠状态里计数走）

`TM.move` 在右端空白处**写空白**（`[]` 分支），所以「右边还有几格」必须由状态计数器保证。
机检两条：

| 机器 | 状态空间 | 走的路线 | 前提 | 结论 |
|---|---|---|---|---|
| `walkTM` | `Fin 3` | 右 1 → 左 1（2 步） | 右邻非空 `b :: r'` | `⟨l,a,b::r'⟩` 逐字复原，状态 0→2（`walkTM_frame_parts`, `walkTM_frame`） |
| `walk2TM` | `Fin 5`（`col` 计数 0→1→2→3→4） | 右 2 → 左 2（4 步） | 右边 ≥ 2 格 `b :: c :: r'` | 同上，`walk2TM_frame_parts`, `walk2TM_frame` |

这就是「边界不可见 ⇒ 用 `col` 数着走」的形式化：**帧是免费的，前提（右边至少 k 格）不是**。
带子级的 `tapeOf` 复原也证了（`PvsNP.UnivFinS4.tapeOf`）。

---

## §3 右支：**成了**（机检）

* `selRightTM`（状态空间沿用 `Step6Q k`）：任意态、任意符号一步跳到右支入口态，**带子原地不动**
  （`δ := fun _ a => (selAcc k, a, .stay)`）。
* `selStart_ne_acc` / `selStart_ne_rej` ⇒ `selRight_not_halted`（入口不停机）。
* **`selRight_run_one`**：`run 1 ⟨selStart, l, a, r⟩ = ⟨selAcc, l, a, r⟩`（帧平凡保持）。
* **`selRight_into_right_run`**：`selAcc` 就是 `step6TM_run_right` 的入口态（逐字）
  ⇒ `step6TM.run (K6steps .right w |bs| m) ⟨selAcc, bs ++ mkA::rest, b, mkB::p0⟩` 落右支出口。
* **`selRight_then_run_right`**：`step6TM.run K6steps (selRightTM.run 1 ⟨selStart, 带子⟩)` = 右支出口。

**步数账**：选择 1 步 + 右支 `K6steps .right w |bs| m`（= `2|bs|+m+7`）。
**状态账**：选择段占 1 个状态（`selStart`）；`K6b` 的状态预算里已预留 `+2`，够。

---

## §4 另两支的行数估计（下一步）

| 支 | 要写什么 | 估计行数 |
|---|---|---|
| 左 | `selLeftTM`（同 `selRightTM`，入口态换 `Sum.inr (Sum.inl (Sum.inl (Sum.inl ⟨0⟩)))`，带子 `⟨mkA::p0, b, bs++(mkB::rest)⟩`）+ `selLeft_into_left_run` + `selLeft_then_run_left` | **≈ 45 行**（纯镜像复制 §3，`step6TM_run_left` 的假设逐字照搬） |
| stay | `selStayTM`（入口态 `Sum.inr (Sum.inr (Sum.inl (DSt.go1 0)))`）+ 带子形状桥（`stayEntry_shape` 已存在，直接 rw）+ 三条 `EntFits`/`hq`/`ha` 假设搬运 + `selStay_into_stay_run` | **≈ 60 行**（多一层 `cfgSym`/`engStart` 形状，但 `stayEntry_shape` 机检过，只是搬运） |

三支合计再加一个「按标签派发」的 `selTM`（`match dir with .stay/.right/.left`，参照 `step6NoHalt` 的写法）：**≈ 25 行**。
⇒ 收口 `step6_sel_run`（一条，`dir` 参数化）总共 **≈ 130 行**。

---

## §5 踩坑

* `Sum` 的嵌套层次极易写错：`Step6Q k = WireQ ⊕ (WireQ ⊕ …)`，`WireQ = (Fin 10 ⊕ ℕ×ℕ) ⊕ Fin 2`，
  所以 **WireQ 的 `Fin 2` 分量要用 `Sum.inr`（不是 `Sum.inl (Sum.inr …)`）**；
  我第一版多写了一层 `Sum.inl`，`0` 被推断成 `ℕ × ℕ`，报错信息里的 `↑↑0` 就是它。
* `walkTM_frame_parts` 带参数，**不能**写 `walkTM_frame_parts.1`——要先 `obtain ⟨h1,h2,h3,-⟩ := …`。
* `tapeOf` 要先 `simp only [PvsNP.UnivFinS4.tapeOf, h1, h2, h3]`，直接 `rw` 找不到投影。
* `List.head?_append` 是**等式**不是 iff，`rcases` 不动它；按 `bsbits` 分情况更省事。
* `if_neg` 在本版已 deprecated（建议 `ite_eq_right`），但能用，只是 warning。

---

## §6 复跑

```
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
nice -n 10 lake env lean PvsNP/UniversalStep6Select.lean; echo EXIT=$?
```
