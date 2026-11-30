# NOTES_L144_HNH — `step6` 的横向两活：`hnh`（沿途不停机）+ `K6steps`（总步数账）

> 新文件：`PvsNP/UniversalStep6Budget.lean`（不改任何已存在 `.lean`）。
> gate：`lake env lean PvsNP/UniversalStep6Budget.lean` → **EXIT=0**，`#print axioms` 全部
> `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`），`step6_no_halt` 连 axiom 都不依赖。

---

## §1 交付了什么

| 名字 | 内容 | 状态 |
|---|---|---|
| `Step6Dir` | `stay / right / left` 三方向枚举 | ✅ |
| `step6NoHalt` | 派发器：`dir ↦` 对应那支的 `Prop` | ✅（def，rfl） |
| `step6_no_halt` | **抽象派发**：三支 `Prop` + 三proof ⇒ `match dir` | ✅ 证成，零 axiom |
| `StayNoHalt / RightNoHalt / LeftNoHalt` | 三支真实义务（真实机器 + 真实步数，形状抄自各支 `_run` 的入口） | ⏳ 定义（未证，见 §2） |
| `step6_no_halt_concrete` | 真实形状版：三支义务 ⇒ 按 `dir` 派发 | ✅ 证成（吃 §1 的 `step6_no_halt`） |
| `K6steps` | 总步数函数：`stay 7w+5`／`right,left 2L+m+7` | ✅ def |
| `K6steps_stay_eq / _right_eq / _left_eq` | 与 `stayBranch_steps` / `rw6_steps` / `lw6_steps` 恒等 | ✅ |
| `K6steps_le` | **真界**：`w,L ≤ d`、`m ≤ 12w+4` ⇒ `K6steps ≤ 14d + 11` | ✅ |
| `K6steps_not_11d` | **否定**：真实 `m = 12w+4`、`d ≥ 5` ⇒ 步数**达不到** `11d+25` | ✅ |
| `K6b_corrected_le` | 状态账修正：`K6b + 2 ≤ 11d + 25`（`K6b_shift10` 的 `+2` 形） | ✅ |

---

## §2 `step6_no_halt` 成没成？——**接口成了，三支的本体义务还没填**（老实说）

**成了的部分**：`step6_no_halt` / `step6_no_halt_concrete` 是**纯派发**——
`cases dir` 之后取对应那支的 proof。这是「把三支捏成一条」的运，零新数学，机检通过。

**没成的部分（缺口在哪）**：**没有任何一支**真正证出自己的「本支全程不停机」。
现状：

* `stayBranch_wire` 吃 `hEngine`，只交**落点**（`stayBranch_wire_halted` 交「落点已停机」，
  是**末态**，不是「沿途不停」）。
* `rw6_run`（右）/ `lw6_run`（左）都把 `hnh1`（移位段前 `k` 步不停）、`hnh2`（重编码段前 `m`
  步不停）当**假设吃进去**，不产出「整支不停」。
* 仓库里唯一的「沿途不停」是真 lemma `seq_no_halt_phases`（L135），但它**类型受限**
  （`M : TM (Fin 10) Sym6`、`N : TM (ℕ×ℕ) Sym6`），只做**两段**复合；`rw6 = (移.seq 重).seq 锚`
  是三段，且外层 `M` 的状态是 `Fin 10 ⊕ (ℕ×ℕ)`，套不进去。

⇒ 每支要补的是**各段自己的计数不停机引理**（`NOTES_L143_STAY.md` §5 第 6 项的 ⏳）：

| 段 | 要证的 | 现状 |
|---|---|---|
| 引擎相（stay 的 `deltaEngine6` 那半 + `ea6` 补锚相） | `∀ j < 7w+3` 不停 + 补锚 2 步不停 | ⏳ |
| 移位（`shiftRightSameFrame` / `asymShift`） | `∀ j < 2\|bs\|+4` 不停（末步落 `⟨8⟩` 接受） | ⏳ |
| 重编码（`symRecode`） | `∀ i < 12w+4` 不停 | ⏳ |
| 回锚（`wAnchor`，1 步） | `start ≠ accept/reject` ⇒ 跑前不停 | 易，但未落成 lemma |

推荐做法（**不是新数学，是计数**）：用 `PvsNP.TM.not_halted_run_le`（`RunSafe`）——
「端点不停 + `j ≤ n` ⇒ 之前不停」。配上各段的「**倒数一步状态 = 非终止相**」引理
（照 `MulUHsafe.no_halt_upto` 那套），各段 `hnh` 就能机检出。把这三支 `hnh` 填进
`StayNoHalt/RightNoHalt/LeftNoHalt`，`step6_no_halt_concrete` 立即可用。

**一句话**：`step6_no_halt` 的**派发骨架成了**；**三支各自 `hnh` 本体没成**，
缺的是「移位 / 重编码 / 引擎 / 回锚」四条**计数不停机**（非新数学）。

---

## §3 `K6steps` 逐项拆解 + 与 `K6b` 的差别

### 3.1 三支步数（time）

| 支 | 步数 | 出处 |
|---|---|---|
| stay | `7w+3+2 = 7w+5` | `stayBranch_steps` |
| right | `(2\|bs\|+4)+1+m+1+1 = 2\|bs\|+m+7` | `rw6_steps` |
| left | 同上 `2\|bs\|+m+7` | `lw6_steps` |

`m` = 重编码跑多少步；对真实起点=终点落点，`m = 12w+4`（`symRecode_run`，精确）。

### 3.2 真界

`w ≤ d`、`|bs| = L ≤ d`、`m ≤ 12w+4`：

* stay：`7w+5 ≤ 7d+5`
* right/left：`2L+m+7 ≤ 2d+(12w+4)+7 ≤ 2d+12d+11 = 14d+11`

⇒ **任一方向 `K6steps ≤ 14d + 11`**（`K6steps_le`，机检）。

### 3.3 为什么**压不到** `11d + 25`（这是关键纠正）

任务里 `11d+25` 来自 `K6b_shift10`（L135）：`K6b - 8 + 10 ≤ 11d + 25`。
**但 `K6b` 是状态账（state），不是步数账（time）。**

* `K6b = (3d+5) + (d+1) + 8 + (3k + (2w+8))` —— 四项都是**状态数**：
  搬运 `3d+5`、导航 `d+1`、移位 `8`（应 `10`）、引擎 `3k+2w+8`。
* 修正移位 `8→10` 得 `K6b+2 ≤ 11d+25`（`K6b_corrected_le`，机检）。

而 `K6steps` 是**跑多少步**：右/左支 `2d + (12d+4) + 7 = 14d+11`。
要它 `≤ 11d+25` 必须 `3d ≤ 14`，即 `d ≤ 4`；`d ≥ 5` 就破（`K6steps_not_11d`，机检，
`d=5` 时 `81 > 80`）。

⇒ **结论**：`11d+25` 是 `K6b`（状态）的界，**不能**当 `K6steps`（步数）的界。
步数的真界是 **`14d + 11`**。两者相差的量级 = 重编码那 `12w+4` 步（它在状态账里不算时间）。

### 3.4 与 `K6b` 的数值差

`K6b`（旧，少记 2）`≤ 11d+23`（`K6b_le`）；修正 `K6b+2 ≤ 11d+25`（`K6b_shift10` 现值）。
`K6steps`（步数）`≤ 14d+11`。**不是同一个量**，不可直接相减说「差多少」；
唯一有意义的对照是：状态账 `11d+25` vs 步数账 `14d+11`（`d` 的系数大 3，常数小 14）。

---

## §4 一句话回报（给主线）

* `step6_no_halt`：**派发骨架证成**；**三支 `hnh` 本体未证**，缺「移位/重编码/引擎/回锚」四条计数不停机。
* `K6steps` 最终界：**`14d + 11`**（`w,L ≤ d`，`m ≤ 12w+4`）。
* 与 `K6b` 差多少：`11d+25` 是**状态**账（`K6b+2`），**不是步数**；步数压不到 `11d+const`，
  `d ≥ 5` 已机检反例（`K6steps_not_11d`）。
