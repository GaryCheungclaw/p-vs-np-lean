# L113 · S10 的 `dir = left` 到底要不要「同物理框内块右移」？

日期：2026-11-30 · 判断 + 交付：`PvsNP/UniversalShiftSameFrame.lean`（**161 行**，`EXIT=0`）
`import PvsNP.UniversalShiftRight`；不改任何已存在 `.lean`。
gate：`lake env lean PvsNP/UniversalShiftSameFrame.lean` → `EXIT=0`（仅 mathlib 本地改动 warning）。
`#print axioms`：
* `shiftRightSameFrame_run` → `[propext, Classical.choice, Quot.sound]`
* `shiftRightSameFrame_run_map` → `[propext, Classical.choice, Quot.sound]`

---

## §0 出口判词

| 问题 | 答 |
|---|---|
| S10 的 `dir = left` 分支需要哪一版右移？ | **必须同框右移**（`mkA 左 / mkB 右`） |
| `asymShiftR`（L112 逐字镜像）够用吗？ | ❌ **不够**：它把物理框翻成 `mkB 左 / mkA 右`，给不了同框右移 |
| 要不要另造？ | ✅ **已造**：`shiftRightSameFrame`（161 行，`EXIT=0`，零 sorry） |
| 造价 | 实测 **161 行**（判断估 ≤300 → 达标；实际远低，见 §3） |

---

## §1 判断依据（引具体行）

### 1.1 `dir = left` 分支逐字要什么（S6）

`NOTES_L101_STEP6.md:77`（S6 行，逐字复制）：

> | S6 | `dir = left` 镜像移位 | `newright = sym :: R`、`newleft = L.tail`、`newhead = L[0]` | … |

这里 `R`/`L` 是**解码后**模拟机配置的 `.right`/`.left` 段（`decLay6` 解出的 `Cfg`）。

### 1.2 物理布局：`R` 段夹在哪两个锚之间

`PvsNP/UniversalIsolate.lean:53-56`（`layOf6`/`layIso6` 注释，逐字）：

> `layOf6 = [入口 5w][间隙 d-5w] mkA [目标 5w] mkA [R] mkB [L] mkB`（前缀长 `d`）。

从左到右锚序：`mkA, mkA, mkB, mkB`。所以：

* 物理 **`R` 段**：左邻**第二个 `mkA`**、右邻**第一个 `mkB`** ⇒ **框 = `mkA 左 / mkB 右`**。
* 物理 **`L` 段**：夹在第一个 `mkB` 与末 `mkB` 之间。

### 1.3 `dir = left` 在物理带上 = `R` 段右移一格（同框内）

`newright = sym :: R`：`R` 段**前端新增 `sym`**。`R` 段前端是紧贴**第二个 `mkA`** 的那侧，
故物理动作 = 在第二个 `mkA` 右侧插入 `sym`、把 `R` 的格子整体**向右挪一格**（让位给 `sym`，
朝第一个 `mkB` 方向）。

逐字前后对照（物理带局部，`R = R0 :: R1 … Rk`）：

```
前：  … mkA, R0, R1, …, Rk, mkB, L0, L1, …, mkB
后：  … mkA, sym, R0, R1, …, Rk, mkB, L1, …, mkB
（L0 被 S7 的 sym 字段吸收 —— `newhead = L[0]`）
```

⇒ **`R` 块在 `mkA(左) / mkB(右)` 这一物理框内右移一格**。这是 S6「镜像移位」的几何真相。

### 1.4 为什么 `asymShiftR` 顶不了

`NOTES_L112_SHIFTR.md:79-92`（逐字要点）：

> * `asymShift` 在 `mkA 左 / mkB 右` 的框里「先右扫、再左搬」→ 块**左移**。
> * 把它逐字镜像，得到的是「先左扫、再右搬」的机器；但物理框**整体被翻了**——
>   新机器的「左锚」是 `mkB`、「右锚」是 `mkA`。
> * 镜像机作用在 `rest…mkB | 块 | mkA…p0` 上，把块**向 `mkA`（右）**移一格。
>   **它不在 `mkA 左 / mkB 右` 的框里工作。**

即 `asymShiftR` 的右移发生在**翻面后的** `mkB 左 / mkA 右` 框里。S6 需要的是**未翻面**的
`mkA 左 / mkB 右` 框。两者锚序相反，`asymShiftR` **不能**直接顶上。

（能否「整带取逆 → 跑 `asymShiftR` → 再取逆」绕过？——`decLay6` 的入口块固定在带子**左端**
`prefix` 之后，整带取逆会把入口块挪到右端、并翻转 `R`/`L` 的角色，不满足 `decLay6` 的骨架假设；
S10 全程不取逆。故无廉价绕过，直接另造同框机最干净。）

**结论：必须同框右移，须另造 `shiftRightSameFrame`。**

---

## §2 交付：`shiftRightSameFrame`（同框右移机）

### 2.1 构造（沿 `mapTM` 抬升，**零重抄**）

* `σ := Equiv.swap mkA mkB`（锚交换置换，其余符号不动；**对合** `σ∘σ = id`）。
* `shiftRightSameFrame := PvsNP.UnivFinS6.mapTM σ σ asymShiftR`。

直觉：把 `asymShiftR` 的字母表沿 `σ` 改名——机器「看到的 `mkB`」其实是 `mkA`、「看到的 `mkA`」
其实是 `mkB`；于是它**扫左停 `mkA`、搬右停 `mkB`**，正好在 `mkA 左 / mkB 右` 框内把块右移一格。

`mapTM_run`（`UniversalFinS6:158`）一次给出 `run` 引理（`shiftRightSameFrame_run_map`），
**步数 `2|bs|+4` 与 `asymShift`/`asymShiftR` 完全相同**（`mapTM` 不改控制流）。

### 2.2 主定理（落到**原始带子**，外层 `rest/p0` 原样）

```
shiftRightSameFrame.run (2|bs|+4)
    ⟨0, bs ++ (mkA :: rest), b, mkB :: p0⟩
  = ⟨8, (bs ++ [z0]).tailD [] ++ (mkA :: rest),
      (bs ++ [z0]).headD z0, mkB :: p0⟩
  （前提：b、bs 全体 ≠ mkA 且 ≠ mkB —— 与 asymShift_run / asymShiftR_run 同一组）
```

与 `asymShiftR_run`（L112 §2）**逐字同式**，唯一差别：框里 `mkA`/`mkB` 的**位置对调**——

| 机 | 输入框（左 / 右） | 块动作 |
|---|---|---|
| `asymShiftR`（L112） | `mkB` / `mkA` | 右移（翻面框） |
| **`shiftRightSameFrame`（本卡）** | **`mkA` / `mkB`** | **右移（同框）** ✅ S6 要的这版 |

`run_map`（`σ`-像形式）与 `run`（原始带子形式）都机检，`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。

### 2.3 关键实现点（给后续复用）

`mapTM_run` 给的是 `cfgSym σ` 形式（外层 `rest`/`p0` 会被 `σ` 映到）。要落回**原始带子**，
本卡做了两件事（`shiftRightSameFrame_run` 证明内）：

* 输入侧 `hin`：`(bs.map σ, σ b, (p0.map σ).map σ)` 归约回 `(bs, b, p0)` —— 用 `map_σ_eq_self`
  （无锚列表 `map σ = id`，因 `b`/`bs` 无锚）+ `map_σσ`（`σ` 对合）+ `σ_mkA/σ_mkB`。
* 输出侧 `hout`：`((bs++[z0]).tailD []).map σ`、`σ((bs++[z0]).headD z0)` 归约回本身 —— 用
  `map_σ_tailD` / `σ_headD`（`bs++[z0]` 无锚，`z0` 非锚）。

⇒ 外层 `rest`/`p0` **原封不动**（正是 S10 需要的：移位窗口两侧的 `L`/目标块等含锚，不能 `σ`）。

---

## §3 造价说明

判断阶段估「同框右移 ≤300 行 / 约 120–160 行」。实测 **161 行**（含文档注释），核心证明：
`σ` 5 条引理（~25 行）+ `mapTM` 抬升（`run_map` 2 行）+ 4 条列表簿记引理（~30 行）+ 主定理（~30 行）。
比「手抄 `asymShift` 的 scan/carry/back 四条 run 引理（~200 行）」省一半以上，因**复用 L112 的
`asymShiftR_run` + `mapTM_run`**，只做锚改名与列表归约。

---

## §4 给 S10 的接口一句话

`dir = left` 分支用 **`shiftRightSameFrame`**（不是 `asymShiftR`）：

```
shiftRightSameFrame.run (2|bs|+4) ⟨0, bs ++ (mkA :: rest), b, mkB :: p0⟩
  = ⟨8, (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩
```

它就在 `layIso6` 的 `… mkA :: [R] ++ mkB …` 那个 `mkA 左 / mkB 右` 框里把 `R` 块右移一格，
落点骨架与 `decLay6` 兼容（外层锚/目标块不动）。

---

## §5 交叉引用

* `PvsNP/UniversalShiftSameFrame.lean`（本卡）：`σ`、`shiftRightSameFrame`、
  `shiftRightSameFrame_run_map`、`shiftRightSameFrame_run`、`shiftRightSameFrame_steps`。
* `PvsNP/UniversalShiftRight.lean`（L112）：`asymShiftR`、`asymShiftR_run`、`TM.mirror_run`。
* `PvsNP/UniversalShiftAsym.lean`（L97）：`asymShift`、`asymShift_run`、`z0`。
* `PvsNP/UniversalFinS6.lean:96/158`：`mapTM`、`mapTM_run`（本卡复用的抬升工具）。
* `PvsNP/UniversalIsolate.lean:53-70`：`layOf6`/`layIso6`（`R` 段框 = `mkA 左 / mkB 右`）。
* `NOTES_L101_STEP6.md:77`（S6 逐字要求）、`NOTES_L112_SHIFTR.md:74-95`（§3 框翻面警告）。
