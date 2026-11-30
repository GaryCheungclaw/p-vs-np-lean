# L169 · `step6TM_run` 总装（一台机、三分支）

**文件**：`PvsNP/UniversalStep6AssembleL169.lean`（新文件）
**门**：`nice -n 10 lake env lean PvsNP/UniversalStep6AssembleL169.lean` → **EXIT=0**，零 sorry / 零 admit / 零新 axiom
（`#print axioms` 全条只有 `propext, Classical.choice, Quot.sound`）

> ⚠️ **文件名**：任务写的是 `PvsNP/UniversalStep6Assemble.lean`，但那个文件 **L101 已占用**
> （`step6TM_run` 第一次总装 + 一条「投影 lift 就够用是假的」的机检证否）。
> 按红线「不改任何已存在 `.lean`」，本次交付放在 `UniversalStep6AssembleL169.lean`。

---

## §1 交付清单

| 名 | 内容 |
|---|---|
| `step6TM` | **一台机器**，状态空间 `Step6Q k = WireQ ⊕ (WireQ ⊕ (DSt k ⊕ Fin 2))` |
| `move_lift` / `lift_step` / `lift_run` | 通用「嵌入模拟」三件套（零专用假设） |
| **`step6TM_run_stay`** | `7w+5` 步，出 `⟨inr 1, bits(e')ᵀ ++ pre, mkA, post⟩` |
| **`step6TM_run_right`** | `2\|bs\|+m+7` 步，出 `⟨inr 1, c₂.left, mkA, c₂.right⟩` |
| **`step6TM_run_left`** | `2\|bs\|+m+7` 步，出 `⟨inr 1, c₂.left, mkA, c₂.right⟩` |
| `step6TM_no_halt_{stay,right,left}` | 三支**沿途不停机**（都在 `K6steps dir w L m` 步内） |
| `step6TM_run_tape_{stay,right,left}` | 带子形：stay = `preᵀ ++ bits(e')ᵀ ++ mkA :: post`；右/左 = `c₂.leftᵀ ++ mkA :: c₂.right` |
| `step6TM_steps_le` | 三支统一 `K6steps ≤ 14d+11`（`w ≤ d`、`\|bs\| ≤ d`、`m ≤ 12w+4`） |

---

## §2 三支拼上没有？——**全部拼上**，入口/出口逐字对得上

* **stay**：`stay_branch_closed`（`UniversalStayClosed:68`）的入口
  `⟨inl (DSt.go1 0), L, f6(some true), tail.map f6 ++ f6 none :: rest⟩`
  ⇔ 我们的入口取 `L := pre.map f6`、`rest := post.map f6`，与
  `cfgSym f6 (engStart w U q a d0 pre post none)` **逐字**相等（`stayEntry_ea6`，`simp [cfgSym, engStart, List.map_append]`）。
  不停机用 `stay_no_halt_image`（`UniversalStep6Halt:337`，无条件）。✔
* **右**：`rw6_run`（`UniversalStep6RightWire:212`）入口/出口/步数 `(2|bs|+4)+1+m+1+1`
  = `K6steps .right w |bs| m`（`K6steps_right_eq`）。不停机用 `right_no_halt_uncond`。✔
* **左**：`lw6_run`（`UniversalStep6LeftWire:99`）同上，用 `left_no_halt_uncond`。✔

**拼装手段**：`lift_run`。三支都是「某个分支机 `M` 在 `ι` 像上跑」，`ι` 是 sum 注入；
`hhalt` 单向（`step6TM` 停机 ⇒ 分支机停机）。stay 支的 `hhalt` 是**真的**（接受/拒绝态逐字对齐：
`inr 1` / `inl DSt.haltReject`），右/左支的 `hhalt` **是空真**（`step6TM_halted_{right,left}_false`：
它们的 summand 上永不可能等于接受/拒绝态）。

**步数界**：三支都归到 `K6steps dir w L m`，直接喂 `K6steps_le`（`UniversalStep6Budget:163`）
⇒ `≤ 14d+11`。`11d+25` 是**状态**账（`K6b`+2），不是步数账——`K6steps_not_11d` 已证否。

---

## §3 还差什么（`step6TM_run` 的真缺口，唯一一条）

`step6TM` **靠入口状态落在哪个 summand 来选支**。所以还缺**选择段**：

> 给定解码后的整步配置，读 δ 输出（`stay/right/left` + 新入口块），**把入口摆进正确的 summand**。

这条段本身就拆成两件（前人都已机检指出）：

1. **摆头**：δ 输出落在入口块的某个槽，头要走到块的起点（`UniversalStep6` §5 的 `navTM` 是零件）。
2. **移位 → 重编码之间必须走位段**：`UniversalStep6RightWire` §9 机检证明「移位落点右尾以 `mkB` 开头」
   而「重编码入口头格是 `phi` 像」⇒ **永不相等**（`mkB_ne_phi_true`、`z0_ne_phi_true`）；
   左支同理（`lw6_landing_head_ne_entry_nil`）。

⇒ 这不是「一条引理」的缺口，是**一条机器段 + 它的帧引理**。本卡不硬造。

---

## §4 踩到的坑（后人别再踩）

* **`abbrev` 带参数的类型不参与实例检索**（本版 Lean/mathlib）：`DecidableEq (Step6Q k)` 解析不出来。
* 更怪：**左嵌套 `⊕` 的深嵌套**类型同样解析不出来——
  `(((DSt k ⊕ Fin 2) ⊕ WireQ) ⊕ WireQ)` ✗，而 `WireQ ⊕ (WireQ ⊕ (DSt k ⊕ Fin 2))` ✔
  （纯右嵌套 4 层含两个 `WireQ` 也行）。所以 `Step6Q` 写成**右嵌套**。
* 显式声明 `instance : DecidableEq (Step6Q k)` 会**自环**（实例类型与目标在 unfolding 后合一 → 递归），
  不要写；右嵌套后 `inferInstance` 本来就能过。
* `rw [h]` 用带前提的等式（如归纳假设 `(∀ i < n, …) → a = b`）会**生成前提作子目标**，
  要写 `rw [ih (fun i hi => …)]`。
* `run` 的步数下标若在目标里还是 `K6steps dir …`，`rw [lift_run (n := 展开式)]` 匹配不上；
  先用 `show` 展开（或对 `j` 建 `have`）。

---

## §5 复跑

```
export PATH="$HOME/.elan/bin:$PATH"
nice -n 10 lake env lean PvsNP/UniversalStep6AssembleL169.lean; echo EXIT=$?
```

前置 olean：`UniversalStayClosed.olean` 原来缺，已用
`lean -o .lake/build/lib/lean/PvsNP/UniversalStayClosed.olean PvsNP/UniversalStayClosed.lean` 补上（EXIT=0）。
