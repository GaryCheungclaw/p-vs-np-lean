# NOTES D38：`rmR` + `rm_exit_avoid` + 整趟拼到相五块首 `65+c+n`

验证（零 sorry / 零 admit；未改任何已存在 `.lean`）：
```
export PATH=$HOME/.elan/bin:$PATH
lake env lean PvsNP/SingleFull3.lean                                → EXIT=0
lake env lean -o .lake/build/lib/lean/PvsNP/SingleFull3.olean PvsNP/SingleFull3.lean → EXIT=0
```
公理（`#print axioms`）：
`rm_exit_avoid` / `rmR_run_eq` = `[propext, Quot.sound]`；
`phase2_run3` / `phase3_run3` / `phase4_run3` / `singleTM3_upto_65` = `[propext, Classical.choice, Quot.sound]`。

新文件：`PvsNP/SingleFull3.lean`。前一棒：`NOTES_D37_S3.md`。

## 1. 成了什么

| 件 | 内容 | 状态 |
|---|---|---|
| **`rmRδ` / `rmR`** | `rmδ` 但在 `0` 上输出 `1`；`accept := 1000+c`、`reject := 1001+c` | ✅ |
| `rmR_zero` / `rmR_eq` | `δ 0 g = (1,g,stay)`；`q ≠ 0` 时 `= rmδ` | ✅ |
| `rmRδ_lt` / `rmR_run_le` / `rmR_ne_acc` | 状态全程 `≤ 11+c`、永不进 accept/reject | ✅ |
| **`rm_exit_avoid`** | `roundMove` 在 `roundMoveSteps an c` 步之前状态 `≠ 0` | ✅ |
| 四个「部分 run」 | `scan_part`（`k≤an` 恒 `9`）/ `emit_part`（`10+k`）/ `approach_part`（`k≥1` 恒 `11+c`）/ `back_part`（`k≤an+1` 恒 `11+c`） | ✅ |
| `rmδ_ge_or_zero` / `rm_run_ne12` | 相内状态 `≥9` 或 `0`；从 `9` 出发永不进 `1`/`2` | ✅ |
| `rmR_step_mk` / `rmR_run_eq` | **`rmR` 的 run = `roundMove` 的 run**（`j ≤ steps`，靠 `rm_exit_avoid`） | ✅ |
| `singleTM3_step_31` | 全局 `31 → 32` 一步 | ✅ |
| `phase2_shift` / `phase2_run3` | 相二分段式；`singleTM3` 跑 `steps+1` 步到 `32` | ✅ |
| `step_switch32` / `switch32_3` | `32 → 43+c` | ✅ |
| `phase3_shift` / `phase3_exit2` / `phase3_run3` | `addU` 段（`43+c → 52+c`），用现成 `addU_hsafe` | ✅ |
| `step52_2` / `switch52_3` | `52+c → 62+c` | ✅ |
| `phase4_shift` / `phase4_exit2` / `phase4_run3` | `rm2` 段（`62+c → 53+c → 54+c → 65+c+n`） | ✅ |
| **`singleTM3_upto_65`** | 整趟四相，显式步数，到相五块首 `65+c+n` | ✅ |

`singleTM3_upto_65` 的步数与出口（`P' := replicate (a+b) hz ++ L`）：

```
k = (mulSteps a b + 1) + (roundMoveSteps (a*b) c + 1) + 1 + addSteps (a*b) c
      + 1 + (roundMoveSteps (a*b + c) n + 2)
entry a b L  ──k步──▶
  cfH (65+c+n) (hz :: hz :: P') (hw^(a*b+c) ++ hx :: (hw^n ++ [hz]))
```

## 2. 🔴 与 D37 §3.1 的两处**订正**（都是真错，不是口味）

1. **`accept := 999 / reject := 998` 会撞上**：`rmδ` 的输出能到 `11+c`，
   `c ≥ 988` 时 `11+c = 999`，`hsafe` 就不白了。改成 `1000+c / 1001+c` 后
   `11+c < 1000+c` 对**所有** `c` 成立（`rmR_ne_acc` 无条件）。
2. **相二不需要「`rmR` 版本的单机移位」**：D37 §3.3 想用 `run_shift2_lt_cfH` 套 `rmR`，
   但那条引理是 `singleTM2` 的（`hδ` 谈的是 `singleδ2`）。更省的路是
   *`rmR_run_eq` + `run_agree`*：
   `rmR` 的 run 与 `roundMove` 逐字相同（`rm_exit_avoid`），
   而 `singleTM3` 与 `singleTM2` 在块内（状态 `[40, 43+c)`）同步（`run_agree`）。
   于是相二/相四都只是「`phase_shift`（`singleTM2` 的分段移位）+ `run_agree` + 末端一步换相」。

## 3. 🔴 精确剩余（下一棒照这个做）

### 3.1 只差相五（`crossTM`，块 `[65+c+n, 70+c+n)`）
入口（`singleTM3_upto_65` 的出口）：
```
左带 = hz :: hz :: (hz^(a+b) ++ L)        读头 = hw
右带 = hw^(a*b+c) ++ hx :: (hw^n ++ [hz])
```
`CrossAll.crossAll_run` 要的入口（`D29 NOTES §4` 早就点过，本轮再次机器核对）：
```
⟨0, hz :: hz :: (K ++ (hw^c ++ L)), hd, T⟩，  hd ∉ {hk1, hz, hw}， L ≠ []
```
差三处，**逐字对**：
1. 读头 `hd` 我们现在是 `hw`（`crossAll_run` 明确不许 `hw`）；
2. `hw^c` 块得在左带（`K ++ hw^c ++ L` 在 `left`），我们现在在右带；
3. `K` 必须全是 `hz`（我们左带里的 `hz` 段是 `hz^(a+b)`，是对的位置，但没有 `hw` 块的缺口）。

⇒ 必须**先定「顺序」**（`cross` 放在模板重发**之前**？）或补一台**桥机**
（右移一格把 `hw` 让开 + 把 `hw^(a*b+c)` 收进左带 + 换锚）。
定了之后：`crossAll_run` → 状态 `4` → `lift` 一步到 `70+c+n`（halt），
`singleTM3_run` 的步数就是 `singleTM3_upto_65` 的 `k` 加上 `crossAll_steps` + 1。

### 3.2 没有任何其它欠账
相一/二/三/四 + 全部相接都已在 `singleTM3` 上闭合；`rm_exit_avoid` 已不再需要
「`31 → 43+c` 块首换相」那条老路（那是 D37 §2 的备选，本轮走的是 `rmR`）。

## 4. 踩坑（本轮，省下一棒的时间）

1. **`cases hd : e with` 对 `e` 是表达式时**会把目标里的 `e` 换成构造子，但**不会**改
   其它假设里的同一个项 ⇒ 想用假设（如 `ih`）就得先把 fvar 列出来，或改用
   「在 `⟨⟩` 形态上证明」：`mk`-形态（`⟨q,l,a,r⟩`）里 `.state`/`.head` 是 **rfl** 可约的，
   `cfH` 形态里要 `cfH_state`，`omega` 看不到投影。**所有「一步」引理都写成 `⟨⟩` 形态**。
2. `run (k+1) x` **不是** `run k (step x)` 的语法实例（定义是 `run (n+1) c = run n (step c)`，
   但 `k+1` 展开成 `Nat.succ k` 之后 `show` 有时匹配不上）⇒ 用
   `TM.run_add (m := k)` 把 `run (k+1)` 拆成 `run 1 (run k ·)`，再用 `run_one`。
3. `run_shift2_lt_cfH` 传给 `o := 43+c, q := 0` 时 LHS 是 `cfH (43+c+0)`，
   与想要的 `cfH (43+c)` **不是**语法同一项 ⇒ `rw [show 43+c+0 = 43+c from by omega] at h`。
4. `phase_exit` 里的 `⟨o+9, run.left, run.head, run.right⟩ = cfH (o+9) L R`：
   先 `cases` 那条右带列表，再 `rw [cfH_state, cfH_left, show o+9 = ...]`，`rfl` 收尾。
   （`phase3_exit2` 就是这么写的。）
5. `split_ifs`/`split` 收尾用 `simp_all <;> omega`（`left; rfl` 在 `simp only` 已经把它
   化成 `True` 时会报「no goals」，很费时间）。
