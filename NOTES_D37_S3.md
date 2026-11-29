# NOTES D37：`singleδ3`（过路换相）＋ 相一移植 —— D36「31 卡死」已修

验证（零 sorry / 零 admit）：
```
export PATH=$HOME/.elan/bin:$PATH
lake env lean PvsNP/SingleFull2.lean   → EXIT=0
lake env lean -o .lake/build/lib/lean/PvsNP/SingleFull2.olean PvsNP/SingleFull2.lean  → EXIT=0
```
未改任何已存在 `.lean`。新文件 `PvsNP/SingleFull2.lean`。

## 1. 成了什么

| 件 | 内容 | 状态 |
|---|---|---|
| `singleδ3` | `singleδ2` + 两条**过路换相**：`31 ↦ 32`、`53+c ↦ 54+c` | ✅ |
| `singleTM3` | `{ singleTM2 n c with δ := singleδ3 n c }`（accept/reject/blank 全同） | ✅ |
| `singleδ3_eq` | 除 `31`、`53+c` 外逐条相等（`if_neg`×2） | ✅ |
| `switch_31_3` / `switch_53_3` | 两条换相的字面值 | ✅ |
| `step_agree` / `run_agree` | 状态不碰 `{31, 53+c}` ⟹ 两机同步（逐段逐字） | ✅ |
| `phase1_shift` | `singleTM2.run j (entry a b L)`（`j ≤ mulSteps`）= `mulU.run j` 逐字（D36 `phase1_run` 的开区间推广） | ✅ |
| `phase1_lt` | 相一沿途状态 `< 31` | ✅ |
| **`phase1_run3` / `phase1_exit3`** | 相一（`singleTM3`）：`mulSteps a b` 步 → `cfH 9 (hz^(a+b+1) ++ L) (hw^(a*b) ++ [hz])` | ✅ |
| **`switch9_3`** | 相接一步 `9 → 40`（`singleTM3`） | ✅ |
| **`singleTM3_upto_40`** | 整趟到相二块首：`mulSteps + 1` 步 → `cfH 40 (hz :: hz^(a+b) ++ L) (hw^(a*b) ++ [hz])` | ✅ |
| `not_stuck_31` | `(singleδ3 n c 31 g).1 ≠ 31` —— D36 的不动点没了 | ✅ |
| `decide_pass31` / `decide_pass53` / `decide_31_to_44` | 小例：`31→32`、`53+c→54+c`、`31→32→43+c`（`c=1`） | ✅ |

⇒ **拼到第 2 相入口（块首 `40`）为止是完整的、可编译的。第 2 相内部（`rm1`）未拼。**

## 2. 🔑 为什么是「过路换相」而不是 D36 §3.1 的 `31 → 43+c`

`run_shift2_lt` 的 `hδ` 是
`∀ q, o+q < bnd → singleδ n c (o+q) g = (o + (M.δ q g).1, …)`
——**在块首 `q = 0`（全局 `31`）上也要求成立**。若把 `31` 直接改成 `→ 43+c`，
则 `q = 0` 处 LHS = `43+c` 而 RHS = `31 + (rmδ 0).1 = 31` ⇒ **永不可证**，
必须另外证「`roundMove` 途中不提前落在状态 `0`」（= 重新分析 `roundMove` 的 tape，很贵）。

改成**过路**：`31 ↦ 32 = 31 + 1`。只要子机在 `0` 上输出 `1`，`q = 0` 处自动成立，
**不需要任何回避引理**。同理 `53+c ↦ 54+c = 53+c+1`。
两条都落到 `singleδ2` 现成的换相点（`32 → 43+c`、`54+c → 65+c+n`）上，接线零成本。

## 3. 🔴 精确剩余（下一棒照这个做）

### 3.1 子机 `rmR`（4 行）
```lean
def rmRδ (c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then (1, g, Dir.stay) else PvsNP.RoundMove.rmδ c q g
def rmR (c : ℕ) : TM ℕ ΓH :=
  { PvsNP.RoundMove.roundMove c with δ := rmRδ c, accept := 999, reject := 998 }
```
`accept = 999 / reject = 998` 是**故意**的：`hsafe`（`≠accept ∧ ≠reject`）变成白给，
不引入任何「提前出口」义务；子机的状态最多 `12+c`，撞不上 `999`。

### 3.2 唯一缺的引理（相二、相四共两条）
```lean
theorem rm_exit_avoid (c an : ℕ) (P' : List ΓH) :
    ∀ j, j < PvsNP.RoundMove.roundMoveSteps an c →
      ((PvsNP.RoundMove.roundMove c).run j
        (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))).state ≠ 0
```
（「`roundMove` 不提前落到出口态 `0`」——它自己的 `roundMove_run` 出口就是 `0`，
所以等价于「第 `roundMoveSteps` 步才到 `0`」。）
有了它：`rmR.run m = roundMove.run m`（`m = roundMoveSteps`，只差 `0` 上的 δ），
于是 `rmR.run (m+1)` 的出口 = `roundMove_run` 的 tape 形 + 状态 `1`。

证明路线（`RoundMove.lean` 现成的四个相都能直接用，因为相内状态全 `≥ 9`，`rmRδ = rmδ`）：
`scan_phase`（`an+1` 步，状态 `9`，末 `10`）→ `emit_gen/emit_run`（`c` 步，状态 `10..10+c`）
→ `approach_pos/zero`（`c+1` 步，状态 `11+c`）→ `back_hx_hz`（`an+2` 步，状态 `11+c`，末步 `→0`）。
即：对 `j < m` 按 `j` 落在哪段做 `by_cases` + `TM.run_add` 拆段，各段用对应的相引理
（`walkR_rep` / `emit_gen` / `walkL_hw` 都是**参数化**的，取任意长度都行）⇒ 状态 `≥ 9`。

### 3.3 相二 / 相四（各 ~30 行，形如下）
```lean
theorem phase2_run3 (n c a b) (ha : 1 ≤ a) (hb : 1 ≤ b) (L) :
    (singleTM3 n c).run (RoundMove.roundMoveSteps (a*b) c + 1)
        (cfH 40 (hz :: (List.replicate (a+b) hz ++ L)) (List.replicate (a*b) hw ++ [hz]))
      = cfH (43 + c) (hz :: (List.replicate (a+b) hz ++ L)) hw
          (List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])) := by
  -- run_shift2_lt_cfH (rmR c) rfl n c 31 (43+c) hbnd hδ hbd (k := steps+1) …
  -- hδ: q = 0 用 switch_31_3 + rmRδ 的 (1,…)；q ≠ 0 用 step_rm1_2（`singleδ3 = singleδ2`）
  -- hbd: 子机输出 ≤ 11+c ⟹ 31 + 11+c = 42+c < 43+c（`to_add` 后 omega）
  -- hsafe: rmR 的 accept/reject = 999/998 ⟹ 只需状态 < 43+c（run_state_lt 的 `≤ 12+c`）
  -- 末态: 子机状态 1 ⟹ 全局 32，再一步 `singleδ2` 的 `32 → 43+c`（`switch_rm1_2`）
```
相四（`rm2`）同形，把 `31↦53+c`、`43+c↦65+c+n`、`a*b ↦ a*b`（`roundMove n`）换掉即可。

### 3.4 相三 / 相五 / 整趟
* 相三 `addU`：`run_agree` + `phase1_shift` 的同款（`addUΔ_lt` 已有；`o = 43+c`，块内不碰 `31`/`53+c`）。
* 相五 `crossTM`：`[65+c+n, 70+c+n)`，只有 `c+n ≥ 3` 时才可能挨着 `53+c`，需 `omega` 一条 `≠`。
* `singleTM3_run`：`mulSteps + 1 + (roundMoveSteps + 1) + addU 段 + (roundMoveSteps + 1) + cross 段`。

## 4. 踩坑（本轮）

1. **`run_shift2_lt` 的 `hδ` 含块首 `q = 0`** ⇒ 「在块首换相」在移位框架里**不可证**；必须过路（块首照走子机 δ）。这是 D36 §3.1 建议的实际障碍。
2. `simp only [TM.step]` 之后 `δ` 是投影 `(singleTM3 n c).6`，`rw [singleδ3_eq …]` 匹配不上 ⇒ 先 `change` 成显式 `singleδ3 n c q a` 再 `rw`。
3. `split_ifs` 之后的 `M.move` 两侧**字面相同但仍要显式 `rfl`**（`rw` 不闭合）。
4. `rw [h, RoundMove.cfH_state]`：`h` 之后状态已经是 `0 + x`，`cfH_state` 的 pattern 不在了 ⇒ 用 `rw [h]; simp`。
5. 手写 `decide` 的 tape 形状容易猜错（我按 `phase2_run` 的入口猜 `⟨40,[hz,hz,hz],hw,[hw,hz]⟩`，`decide` 判假）⇒ 小例只写单步/两步，整趟例用已有定理推。
6. `calc` 里 `TM.run_add (m := 1)` 之后还要一个 `rfl`（`run 1 = step` 是 rfl，但 `rw` 之后位置变了）；四段 `calc` 比一串 `rw` 稳。
