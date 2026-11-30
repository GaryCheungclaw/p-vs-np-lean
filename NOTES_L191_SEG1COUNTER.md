# NOTES L191 · 段 1 计数器落带（`Seg1CounterLandPending`）

文件：`PvsNP/InterpBSeg1Counter.lean`（新文件；**未改动任何已存在 `.lean`**）
gate：`EXIT=0`，零 `sorry`/`admit`，公理只有 `propext` / `Classical.choice` / `Quot.sound`。

## 结论（最重要的两条）

### 1. `Seg1CounterLandPending` 是 **FALSE**（不是「弱」）

原 Prop（`InterpBSeg1Init.lean` §6）：

```lean
def Seg1CounterLandPending : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (_hP : 0 < P) (hB : 0 < B) (M : OTM (Fin k) (Fin m)),
    ∃ s : TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)),
      ∀ (p : Fin P) (x : List Bool) (N : ℕ),
        ∃ n : ℕ, n ≤ x.length + N + 2
          ∧ ContainsRun (markEmbed ⟨0, hB⟩) N
              ((s.run n (s.init x)).left.reverse ++ head :: right)
```

**反例**：`k = 1, m = 1, P = 1, ki = 0, ctrl = 0, B = 1`。
此时 `stateCount 1 1 0 0 = 1·1 + 0 + 0 = 1` ⇒ 状态集 `Fin 1` 只有**一个**元素
⇒ 任何 `s` 的 `start` 只能等于 `accept`（也等于 `reject`）⇒ `step` 恒等、`run n = id`。
取 `x = []`、`N = 5`：`run` 后带子是 `[blank]`，长 1；而 `ContainsRun mark 5` 要求带长 ≥ 5
（`containsRun_le_length`）。矛盾。见 `seg1CounterLandPending_false`（真证明）。

⚠️ 教训：L189 的 §6 写这个 Prop 时以为「弱」，实际在 `k=1, P=1, ki=ctrl=0` 的
退化点是**假**的。`stateCount ≥ 1` 只在 `k·P ≥ 1` 时成立，`≥ 2` 才是非退化条件。

### 2. 修正版（加一条 `1 < stateCount`）= **真定理**，且已兑现

`Seg1CounterLandPending'`：与原件逐字相同，只多假设 `_hS : 1 < stateCount k P ki ctrl`。
`seg1CounterLandPending'_holds` 把它真证出来：机器 = `appendMarksTM`，`N` 步
（`N ≤ |x| + N + 2` 自动成立）写出 `N` 个 `mark`。

## 交付清单

| 要点 | 兑现 | 名字 |
|---|---|---|
| ① 追加写 `mark` 的右移机（`δ` 零算术，不新建字母表） | ✅ def | `appendMarksTM`（`Q Γ` 两级，`start≠acc`） |
| ② **真 `run` 等式**：左栈精确 `= replicate N mark ++ L` | ✅ 归纳证明 | `appendMarks_run_left`（附单步 `appendMarks_step_nil/cons`） |
| ③ 落带引理：`N` 步后整带含 `N` 个 `mark`（`ContainsRun`） | ✅ | `appendMarks_contains_nil` / `appendMarks_land` |
| ④ 原 Prop 为假 | ✅ 反例 | `seg1CounterLandPending_false` |
| ⑤ 修正版 Prop 兑现 | ✅ | `Seg1CounterLandPending'` + `seg1CounterLandPending'_holds` |
| ⑥ 整机别名 + 落地定理 | ✅ | `counterLandTM` / `counterLand_run`（`N` 步） |
| ⑦ 一处拿全 | ✅ | `seg1_counter_summary : Seg1CounterLandPending' ∧ ¬ Seg1CounterLandPending` |

## 关键机制（为什么 `N` 步就够）

`appendMarksTM`：`δ := fun _ _ => (start, mark, Dir.right)`、`inp := fun _ => mark`。
- 每步：把当前头格**改写**成 `mark`，头右移一格（`TM.move … Dir.right`）。
- 左栈存「最近的在前」，故 `N` 步后 `left = replicate N mark`（`appendMarks_run_left`）。
- 整带 `left.reverse ++ head :: right = replicate N mark ++ (head :: right)`
  （`(replicate N mark).reverse = replicate N mark`，`List.reverse_replicate`）。
- `ContainsRun mark N` 取 `pre = []`、`post = head :: right`。

`blank` 用 `⟨0, _⟩`（`altCount m B = m+2+B ≥ 3`）；`start = ⟨0,_⟩`、`accept = ⟨1,_⟩`
只需 `1 < stateCount` 就能取到两个不同态。

## 没做、以及为什么

- **没有**造 `scanR ▸ appendMarks ▸ copyTM` 三段复合机：`ContainsRun` 在追加写结束时
  已成立，左扫不会让它「更成立」；而跨机改名 + 相位计数器纯属白烧。更关键的是
  **原 Prop 为假**，任何复合也救不了它。真需要「带外置计数器的三段机」时，
  应在修正版（`stateCount ≥ 2`，或干脆给定 `ctrl ≥ 1` 的控制态）之上做，
  并额外要求「计数器长度由外层预算给定、机器不随 `x` 定制」——那是下一步的真缺口。
- `N` 步 vs `|x|+N+2`：本机用**恰好 `N` 步**，比预算更省；`N ≤ |x| + N + 2` 平凡。

## 复现

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean -o .lake/build/lib/lean/PvsNP/InterpBSeg1Init.olean PvsNP/InterpBSeg1Init.lean   # 若缺 olean
nice -n 10 lake env lean PvsNP/InterpBSeg1Counter.lean   # EXIT=0
```
