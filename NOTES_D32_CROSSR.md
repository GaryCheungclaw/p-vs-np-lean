# NOTES D32：`crossR`（右带走带/锚点移位段）—— **`crossR_run` 绿**

验证：`export PATH=$HOME/.elan/bin:$PATH; lake env lean PvsNP/CrossR.lean` → **EXIT=0**
（只有 `if_neg` 已弃用 + 一个 `ha` 未用变量警告）。
`#print axioms`（把 CrossR.lean 连体喂给 lean，尾部加 `#print axioms`）：四条主定理全部
**`[propext, Quot.sound]`** ⊆ 允许集。零 sorry / 零 admit；**未改任何已有 `.lean`**。

## 1. 做了什么（新文件 `PvsNP/CrossR.lean`，import `PvsNP.RoundMove`）

`rm2`（`RoundMove.roundMove_run`）出口逐字是

```
⟨0, hz :: P', hw, hw^(an-1) ++ hx :: (hw^c ++ [hz])⟩        (an ≥ 1)
```

块 `hw^c` 在**右带**、读头在 `hw^an` 段首格；`crossTM` 只吃「块在左带」。本文件给的就是
**右带版**的走带段 `crossR`（`0` 右行、撞 `hz` 进 `4` 停；`accept = 5, reject = 6`）：

| 引理 | 内容 |
|---|---|
| `stepR_cons` | `q = 0`、读非 `hz`：一步 = 右移一格，`left` **近端在前**故 `a :: L` |
| `walkR_run` | 从 `⟨0, L, a, R1 ++ b::S⟩` 走 `|R1|+1` 步 → `⟨0, R1.reverse ++ a::L, b, S⟩`（要求 `a`、`R1` 各格 ≠ `hz`） |
| **`crossR_run`** | 入口 = `rm2` 出口逐字，**步数 `an + c + 2`**，出口左带**以整段 `hw^c` 开头**：`⟨4, hw :: (hw^(c-1) ++ hx :: (hw^(an-1) ++ hw :: hz :: P')), hz, []⟩` |
| `rep_succ` | `hw^an = hw :: hw^(an-1)`（`an ≥ 1`） |
| **`rm2_out_eq_crossR_in`** | `cfH 0 (hz::P') (hw^an ++ hx :: (hw^c ++ [hz]))` **逐字 =** `crossR` 入口（`an ≥ 1`）——入口对齐成立，不需要重排左带 |
| **`roundMove_then_crossR`** | 相四 + `crossR` 直接拼：`crossR.run (an+c+2) ((roundMove c).run (roundMoveSteps an c) (cfH 9 …))` = 上面的出口（步数显式） |
| `crossR_noHalt` | `{0,4}` 出发任意步不停（`state_04`：状态恒留在 `{0,4}`） |
| `decide` 小例 | `(an,c) = (2,1) 5 步`、`(3,1) 6 步`、`(2,2) 6 步`；`run 4` 仍状态 `0` |

## 2. 出口形状与「块进左带」的准确含义

左带是**近端在前**（`Cfg.left` 的存储约定，`TM.move .right` 用 `a :: l`）。所以 `crossR_run`
的出口左带 `hw :: hw^(c-1) ++ …` 表示：**块 `hw^c` 就是左带最靠读头的那 `c` 格**，其后依次是
`hx`、`hw^(an-1)`、`hw`、`hz`、`P'`。整个运行只右行、不改任何符号（纯走带），
`an + c + 2` = 走过 `hw^(an-1)`（`an` 步到 `hx`）+ 走过 `hw^c`（`c` 步到末格 `hw`）+ 撞 `hz`（1）+ 换相 `4`（1）。

## 3. 剩下什么

1. **`crossR` 的真「搬」段**：本文件的 `crossR` 是走带/锚点移位段（读到块右端，块自然落进左带）。
   若下游 `crossTM` 需要的是「块被**写到**左带近端且原位被擦」（`crossAll_run` 那种 copy 语义），
   还要在本文件之上叠一台 5 状态 mirror ferry（`walk/ferry/finalize`，仿 `CrossMove.ferry_run`）。
   本文件已把 ferry 需要的 `walkR_run`（右行段）铺好，且入口/出口都已显式。
2. **有界 `hsafe` ×4**（D31 §4 的 ①）：`j < 首达 accept 步数` 段 `state ≠ accept`，从
   `mulU_run`/`addU_run`/`roundMove_run` 分段中间态拼（各 30–60 行）。
3. `singleTM2_run` 8 段串接：相接各 1 步（`SingleChain.switch_*`）+ 各相有界 run + `roundMove_then_crossR`。

## 4. 踩坑（给下一棒）

1. `Cfg.left` 近端在前（`TM.move .right: a :: l`）——写「走带后左带长什么样」时**别写 `L ++ [a]`**。
2. `cfH 0 L (X ++ Y)` 里 `X = hw :: …` 时 `cfH_cons` **不匹配**：`::` 比 `++` 紧，替换后是
   `(hw :: X') ++ Y`，要先 `rw [List.cons_append]`。
3. `rw [halted_iff]` 后目标是 `⟨q,L,a,r⟩.state = 5`，投影不归约 ⇒ `omega` 看不到 `q`：
   加 `show (⟨q,L,a,r⟩ : Cfg ℕ ΓH).state = q from rfl` 再 `rintro/omega`。
4. `run (n+2) = run n (run 2)` 用 `TM.run_add (m := n) (n := 2)`；`run 2 = run 1 ∘ run 1` 后要
   **两次** `run_one` 才能让 `step` 显形（`rw [.., run_one, run_one, hstepC, hstepD]`）。
5. `replicate an hw = hw :: replicate (an-1) hw` 用 `List.replicate_succ`（**不是** `replicate_add`
   ——那个给的是 `replicate (an-1) ++ replicate 1`，顺序反）。
