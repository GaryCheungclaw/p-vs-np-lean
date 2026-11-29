# NOTES_F14_FIN3 — `Fin 3` 子机 `qSub3F`：一般形依赖**两侧**闭环

文件：`PvsNP/AskSubFin3.lean`（新，EXIT=0，零 sorry / 零 admit，未改任何已存在的 `.lean`）

## 1. 结论表

| 定理 | 内容 |
|---|---|
| `qSub3F : TM (Fin 4) (Fin 3)` | `blank=0 / 答案1 / 答案2`；`0` 上右移一格扫进查询块，`1` 上判块首：`1⇒accept(2)`、否则`⇒reject(3)` |
| `qSub3F_run2_yes / _no` | 2 步闭式：块首 `1` ⇒ `⟨2,[0],1,rest⟩`；块首 `2` ⇒ `⟨3,[0],2,rest⟩` |
| `hangHalt_run_at_rej` | `AskSubSpec.hangHalt_run_at` 的**拒绝侧对偶**（同一台 `hangHalt`，出口 `Ctl.rej`；多一条 `hne : S.accept ≠ S.reject`） |
| `hangHalt_run_at_qSub3_yes` | 出口块 `1::rest` ⇒ `t+1+(k+2)+4` 步真停机 `Ctl.acc`，带子 `[0]/1/rest` |
| `hangHalt_run_at_qSub3_no` | 出口块 `2::rest` ⇒ 同款步数真停机 `Ctl.rej`，带子 `[0]/2/rest` |
| **`askRoundB_depends_real_general`** | 同一台 `M` + 同一台 `hangHalt M ask qSub3F`，两条查询（块首 1 vs 2）⇒ 出口 `Ctl.acc` vs `Ctl.rej`，**且把两个出口格局的 `≠` 作为结论第三条**（不是前提） |
| `qSub3F_literal_depends` | `decide` 内核直算：`litOuter`（start=0=ask，inp true→1 / false→2），7 步 `[true]⇒acc`、`[false]⇒rej` |

## 2. F13 §4 那条真问题怎么闭的

F13 说的障碍：`hangHalt` 检测段保证块首格 ≠ `M.blank`；`Fin 2` 上 `blank=0` ⇒ 块首只能 `1` ⇒ 恒接受。
解法两步，都在 `Fin 3` 上：

1. 字母表多一个符号：`blank=0 / 答案 1 / 答案 2`，子机认 `1` 接受、认 `2` 拒绝 ⇒ 块首有两个合法取值，拒绝侧才存在。
2. `hangHalt_run_at` 原本只有接受侧（结论写死 `Ctl.acc`、前提写死 `hbacc`）。
   本棒补 `hangHalt_run_at_rej`：证明骨架逐字相同（`hangHalt_pre_run_exact` → `run_add` → `run_succ` →
   `run_dispatch_sub` → 换相），只把最后一步 `step_accept` 换成 `step_reject`（需 `S.accept ≠ S.reject`）。
   这是通用引理，不依赖 `qSub3F`。

依赖闭环的诚实说法：`askRoundB_depends_real_general` 的前提里 `hblk₁`/`hblk₂` 是**两条不同查询各自的**
检测段出口（`1::rest₁` / `2::rest₂`）。它们不可能同时成立于**同一条**查询（块首是一个符号，`1≠2`），
所以这条定理说的是「同一台机、不同查询 ⇒ 不同出口」，而不是「同一条查询同时两解」——
这正是「答案随查询变」的一般形表述。

## 3. 踩坑

- `rw [hrun, hbl]` 后目标里的 `qSub3F.start` 是投影，`rw [qSub3F_run2_yes rest]` 匹配不上（LHS 写成 `0`）。
  照 F13 `qSubR` 的办法：先 `have h2 : qSub3F.run 2 ⟨qSub3F.start, [], (0:Fin 3), …⟩ = … := qSub3F_run2_yes rest`，
  再 `rw [h2]`。
- `interval_cases` 分支里 `show (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3`，`exact ⟨by decide, by decide⟩` 照抄 F13 可用。
- `#print axioms` 只能在文件内测（没有 olean 就不能 `import PvsNP.AskSubFin3`，而规矩禁 `lake build`）。

## 4. 公理实测

- `hangHalt_run_at_rej` / `_yes` / `_no` / `askRoundB_depends_real_general` ⇒ `{propext, Quot.sound}`
- `qSub3F_literal_depends` ⇒ `{propext}`

## 5. 剩什么

1. `qSub3F` 的**空间界 + `acceptsInSpace`**（照 `qSubF_space_run` / `qSubF_acceptsInSpace` 平移，≈40 行），
   才能给它一个 `SubAnswerSpec qAns3 2`（`Fin 3` 版答案函数）。
2. 把 `hangHalt + qSub3F` 接到 `AskBranch.askRoundB` 的**一般形**（现在只接了字面 `decide` 级；
   `askRoundB` 的 `r'` 逐点版已在 F13 就绪，剩的是块首 `2` 那侧的实例化）。
3. 三条以上答案符号（`Fin k`, `k≥4`）时同样的两侧配方可直接推广，本棒没做。
