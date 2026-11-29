# NOTES D33：有界 `hsafe`（相内不误停）—— 通用件 + `addU` 全证

验证：`export PATH=$HOME/.elan/bin:$PATH; lake env lean PvsNP/SingleBounded.lean` → **EXIT=0**
（无 sorry / 无 admit；`#print axioms` 四条主定理全部 **`[propext, Quot.sound]`** ⊆ 允许集；
未改任何已存在 `.lean`）。

新文件 `PvsNP/SingleBounded.lean`（import `PvsNP.CrossR` + `PvsNP.AddU`）。

## 1. 成了什么

| 件 | 内容 |
|---|---|
| `not_halted_of_ne` | `state ≠ accept ∧ ≠ reject → ¬ halted`（机器无关） |
| **`hsafe_add`** | 两段 `hsafe` 用 `run_add` 拼成整段：前 `k` 步没停 + 第 `k` 步没停 + 从第 `k` 步起 `m` 步没停 ⟹ 前 `k+m` 步都没停。**这就是「首次到 accept 的步数相加」的骨架** |
| `hsafe_le` | 窗口弱化（`n ≤ k`，更短的界） |
| **`walkR_state`** | `addU` 右行走带（`state = q` 恒定）：从 `cfH q L (x^n ++ R)` 走 `j ≤ n` 步，状态恒 `q` |
| **`walkL_state`** | `addU` 左行走带（`state = 2` 恒定）：从 `cfH 2 (hw^n ++ L') (hw :: R)` 走 `j ≤ n` 步，状态恒 `2` |
| `nh_cfH0/1/2`、`nh_of_state1/2` | 状态为 `0/1/2` 的配置未停机（`accept=9, reject=99`） |
| **`addU_hsafe`** | `1 ≤ p, 1 ≤ q`：`∀ j < addSteps p q, ¬ addU.halted (addU.run j 入口)` —— **`addU` 相内有界 hsafe 全绿** |

`addU_hsafe` 的分段账（与 `addU_run` 的段落逐字对齐）：
`addSteps p q = (1+(p+q)) + ((p+q)+2)`，
`1` 步吃块首 → `p+q` 步右行（`p'+1+q`，中间 `1` 步吃 `hx`）→ `1` 步转身 → `(p+q)-1+1` 步左行 → `1` 步接受。
每截的「状态恒定」由 `walkR_state`/`walkL_state` 直接给出，交界处用 `nh_cfH*` 一锤定音。

## 2. 还差什么（精确）

### 2.1 `addU_hsafe` 的退化边界
只证了 `1 ≤ p ∧ 1 ≤ q`。`p = 0` 用 `phaseA_p0`、`q = 0` 走 `phaseB0`，两处退化段更短
（`addSteps p 0 = (1+p) + (p+2)`、`addSteps 0 q = (1+q) + (q+2)`），照抄同一分段账即可，
**不需要新想法**，只是 4 个 `rcases` 分支的体力活（约 60–80 行）。

### 2.2 `mulU`（最容易翻车的一相）
- 状态集 = `{0..8,10..13,20,21,30}`，accept = `9`。**但 δ 有「意外符号 → 9」的兜底**
  （如 `d0_other`、`d1_other` … 都是 `(9, g, stay)`），所以**不能只用「状态 ∈ 好集」的状态不变量**——
  必须同时锁带子形状（读头在这些状态下读到的符号一定在「期望集」内）。
  这是 `mulU` 比 `addU` 麻烦的唯一原因。
- 推荐做法：给每截走路/循环配一条 `walkX_state` 式伴生引理（**同一归纳结构 + 一条状态等式**），
  底部单步用现成的 `d*_hw/d*_hx/…` 逐条 δ 等式（都有）。分段账直接抄 `mulU_run`：
  `mulSteps = (a+2) + loopChain + finSteps`，循环内 `preSteps/innerChain/resetSteps` 已现成。

### 2.3 `roundMove`（rm1 / rm2 同一台，参数不同）
- 状态 `{0, 9,10,11+c}` + 工作态 `31+q'` 之类（嵌入 `singleTM2` 时加基址）；accept = `1`、reject = `2`。
- 同样有「意外符号 → accept」兜底（`rmδ` 的 if 链）。`scan_phase`、`d_emit`、`d_fin` 全现成；
  照 `roundMove_run` 的 `an+1`、`c+(c+1+an+2)` 分段做伴生状态引理。
- rm1/rm2 是同一台 `roundMove`，**证一次、两处实例化**（只换 `c`/`n` 与基址）。

### 2.4 `singleTM2_run`
`hsafe` 四条齐了之后：每相 `run_shift2_upto`（`SingleChain` 现成，喂 `hsafe`）拿相内 `singleTM2` run，
相间各 1 步用 `SingleChain.switch_step_mulU/rm1/addU/rm2`（6 条现成），最后 `CrossR.roundMove_then_crossR`
（D32 已绿）。步数 = `mulSteps + 1 + roundMoveSteps + 1 + addSteps + 1 + roundMoveSteps + (an+c+2)`。
**注意**：`run_shift2_upto` 的 `hsafe` 要求 `j ≤ k`（含末态），而末态就是 accept ⇒ 实际要用
`k = N-1`（`hsafe` 到 `j < N`），再单独补最后一步的 `step_shift2`。这是接缝处唯一的口径坑，D32 的
`hsafe_add`（本文件）正好用来在 `N-1` 上加那 1 步。

### 2.5 copy 语义 ferry（D32 §3 的可选项，仍未做）
`crossR` 现在是走带/锚点移位（块自然落左带）。若下游要「块被写到左带近端且原位被擦」，
需在 `crossR` 之上叠 5 状态 mirror ferry（仿 `CrossMove.ferry_run`），`walkR_run` 已铺好。

## 3. 踩坑（给下一棒）
1. `obtain ⟨p', rfl⟩` 之后**原变量 `p` 就没了**，后面的陈述里必须全部改写成 `p' + 1`（写成 `p` 会
   `unknown identifier`）。
2. 显式等式引理（`run 1 c = …`）要用 `rw [run_one]` 再 `exact step_right/step_left …`；
   `show addU.step _ = _` 因下划线是 metavar 会报 "not definitionally equal"。
3. `addU_nh1 rfl` 这种「用 `rfl` 喂状态等式」**在隐式配置未定向时会失败**——改成
   `nh_cfH1 _ _`（配置字面量就是 `cfH 1 L r`，零前提），或 `refine … ?_; rfl`。
4. `hsafe_add` 返回界是 `k + m` 的右结合（`p' + (1+q)`），和 `p' + 1 + q` 不 sintactically 等
   → 用 `intro j hj; exact this j (by omega)` 桥一下。
5. `walkL_hz` 的结果右带是 `[hw, hz]`（`hw :: hz :: []`），要喂 `walkL_state` 时 `R := hz :: []`；
   `cfH … [hw]` 与 `cfH … (hw :: hz :: [])` 别混。
6. `simp [TM.halted, cfH, addU]` 在 `cfH` 的带子是**变量**时不拆 → 先 `cases r`。
