# L186 · 一般系数表 Horner（`hornerPolyTM` + 完整 `hornerPoly_run`）

**文件**：`PvsNP/MulVarHornerPoly.lean`（新，不改任何已存在 `.lean`）
**判据**：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
（实测 `hornerPoly_run`、`hornerPoly_runR`、`poly_round_run` 只依赖
`[propext, Classical.choice, Quot.sound]`；`poly_step_eq` 只依赖 `[propext, Quot.sound]`）。

## 交付

### 机器
**`hornerPolyTM (cs : List ℕ) b : TM HSt ΓH`** —— 一般系数表 Horner 单机。
- 状态复用 L177 的 `HSt`（`running r inner`，`r` = 还剩几轮）；**不把整张表塞进状态空间**。
- `start = running cs.length mulEntry`，`accept = running 0 (Sum.inr 0)`，`reject = bad`，`blank = hz`。
- 乘法相按**剩余轮数**查表：`c_k = pc cs r = cs.getD (cs.length - r) 0`（`k = cs.length - r`）；
  复制相 / 切换 / 终态与 `hornerTM` **逐字相同**（与 `c` 无关）。

### 换 `c` 桥（核心）
- **`poly_delta_eq`（δ 层）**：状态 `running r inner` 上、`c = cs.getD (cs.length - r) 0` 时，
  `(hornerPolyTM cs b).δ … = (hornerTM b c K').δ …`（任意 `K'`）。
- **`poly_step_eq` / `poly_step_eq_cfS`（step 层）**——「换 `c` 不改状态形状」：
  同前提下两机 `step` 逐字相同（`halted` 只看 accept/reject，`move` 只看 `blank`，二者都相同）。
- 辅助 `move_eq`。

### 全部相 + 整轮 + `r` 轮（**直接复用 Horner 本体，不重证**）
- `poly_hstep_mul/bridge/bridge_list/dup/reset/reset_list`：均由 `poly_step_eq_cfS` 换成
  horner 版再套 **已证** `hstep_mul/bridge/dup/reset`（Horner 本体只调用不重证）。
- `poly_run_mul` / `poly_run_dup`：整相 `run` 与子机逐字同步（镜像 L177 的 `run_mul/run_dup`，
  步进处经 `poly_step_eq_cfS` 换到子机）。`mulRound_run_uncond`、`dupT_spec_cfS`、
  `mulRound_noHalt`、`COk_all` 全部复用。
- `poly_round_run`：一轮 `mulRound ▸ 切换 ▸ dup ▸ 切换`（poly 版）。

### 主定理
- **`hornerPoly_runR`**：按**剩余轮数**归纳（**单机不换表**，避免跨机搬运）：
  `hornerPolyTM cs b` 从 `running (r'+1) mulEntry`、初值 `a` 跑 `runLenR cs b (r'+1) a` 步，
  落到接受态，左带空白前缀 `blankR`，值 `valR cs b (r'+1) a`。
  每轮 `c` 由 `pc cs` 查表，`dup-≥9` 前提由 `COk_all` 无条件消去。
- **`hornerPoly_run`**（落点 = 多项式值）：
  `hornerPolyTM (c :: cs') b` 从 `running (c::cs').length mulEntry`、带子 `hw^a x hw^b z`、
  初值 `a` 出发，跑 `runLenR … ` 步后：
  状态 `running 0 (Sum.inr 0)`（accept），左带 `hz^{blankR} ++ L`，右带 `hw^{valR} ++ x hw^b z`，
  其中 **`valR (c::cs') b (c::cs').length a = (((…(a*b+c₁)*b+c₂)…)*b+c_K)`**（系数表 `c₁…c_K`）。

  ⇒ 这就是「一般系数表 Horner 求值机 + 求值正确性」，`mulVar` 覆盖全量 `q` 的系数侧已就位。

## 备注
- 步数 / 空白宽度 / 值均以对「剩余轮数」递归的 `runLenR / blankR / valR` 表示（`pc` 按 `r` 查表），
  等价于对列表的折叠。若下游需要纯列表形式，可加 `valR cs b (length cs) 0 = polyAcc b 0 cs` 的桥（少量归纳）。
- 所有 `rw` 处 `run_one'` 需显式 `(M := hornerPolyTM cs b)`（否则 Lean 留 `⊢ ℕ` 隐参目标，已踩坑记录）。
