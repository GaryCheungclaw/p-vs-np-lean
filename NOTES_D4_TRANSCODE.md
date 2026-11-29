# NOTES_D4_TRANSCODE · D4 站 H 交接卡（转码路线，2026-11-29）

**一句话**：不再在 3 符号字母表里硬造一元加倍；改为**边界转码**——把 `1^n` 搬到
仓库主字母表 `ΓH` 上一元块 `hw^n`，中间接任意算术机（`DupTM2` / `ArithTM.mulTM` /
`TabTM` 那一套），再转回来。转码机 `encU` / `decU` **已绿**（零 sorry），
链契约 `horner_chain` **已绿**，`horner_run`（恒等多项式 `polyEval [0,1]`）**已绿**。
**剩的只有算术中间相**：`hw^n ↦ hw^{2n}` 的「materialize 成 `n` 段 `o^n z`」铺段件。

## 1. 交付（两个新文件，共 ~600 行，全绿）

### `PvsNP/TranscodeU.lean`（362+120 行）

| 名字 | 内容 |
|---|---|
| `c2h : Option Bool → ΓH` / `h2c` | `none↦hz`、`some true↦ho`、`some false↦hx`；`h2c ∘ c2h = id`（`h2c_c2h` / `map_h2c_c2h`） |
| `trTM s t : TM ℕ ΓH` | **三段式**转码机：① 块首写哨兵 `hs` ② 正向逐格 `s→t` 到空白 ③ 反向走到哨兵 `hs`、改成 `t` 接受 |
| `trTM_step_{mark,fwd,toBack,back,accept}` | 五个相位的单步（左带一般 `L`） |
| `trTM_fwd` | 正向相位：`j` 步走完 `s^j` |
| `trTM_back` / `trTM_backL` | 反向相位：`m+2` 步撞哨兵接受（`L` 版保留左带） |
| **`trTM_run`** | 主定理：`2k+1` 步 `cfH 0 [] (s^k ++ hz::rest) ↦ cfH 4 [] (t^k ++ hz::rest)` |
| **`trTM_runL`** | 左带任意 `L` 版（链入口带标记格靠这条） |
| `encU := trTM ho hw` / `decU := trTM hw ho` | `1^k ↦ hw^k` / `hw^k ↦ 1^k` |
| `encUSteps k = decUSteps k = 2k+1` | **线性 O(n)** |
| **`encU_run` / `decU_run` / `encU_runL` / `decU_runL`** | 逐字 run 主定理（出口 = 入口约定：读头在块首、左带 `L` 原样、状态 4） |
| **`decU_encU_tape` / `encU_decU_tape`** | **`decU∘encU = id`** 带层面（`tapeBits`），互逆 |
| `decU_encU_tape_bits` | `Option Bool` 带面往返（`1^k ↦ hw^k ↦ 1^k`） |
| `encU_run_{zero,one,three}` + `decU_run_{zero,one,three}` | **6 条 `decide` 真跑**（k=0,1,3） |

**关键设计点（上一棒卡死的地方）**：出口约定必须等于入口约定（读头在块首、左带空），
否则下游 `ArithTM`（入口 `cfH 2 L (o^b z ++ ...)`）接不上。用**哨兵 `hs`** 实现
「反向走到最左格、把哨兵改成 `t`」—— 不需要计数器，也不需要「往左撞墙」那一步
（撞墙会产生多一个空白格的表示，出口就对不上了）。

### `PvsNP/HornerUnary.lean`（~180 行）

| 名字 | 内容 |
|---|---|
| `markTM` / `markTM_step` | 标记格跳过机：`⟨0,[],hx,g::R⟩ ↦ ⟨0,[hx],g,R⟩`（1 步） |
| `hornerInBits n rest` | 链入口（`Option Bool` 字面）：`⟨0, [], some false, 1^n ++ none::rest⟩` |
| `hornerIn n rest` | 同上在 `ΓH`：`cfH 0 [] (hx :: ho^n ++ hz::rest)` |
| `c2h_chain` | 两个入口逐格对齐 |
| `markTM_hornerIn` | 1 步 → `encU` 入口（左带 `[hx]`） |
| `rehead_hw'` / `rehead_ho'` / `tapeBits_ho'` | 相位间状态换名（带子一格不动）与带面收口（左带一般 `L`） |
| **`horner_chain`** | **链契约**：任意 `A` 满足 `hw^n ↦ hw^m`（左带 `[hx]` 原样、读头回块首、任意停机态）⇒ 整链跑到 `hx :: 1^m ++ rest` |
| `hornerSteps n m tA = 1+(2n+1)+tA+(2m+1)` | 步数账（转码线性，`tA` 用 `A` 自己的） |
| `polyEval_linear` | `polyEval [0,1] n = n` |
| **`horner_run`** | 恒等多项式完整实例：`1^n ↦ 1^{polyEval [0,1] n}`，三段转码全真跑 |
| `horner_run_blank` | 同上 + `rest` 全空白前提 |
| `horner_run_{zero,three}` | `decide` 真跑整条链 |

**出口为什么带 `hx`**：TM 不能删格——标记格 `some false` 被推向右边进了左带，
所以出口带面是 `some false :: 1^m ++ rest`（不是 `1^m ++ rest`）。块的**长度**正确
（`m = polyEval coeffs n`），标记格位置不变（还在最左）。

## 2. 剩余缺口（明确，不假装做掉）

`horner_chain` 的 `A` 槽位需要一个「`hw^n ↦ hw^{m}`」机，且满足左带原样、读头回块首。
仓库现有料：

* `DupTM2.dupTM2`（`Γ₅`，`c1^a ↦ cX^a # cC^a`，计数器格总数 `2a`）：手法齐了，
  但 (a) 字母表是 `Γ₅` 不是 `ΓH`（要 `TM.mapSym` + 单射 `Γ₅ ↪ ΓH`，已有 `CfgH.embSH`
  那条路的样板）；(b) 出口是 `X^a # C^a` 而不是扁平 `hw^{2a}`（要一个 `X,#,C ↦ hw` 的
  归一相）；(c) 出口读头在左端空白、左带空 —— 正好合契约（`L=[hx]` 也成立，
  它的左找是「撞空白才接受」，标记格 `hx` 会被跨过——需要单独验一遍）。
* `ArithTM.mulTM a`（`a` 段 `o^b z ↦ hw^{a*b}` 块）：`mulSteps a b = a*(b+1)`（**如实二次**），
  入口 `cfH (2a) L (map inpB (encNats (replicate a b)) ++ rest)`。**但**要先有
  「`hw^n` → `n` 段 `o^n z`」的**铺段/materialize** 机——本仓没有（`NOTES_G3B_PLAN` 记过）。
  这一件是真正的缺口，工作量 ≈ 一个 `ExpandTM` 级新机（O(n²) 位置码，跟 `DupTM2` 同手法）。

**下一步建议**（按省力排序）：

1. **先做归一相**（省力）：`DupTM2` 抬到 `ΓH` + 一个 `X,#,C ↦ hw` 的扫块机
   （直接复用 `TranscodeU.trTM` 的三段式骨架，把符号表从「一个符号」扩成「三类→hw」）。
   这样 `polyEval [0,2] n = 2n` 就能端到端跑通，`horner_chain` 直接吃。
2. **再做铺段件**：`hw^n → (o^n z)^n`（或先做 `hw^n → (o^n z)^k` 的定 `k` 版），
   之后 `mulTM` 就能算 `n*n`，接 `c0 + c1*n + c2*n²`。
3. 每段都可先用 `Reaches` + `exists_run_of_reaches` 拿存在性，再补精确步数。

## 3. 口径 / 判据

* 零 `sorry`、零 `admit`；`#print axioms` 全在文件尾，只有 `propext` / `Quot.sound`。
* 没改任何**其他线**的 `.lean`；只新增 `TranscodeU.lean`、`HornerUnary.lean`，
  并追加 `scratch/audit_D.txt`。
* 验证方式：`lake env lean PvsNP/TranscodeU.lean`、`lake env lean PvsNP/HornerUnary.lean`。
  ⚠️ `TranscodeU.olean` 当时不在 `.lake/build` 里，用
  `lake env lean -o .lake/build/lib/lean/PvsNP/TranscodeU.olean PvsNP/TranscodeU.lean`
  原地重生成了一次（源文件一字未改）。没跑 `lake build`、没跑 `tools/gate.sh`。
* 提交：`b303553`（转码机）→ `2d2fe9e`（推广左带任意 L）→ 本卡（HornerUnary + NOTES）。
