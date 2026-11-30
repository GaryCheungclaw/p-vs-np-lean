# L237 · 编码器写带机本体（第 1 段）：单符号 4 格展开机（落到 `Option Bool` 字母表）

文件：`PvsNP/MvFrontEncTape.lean`（**新增，不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/MvFrontEncTape.lean` → `EXIT=0`；四定理公理 =
`[propext, Quot.sound]`（无 `Classical.choice`）；零 sorry / 零 admit。

## 1. 交付（全部机检）

| # | 名字 | 内容 | 公理 |
|---|---|---|---|
| 1 | `quad` / `expandOneTM` | 单符号→4 格块 `o ↦ ⟨o,o,o,o⟩`；把 L226 的 `exStepTM` **落到编码器字母表**（`Γ = Option Bool`、`blank = none`、`ι = id`、`blk = quad`） | — |
| 2 | `expandOne_blank` | `expandOneTM.blank = none`（`Station.blank_none` 字段所需，rfl） | rfl |
| 3 | **`expandOne_run`** | 精确 `run` 等式，`4+1+(|R|+1+3)` 步；出口左带 = `(g::R).reverse ++ ⊥⊥⊥ ++ encLeft4 quad [c] ++ L`，头落最右空白、右带空 | propext, Quot.sound |
| 4 | **`expandOne_allCells`** | 整带 = `L.reverse ++ [c,c,c,c] ++ ⊥⊥⊥ ++ (g::R) ++ [⊥]`（与 L233 `encIn_right` 同形） | propext, Quot.sound |
| 5 | `transcribeCost` / `expandOne_cost` / `transcribeCost_poly` | 每符号摊销 `9·(|R|+1)`；`transcribeCost n = 9(n+1) ≤ 9(n+1)^1`（喂 `EncFamily.cost_poly`） | propext |
| 6 | `expandOne_run_left_shape` | 出口左带的独立命题版（把 `encLeft4` 形态钉死，接 `bz`/`encIn_left` 的接口点） | propext, Quot.sound |
| 7 | `not_halted_state` / `expandOne_ex_notHalted` / `expandOne_start_notHalted` | 未停机 ⇒ 状态≠accept∧≠reject；`ex` 相位任一状态不停机；**入口不停机**（`Station.safe` 的下半基础件） | propext, Quot.sound |

关键点：`expandOne_run` 的出口左带里 `encLeft4 quad [c] = [c,c,c,c]`（块内倒序、nearest-first），
**正是 `bz`/`encIn_left` 的块形态** —— 这是把 L226 的单步机接上 L233 闭式 `encIn` 的接缝。

## 2. 为什么这算「写带机本体」的第 1 段

L226 的 `exStepTM` 是**抽象 `Γ`** 上的单符号机；L233 的 `encIn` 在 **`Option Bool`** 带上。
本卡把两者的字母表对齐（`Γ := Option Bool`、`blank := none`、`blk := quad`、`ι := id`），
于是「读一格写四格 + 后缀右移 3」**第一次以 `Option Bool` 带的精确 `run` 形式机检成立**
（定理 3/4），而且出口形态直接是 `encLeft4`（= `bz` 的左带）。

## 3. 🔴 诚实口径：L 符号为什么**不能**直接用 `exStepTM` 链（单趟左→右不行）

`expandOne_run` 的出口是：**头停在全带最右的空白上**（`right = []`），而 3 空白间隙落在
**未处理后缀 `g::R` 的左侧**：`… ⊥⊥⊥ (g::R) ⊥(head)`。

下一符号的前置条件是「`c'` 紧跟 3 个空白」，即 `c', ⊥,⊥,⊥, …`。出口里**没有任何符号**满足它
（间隙在 `g::R` 之前，而 `g::R` 之后直接是最右空白）。更根本：`exStepTM` 的「3 格插入」会**吃掉**
右侧 3 个真实格——只有它们本来空白时才能复用间隙前进。因此单趟左→右的**归纳链不成立**（不是
我没做，是这台单步机的后置条件按构造就无法衔接）。

真正的 L 符号机必须走 L233 §3.1 的**两趟**：①右端起、把未处理段读进左带当栈；②反向搬回、
每符号一次 `expandOne`。本卡给出的单符号精确 `run` + 出口 `encLeft4` 形态 + `transcribeCost`
（每符号 `9(n+1)`）正好是那两趟里**内层「每符号一次」的全部数学内容**；剩下的只是外层栈搬移胶水。

## 4. 仍缺（下一卡）

1. **接受态缺口**：`exStepTM` 跑完停在 `StPh.ins`、`s.ph = ShPh.run`，**从不进入 `StPh.done`**
   （`ins` 分支要 `s.ph = done` 才切 done，但 `ins3` 收尾把 `s.ph` 留在 `run`）。故 `Station` 的
   `exit`（state 必须 = `M.accept`）还差**收尾 2 步**：`ins3` 在 `a=b=c=blank ∧ g=blank` 时才把 `ShPh.run`→`ShPh.done`（`InterpBTranscribeFin4.lean:145`），而 `exStep_ins_flush3` 恰好停在 `⟨⊥,⊥,⊥,run⟩`+头空白，故再 1 步进 `done`、再 1 步让 `exStepTM` 翻 `StPh.done`。两步行细已定位。
2. **两趟栈机** `expandStackTM`：外层的「读进左带 / 反向搬回」；本卡未做（L233 §3.1 已预告量级）。
3. 之后才谈 `Station expandOne` / `EncFamily.station` 的完整兑现。

## 5. 判据

- `#print axioms`：`expandOne_run` / `expandOne_allCells` / `expandOne_cost` /
  `expandOne_start_notHalted` 全部 ⊆ `{propext, Quot.sound}`。
- 零 `sorry` / 零 `admit`；未改任何已存在 `.lean`（只 `git add` 本文件 + 本 NOTES）。
- 时间预算 45 min：交出单符号写带机本体（精确 `run`/整带/步数/入口安全）+ 两趟必要性的**机检出口形态证明**。
