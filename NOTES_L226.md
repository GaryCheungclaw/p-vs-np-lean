# L226 · 单符号整步 `exStepTM`（写 4 格 + 后缀右移 3 格合一）

**文件**：`PvsNP/InterpBTranscribeFin4Step.lean`（新文件，未改任何已存在 `.lean`）
**Gate**：`EXIT=0`，零 `sorry`/`admit`；`#print axioms` 全在 `{propext, Quot.sound}` 内。
**commit**：`52b4e7d` · `91e2744` · `6e137ac`（`feat(L226): …`）。

## 交了什么（任务 1 + 任务 2 完成；任务 3 卡点写明）

### §1 合并状态机 `exStepTM`（任务 1 ✅）

状态 `ESSt Γ = ⟨e : ESt Γ, s : ShSt Γ, ph : StPh⟩`，`StPh = ex | ins | done`。
`δ`：`ph = ex` 跑 `exOne` 的 `δ`；`e.ph = done` 时**一步**「原地写、右移、切 `ins`、延迟线清空」；
`ph = ins` 跑 `ins3TM` 的 `δ`；`s.ph = done` 时切 `StPh.done`。

| 定理 | 内容 |
|---|---|
| `exStep_not_halted` | 相位非 `done` ⇒ 不停机 |
| `exStep_step_rd/w1/w2/w3` | `ex` 相 4 步（`exOne` 步的状态上抬版） |
| `exStep_step_fin_cons/_nil` | 写完 4 格后一步：右移 + 切 `ins` + 清空延迟线（右带空/非空两支） |
| `exStep_ins_cons/_nil/_blank/_flush3` | `ins` 相步（`ins3TM` 步的状态上抬版） |
| `exStep_ins_run` | `ins` 相 `run` 闭式（逐行复刻 `ins3_run`，状态上抬） |
| `exStep_four_run` | `ex` 相 4 步 `run`（复刻 `ex_one_run`） |
| `exStep_run_one` | `run 1 = step`（`rfl`，靠 `run` 的递归方程） |
| **`exStep_run`** | **单符号整步**：`4 + 1 + (|R|+1+3)` 步读 `c`、写 4 格、后缀 `g::R` 右移 3 |
| `exStep_allCells` | 纸带 `L.reverse ++ (blk c).toList.map ι ++ ⊥⊥⊥ ++ (g::R) ++ [⊥]` |
| `exStep_cost` | `|R|+9 ≤ 2(|R|+1)+8` |

**关键设计点**

1. 拼接处**必须**多 1 步：`exOne` 写完 `c3` 停在 `EPh.done`（对 `exOne` 是停机态，对合并机不是），
   合并机加一步「右移 + 切相」把后缀交给 `ins`。漏这步总步数少 1。
2. `exStep_step_fin_*` 的写值是 `g`（原值不变、只右移）——不是「写空白」；延迟线在此步清成 `⊥⊥⊥`。
3. `ex` 相 4 步不碰 `s`，故 4 个 `exStep_step_*` 的 `s` 参数恒为 `⟨⊥,⊥,⊥,run⟩`。
4. `exStep_ins_blank` 的 `hδ`：`simp [exStepTM, ins3TM, hnb]`（`hnb : ¬(a=⊥∧b=⊥∧c=⊥)` 直接化简 `ite`；
   我第一版写 `simp … ; tauto`，`simp` 已把条件化简到 `¬(a=⊥∧b=⊥∧c=⊥)`、`tauto` 没目标 → 报错，去掉即可）。
5. `exStep_run` 的步数拆分用 `TM.run_add`（`4 + (1 + N)`，再 `1 + N`），`run 1 → step` 用 `rfl`；
   别用 `show n = (n-1)+1` 的数字舞（`N` 是变量，`show` 拼不出来）。

### §2 回扫机 `backTM`（任务 2 ✅，机已交）

`BkSt Γ = ⟨ph : BkPh⟩`，`BkPh = go | done`；`go` 相左走，遇空白转 `done`（原地停）。

| 定理 | 内容 |
|---|---|
| `back_not_halted_go` | `go` 相不停机 |
| `back_step_nil/_cons` | 左走一步（右带空/非空两支） |
| `back_step_blank` | 遇空白：一步转 `done` |
| **`back_run`** | **左段 `L` 全非空白、头 `g` 非空白 ⇒ `|L|+1` 步后头落最左空白**，`right = L.reverse ++ (g::R)` |
| `back_run_done` | 再多一步转 `done`（`|L|+2` 步停机） |
| `back_cost` | `|L|+2 ≤ 2(|L|+1)` |

`back_run` 的 nil/cons 拆分；cons 的 `show (b::l).length+1 = (l.length+1)+1` 只用
`rw [List.length_cons]`（构造完两边就相等，别再加 `omega`——`omega` 会「无目标」报错）。

## 没做：任务 3「多符号循环 `multi_expand_run`」——真卡点

**结论：按 L223 的 `exOne`+`ins3` 语义，`multi_expand_run` 不是「加个归纳」就行，有实质障碍。**
如实记两点，供下一步定方向：

### 障碍 A：产物带 3 格分隔（`⊥⊥⊥`），输入必须按 `s ⊥⊥⊥ s ⊥⊥⊥ …` 预加密

`exStep_allCells` 给出 `block ++ ⊥⊥⊥ ++ (g::R)`：`exOne` 把 `c1c2c3` 写过**头右侧原本那 3 格**，
所以那 3 格**必须先是空白**（工作格）。`ins3` 再把后缀右移 3、在原位补回 `⊥⊥⊥`。
因此：
- 单符号看是「写 4 + 后缀右移 3」，**但块与块之间恒留 `⊥⊥⊥`**；
- 要让下一个符号也能展开（它右侧也得有 3 个空白工作格），**输入得预加密成 `s1 ⊥⊥⊥ s2 ⊥⊥⊥ … sn ⊥⊥⊥`**。
- 这是可行的一致编码，但长度是 `7n` 量级，不是 `4n`。若要「干净 4n」编码，得换一个「先存后缀 3 格、
  写 4 格、再原地续写」的机（`exOne` 现在会先毁掉 `p+1..p+3`），那是另一台机，不是本卡的 `exOne`+`ins3`。

### 障碍 B：回扫无法定位「下一个待展开符号」（有限状态数不清块数）

处理完第 k 个符号后头在最右空白。下一个待展开符号在第 k 块之后、第 k 个分隔符之后，
离右端有 `(n-k)` 个「原始符号 + 分隔符」那么远——**这个距离随 k 变，有限状态机数不出来**。
`backTM`（左走到空白）会停在「最右那个 `⊥⊥⊥`」，不是「第 k 块后的 `⊥⊥⊥`」。
所以要 `multi_expand_run`，需要**地标方案**：例如把「已展开/未展开」用不同符号标记，或每轮右移时
在块头留标记，让回扫能「数已展开块」——这是新的机（记状态/符号），L223 的两台机不够。

### 若纯走「摊销成本」账（结论对、但缺机）

若上述机存在，每符号成本 `≤ 2(|R|+1)+8`（`exStep_cost`），后缀长度依次 `L, L-1, …, 1`，
总和 `≤ Σ_{s≤L} (2s+8) ≤ L² + 8L ≤ 16L²+16L = transcribeCost L`（`L≥1`）。
即 `transcribeCost L = 4L(4L+4)` 的二次账**兼容**——但本卡只到「单步 + 回扫机」，
`multi_expand_run` 的真证明要等障碍 A/B 的新机。

## 交接提示

* 复用 `exStepTM`：`exStep_step_fin_*` 的右移是「写原值 `g` 再右移」，延迟线清成 `⊥⊥⊥`。
* `exStep_ins_*` / `exStep_four_run` 里 `s`/`e` 都是**状态上抬**，机行为与原机逐位一致。
* `backTM` 的 `blank` 参数**必须显式传**（`(blank := blank)`，它不出现在配置类型里）。
* 下一步首选「带地标的展开机」同时解决 A（原地续写、无分隔）和 B（回扫定位）；
  或直接用 L220 的 `blockSim4` 机制绕开单带搬运的定位问题。
