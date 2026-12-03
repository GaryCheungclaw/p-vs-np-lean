# CONTRACT_LAYERED_SIM · 分层模拟的接口契约

**性质**：口径文件，不是定理文件。只读审计 + 形式定义建议；未改任何 `.lean`，未跑 `lake build`。
**基线**：`e77aed9`（2026-12-02 13:0x）。**适用范围**：`stepV2` 流水线与一切「多机串成一条长链」的构造。

## 0. 为什么必须有这份契约（今天五堵墙，全是同一个病）

| 线 | commit | 撞的墙 | 本质 |
|---|---|---|---|
| L7ax | `d900de1` | `seqTM` 接不上 `stepV2`：出口 `Sum.inr`、`accept` 是 `Sum.inl` | 出口形态 ≠ 下游入口形态 |
| L7aw | `023090b` | 读机出口读头在 `sep`，写机入口读头在 `start` | 接缝处带面不同 |
| L7be | `61087f6` | 不存在常数步封口机，下界 `3(k+1)+\|La\|` | 换机代价随带长线性增长 |
| L7bl | `2940bf4` | 71 步做不成单机一条 run（左挪 `go` 见非 `start` 即 `bad`） | 中间必须换机 |
| L7bj | `34c94a7` | 两路出口差恰好一格空白（`[none]` vs `[]`） | 需要「等价」而不是「逐字」 |

结论不是「某台机器写错了」，而是**这套模拟天生分层**：一条长链 = 若干台各自正确的机器 + 若干接缝。
契约就是把「段」「接缝」「闸门」三件事固定下来，让明天的卡不再各自发明接法。

---

## 1. 什么叫「一段」

今天代码里已经存在**两级**「段」，契约保留两级，不许混用：

### 1.1 微段 `Leg`（相位内部，以子机 accept 收尾）

`StepTMV2Run.lean:37-48`：

```lean
structure Leg (S : PhaseSys Γ) (p : S.P) (c : Cfg (S.Q p) Γ) where
  m : ℕ
  hne : ∀ i, i ≤ m → ((S.M p).run i c).state ≠ (S.M p).accept ∧
                     ((S.M p).run i c).state ≠ (S.M p).reject
  hacc : ((S.M p).run (m + 1) c).state = (S.M p).accept
```

- **语义**：跑 `m` 步不撞 accept/reject，第 `m+1` 步撞 accept；`Leg.run`（同文件 51-58）把它翻译成
  「整机落到 `next p` 的 `start`、带面 = 子机终局带面」。
- **适用**：48 步那条九相位链（`2e57e14` L7am 的 `stepV2_run` 就是 `Chain` 串 `Leg`）。
- **不适用**：57 / 71 这种**不以 accept 收尾**的段。`stepV2_shift_right_run`（`a6867f8`）的出口是
  `runSt phShift start`，压根没有 accept —— 硬套 `Leg` 就得伪造一个 accept，禁止。

### 1.2 宏段 `Seg`（跨机、以 run 等式收尾）——本契约建议的正式口径

不新造结构体，**一个 `abbrev` 就够**（等式即证明，最便宜、最难作假）：

```lean
/-- 一段：机器 M 从 c 出发恰走 n 步，落在 c'。状态类型必须同（跨机另见 §2.2 的 Seam）。 -/
abbrev Seg {Q : Type} (M : TM Q Γ) (n : ℕ) (c c' : Cfg Q Γ) : Prop := M.run n c = c'
```

今天所有能用的腿都是这个形状：
`stepV2_run2`（48，`2e57e14`）、`stepV2_shift_right_run`（57=`48+9`，`a6867f8`）、
`embed_sim`（`TM.run_add` 拼 48+9）、`mirror_bridge`（9，`569517e`）、
`left_run`（14，`2b83748`）、`rewindNorm_right_run`（2，`2e3789f`）。

**为什么不用 `SameTape` 当段**：`SameTape`（`StepTMV2Run.lean:37`）只有带面三元组，没有步数与状态，
它只能当**接缝**（§2），不能当段。

**为什么 `Seg` 不写成结构体**：结构体带 `steps/outL/outH/outR` 字段（`Chain`，`StepTMV2Run.lean:96-104`）
只对「同一 `PhaseSys` 内部」有用；跨机时状态类型不同，字段化会逼出一堆 `HEq`。**等式最省事**。

### 1.3 段的四要素（写卡时必须四行齐）

1. **机器**：`M`（哪个 `TM`，或哪个 `PhaseSys` 的哪一相位）
2. **步数**：`n`（不许写「约」；L7bd 的教训：卡上猜 9，实算 14，`2b83748`）
3. **入口谓词**：`Entry c`（见 §3 闸 1）
4. **出口形态**：状态标签 + 读头符号 + 左带长度/远端空白（见 §3 闸 2）

---

## 2. 什么叫「接上」

今天实际用了两种接法，**适用条件不同，不许互换**。

### 2.1 逐字相等（literal）

`c'.left = c''.left ∧ c'.head = c''.head ∧ c'.right = c''.right`（+ 状态按显式映射送到下一机 `start`），
即 `SameTape` + 状态等式。等价于「两台机器看的是同一张带子」。

**必须逐字的场合**（今天的判例）：
- **下游机器会按符号分支**：左挪机 `go` 见非 `start` 直接 `bad`（`ShiftLeftV3TM.step_go_bad`，
  L7bl `2940bf4`）。接缝差一格空白都会被判错。
- **接缝在同一台相位机内部**：`pdelta`（`StepTMV2.lean:60-70`）在子机 accept 的瞬间改走 `next p`，
  没有任何机会做「适配」。此时带面必须逐字。
- **接缝要喂 `seqTM`**：`seqTM` 只在 `c₁.state = M₁.accept` 处交接（`SeqTM.lean:145-147`），
  且要求 `hne : accept ≠ reject`（`SeqTM.lean:389`）。逐字都未必够，见 §3 闸 3。

**今天的正例**：L7bl 71 步 = 57 + 14，中段 `shiftHomeL_tape_eq_57`（`2940bf4`）证 48+9 的出口带面
与左向入口**逐字相等** —— 这是唯一能让 14 步腿原样套用的接法。

### 2.2 带面等价（`TapeBlankEq`）

`EatBlank.lean:64-70`：

```lean
structure TapeBlankEq (c c' : Cfg Q RG) : Prop where
  state_eq : c.state = c'.state          -- 状态必须逐字
  head_eq  : c.head  = c'.head           -- 读头符号必须逐字
  left_eq  : trimFar c.left  = trimFar c'.left    -- 只允许「远端空白」不同
  right_eq : trimFar c.right = trimFar c'.right
```

**语义根据**：带栈尽头之外全是空白，`[none]` 与 `[]` 描述同一张带面；`haltS` 是 `step` 的不动点
（`halt_fixed`），所以「吃空白机」不存在（L7bm `e77aed9`，`EatBlank.lean` 头部已证）——只能改用等价。

**适用条件（四条全满足才准用）**：
1. 接缝在**轮边界 / 观察点**，下游只消费一个谓词（如 `IsRoundExit`），不直接套用某条逐字腿；
2. 状态逐字相等（或已用显式 `σ : Q → Q'` 映射并证了 `σ` 只依赖带面）；
3. 差异只在 `trimFar`（列表远端连续空白），**不在读头附近**；
4. 下游机器若会走进被裁掉的区域，读到的必须是 `blank` —— 这对本项目的 `none` 空白成立，
   但**必须在该腿上单独写一句**，不许默认。

**今天的正例**：L7bj `34c94a7` 的 `[none]` vs `[]`，由 L7bm `e77aed9` 的 `eatBlank_run`（0 步 + 等价）
与 `roundFull_exit_unified`（两路都进 `IsRoundExit`）收口。

### 2.3 🔴 等价是**单向**的，这是最容易翻车的地方

`sameTape_to_tapeBlankEq`（`EatBlank.lean:92`）只证了 `逐字 ⇒ 等价`，**没有反方向**，
也没有「等价 ⇒ 下游腿仍成立」的传输引理。因此：

- **禁止**：拿 `TapeBlankEq` 把一个在 `[]` 上证的腿「搬」到 `[none]` 上（没有这条定理）。
- **正确做法**：要么把下游腿在 `canonCfg`（规范形，`EatBlank.lean:100`）上重证一遍；
  要么把接缝抬到轮边界，用谓词（`IsRoundExit`）而不是用腿。

### 2.4 接缝判据表（照这张表选，不许拍脑袋）

| 下游动作 | 接法 | 判据 |
|---|---|---|
| 按读头符号分支 / 相位机内部换相位 | **逐字** | `SameTape` + 状态等式 |
| 相位机终止、`seqTM` 交接 | **逐字 + `hne`** | 还要 `accept ≠ reject`（§3 闸 3） |
| 只检查「这一轮结束了」 | **等价** | `TapeBlankEq` 或 `IsRoundExit` |
| 远端空白差、但下游腿已证在规范形上 | **等价 + 规范形重证** | `canonCfg` |

---

## 3. 三档闸门（今天实测的判据，按顺序过，前一档不过不许看后一档）

### 闸 1 · 入口前提

- 通用四件：`inp`（输入形态）、`hb`（blank 一致）、`hwf`（良形/无杂符）、`hne`（accept ≠ reject）。
- 相位机特有：`PhaseSys.blank_consistent`（`StepTMV2.lean:47`）必须在构造时就填，不能事后补。
- `hne` 是 `seqTM` 的硬门槛（`SeqTM.lean:389`）。`stepV2` **过不了**（`accP = badP`，`StepAccept.lean:46`）；
  `stepV2Decide` 过了类型层（`f261538`，`accP ≠ badP`），但 `pdelta` 还没改，段 2/3 未落地。
- 另有算术前提（如 `v < 2`、`s' < 2`）必须写进入口谓词，今天的 48/57 定理都带了（`2e57e14`、`a6867f8`）。

### 闸 2 · 出口形态

必须回答三问，缺一不可：

1. **状态标签是什么构造子**？`Sum.inr ⟨p, q⟩` 还是 `Sum.inl accP`？——L7ax `d900de1` 就死在这：
   `stepV2_run2_not_accept`（`StepV2Dirs.lean:51-58`）证明出口永远不是 `Sum.inl`，`seqTM` 的交接条件不可满足。
2. **读头压什么符号**？57 步出口压在 `sep` 上（`a6867f8`），左挪机要 `start` —— 差一个符号就整段报废。
3. **左带多长 / 远端空白几格**？L7bj 就死在 `[none]` vs `[]`。写法固定为「左带长度 + 远端空白规范形」。

### 闸 3 · 停机语义（`halted` 真不真）

`TM.halted c := c.state = M.accept ∨ c.state = M.reject`（`TuringMachine.lean:54`），它**天生吸收**
（`run_of_halted`，同文件 100）。三段式检查：

- **真不真**：`phaseTM` 的运行态恒不停机（`phaseTM_not_halted`）；57 步接受点也**不停机**
  （`accept_not_halted`，`StepAccept.lean:114`）——它停在 `Sum.inr ⟨phShift, start⟩`，`nextS phShift = phShift` 自环，
  58 步就漂走。**判定：闸 3 关闭。**
- **排他不排他**：`accept = reject`（`StepAccept.lean:50-52`，`rfl`）⇒ 接受与拒绝同真同假，
  这台机器不判定任何语言（`AUDIT_ACCEPT_20261202.md` 总判 ③）。
- **补到什么程度才算过**：`stepV2Decide`（`f261538`）只完成了类型层（`phAcc`/`phBad`、`haltedD`、
  两种停机构型互异）；`pdelta` 未改 ⇒ 真正跑到 57 步仍落 `Sum.inr`。**闸 3 仍关闭**，直到段 2/3 落地。

> 一句话：**闸 1、2 决定「能不能接上」，闸 3 决定「接上了算不算判完」。** 今天所有长链最多过闸 2。

---

## 4. 「跑 T 步」怎么定义 —— **选 ②：T 段归纳（分层链）**

### 候选与代价

**① 分层解释器（一台相位机，相位里带「层」）**
- 要什么：把 `Layer` 编进 `PhaseSys.P`（`P := 层 × 相位`），`next` 在层边界做 `layer+1`，
  外加每层的入口不变式与层间带面桥；终结相位（`stepV2Decide` 的 `phAcc/phBad`）负责收口。
- 代价：动 `pdelta` 核心 + 重证 48/57/9 的 `decide` 链（审计 `AUDIT_ACCEPT_20261202.md` Q5 路 A
  估 3–4 条线、核心引理重证、风险中）；且层数若依赖输入长度，等于重写一遍解释器（`InterpStep` 那条线已经在做）。
- 收益：一次到位，产出单机 `run (f T)`，直接喂 `haltsWithin` / `seqTM`。

**② T 次换机的归纳（在定理层归纳，不在机器层）**
- 要什么：一个 `Seg` 列表 + 每条腿已证的 run 等式 + 每个接缝过闸 2；归纳步用 `TM.run_add`
  （`TuringMachine.lean:92`）。步数账 = 各腿之和（今天 71 = 57 + 14 就是两条腿的实例）。
- 代价：近零。不新造机器、不动 `pdelta`、每条腿都是现成定理。
- 收益：立刻能写「T 轮之后带面是什么」；T 轮同机时还能进一步收成循环不变式（见下）。

### 选择：**②**

理由一句：**今天唯一被证明可行的就是它**——L7bl 的 71 步单机 run 被 `step_go_bad` 明确否掉（`2940bf4`），
而 57+14 的两腿拼法当场通过；① 需要先把 `pdelta` 拆成 continue/finish 两支并重跑全部 `decide`，
在闸 3 还关着的时候做 ①，等于在流沙上盖楼。

### ② 的正式形状（明天照这个写）

```lean
/-- 一段：步数 + 入口 + 出口（同机同状态类型；跨机时按 §2.2 加显式状态映射）。 -/
structure Layer (Q : Type) where
  n : ℕ
  entry : Cfg Q Γ          -- 本层入口（上一层的出口，已过接缝）
  exit  : Cfg Q Γ          -- 本层出口（形态三问齐备）

/-- 主定理形状：链上每段都是 Seg，总步数 = Σ n，末配置 = 最后一层的 exit。 -/
theorem layered_run (M : TM Q Γ) (Ls : List (Layer Q)) (hne : Ls ≠ [])
    (hconn : ∀ i, i + 1 < Ls.length → (Ls[i+1]).entry = (Ls[i]).exit)  -- 接缝已过 §2
    (h : ∀ L ∈ Ls, Seg M L.n L.entry L.exit) :
    M.run (Ls.map (·.n)).sum (Ls.head hne).entry = (Ls.getLast hne).exit
```

（上面是形状不是可编译代码：`hconn` 在异机时换成 `TapeBlankEq` 版 + 状态映射；实现时按需补。）

两个必须遵守的附则：

1. **同机循环优先**：若某一轮满足「出口带面 = 入口带面（逐字或 `TapeBlankEq`）+ 状态回到同一 `start`」，
   则该轮可归纳成 `run (T * n)`，**不需要 T 台机器**——这是唯一既保持单机、又不用改 `pdelta` 的形态，
   应优先把轮做成这个形状（今天的 57+14 还不满足：出口带面 ≠ 入口带面）。
2. **① 不废弃，降级为装配步骤**：等闸 3 由 `stepV2Decide` 段 2/3 打通后，再把 ② 的链**静态展开**成
   一台相位机（层号在构造期固定，不上带）。若层数依赖输入，则改用 `InterpStep` 那条解释器线，不在这里硬造。

---

## 5. 给明天的硬建议（可直接当卡）

1. **卡 A（60 行，零风险）**：把 `Seg` + `Seam`（逐字/等价两版）落成 `PvsNP/LayeredSim.lean`，
   只含定义与 `run_add` 归纳骨架，不碰任何机器。验收：`example` 能把 57+14 重述成两段 `Seg`。
2. **卡 B（验证契约）**：把 L7bl 的 71 步改写成 `Seg` 链（48 / 9 / 14 三段），证明成本应接近零
   （三条腿都是现成定理），用来证明契约不是纸上文章。若重述时卡住，说明 §2 的判据表漏了一种接法，先补表。
3. **卡 C（闸 3 优先）**：`stepV2Decide` 段 2/3（改 `pdelta`、57 步落 `Sum.inl`）。**在这张卡完成前，
   禁止开任何「≥72 步」或「判定 L」的卡**——否则又是「能跑不能判」，重复 `AUDIT_ACCEPT_20261202.md` 的坑。
4. **写作规范（强制）**：每张卡的「出口」栏必须写三行——状态标签 / 读头符号 / 左带长度与远端空白规范形。
   缺一行就不许开工。L7bj 和 L7bl 的返工全是这一栏没写。
5. **禁止事项**：不许用 `TapeBlankEq` 反向传输下游腿（单向，§2.3）；不许给 `Leg` 伪造 accept 来套 57/71；
   不许在接缝处「假设带面相同」而不给出等式或等价证明。

---

_契约：L7bp 线，2026-12-02，基于 `e77aed9`；只读，未改代码、未 build。_
