# AUDIT_ACCEPT_20261202 · `stepV2` 体系的「接受」到底能不能判

审计对象：`PvsNP/StepTMV2.lean`（342 行）、`StepV2Shift.lean`（199）、`StepAccept.lean`（152）、`StepV2Compose.lean`（128）
基线 commit：`73f4eeb`（另参 `StepFinal2.lean:617`、`SeqTM.lean:145/152/389`、`TuringMachine.lean:54/79`、`StepV2Dirs.lean:51`、`StepTMV2Run.lean:286`）
性质：只读审计，未改任何 `.lean`，未跑 `lake build`。

## 总判

**③ 语义问题**（以 ② 接口故障的形式暴露；**不是** ① 编码问题）。
一句话：这台机器每一步都对，但它没有一个「判定」的动作——`accept` 与 `reject` 是同一个字面，
且真正的接受点是「运行态 + 固定带形」，处在那里 `halted` 为假、下一步就失效。

---

## Q1 `phaseTM` 的 `accept` / `reject` 到底是什么

| 项 | 位置 | 内容 |
|---|---|---|
| `phaseTM.accept` | `StepTMV2.lean:73` | `Sum.inl S.accP` |
| `phaseTM.reject` | `StepTMV2.lean:74` | `Sum.inl S.badP` |
| `pdelta` 三条支 | `StepTMV2.lean:60-70` | `inl _ → (inl badP, stay)`；子机 accept → **`inr ⟨next p, start⟩`**（65-66）；子机 reject → `inl badP`；否则 `inr ⟨p, q'⟩` |
| `stepV2` 的 accP/badP | `StepTMV2.lean:297-298` | `.rew5` / `.rew5`（同一个） |
| `stepV2Shift` 的 accP/badP | `StepV2Shift.lean:70-71` | `.phShift` / `.phShift`（同一个） |

结论（三条，都有定理）：
1. `accP = badP`（`StepAccept.lean:46`），故 `accept = reject` 逐字相等（`StepAccept.lean:50-52`，`rfl`）。
2. **子机 accept 分支永远不产出 `Sum.inl`**（`StepAccept.lean:54-62` `pdelta_accept`：回 `runSt (next p) start`）。
   即整机 `accept` 这个标签，**只能由 reject 分支写出**（`pdelta_inl`，`StepAccept.lean:49`）。
3. 有一个可执行的实证：`stepV2` 在「读头撞空白」时 1 步落 `Sum.inl .rew5`，定理写成「= accept」
   （`StepTMV2Run.lean:286-300` `stepV2_blank_accept/halts`）——而那一步走的正是**子机 reject**。
   于是「接受」在这台上是「拒绝路径的别名」。

所以 `badP` 的语义不是「整机拒绝」，而是「子机 reject 的落点」；`accP` 是「流水线跑完的那个相位」，
两者被塞进了同一个 `Sum.inl` 标签，语义在这里就塌了。

## Q2 有没有独立的停机谓词

- 全库唯一的停机谓词是 `TM.halted`（`TuringMachine.lean:54-55`）：`c.state = M.accept ∨ c.state = M.reject`。
  `phaseTM` **没有**自己的停机谓词，也没加字段（`StepTMV2.lean:71-79`）。
- 后果一：运行态恒不停机（`StepTMV2.lean:87-90` `phaseTM_not_halted`）。
- 后果二：57 步的接受点也**不停机**（`StepAccept.lean:114-126` `accept_not_halted(_run)`），
  因为它停在 `Sum.inr ⟨phShift, tm.start⟩`。
- 后果三：**没人负责停**。`nextS .phShift = .phShift`（`StepV2Shift.lean:170`）自环，
  accept 后子机重置为 `tm.start` 再挪一格 —— 越跑越远，永不停止（且 `IsAccepting` 在 58 步即失效）。
- 唯一能「停」的外部手段是 `TM.run T` 里写死步数，或事后用构型谓词 `IsAccepting`（`StepAccept.lean:69-74`）去认。
  「停」不在这台机器的定义里，只在外部的 T 里把步数写死。

## Q3 出口能否被下游认成「这一步算完了」

三个出口全是**运行态**（`Sum.inr`）：
- `stepV2_run2`：`StepFinal2.lean:617-621` → `runSt Ph.rew5 _`
- `stepV2_shift_right_run`：`StepV2Compose.lean:88-97` → `runSt PhS.phShift ShiftRightV3TM.tm.start`
- 57 步的接受构型：`StepAccept.lean:88-93`，state 同上

下游是谁、怎么认的：
- 标准接续机 `seqTM`（`SeqTM.lean:152-160`）：`accept := Sum.inr M₂.accept`，交接只在
  `seqδ` 的 `q = M₁.accept` 分支触发（`SeqTM.lean:145-147`），主定理还要求
  `hne : M₁.accept ≠ M₁.reject`（`SeqTM.lean:389-391`）。
- 三道坎全撞上：① 出口是 `inl`/`inr` 构造子不同，`c₁.state = M₁.accept` 不可满足
  （`StepV2Dirs.lean:51-58` 已证 `stepV2_run2_not_accept`）；② `accept = reject` 使 `hne` 不可证；
  ③ 即便硬接，交接后 M₂ 从 `start` 起跑，而这里根本没有「M₁ 结束」这件事。
- 另一个下游 `haltsWithin` / `acceptsAt`（`TuringMachine.lean:79-82`）也认证不了（`accept_not_halted_run`）。

现状（grep 全库）：`StepV2Compose.lean` / `StepAccept.lean` 目前**没有任何下游 import**
（`TapeMirror.lean` 里只是注释文字提到 `StepAccept`）。缺陷尚未扩散，但装配那一步必卡。

## Q4 影响范围：①②③

**判 ③**，理由分三层：

- **不是 ①**：带面编码与挪格全部 `decide` 核过（`StepV2Compose.lean:46-57` `embed_sim`、
  `88-97`；`StepV2Shift.lean:142-152`），带形 `accept_tape_shape`（`StepAccept.lean:104-112`）也对；
  `StepV2Dirs.lean:60-62` 明写「带面这一侧没有坎」。
- **是 ②**：凡以 `TM.accept` / `TM.halted` / `seqTM` / `acceptsAt` 为接口的下游全部接不上（见 Q3）。
- **更是 ③，且比 ② 严重**：`accept = reject` ⇒ 这台机器**没有判定这个动作**。
  强形式：把 `acceptsAt` 用在这台上，「接受」与「拒绝」同真同假，故它不能判定任何语言；
  又因永不 halt（Q2），它是「处处不停」，本来也不是 decider。
  于是这不是「跨机串联才有的接缝问题」，而是「这台机器不是 decider」——
  任何「本流水线在多项式时间内判定 L」的陈述在语义上是空的。

对「一步模拟的正确性」本身：**不影响**。`run 57` 的带面结果逐字正确（`StepV2Compose.lean:110-128`
两条 `decide` 小测）。受影响的是「运行 ⇒ 判定」这条推理链，不是「运行 ⇒ 带面」。
故 48/57 步的既有定理无需改（它们都是构型层面的事实），被挡的是最终装配。

## Q5 最小修法（两条路）

**路 A · 加显式停机态（真 decider）**
改 `pdelta`（`StepTMV2.lean:60-70`）：子机 accept 且当前相位为终结相位时回 `Sum.inl accP`；
给 `PhaseSys` 加 `fin : P → Bool`（或独立 `finP`），并保证 `accP ≠ badP`。
- 代价：动核心 `pdelta` + `phase_run`（`StepTMV2.lean:189-231`）需拆成 continue / finish 两支；
  `stepV2_run2`（48 步）、`stepV2_shift_right_run`（57 步）、`stepV2Shift_run`（9 步）的**陈述**
  全部要改成终点 `Sum.inl`，并重跑 `decide` 链；只有这样才能证 `seqTM_run` 的 `hne`。
- 规模估计：3-4 条线，核心引理重证，风险中。

**路 B · 用构型谓词（已半成，但要补三条）**
保留 `pdelta`，以 `IsAccepting`（`StepAccept.lean:69-74`）为准。
- **必须先补的三条缺口**：
  ① **吸收性不成立**：57 步后相位自环、子机重置 → 58 步 `left.length = 3`，谓词立刻为假。
     所以 `IsAccepting` 是「一个时刻」不是「一个状态」，不能当 `halted` 用（`TM.halted` 天生是吸收的）。
  ② **排他性未证**：没有定理说坏路径（子机 reject 分支）到不了 `IsAccepting` 构型。
  ③ **下游适配**：`seqTM` 用不了，需自写 `IsAccepting` 版的组合引理。
- 代价：便宜（1 条线内可做），但换不到 TM 级 decider，最终定理仍需路 A。
- 折中（推荐）：**路 B 锁死 57 步 + 一层 3-5 行 adapter 机**（在 `IsAccepting` 区域把状态跳到真
  `accept`/`reject` 标签），既不动 `pdelta`，又能喂 `seqTM` / `haltsWithin`。这是路 A 的廉价版。

---

## 这是不是能挡住「跑 T 步」

- **挡不住「跑 T 步」这个计算动作**：`run T` 对任意 T 有定义；48 / 57 步的带面字面已证，
  可再用 `run_add`（`TuringMachine.lean:87-90`）外推。
- **挡住的是「跑 T 步就算判完」**：`haltsWithin` / `acceptsAt` / `seqTM` / 任何「这台机器判定 L」
  的陈述都无法成立（accept = reject、永不 halt、接受点不 halt）。
- **T = 57 的具体情形**：能证「57 步后带面是 `start·(b v·sep)·hd·E`、读头在 `sep`」，
  不能证「57 步后它接受了」——除非改用 `IsAccepting`，而该谓词 58 步即失效，仍不是 TM 意义的停机。
- 结论：**这一层可以继续「跑」，但不能「判」**；装配成 P/NP 语言的 decider 之前，
  必须先补路 A 或 adapter。

---

_审计：L7bk 线，2026-12-02，基于 `73f4eeb`；未改代码、未 build。_
