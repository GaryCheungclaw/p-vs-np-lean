# T29 · 三段整趟打包（n₃/s 自动取见证）

仓库 `frontier/p-vs-np-lean`，基线 HEAD `8232a51`（T24 的 NOTES）。

## 新增 `PvsNP/ThreePack.lean`（`lake env lean` EXIT=0，零 sorry）

T24 留的两件里第 1 件**已完成**：调用方不再需要手交 `(n₃, s)`。

| 定理 | 陈述要点 |
|---|---|
| `packM x t = |x| + 2(t+1)` | 三段机的候选宽度（`threeTM q t B` 的 loop 段宽度） |
| `packSteps x t n₃ = 3S1 x + 3S2 t |x| + n₃ + 2` | 整趟显式步数 |
| `LoopWitness B m` | `loop_decides` 左手边：`∃ K s, loopTM.run K (homeAt (inl start) 0^m) = homeAt (inr 4) s` |
| `RejWitness B m` | `loop_decides` 右手边：`∃ k t s, k < 2^m ∧ incN k 0^m = some s ∧ B.run t (homeAt start s) = homeAt reject s` |
| `three_run_exists_of_loop` | 给 loop 级见证 ⇒ 整趟 `packSteps` 步落 `encR (homeAt (inr 4) s)`（不需 `InnerOK`） |
| **`three_run_exists`** | `InnerOK B (packM x t) b` + `RejWitness` ⇒ `∃ n₃ s, threeTM.run (packSteps x t n₃) (init x) = encR (homeAt (inr 4) s)` |
| **`three_run_accept`** | 同上且 `∧ halted (…) ∧ (run …).state = threeTM.accept` |
| `three_run_accept_of_loop` | loop 级见证版：落点等式 + 停机（二元组） |

关键点：
- `(loopTM B).start` 定义上就是 `Sum.inl B.start`（`loopTM.start := Sum.inl B.start`），
  所以 `loop_decides` 的见证与 `three_run_from_init` 的 `hs` 形状**直接对齐**，无需 `simpa`。
- `threeTM q t B).accept = Sum.inr (Sum.inr 4)`，与 `encR (homeAt (Sum.inr 4) s)).state` 同形，`rfl` 收尾。

公理（`#print axioms` 实测）：四条全部 ⊆ {propext, Classical.choice, Quot.sound}。

## 第 2 件（4 段 `demoTM` retag）：未做

差的东西写清了：
- 目标：`demoTM = fourTM prefixTM shiftOneTM zoneTM2 loopTM`（`DeviceFull.lean:288`）在裸 `init x`
  上整趟落到 `encR (encR (encR …)) (homeAt (inr 4) s)`，把 T24/T29 这套「段语义 + 接缝 retag」
  从 3 段推广到 4 段。
- 缺的件：`ShiftOne.shiftOneTM` 段的**真输入语义**（`init (1^n) → homeAt (inl q) (1^n)`，`2n+2` 步）
  在 `ChainWire.lean` 里已有形状（`shiftOne_run`），但**接到 prefix 落点**（`homeAt (inl q) 1^{|x|}`）
  的入口 retag 与「`shiftOne` 输出带子 = zone 入口带子」两处需要新证；另外 `four_run` 需要
  `hNH₃`（三层复合机沿途不停机）这种新形状，不是把 3 段的 `segment_noHalt` 直接套。
- 工作量估计：~120–180 行，需先补 `shiftOne` 的 noHalt（`p1/c/back` 三态）再拼 retag，属中等活。
