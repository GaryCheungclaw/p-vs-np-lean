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

## 第 2 件（4 段 `demoTM`）：半成（retag 已证），剩余卡点已定死

**已证**（`DevFourPack`，零 sorry）：

| 定理 | 内容 |
|---|---|
| `demoTM_init` | `(demoTM q t B).init x = encL (encL (encL (prefixTM q).init x))`（四段 `inp/blank` 一致） |
| **`seam_prefix_shift`** | `nextCfg (shiftOneTM q0).start (prefix 落点)` **=** `homeAt (Sum.inr .p1) (1^|x|)` —— 即「前缀落点 = `shiftOne` 入口」这处 retag，逐字成立（带子不动） |

**卡在哪（实测，不是猜）**：`shiftOne` 从「在家形」入口（左文 `[none]`）起跑，落点左文会变成
`[none, none]`（多一格空白）。实测（`#eval`，Q=Unit）：
- `shiftOneTM ()` 从 `⟨p1, [none], some true, [some true]⟩` 跑 8 / 10 步 → `([none,none], some true, [some true])`；
  而从裸 `init (1^2)` 起是 `([none], some true, [some true])`（`shiftOne_run`）。**只多左文那一格空白。**
- 于是 `zoneTM2` 的入口左文变成 `[none,none]`。而 `ZoneCtl2.all_run` 的入口前提写死
  `hP₀ : P₀ = [] ∨ P₀ = [none]`（`ZoneControl2.lean:222`），`round_run` 的核心就是靠这条做左走停位；
  实测 `zoneTM2 0 ()` 从 `⟨g 1, [none,none], some true, pack [true]⟩` 跑 10 步落
  `([none,none], some false, [some false, some false, some false])`，与规范落点
  `homeAt (inl ()) 0^3 = ([none], some false, [some false, some false])` **不等**（多一格空白）。

所以 4 段整趟剩下的两件活：
1. `shiftOne_run_fromHome`：`shiftOne` 从 `⟨p1, [none], ·⟩` 起跑，`2n+2` 步落 `⟨inl q0, [none,none], ·⟩`
   —— 中等活，现成小件（`p1_step` / `c_run` / `back_run`）都对 `P₀` 是通用的，照抄 `shiftOne_run` 的归纳即可，~50 行；
2. `zone_run_from_home₂`：`zoneTM2` 入口左文允许 `[none,none]` —— **贵**：`all_run`/`round_run`
   的 `hP₀` 是写死的，要重证 `round_run` 核心（或改 `all_run` 的接口），属 T 级工作量；
   或者绕开：给「前缀→迁移」接缝换一条**不产生多余空白**的路线（例如把 `shiftOne` 段换成
   ChainWire 已证的「裸 `init (1^n)` → `homeAt`」，但那要求前缀落点带子 = `init` 形，现证不到）。

结论：**只差上面 1+2 两块**，不是「接缝 retag」的问题（那处已经证光了）。
