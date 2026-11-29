# L28 · oracle 版枚举循环 `loopOTM` —— 交付说明

**文件**：`PvsNP/EnumLoopOracle.lean`（1203 行，50 个 def/theorem，零 sorry、零新 axiom）
**gate**：`lake env lean PvsNP/EnumLoopOracle.lean` → `EXIT=0`（只有 `if_pos/if_neg` 的 deprecation 警告，全仓库同款）
**依赖**：`PvsNP.EnumLoop`（`loopTM` / `homeAt` / `loop_step_wrap` / `loop_round` 系列）、
`PvsNP.SpaceBoundTM`（`Cfg.space` 的 `step_space_le_succ` / `space_le_step_space` / `homeAt_space_le` /
`loopRejectCfg_space`）、`PvsNP.OracleVerifiers`（`OTM` / `orun` / `OCfg`）、`PvsNP.OCat`（`OTM.orun_succ`）。

---

## 1. 机器：`loopOTM`

```lean
def loopOTM (B : OTM Qb (Option Bool)) : OTM (Qb ⊕ Fin 6) (Option Bool) where
  toTM := EnumLoop.loopTM B.toTM     -- 状态空间/δ 与纯 TM 版逐字相同
  ask  := Sum.inl B.ask
  yes  := Sum.inl B.yes
  no   := Sum.inl B.no
  wr   := fun q g => match q with | Sum.inl qb => B.wr qb g | Sum.inr _ => none
```

要点：**没有新造 oracle 机制**，`ask/yes/no/wr` 只是接到内层机 `B` 那三个态上；
`toTM` 直接复用 `loopTM`，所以捕获不了任何新的 oracle 行为。

- 内层那半边：`loopOTM_ostep_wrap`（`B` 没停机时 `ostep` = `B.ostep` 再套 `Sum.inl`，
  **缓冲逐字跟上**，因为 `wr` 逐字继承）→ `loopOTM_orun_wrap`（整段 `orun` 对应）。
- 计数器那半边：状态全是 `inr _` ⇒ `≠ ask = inl B.ask`，且 `wr (inr _) _ = none` ⇒
  `loopOTM_ostep_inr`（单步 = `loopTM` 的 `step`，缓冲原样）→ `loopOTM_orun_inr`（整段）。

## 2. 交付清单（条目 1–6）

| # | 定理 | 说明 |
|---|---|---|
| 1 | `loopOTM` | OTM 版枚举循环（上面那台） |
| 2 | `loopOTM_run_prefix` | **前缀版可达**：只假设 `k < K₀` 的候选干净接受，就把第 `k ≤ K₀` 个候选走到；步数 `≤ k·(b+2m+7)`。**没有抄旧 `loop_found` 里那条不可满足的前提**（前提是逐候选的 `InnerAcceptPrefixO`，形状照 `CertEnum.certEnum_run_prefix`） |
| 3 | `loopOTM_run_found` | 前缀版找到见证：≤ `k₀(b+2m+7)+b+1` 步落 `homeAt (inr 4) s₀` |
| 3 | `loopOTM_run_exhausted` | `2^m` 个候选全接受 ⇒ ≤ `(2^m−1)(b+2m+7)+b+1+(m+1)` 步落 `inr 2`（溢出） |
| 4 | `loopOTM_accepts_iff` | **判定定理（成）**：接受 ⟺ 存在长度 `m` 的被拒候选 |
| 5 | `loopOTM_halts_space` | **两出口停机 + 全程空间 `≤ m+2`（成）**；非空实例：`loopOTM_found_halt_space` / `loopOTM_exhausted_halt_space` |
| 6 | 本文件 | |

### 4 的细节（反向是重点）

- 反向不变量 `oreInv`（四种形态：内层机在跑 / 计数器在自增 / 已接受带见证 / 已溢出），
  `oreInv_zero` + `oreInv_step` + `oreInv_all`，靠三条单步引理（`loopOTM_ostep_wrap`、
  `loopOTM_ostep_inr`、两个 `loopOTM_ostep_accept/reject`）走完。
- 关键小引理：`loop_counter_states`（计数器一轮 `k₁ ≤ 2m+6` 步、`0 < k₁`、以及**沿途状态全是
  `inr 0/1/3`**）、`loop_home_left_states`、`loop_overflow_states`。
  这条「沿途状态」是 OTM 版才需要的新东西：纯 TM 版 `revInv` 不需要知道状态形状
  （不存在「问 oracle」这回事），OTM 版必须证明计数器段撞不上 `ask`。
- 结论：`loopOTM_accepts_only_on_reject`（⟹，只靠内层机接口）+
  `loopOTM_some_reject_accepts`（⟸，经 `loopOTM_walk`）+ `loopOTM_accepts_iff`。

### 5 的细节（空间怎么算）

- 定义 `ospc c := c.cfg.space`（缓冲不算：`OCfg.buf` 只写、不影响带子）。
- `ospc_ostep_le_succ` / `ospc_le_ostep_ospc`：`ostep` 三步分支里
  `halted` 与 `ask` 都**不动带子**（`answer` 只换状态格），只有 `plain` 走一步，故空间最多涨 1 且单调。
- `orun_ospc_le` + `orun_ospc_le_of_final`：**终点装得下 ⇒ 全程装得下**
  （不需要「沿途不停机」这条，纯靠单调）。
- 两个出口的终点空间：接受出口 `homeAt (inr 4) s`（`s.length = m`）→ `≤ m+2`（`homeAt_space_le`）；
  穷尽出口 `⟨inr 2, 0^m ++ [none], none, []⟩` → `= m+2`（`loopRejectCfg_space`）。

## 3. 内层机预算怎么接（问的就是这条）

接口是**逐候选、带 oracle、干净停机**的两条 Prop：

```lean
def InnerAcceptPrefixO (B) (A) (b m K₀) : Prop :=     -- 前缀版（loopOTM_run_prefix 用）
  ∀ k < K₀, ∀ s, s.length = m → incN k 0^m = some s →
    ∃ t, t ≤ b ∧ B.orun A t ⟨homeAt B.start s, []⟩ = ⟨homeAt B.accept s, []⟩ ∧
      ∀ i < t, 状态 ≠ accept ∧ ≠ reject

def CleanHaltsB_O (B) (A) (m b) : Prop :=            -- 全候选版（反向/判定/穷尽用）
  ∀ bs, bs.length = m → ∃ t ≤ b, (停在 accept ∨ 停在 reject) ∧ 之前不停
```

接法：**每个候选的 `b` 步预算**是唯一的契约，复合机的账是
`内层 t (≤ b) + 交接 1 + 自增 k₁ (≤ 2m+6) ≤ b + 2m + 7`，逐轮相加，故
- 第 `k` 个候选：`k·(b+2m+7)`；
- 找到见证：`k₀·(b+2m+7) + b + 1`；
- 全部试完：`(2^m−1)(b+2m+7) + b + 1 + (m+1)`。

所以内层机的**空间**预算**没进这几个定理**：空间的账是 `m+2` 那半边（计数器/候选带），
与内层机自己的空间无关——这一点很重要：`loopOTM` 只保证「候选带 + 计数器」`m+2`，
**内层机在候选带上跑的时候自己占了多大空间，本文件不管**（那属于 `W ∈ OracleP A` 那台
verifier 的空间账）。如果装配要「整台机器空间 `≤ d(|x|)`」，需要另外一条
「内层机空间 ≤ 某界」的接口 + 一次 `max` 的放缩；本文件把这条路留清楚了：
`ospc_ostep_le_succ` 已经把「每步最多涨 1」交出来，加一条内层机的 `ospc` 上界就能接。

## 4. 还剩什么（精确缺口）

1. **真实 verifier → `InnerAcceptPrefixO` / `CleanHaltsB_O` 的实例化**（语言半的最后一段）。
   具体要的是那台「判 `y ∈ W` 要问 `A`」的 OTM 的 `orun` 预算证明：
   签名形状
   `theorem verifier_clean : CleanHaltsB_O V A m b`，`b` 取多项式；
   现在仓库里查得到的 `ODecidesInTime`（`Relativization.lean:95-130`）只到「决定语言」，
   没有「带空缓冲干净停机」这一层。
2. **缓冲区纪律**：本文件假设 `B.wr B.accept _ = none`、`B.wr B.reject _ = none`
   （`hwrA` / `hwrR`），即停机那一步不往查询缓冲里写。真实 verifier 满足，但它不在这条接口的
   显式假设里——接实例化时要把这两条一起证明。
3. `loopOTM_run_prefix` **没带「沿途不停机」这一条**（纯 TM 版有）。这是**故意的**：
   空间半靠 `orun_ospc_le_of_final`（单调性）而不是靠「终点没停机 ⇒ 全程没停机」，
   所以不需要。若下游有地方要用「前缀不停机」（比如时间/空间交替论证），
   缺的引理名建议：`loopOTM_run_prefix_nonhalt`
   （形状照 `EnumLoop.loop_round_nonhalt`，多带一个 `∀ i < K, ¬toTM.halted (orun i c).cfg`）。
4. L26 那条**前端机物化 `m = q.eval |x|`** 与本文件正交，仍然缺（`no_fixed_m_slice_chain_for_nil_slice`
   已经钉死「固定 `m` 的机器认不出非常数切片」）。

## 5. 只读约束遵守情况

- 只新建 `PvsNP/EnumLoopOracle.lean` + 本 NOTES；**没改任何已有 `.lean`**
  （`git status` 里 `Audit.lean`/`PvsNP.lean`/`EvalPolyTM.lean`/`PhaseNoHalt.lean`/`RejectDecider.lean`
  的改动是别人/别的会话留下的，本文件一个字节都没动）。
- 没跑 `lake build` / `tools/gate.sh`；没开子代理；没碰 `ExactBlockOdo.lean`/`EvalPolyTM.lean`/`UniversalFinS3.lean`。
- commit 前缀 `feat(L28):`，只 `git add` 本文件 + 本 NOTES，没有 `git add -A` / `--amend`。

## 6. 复现

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/EnumLoopOracle.lean > /tmp/l28.log 2>&1; echo EXIT=$?
```
→ `EXIT=0`。
