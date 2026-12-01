# AUDIT_假设账 —— 7 条头条定理的每个前提，到底有没有被用到

日期：2026-12-01　执行：S2-N51-hypaudit（只查账，不写定理，零仓库改动）

## 0. 方法 + 一句结论

**方法**：逐条前提做扰动。把「定理签名 + 证明体」原样抄到 `/tmp/probe_*.lean`，只把**那一条**前提换成 `True`
（或按 §B 换成更弱形状），然后 `lake env lean /tmp/probe_x.lean`。判据：编译失败 ⇒ 承重；通过 ⇒ 装饰 / 可弱化。
每条都先跑「基线」（一字不改的抄写）确认能过，所以扰动后的差异只可能来自那一条前提。

**方法坑（必须先说）**：这四个文件都写了 `set_option linter.unusedVariables false`
（`BridgeClosed.lean:40`、`AlgClasses.lean:27`、`AlgContainsP.lean:26`、`NaturalNoPatch.lean:31`），
所以卡上说的「通过但有 unused 警告」这条路**走不通**——警告被全局关了。本审计改用「前提换成 `True` 还能不能编译」判装饰，
这比警告更硬（`True` 帮不上任何真证明）。

**一句结论**：17 条前提里 **2 条纯装饰**（`algOracle_congruent` 的 `hm`/`hnb`），**4 处可实质弱化**（`hdec`×2、`hF`×2），
其余承重；另有 3 条 `[Fact p.Prime]` 是「陈述需要、证明不用」，删不掉，不算装饰。**没有发现第二个 `hsize`**（即没有别的前提是彻底空转的）。

## 1. 总表

| 定理（文件:行） | 前提 | 类型 | 证据 |
|---|---|---|---|
| `polyTimeBridge_closed`（BridgeClosed.lean:360） | `hdec` | 承重 · **可弱化** | 换 `True` → 探针:24 `closedDag_eval … hdec` 类型不符；弱化形状见 §B-1（机检通过） |
| 同上 | `hC` | 承重（必须整条 iff） | 换 `True` → 探针:26 `testFn_eq_decider_list hC` 失败；只留 `→` 单向也失败（该引理 NaturalFinal.lean:154 要两向） |
| 同上 | `hK` | 承重 | 换 `True` → 探针:20 `hK n` 失败；且形状被结论 `(2^m)^K+K` 钉死，结论不变就弱化不了 |
| `polyTimeBridge_closed_exists`（:379） | `hdec` | 承重 · **可弱化** | 只转发给 :385；换 `True` 失败；弱化版机检通过（§B-2） |
| 同上 | `hC` | 承重 | 换 `True` → :385 失败 |
| `no_natural_property_dag_closed`（:597） | `hNat` | 承重（三件都用） | 换 `True` → :599 `hNat.1` 失败；`Large` 在 NaturalFinal.lean:234 用，`Useful` 经 :199 的 `hNat.2.2` 用 |
| 同上 | `hsec` | 承重 | 换 `True` → :608–609 失败（「只用到一点」的讨论见 §C-2） |
| 同上 | `hF` | 承重 · **可弱化** | 换 `True` → :609 失败；换 `∃ F, F ∈ PPoly` 则 exit 0（§B-3） |
| `no_natural_property_dag_closed_ge1`（NaturalNoPatch.lean:128） | `hNat` | 承重 | 换 `True` → :130 失败 |
| 同上 | `hsec` | 承重 | 换 `True` → :140 失败 |
| 同上 | `hF` | 承重 · **可弱化** | 换 `True` → :140 失败；`∃ F, F ∈ PPoly` 通过（§B-4） |
| `P_subset_AlgP`（AlgContainsP.lean:116） | `[Fact p.Prime]` | 承重于**陈述**，证明不用 | 删掉 → `failed to synthesize Fact (Nat.Prime p)`（`AlgP`→`algOracleBit` 定义要它，AlgOracleBit.lean:187）；全文 `Fact` 只在 :116 出现一次 |
| `AlgP_subset_AlgNP`（AlgClasses.lean:50） | `[Fact p.Prime]` | 同上 | 删掉 → `synthInstanceFailed`；证明只有 `fun _ h => Or.inl h`（:52），不碰它 |
| `algOracle_congruent`（AlgClasses.lean:66） | `[Fact p.Prime]` | 承重于**陈述** | 删掉 → 无法陈述 `algOracleBit`（同上理由） |
| 同上 | `hm : 0 < m` | **装饰** | 删掉 → 编译通过、0 error；证明体 :72 只调 `otm_congruent`，压根不提 `hm`；文件自己 :64–65 也写了「本定理本身不需要它们」 |
| 同上 | `hnb : 0 < nbits` | **装饰** | 单独删掉也通过（0 error） |
| 同上 | `h` | 承重 | 换 `True` → :72 `otm_congruent … h` 失败 |

> 卡片把第 6 项写成两条定理（`AlgP_subset_AlgNP` + `algOracle_congruent`），表里拆成两行，故共 7 条定理。

## §A 装饰品清单（2 条，不是空）

1. `algOracle_congruent` 的 `hm : 0 < m` —— 删掉照样编译。纯摆设。
2. `algOracle_congruent` 的 `hnb : 0 < nbits` —— 同上。

两条都是「为了和 `AlgP`/`AlgNP` 的参数形状对齐」而带上的（文件注释自己承认），**证明零消费**。
建议：要么删掉，要么在注释里明写「仅为 API 对齐、非证明所需」，免得下次又被当成承重假设。
（其余 15 条都不是摆设；其中 3 条 `[Fact p.Prime]` 属于「陈述必需」——见 §C-1。）

## §B 可弱化的前提（4 处，都可直接抄）

- **B-1 `polyTimeBridge_closed.hdec`**：把
  `DecidesInTime M L (fun n => p.eval n)`（要求**所有** `x : List Bool`、含停机）
  弱化成
  `∀ n (v : Fin (2 ^ n) → Bool), (M.run (p.eval (2^n)) (M.init (List.ofFn v))).state = M.accept ↔ List.ofFn v ∈ L`
  —— 不要停机、只管长度 `2^n` 的真值表输入上的隶属关系。机检：`/tmp/probe_ptb_weak_hdec.lean` exit 0。
  意义：收口 DAG 只会被喂 `Dag.extend v` 这一种输入，停机那半条本来就没进证明（`closedDag_eval_state` 只做模拟，
  停机由保持层无条件保持，见文件头 :358）。**这条定理真正吃的东西比 `DecidesInTime` 少得多。**
- **B-2 `polyTimeBridge_closed_exists.hdec`**：同一弱化形状，机检 `/tmp/probe_pte_weak.lean` exit 0。
- **B-3 `no_natural_property_dag_closed.hF`**：`(F : BoolSeq) (hF : F ∈ PPoly)` → `(hF : ∃ F : BoolSeq, F ∈ PPoly)`
  （前提更弱：不用点名一个具体函数），结论不变。机检 exit 0。
- **B-4 `no_natural_property_dag_closed_ge1.hF`**：同上，机检 exit 0。
- 附注（**不确定**，未机检）：B-3/B-4 或许能再往前走一步、彻底删掉 `hF`（因为 `PPoly` 显然非空，常数族就行，
  参考 NaturalProofs.lean 的 `const_false_has_circuit`）。但那是「新写一小段证明」，不是扰动试验，本审计没做。

## §C 无法判定的 / 看着能弱化其实等价的（诚实区）

- **C-1（3 条）`[Fact p.Prime]`**：`P_subset_AlgP`、`AlgP_subset_AlgNP`、`algOracle_congruent` 各一条。
  删了**陈述就不合法**（`AlgP`/`algOracleBit` 的定义要这个实例），所以既不能说装饰，也不能说可弱化：
  它承重的是**陈述**、不是**证明**。真要拿掉，得先改 `algOracleBit`/`AlgP` 的定义（建一个不需要 prime 的口径），
  那是新活，超出「扰动」范围。**明确的下一步是「改定义」而不是「改签名」。**
- **C-2 两条屏障的 `hsec`**：下游只用到**一个具体 c**（`max c₀ (k+1)`，NaturalFinal.lean:237–238），
  看起来能弱化成「只对某个 c 成立」。但那个 c 依赖 `k`/`c₀`，用 `∃ c` 写不出来。
  而「只要求 `c ≥ 1`」这条路我推了一下，是**等价**不是弱化：`SecureAgainstSmallDag C c n₀` 随 `c` 增大而**变强**
  （允许的测试族 `2^(c·m)` 变大、要骗过的上界 `1/2^(c·m)` 变小），所以 `c=1` 能反推 `c=0`，两种写法互相蕴含。
  **这条是推理，未机检，标「不确定」**——建议别当成改进项。
- **C-3 `hC` 换成按 `v : Fin (2^n) → Bool` 量化**：`decode` 在 `Fin (2^n)→Bool` 与 `BoolFn n` 之间是双射，
  形状等价、不算弱化。未机检。
- **C-4 `hK`、`hNat`**：前者形状被结论钉死；后者三件套（Constructive / Large / Useful）都在流水线上真被用（见总表证据），
  未找到可弱化形状。

## 附录：探针（全部在 /tmp，已删；复现命令）

`export PATH="$HOME/.elan/bin:$PATH"` 后
`lake env lean /tmp/probe_<名>.lean`。
探针清单：`ptb_base / ptb_A_hdec_True / ptb_B_hC_True / ptb_C_hK_True / ptb_D_hC_fwd_only / ptb_weak_hdec`（T1）、
`pte_base / pte_a_hdec / pte_b_hC / pte_weak`（T2）、`nnp_base / nnp_a_hNat / nnp_b_hsec / nnp_c_hF / nnp_d_hF_exists`（T3）、
`ge1_base / ge1_a_hNat / ge1_b_hsec / ge1_c_hF / ge1_d_hF_exists`（T4）、`psub_base / psub_a_noFact / psub_b_named`（T5）、
`asn_base / asn_noFact`（T6a）、`aoc_base / aoc_a_no_hm_hnb / aoc_b_no_hnb / aoc_c_h_True`（T6b）。
全部探针写在 `/tmp`，默认输出落 `/tmp`，**没有写进 `.lake/build`，也没有新建任何仓库内 `.lean`**。
`NaturalNoPatch` / `AlgContainsP` 最近改过、`.lake/build` 里没有它的 olean，所以 T4/T5 的探针是**整份文件复制到 /tmp 再改**，
其余五条是「import 仓库模块 + 重述定理」，都先跑基线确认通过。
