# L93 · 对抗性审计（只读）：前提里的真空 / 矛盾

新文件：`PvsNP/AuditVacuity.lean`（零 sorry / 零 admit；**未改动任何已存在 `.lean`**）。
gate：`lake env lean PvsNP/AuditVacuity.lean` → EXIT=0。

## 三态清单

| # | 对象 | 三态 | 依据 |
|---|------|------|------|
| 1 | `hnil : ∀ W ∈ OracleP A, [] ∉ W`（`SliceFamilyFinal:144`、`:212`；`SliceFamilyFinal:246` 是导出版）| **不可满足** | `hnil_forallW_unsat`：`Set.univ ∈ OracleP A`（`univ_mem_oracleP`）且 `[] ∈ Set.univ` |
| 2 | `SliceFamilyCorrect A (fun _ q => sel0 q)`（`sel` 不随 `W` 变）| **不可满足** | `sliceFamilyCorrect_const_unsat`；点名版 `sliceFamilyCorrect_v3style_unsat`（`sel := sliceMachineForAll …`）|
| 3 | `SliceFamilyLang A (fun _ q => sel0 q)`（`SliceFamilyAssembly:69` 的装配入口）| **不可满足** | `sliceFamilyLang_const_unsat` |
| 4 | `sliceFamilyCorrect_v3` 的**语言半**：`hbrW` + `hnotRejB` + `hclean` + `B` 形状（`hblank/hne/hsA/hsR`）| **可满足** | `W = ∅`、`B` 恒接受（三状态 `start≠accept≠reject`）：`hbrW` = 「从不拒」=「`y ∈ ∅`」；`hclean` 由「1 步进 accept」满足；`hbr_pointwise_sat` 已给 `hbrW+hnotRejB` 的证书 |
| 5 | `sliceFamilyCorrect_v3` 的 `hchain0` | **可满足** | V2 是**从** `chainFront0_no_accept` + `sliceChainFront_zero_hfront0` 把它**证出来**的（不是假定），故非真空 |
| 6 | `sliceFamilyCorrect_v3` 的 `hspace`（全局 `d`、`S n = n^d+d`）| **未能判定** | 本仓只有空间**上界**（`chainTM_space_le_dT5'`），无下界 ⇒ 无法证否；但 `uniform_d_slot_false_of_chain_space` 给出算术否证接口（见 §4）|
| 7 | `SliceFamilyNorm.no_uniform_norm`（否定结论）| **成立**（正确，未见漏洞）| 反例 `q = X^(E+1)`、`n = 2`；`X = 2·2^(E+1)+1`；`(X)^dT5 + dT5 ≥ 2^((E+1)dT5) ≥ 2^(2E+2) > 2^E + E`。用 `two_pow_counter E` + `omega`，`dT5 ≥ 2` 是关键 |
| 8 | `structure StepOk`（`SimIterate:148`，7 条含 `∃`/边界比较的守卫）| **可满足** | `stepOk_sat` 显式见证：`stepOkTM`、`W=4`、`P=3`、`c = ⟨2,[1,0],0,[0]⟩` |
| 9 | `MvSpec` / `RoundSpec`（`SliceFamilyHof:197/211`）| **未能判定** | 语义上存在（一元乘法机），但本仓无构造；无逻辑矛盾 |
| 10 | `Legal`（`PolyLayout:87`）| **未能判定** | 11 条数值约束；可疑点是 `aW : a+2 = W` 与 `Acell : ∀ p ∈ A, p.2 = false` 同时约束「满格值」与「格内布尔」——需 `Layout` 字段语义才能判 |
| 11 | `InnerOKPT`（`EnumInner:578`）/ `StateBounded` / `StateClosed` | **可满足** | 都是「存在机器/状态编号」型；`StateClosed` 还是有限合取（可判定），已自带 `stateClosed_decidable` |

## 关键判断

1. **本轮新增 3 条 Lean 证否**（#1、#2、#3），其中 #2/#3 是**同一个病**：`sel` 与 `W` 无关。
   `SliceFamilyHbr` 的「附带发现」当时只写在注释里、未形式化；现在形式化了，而且更强——
   它同时打死 `SliceFamilyCorrect`（`OAcceptsInSpace` 口径）与 `SliceFamilyLang`（state 口径）两个装配入口。
   结论：**任何** `sel` 不随 `W` 变的版本（V1/V2/V3/Assembly 逐字如此）都不是「待证命题」，是**假命题**。
   修法只有一条：`sel W q` 里 `B` 必须换成 `W` 的判定器（`SliceFamilyPerQ` 正在做的签名手术方向正确）。

2. **`hbr` 与 `hnil` 是同一个病的两个症状**：`hbr`（∀`W`）不可满足（L82 已证），`hnil`（∀`W`）
   也不可满足——不仅因为 `hbr` 逼出它，而且独立地因为 `univ` 就有 `[]`。V3 的逐点化处理是对的。

3. **`hspace` 不是真空，但也不是能证的东西**（诚实结论）：
   - `hspace` 的 `S n = n^d+d` 与 `q` 无关，而链在 `q = X^(d+1)` 处的自然空间是 `X^dT5+dT5`；
     只要链真用满自然空间，槽即假（`uniform_d_slot_false_of_chain_space`，纯算术 + `two_pow_counter`）。
   - 但仓库里没有机器级空间**下界**，只有上界（`chainTM_space_le_dT5'` 是 `≤`）。所以「槽为假」
     目前**证不出来**，只能证「给它一条下界它就假」。
   - 因此 V2 里 `hideal : 理想入口整链 ≤ |x|^dT5 + dT5`（`n = |x|`，而链输入长 `X ≈ 2·q.eval n + 1`）
     **不能**由 L76 的上界推出——它对 `deg q ≥ 2` 是**强于自然界**的要求。这是 L90 改 per-`q` `d`
     的真正理由：不是「写法难看」，是这个槽在全局 `d` 下几乎不可能成立。

4. **`no_uniform_norm` 本身没毛病**（逐行核过）：`hE` 在 `q = X^(E+1), n = 2` 处给
   `X^dT5+dT5 ≤ 2^E+E`，而 `two_pow_counter E` 给反向严格不等；`encInput_length` 拆出 `2m+1`。
   注意它的**适用范围**：它只否掉「单个 `E` 对所有 `q`」，**不**否掉 per-`q` 的 `S`。别把它当成
   「`hspace` 不可满足」的证明——那是两回事（上表 #6 与 #7 必须分开读）。

5. **`StepOk` 清白**：十条字段（含 `hl` 的「左带尾部非空」与 `he` 的 `P - state` 余量）能同时成立，
   见证已形式化。之前怀疑它的理由（`∃ u rs` / `∃ w ls` 两处非空要求）经查只是「不在带边界」。

## 未做 / 建议下一步

- `hspace` 要真正了结，需要 `chainTM` 的空间**下界**（至少「写 `m` 位候选就要 `m` 格」），
  这是新定理，不在审计范围。
- `Legal` 的 `aW`/`Acell` 冲突嫌疑值得 L94 单独查（要看 `Layout.A` 里是否含头格）。
- `MvSpec`/`RoundSpec` 建议造一台具体的 unary-mult TM 作为存在性证书，可顺带把
  `SliceFamilyHof` 的两条 `∃` 前提从「接口」降级为「已证」。
