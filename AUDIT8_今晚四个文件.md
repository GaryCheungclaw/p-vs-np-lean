# AUDIT8 · 今晚四个文件逐条机检（S2-N101）

- 仓库：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`ac963f9`（审计时未改动任何源码）
- 对象：`PvsNP/StateMoveTM.lean`(459 行, `966a840`) · `PvsNP/CarryTradeoff.lean`(399 行, `c695bb7`) · `PvsNP/WalkTM.lean`(400 行, `ac963f9`) · `PvsNP/InterpComposite.lean`(514 行, `0c03e55`)
- 手法：`lake env lean /tmp/p8_*.lean`（探针跑完已删），无 `lake build`、无全库、无改源码、无改 `tools/check_docs.py`
- 旁证：`tools/check_docs.py` → `OK: 857 files, no new false claims`（文档点名的 decl 都存在）

## 0. 一句话结论

**103 条定理零 `sorry`、公理全干净（⊆ propext/Classical.choice/Quot.sound）、四台机器都真的会停机、步数/状态数大体逐条对得上；但 `CarryTradeoff` 有一条名不副实的「伪权衡」`carry_tradeoff`、两处「注释比定理强」（`blind_write_needs_states`、`C_cannot_deliver_three`）、一处数字与标签错（`blockWidth` 的「⌈log₂ m⌉」），`StateMoveTM` 有一句「两条诚实边界都在正文里给成定理」不实。**

## 1. 总表

| 文件 | 定理数 | 干净 | 可疑（定理级） | 装饰/重导出（轻） | 文档级问题 |
|---|---|---|---|---|---|
| `StateMoveTM` | 22 | 22 | 0 | 0 | 2（`\|Qmv\|=4+\|Sym\|`；「都在正文里给成定理」） |
| `CarryTradeoff` | 32 | 29 | **3**（`carry_tradeoff` / `blind_write_needs_states` / `C_cannot_deliver_three`） | 3（`B_stateCount_indep` / `A_meets_lower_bound` / `B_perCell` 等重导出）+ 1 处数字标签错（`blockWidth`） | 3（B 栏「步数」；LaTeX 残渣；C 栏因果） |
| `WalkTM` | 20 | 20 | 0 | 0 | 0（§0 的「假」论证是散文，但方向对） |
| `InterpComposite` | 29 | 29 | 0 | 4（四条主定理的 `c` 白带） | 1（`c` 白带未注明） |
| **合计** | **103** | **100** | **3** | **7** | **6** |

公理/`sorry` 总账：对 103 条定理逐条 `#print axioms`（`/tmp/p8_ax_all.lean`）→ **0 条例外**，全部 ⊆ `{propext, Classical.choice, Quot.sound}`；四文件 grep `sorry|admit|native_decide` → 无（只有 `by decide` 用在有限可判目标上）。

## 2. 三个特别重点的结论

### 2.1 `CarryTradeoff.carry_tradeoff` = **伪权衡（并排，不是权衡）**

实际签名（`#check` 原样）：

```
carry_tradeoff : ∀ (c : MachineCode), 0 < c.m →
    Fintype.card (CarryCtrlF c.m) = 2 * c.m + 1
  ∧ Fintype.card ShiftCtrl = 4
  ∧ (∀ D, BSteps D (blockWidth c.m) = D * blockWidth c.m * (blockWidth c.m + 2))
  ∧ (∀ D, BSteps D (blockWidth c.m) ≤ D * c.m * (3 * c.m + 5))
```

四个合取项的独立身份（机检）：

| 合取项 | 内容 | 实际情况 |
|---|---|---|
| ① | A 栏状态数 `2m+1` | `A_stateCount`，独立定理 |
| ② | B 栏状态数 `4` | `B_stateCount`，独立定理（比上游 `≤8` 强） |
| ③ | `∀D, BSteps D s = D*s*(s+2)` | **`BSteps` 就是这么定义的 ⇒ `fun _ => rfl` 即可**（探针实证） |
| ④ | `BSteps ≤ D*m*(3m+5)` | `BSteps_le_poly`，纯算术（`s≤m`、`s+2≤3m+5`） |

结论：**这不是权衡，是四条互不相干事实的并置**。理由：

1. 陈述里**没有 A 的步数**（`D+3` 只在 `A_steps_exact` 与注释里），而 B 栏却带了步数 ⇒ 两栏不对称，连「A 大状态小步 / B 小状态大步」这句对照都没进定理。
2. **没有任何「此消彼长」命题**：既没证明「状态数压到 4 ⇒ 步数 ≥ 某某」，也没证明「步数压到 D+3 ⇒ 状态数 ≥ 某某」。
3. **C 栏根本不在定理里**（文件标题却叫「搬运三选一」）。
4. 四条事实可分别由四个独立定理重述，去掉本条不丢任何信息；把 A 状态数换成任意 `k` 仍成立同型（探针 (g) 实证）。
5. 三条线的「同一动作」也不同型：A 的字母表是 `Fin c.m`，B 是 Bool 块，C 是 `Option Sym` —— 无法在同一实例上比。

另外该定理 docstring 有 LaTeX 残渣：`（$c^0$$|Γ|^1$）`（`CarryTradeoff.lean:349`）。

### 2.2 `blind_write_needs_states` 的 `hg : Function.Injective g` —— **必要**，但前提本身偏弱

- **`hg` 必要性：是。** 去掉后陈述为假。反例（探针 (a)，已机检）：
  `Q = Unit`、`Γ = Bool`、`m = 2`、`f ≡ ()`、`g ≡ false`、`M.δ ≡ ((), false, stay)`：
  前提 `∀i, (M.δ (f i) a).2.1 = g i` 成立，而结论 `2 ≤ card Unit = 1` 假。
- **真正的缺陷是「写出」这个词**：前提只约束 `δ` **表**，不约束运行时。取 `f i := M.accept`（停机态），`δ` 照样可映到任意 `g i`，但 `step` 在停机态是恒等 ⇒ **一格没写**（探针 (h) 机检：`Mhalt.step ⟨true,l,a,r⟩ = ⟨true,l,a,r⟩`）。所以注释「控制要在读同一符号 `a` 时**写出** `m` 个符号」比定理强；定理是「δ 表把 `(f i, a)` 映到 `g i`」。
- 无空前提：`A_delivers` 给出可达正例（`carryMF` 的 `.toCell`），`A_meets_lower_bound` 把它接上了。

### 2.3 `WalkTM.rewindM_run_ge` —— **不是包装，干净**（但很便宜）

`rewindM_run_ge` 的证明只用了通用 `leftLen_run_lip` 的第二个不等式（`入口 left 长 ≤ 出口 left 长 + t`），**与 `rewindM_run` 的精确等式完全解耦**，也不是它的推论；两者只在 `t = n = |P|+1` 这个实例上「夹成等号」。所以：**不是装饰品/不是同一证明的包装**。诚实地说，它的信息量 = 「每步左带长至多变一」的一条实例化（3 行），且前提（出口 `left = []`）较强；`walkToMarkM_run_ge` 同理（用第一个不等式）。两条都成立、都不空（前提在 `t=n`/`t=|mid|+2` 时可达）。

## 3. 逐条清单

### 3.1 `PvsNP/StateMoveTM.lean`（22 条，全干净）

| # | 定理 | 实际签名要点 | 判定 |
|---|---|---|---|
| 1 | `moveM_right_run` | `∀ pre suf c, (moveM right).run 4 ⟨idle, pre.reverse, mark, c::suf⟩ = ⟨fin, c::pre.reverse, mark, suf⟩` | 干净（**零前提**，精确 4 步） |
| 2 | `moveM_left_run` | `∀ pre suf d, (moveM left).run 4 ⟨idle, d::pre.reverse, mark, suf⟩ = ⟨fin, pre.reverse, mark, d::suf⟩` | 干净（零前提） |
| 3 | `moveM_right_tape` | `cfg.right = r1::rs → tapeOf(run 4 …) = tapeFwd (moveRightCons cfg r1 rs)` | 干净（`hr` 只是「右边那格」的分解前提，可达） |
| 4 | `moveM_left_tape` | `cfg.left = pre++[d] → …= tapeFwd (moveLeftCons cfg pre d cfg.head)` | 干净 |
| 5–6 | `moveM_right_noHalt` / `_left_noHalt` | `∀ t<4, ¬ halted (run t …)` | 干净；`t=4` 时确实 `fin`（探针 (i) 用 `halted` 机检） |
| 7–8 | `moveM_right_space` / `_left_space` | `zLen (run 4 …) = zLen 入口`（等式，不是 ≤） | 干净 |
| 9 | `setStateM_step` | `s'.val = s.val+1 → s.val < width → step ⟨s,l,a,b::rs⟩ = ⟨s', bitAt k' s.val :: l, b, rs⟩` | 干净 |
| 10 | `tail_drop` | `(xs.drop n).tail = xs.drop (n+1)` | 干净（工具） |
| 11 | `tm_run_one` | `M.run 1 c = M.step c` | 干净（`rfl`，注释已说明） |
| 12 | `setStateM_run_aux` | 不变式：`run t ⟨⟨0⟩,[],(bsS++rest).headD…,(bsS++rest).tail⟩ = ⟨ofLe width t ht,(bsS'.take t).reverse,(bsS.drop t++rest).headD…,…⟩`，前提 `bsS.length = width+1` + `htake` | 干净（`htake` 由 `stateBlock_take_succ_bit` 兑现，非自噬） |
| 13–16 | `stateBlock_getElem?` / `_getElem?_append_sep` / `stateBlock_getElem` / `stateBlock_take_succ_bit` | 块第 `i` 项 = `bitAt k i` | 干净 |
| 17–18 | `take_left_of_length` / `drop_left_of_length` | `xs.length = n → (xs++ys).take n = xs` / `.drop n = ys` | 干净 |
| 19 | `setStateM_run` | `(stateBlock width k ++ [sep]) ++ rest = w::r → run width ⟨⟨0⟩,[],w,r⟩ = ⟨⟨width⟩,(stateBlock width k').reverse,sep,rest⟩` | 干净（`hw` 恒可满足：取 `w,r` 为首/尾） |
| 20 | `setStateM_tape` | 同上 → `tapeOf = layoutFixed width ⟨k',…⟩`（精确等式） | 干净 |
| 21 | `setStateM_noHalt` | `∀ t<width, ¬ halted (run t …)` | 干净（`t=width` 时停，探针 (k)） |
| 22 | `setStateM_space` | `zLen` 等式 | 干净 |

**文档问题（2 处，非定理）**
- §0：「两条诚实边界（**都在正文里给成定理，不是注释**）」——不实。边界 1 的 `|Q| ≥ |Γ|` **在四文件里没有任何定理**（全库也无 `Fintype Qmv`/`card Qmv` 定理），而 `NOTES_L206_SHIFT.md:52` 自己写的是「推论（**非形式论证，本卡未形式化**）」。
- §0：「`|Qmv| = 4 + |Sym|`」——`Sym` 是无限类型（`data : ℕ → Sym`），Lean 里 `#synth Fintype Sym` 实测失败（探针 (e)）⇒ 这不是可陈述的基数等式。正确说法是「4 个固定状态 + 每个符号一个 `back c`」。

**加分项**：`moveM` 真机取代了历史 `step_local` 的 `∃ k ≤ 6` 装饰（这里是精确 4 步、无 `∃`、无 `≤`），且不需要 `step_local` 的 `hpre : pre 中无 mark`。

### 3.2 `PvsNP/CarryTradeoff.lean`（32 条：29 干净 / 3 可疑）

| # | 定理 | 判定 | 证据 |
|---|---|---|---|
| 1 | `alphabet_card` | 干净 | `card (Fin c.m) = c.m` |
| 2 | `data_inj` | 干净 | `Sym.data` 单射 |
| 3 | `symOf_injective` | 干净 | 由 2 |
| 4 | `alphabet_fits` | 干净 | `a.val < 2^blockWidth m`，`hm` 必要（`m≥1`） |
| 5 | `blockWidth_le` | 干净 | `log2 m + 1 ≤ m`，`m≥1` 时真（m=1:1≤1, m=2:2≤2） |
| 6 | `symBits_injective` | 干净 | 解码左逆 |
| 7 | `A_stateCount` | 干净 | `card (CarryCtrlF m) = 2m+1` 恰等（显式等势 `ctrlEquiv`） |
| 8 | `A_stateCount_strict` | 干净 | `2m+1 < 2(m+1)+1` |
| 9 | `A_delivers` | 干净 | 盲写见证：`δ (.toCell x) a` 的写出项 = `Sym.data x.val` |
| 10–14 | `emb_done_iff` / `halted_map` / `step_map` / `run_map` / `probeCfg_map` | 干净 | 有限控制 ↪ 上游 `CarryCtrl` 的逐步交换 |
| 15 | `A_steps_exact` | 干净 | `run (|left|+3) probeCfgF = ⟨done, mark::…, data a, …⟩`，精确 |
| 16 | `B_stateCount` | 干净 | `card ShiftCtrl = 4`（**强于上游 `carryBits_stateCount` 的 `≤8`**） |
| 17 | `B_stateCount_indep (m)` | **装饰** | `m` 在陈述里**完全不出现**（`card ShiftCtrl = 4`），纯白带参数 |
| 18 | `B_perCell` | **重导出** | 结论三项逐字 = 上游 `carryBits_steps` 的 `.1/.2.1/.2.2.1`，无新证 |
| 19 | `BCells_eq` | **重导出** | = 上游 `tapeToBits_length` 的实例（`D` 个符号 ⇒ `D*s` 比特格） |
| 20 | `BSteps_eq_encoded` | 干净 | 把定义 `BSteps` 与格数接上 |
| 21 | `BSteps_succ` | 干净 | 线性增量 `s(s+2)` |
| 22 | `BSteps_le` | 干净 | `s+2 ≤ 3s+5` |
| 23 | `BSteps_le_poly` | 干净 | `D*s*(s+2) ≤ D*m*(3m+5)`（`hm` 必要：`m=0` 时假，探针 (f)） |
| 24 | `blind_write_needs_states` | **可疑** | 见 §2.2：`hg` 必要，但前提只到 `δ` 表，不含「真的写」 |
| 25 | `A_meets_lower_bound` | **轻（名过）** | 结论 = `m ≤ 2m+1`，由 `A_stateCount` 一行可得（探针 (c)）；「A **恰好**踩到下界」不成立（2m+1 与 m 差一个因子 2） |
| 26 | `C_stateCount` | 重导出 | = 上游 `fetchStateCount_eq_two` |
| 27 | `C_write_is_read` | 重导出 | = 上游 `fetch_noWrite` |
| 28 | `C_cannot_deliver` | 干净 | 由 27 直接得 |
| 29 | `C_cannot_deliver_three` | **可疑** | 见下：真正原因是「读啥写啥」，**与 2 状态无关** |
| 30 | `carry_finite_alphabet` | 干净 | `card Alphabet = c.m ∧ card = 2m+1` |
| 31 | `carry_tradeoff` | **可疑（伪权衡）** | 见 §2.1 |
| 32 | `concrete_three` | 干净（部分数字） | `7 / 4 / BSteps 10 2 = 80 / blockWidth 3 = 2` 全部机检；注释里的「步 13」不在定理里 |

**`C_cannot_deliver_three` 的因果错**：探针 (d) 只用 `C_write_is_read`（不用 `Fintype`、不用 `blind_write_needs_states`、不用 card=2）就证出了同一条否证。所以「2 状态**因此**写不出 3 个符号」（`PvsNP/CarryTradeoff.lean` 文件头、§4、§7）是错因果：`fetchM` 永远写回读到的符号，**任何**状态数都写不出第二个符号。这条否证没有踩到 §4 的下界，不是「下界的否证侧」。

**数字核对表**

| 文档数字 | 出处 | 机检 |
|---|---|---|
| `2·c.m+1` | 文件头 / `A_stateCount` | ✓ |
| `\|left\|+3`（A 步数） | 文件头 / `A_steps_exact` | ✓ |
| `4`（B 状态） | 文件头 / `B_stateCount` | ✓（上游只有 `≤8`） |
| `D·s·(s+2)` | 文件头「步数」列 / `BSteps` | **⚠ 这是 `def BSteps`，不是任何 `run` 定理测出来的**；只有单格 `s+2`（`B_perCell`）与格数 `D*s`（`BCells_eq`），乘起来是手算，逐格复合无定理 |
| `s = log2 m + 1` | 文件头 | ✓ 与 `blockWidth` 一致 |
| `⌈log₂ m⌉` | `blockWidth` 注释 | **✗** `blockWidth 4 = 3` 而 `⌈log₂4⌉ = 2`；`8 → 4` vs `3`（探针 (b)） |
| `≤ D·m·(3m+5)` | 文件头 / `BSteps_le_poly` | ✓（仅 `m ≥ 1`） |
| `m=3：7 vs 4` | `concrete_three` | ✓ |
| `D=10：步 13 vs 80` | `concrete_three` 注释 | `80` ✓；`13` **未机检**（=10+3 手算） |
| `2`（C 状态） | 文件头 / `C_stateCount` | ✓（上游） |
| `\|left\|+state+4`（C 步数） | 文件头 | 本文件**未**机检 |

### 3.3 `PvsNP/WalkTM.lean`（20 条，全干净）

| # | 定理 | 判定 |
|---|---|---|
| 1 | `rewindM_step` | 干净（计数器 `<n` 时写回原符、左移） |
| 2 | `rewindM_walk` | 干净（强化版：从计数器 `s` 起走 `m+1` 步，前提 `s+m+1 ≤ n`） |
| 3 | `rewindM_run` | 干净（`\|P\|+1 = n` 时 `run n` 精确到带首，零附加前提） |
| 4 | `rewindM_step_val` | 干净（计数器每步 +1，δ 不看读符） |
| 5 | `rewindM_val` | 干净（`t ≤ n` 时状态恰 `⟨t⟩`） |
| 6 | `rewindM_noHalt` | 干净（`t<n` 不停；`t=n` 停） |
| 7 | `rewindM_space` | 干净（`zLen` 等式） |
| 8 | `walkToMarkM_step_cons` | 干净 |
| 9 | `walkToMarkM_step_mark` | 干净 |
| 10 | `walkToMarkM_prefix` | 干净（跨 `M₁` 到 `c` 上，`\|M₁\|+1` 步） |
| 11 | `walkToMarkM_arrive` | 干净（`\|mid\|+1` 步站上 `mark`，状态仍 `go`） |
| 12 | `walkToMarkM_run` | 干净（`\|mid\|+2` 步、`done`、头在 `mark`） |
| 13 | `walkToMarkM_space` | 干净 |
| 14 | `leftLen_step_lip` | 干净（一步内 `left` 长至多变 1，双向） |
| 15 | `leftLen_run_lip` | 干净（`\|Δ\| ≤ t`，双向） |
| 16 | `walkToMarkM_noHalt` | 干净（用 12 + 15 反证；推导正确：`t=|mid|+1` 时状态撞 `done/go`） |
| 17 | `rewindM_run_ge` | 干净（见 §2.3） |
| 18 | `walkToMarkM_run_ge` | 干净（前提把出口左带钉死，比 17 强，结论仍可达且紧） |
| 19 | `walkToMarkM_exit_moveM_entry` | 干净（出口左带 = `(L₀++a::mid).reverse`，接 `moveM` 入口形状） |
| 20 | `halt_tape_indep` | 干净（`halted` 与带子无关） |

**备注**：§0① 说「卡里那条『对任意 `pre` 停在 `left=[]`』按字面是假的」——方向对，但正式支撑只有 `halt_tape_indep`（停机只看状态），严格证明「不存在这样的机器」还需一步「轨迹由读到的符号序列决定」的论证（未形式化）。属 §0 自检散文，不算定理缺陷。§0 说「两条 `_run` 等式摊开后带子逐字相同、只搬头不写格（不单列定理）」——我手工核对成立（`rewindM` 与 `walkToMarkM` 的 `tapeOf` 两端确实逐字相同）。

### 3.4 `PvsNP/InterpComposite.lean`（29 条，全真；4 条带白带参数）

| 组 | 定理 | 判定 |
|---|---|---|
| §1 | `carryAt_blank`, `carryAt_step` | 干净（`rfl`） |
| §2 单步 | `comp_step_inl`, `comp_step_toLeft_cons`, `comp_step_toLeft_sep`, `comp_step_turn_cons`, `comp_step_toMark_cons`, `comp_step_toMark_mark` | 干净（前提 `x ≠ sep/mark` 必要且可达） |
| §2 run | `comp_run_succ`, `comp_run_one`, `comp_run_two` | 干净（`rfl`） |
| §3 扫描 | `comp_scanL`(`|bs|+2`), `comp_scanR`(`|bs|+2`), `comp_scanR_turn`(`|bs|+2`) | 干净（**精确**，不需 `noHalt`） |
| §3 承重 | `comp_roundtrip` | 干净（`2|left|+5`，与 `|left|+3` + `|left|+2` 相加吻合） |
| §4 交接 | `comp_handover`(1 步), `comp_step_scan_mark`, `comp_step_toCell`, `comp_carry`(2 步) | 干净 |
| §5 承重 | `interpAll_run`(`2|left|+8`), `interpAll_tapeOf`, `interpAll_space` | 干净；**`c : MachineCode` 白带**（结论不出现 `c`，`interpAll`/`startCfg` 都不吃 `c`；上游 `interpCtrl_indep` 已明说机器与编码无关） |
| §6 停机账 | `toLeft_state`, `toLeft_at_sep`, `toMark_state`, `toMark_at_mark`, `turn_scan_not_ready`, `interpBase_noReady` | 干净 |
| §6 承重 | `interpAll_noHalt` | 干净；同样 `c` 白带；`i = 2|left|+8` 时确实停机（探针 (j) 用 `halted` 机检） |

**数字核对**：`|left|+3`(scanL: `|left|+1` 个 `bs` + 2) ✓ · `|left|+2` ✓ · `2|left|+5` ✓ · `2|left|+8` = 5+1+2 ✓ · 1 步交接 ✓ · 2 步写 ✓。**诚实披露对**：文件明确写了「出口 ≠ `layoutFixed (c.simStep cfg)`，差改状态块 + 移头两件事」，与事实相符（`interpAll_tapeOf` 只改一格）。

## 4. 必须修清单（按严重度）

| # | 位置 | 问题 | 最小修法 |
|---|---|---|---|
| **M1** | `CarryTradeoff.carry_tradeoff` | 名不副实：四合一，无 A 步数、无 C、无任何「此消彼长」关系；第 3 合取项是 `rfl`。标题「搬运三选一 / 两栏对照」撑不住 | 改注释与名（如 `carry_two_columns_facts`），明写「三条独立事实的并置，不是权衡定理」；若要真对照，需加一条**同一 `cfg` 上 A 与 B 各跑一遍**的步数/状态对比（A 的 `D+3` 可从 `A_steps_exact` 取） |
| **M2** | `C_cannot_deliver_three`（+ 文件头 / §4 / §7 的「2 状态因此」） | 因果错：真正原因是 `C_write_is_read`（读啥写啥），与 2 状态无关（探针 (d) 只用 27 就证出同一条） | 改注释：这条否证的是「只读不写的机器」，不是「2 状态的机器」；若想真的用状态数，另找一台**会写**的 2 状态机器（本模型里不存在，可写成不可能命题） |
| **M3** | `blind_write_needs_states` docstring | 「**写出** `m` 个符号」比前提强；前提只约束 `δ` 表，`f i` 可以是停机态（那时一步不写，探针 (h)） | 改注释为「`δ` 表在读同一 `a` 时给出 `m` 个互异输出」；或在陈述里加 `∀ i, f i ≠ M.accept ∧ f i ≠ M.reject`（仍不等于「真的走到」，但至少排除退化解） |
| **M4** | `blockWidth` docstring | 「`⌈log₂ m⌉` 的具体实现」错：`blockWidth 4 = 3`，`⌈log₂4⌉ = 2`（探针 (b)；2 的幂处差 1） | 改成「`Nat.log2 m + 1`（= `⌈log₂(m+1)⌉` 的上界）」 |
| **M5** | `StateMoveTM` §0「两条诚实边界（都在正文里给成定理，不是注释）」 | 不实：`\|Q\| ≥ \|Γ\|` 无任何定理；`NOTES_L206_SHIFT.md` 自己标「非形式论证，未形式化」 | 改这句话（「边界 1 只有 NOTES 的非形式论证」），或补一条 `Fintype Qmv` 上的下界定理 |
| **M6** | `CarryTradeoff` 文件头「步数」列 + `carry_tradeoff` docstring | B 栏「`D·s·(s+2)` 步」是 `def BSteps`，不是 `run` 测量；逐格复合（`D*s` 格）无定理。另 `:349` 有 LaTeX 残渣 `$c^0$$\|Γ\|^1$` | 注释降级为「按单格成本 × 格数估算」；删残渣 |

## 5. 建议修（非必须）

1. `CarryTradeoff.B_stateCount_indep (m)`：`m` 在陈述里不出现，纯白带 —— 删掉，或改 `∀ m, card ShiftCtrl = 4`。
2. `CarryTradeoff.A_meets_lower_bound`：「A 恰好踩到下界」→ 改为「A 的状态数是下界的常数倍（`m ≤ 2m+1 ≤ 2·(m+1)`）」，这才是机检支持的。
3. `CarryTradeoff.B_perCell` / `BCells_eq` / `C_stateCount` / `C_write_is_read`：是上游定理的逐字重导出（body 就是 `exact ⟨上游…⟩`），建议注释标「重导出，无新证」，避免被当成 §3/§5 的新成果计数。
4. `InterpComposite` 四条主定理的 `c`：删参数，或注释明写「`c` 只为接口对齐；机器与编码无关（见 `InterpCtrl_indep`）」。
5. `WalkTM` §0①「按字面是假的」：补一句「轨迹由读到的符号序列决定（未形式化）」，或把它明确标成设计理由而非定理。

## 6. 我没能判定的

1. **`moveM` 是否「必须」有 `|Γ|` 个状态**：`|Q| ≥ |Γ|` 只是 NOTES 的非形式论证（NOTES 自己承认）。我没有形式化任何交换机的下界，也没有找到反例机器（在单带、一步只读写一格的模型下，我倾向为真但未证）。
2. **B 栏「`D` 个符号格整体右移 `D·s` 个比特格」的复合**：上游只给了单块 `carryBits_steps`，没有把 `D` 块串起来的 `run` 定理；`BSteps` 是定义出来的总账，无法机检「真的跑这么多步」。要不要补，取决于口径（论文里算成本 vs 机器实测）。
3. **`hm : 0 < c.m` 是否算「空前提」**：`MachineCode` 是自由结构，`m = 0` 的值可以构造（我构造过 `dummyCode`，只是 `m=1`）；仓库里没找到 `MachineCode` 的良构谓词，所以 `m=0` 的「机器」在语义上无意义但类型上存在。我把 `hm` 记为「非恒真、语义上合理的限制」。
4. **`step_local` 与 `moveM` 的「规格对齐」**：`moveM_right_tape` 对齐的是 `TapeLayout.moveRightCons`（布局层定义），不是 `SimCfg` 的 `simStep`；两者之间是否还有一层没接，超出本卡四文件范围，未查。

## 7. 复现

```
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean /tmp/p8_check1.lean    # 26 条 #check 签名
lake env lean /tmp/p8_ax_all.lean    # 103 条 #print axioms（0 例外）
lake env lean /tmp/p8_probe2.lean    # (a)(b)(c)(d)(f)(g) 反例/平凡性/数字
lake env lean /tmp/p8_probe3.lean    # (h) δ表≠真写；(i)(j)(k)(l) 真停机
python3 tools/check_docs.py          # OK: 857 files, no new false claims
```
（探针文件只在 `/tmp`，跑完已删；本报告是唯一新增文件。）
