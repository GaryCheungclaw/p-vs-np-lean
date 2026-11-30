# NOTES L79 · B / C 两槽（`hideal` / `hih`）——**证否：L76 的 `'` 版填不了**

**结论先读**：`NOTES_L78_V2.md` / `SliceFamilyV2.lean` 抬头写的「`hideal`、`hih` 可直接由
L76 `chainTM_space_le_dT5'` / `chainTM_ideal_halted_budget'` 填」，**是错的**。
那两条定理的见证集（`hacc` + `k₀`/`s₀`/`hbody`）**不可满足**，所以对任何具体 `B`
都交付不出来。两槽**仍未填**（B ❌ / C ❌）。

交付：`PvsNP/SliceFamilyBC.lean`（新文件，未改任何已存在 `.lean`）。
gate：`lake env lean PvsNP/SliceFamilyBC.lean` → **EXIT=0**；
六条定理 `#print axioms` 只有 `[propext]` / `[propext, Quot.sound]`，**零 `sorry`**。

---

## 1. 为什么填不了（一句话）

L76 的前提块里同时有：

```
hacc  : ∀ bs, |bs| = m → B 在 ≤ b 步内停在 ACCEPT（干净：之前不落 accept/reject）
hbody :            B 在 ≤ b 步内停在 REJECT    （同一个 m，候选 s₀，|s₀| = m）
```

`B` 是确定性机，停机后格局冻结（`TM.step_of_halted`、`TM.run_of_halted`）。两次停机
（`t₁` 停 accept、`t` 停 reject）无论谁先，后到的那次都被冻死在前者的状态上 ⇒
`accept = reject`，与 `hne` 矛盾。**跟 `hacc` 是否来自 `hclean` 无关**，这是前提块自己打架。

机检：`hacc_hbody_contradiction`（`SliceFamilyBC.lean` §2）。
打包成与 L76 前提块**逐字同形**的：`l76_primed_premises_false`（§3，两槽共用）。

### 语义上为什么 `hacc` 本来就写强了

`hbr : RejB B y ↔ y ∈ W`（`SliceFamilyV2` 的语言半）⇒ 真实 `B` 在长度 `m` 的候选上
**接受和拒绝都有**（`y ∈ W` 的拒、`y ∉ W` 的接）。而 `hacc` 要求**全体停 accept**。
所以 L76 的 `hacc` 不是「`B` 是多项式判定器」的正确物化，而是过强假设。

---

## 2. 口径桥到底能搬多少（§1 是真东西）

`hclean : CleanHaltsPTB B m (b m) 1` 的入口是 `homeBlanks B.start bs 1`
（`homeAt` 多一格**远端**空白），L76 用 `homeAt`。桥的做法：

| 步骤 | 用的件 | 结果 |
|---|---|---|
| 入口差一格空白 | `Padded` + `homeAt_padded_homeBlanks_any`（本文件补的**泛型**版；仓库里原来只有 `replicate m false` 版） | `Padded (homeAt … bs) (homeBlanks … bs 1)` |
| 跑 `i` 步 | `padded_run_state` | **状态**逐位相同 |
| 停机 | `CleanHaltsPTB` 的析取 | `∃ t ≤ b, state = accept ∨ state = reject`（`cleanHaltsPTB_state_homeAt`） |
| 想只要 accept | 需另加「从不落 reject」 | `cleanHaltsPTB_state_accept_of_noRej` |

**两个缺口，都不是「再写 20–40 行」能补的：**

1. **析取 vs 单一**：`CleanHaltsPTB` 只给 `accept ∨ reject`；要 `accept` 必须排除 reject
   —— 而那正是 `hbody` 要求的（同一个候选）。
2. **状态 vs 整条带子**：`Padded` 只保**状态**。`hacc` 要的是**配置逐字相等**
   `B.run t (homeAt …) = homeAt B.accept bs`；从 `homeBlanks … 1` 入口只能得到
   「状态 = accept」，`head/left/right` 可能多/少那格远端空白。这个方向**没有**可证的桥
   （只有反方向的 `padded_run`：从 `homeAt` 出发的结果可 padding 到 `homeBlanks`）。

所以口径桥我交了 **2.5 条**（3 条定理，约 55 行）：状态级全通，配置级与「只要 accept」
两处卡死在前提形状上。

---

## 3. 修法（给下一条线，本文件不实施 —— 不许改 L76）

L76 的 `hacc` 应**按下标受限**，而不是 `∀ bs`：

```lean
hbefore : ∀ (k : ℕ), k < k₀ → ∀ (s : List Bool), Count.incN k (replicate m false) = some s →
            ∃ t ≤ b, B.run t (homeAt B.start s) = homeAt B.accept s ∧ (之前干净)
hk₀rej  : ∃ t ≤ b, B.run t (homeAt B.start s₀) = homeAt B.reject s₀ ∧ (之前干净)
```

依据（都是现成的、而且是 **tail 泛型 + `CleanHaltsPTB` 入口**，根本不需要 `hacc`）：

* `EnumLoopBlanks.loop_walkPT`（`:316`）：走 `k` 轮，要么回到第 `k` 个候选起点、要么已接受；
* `EnumLoopBlanks.loop_some_reject_acceptsPT`（`:360`）：存在被拒候选 ⇒ 本机接受，
  步数 `K ≤ k₀·(b+2m+7)+b+1`（**比 `2^m·(C·m^D)` 更紧**）；
* 唯一缺的一块是「`K` 之前不停机」，对应 L76 现在的 `loop_found_blanks_nonhalt`
  （`EnumCandLen.lean:98`）——它的 `hacc` 也该同样按下标受限。改完 `hacc` 后那段证明
  结构不变（`loop_rounds` 的归纳里本来就只对 `k < k₀` 用）。

预期工作量：`loop_found_blanks_nonhalt` 的受限版 **60–100 行**（把 `loop_rounds` 的
`hacc` 参数改成「只到 `k₀`」），然后两槽各 30–50 行实例化。**这是 L80 的活。**

---

## 4. 交付清单

| 文件 | 内容 |
|---|---|
| `PvsNP/SliceFamilyBC.lean` | `homeAt_padded_homeBlanks_any` · `cleanHaltsPTB_state_homeAt` · `cleanHaltsPTB_state_accept_of_noRej` · `hacc_hbody_contradiction` · `l76_witness_unsat` · `l76_primed_premises_false` |
| `NOTES_L79_BC.md` | 本文件 |

* B（`hideal`）填没填：**没填**（证否：L76 见证集不可满足）
* C（`hih`）填没填：**没填**（同上，前提块逐字相同）
* 口径桥：**3 条定理 / 约 55 行**（状态级通，配置级与 accept-only 卡在前提形状）
* `sliceFamilyCorrect_v2` 还剩几槽：**3 个里还剩 2 个**（`hideal`、`hih`；`hPsp` 是 A 线，别抢）
  —— 但这 2 槽需要**先修 L76 的前提**，否则任何「填法」都是空真。
