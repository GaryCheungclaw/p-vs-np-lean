# L80 · `hacc` 下标受限版 + B/C 两槽真填（`PvsNP/SliceFamilyBC2.lean`，383 行）

gate：`lake env lean PvsNP/SliceFamilyBC2.lean` → **EXIT=0**，零 sorry / 零 admit，
公理只有 `propext` / `Classical.choice` / `Quot.sound`（10 个 `#print axioms` 全绿）。

## 一句话

L79 说「L76 两条 `'` 定理的前提块不可满足」——对。本文件照 L79 的修法把 `hacc`
换成**按下标受限**的 `AccBefore`，把 B（`hideal`）和 C（`hih`）在**可满足前提下**
重新推出来了。

## 1. 受限前提（新定义）

```lean
def AccBefore (B) (m b k₀) : Prop :=
  ∀ k < k₀, ∀ s, incN k 0^m = some s →
    ∃ t ≤ b, run t (homeAt B.start s) = homeAt B.accept s ∧ 干净
```

* 只谈**下标 `< k₀`** 的候选；第 `k₀` 个候选由 `Witness.body` 单独说「落 `reject`」。
* 两组前提落在**不同候选**上 ⇒ 不再有 L79 那种「同一候选既 accept 又 reject」的冲突。
* `accBefore_zero`：`k₀ = 0` 时 `AccBefore` **恒真**（`k < 0` 无解）——这条是「上一半前提
  永不自相矛盾」的机检证据（不是空话：L76 的 `hacc` 在 `k₀ = 0` 时仍然要求 `s₀` 接受）。

`Witness B b m` 结构 = `k₀ / s₀ / t₀ / hk₀ / hinc / ht₀ / before / body / safe`，
就是 L79 说的那一套「前 `k₀` 个接受 + 第 `k₀` 个拒绝」的紧凑打包。

## 2. 受限的「K 之前不停机」（活 1，成了）

| 定理 | 内容 |
|---|---|
| `loop_rounds_le` | `EnumLoop.loop_rounds` 的受限版：只归纳到 `k ≤ k₀`，每轮用 `AccBefore k (k<k₀)` |
| `loop_found_restricted` | `EnumLoop.loop_found` 的受限版：`K ≤ k₀(b+2m+7)+b+1`，停 `homeAt (inr 4) s₀`，**`K` 之前不停机** |
| `loop_found_restricted_blanks` | 搬到 `homeBlanks … 1` 入口（`padded_halted_iff` 逐位搬） |
| `loop_homeBlanks_found_full_restricted` | 三合一：`K ≤ 2^m(C·m^D)` + 停机 + `0..K` 空间 `≤ m+3` + 之前不停机 |
| `Witness.loop_full` | 上面那条的 `Witness` 包装 |

实现方式：把 `loop_rounds` 的归纳改成「`intro k; induction k`」，归纳假设带 `k ≤ k₀`；
`loop_found` 的其余部分（`loop_round_full_reject` + `loop_head_nonhalt_reject` +
`not_halted_run_add`）一行没改，因为机器事实本来就与 `hacc` 无关（L79 的判断正确）。

## 3. B / C 两槽（活 2、3）

| 槽 | 定理 | 说明 |
|---|---|---|
| B | `chainTM_space_le_handoff_restricted` | `0..s` 全程 `≤ Bsp0`，`s` **任意**（停机后冻结）|
| B | `chainTM_space_le_dT5_restricted` | `n^dT5+dT5` 形（L76 `chainTM_space_le_dT5'` 的替换）|
| C | `chainTM_ideal_halted_budget_restricted` | 显式多项式预算内停机（L76 `chainTM_ideal_halted_budget'` 的替换）|
| B' | `hideal_slot` | `sliceFamilyCorrect_v2` 里 `hideal` 的**逐字形状**（`m`、`n=|x|` 参数化）|
| C' | `hih_slot` | 同上，`hih` 的逐字形状 |

三条桥（`hloop` / `hnr` / `hch`）现在全部来自 `Witness.loop_full`，是**真前提推出来的**；
L79 §1 的口径桥（`homeAt` ↔ `homeBlanks … 1`）复用了它证过的 `padded_halted_iff` 路线。

## 4. L78 的 `sliceFamilyCorrect_v2` 能不能直接用？

**能，且不用改。** 两槽的**形状没变**（`hideal`：`∀ j ≤ sfun q x` 空间界；`hih`：
`sfun q x` 步内停机）。变的只是填法：从不可满足的 `'` 版换成 `_restricted` 版。
所以 v2 的装配代码原样保留，只需把两个前提换成 `hideal_slot` / `hih_slot` 的实例。

## 5. 还差什么（诚实清单，按重要性）

1. **`Witness` 一族（语言半）**：每个 `m ≥ 1` 要一台 `Witness B (b m) m`，即「枚举到第
   `k₀` 个候选时 `B` 拒它、之前各轮都接受」。这就是 `hbr`（`RejB ↔ W`）那条语言半的
   具体化：需要「`W` 在每个长度 `m ≥ 1` 上都非空」+ 取**最小**被拒下标
   （`Nat.find`，`m ≥ 1` 时 `k₀ ≤ 2^m-1`）。本文件没做这一步（不碰语言半，且要
   `W` 非空的假设，装配前提里目前**没有**）——**这是 B/C 真正剩的第一块**。
2. **数值 (b)**：`2·(|encInput m tab 0^m| + 1) ≤ n^dT5 + dT5`（`n = |x|`，`m = q.eval |x|`）。
   `|encInput m tab 0^m| = 2m+1+|tab|`，要 ≤ `|x|` 就得 `q.eval |x|` 的增长界
   （`q` 是**泛** `q`，`q.eval |x|` 可以任意大）⇒ 这条**不能**从 `1 ≤ q.eval |x|` 推出来，
   必须作为 `sfun`/`d` 的选点假设或换 `n := |encInput|` 的口径。L76 的 `'` 版其实用的是
   `n = |encInput|`；V2 的 `hideal` 字面写的是 `x.length^dT5`，**两者不一致**——这是
   L78 遗留的一处口径错位，v2 不改形状的话就得补增长界。
3. 未碰：`hPsp`（泛 `q` 前端空间）、`hbr`/`hnotRejB`、`m = 0` 支（`hchain0`）。

## 6. 没做的事

* 没改任何已存在的 `.lean`（只新增 `SliceFamilyBC2.lean` + 本文件）。
* 没跑 `lake build` / `tools/gate.sh`（按规矩）。
* 没碰 `SliceFamilyCT/Mv/UniversalIsolate`。
