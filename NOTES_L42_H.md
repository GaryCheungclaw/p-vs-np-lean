# NOTES_L42_H —— 站 `H`（系数族 `[c₀, c₁]`：`n ↦ c₀ + c₁·n`）

最后更新：2026-11-30 04:1x ｜ 文件 `PvsNP/SliceFamilyH.lean`（1100 行，**EXIT=0，零 sorry / 零假定理**）
提交：`42e14ea`（mul 段全绿）→ `327f9bd`（addTM/addStation/hTM/hStation）

---

## 1. 这个文件里有什么（全部已证，`Station` 实例）

| Station | 输入 `In n` | 输出 `Out n` | 步数 `p n` | 状态数 |
|---|---|---|---|---|
| `opnStation` | `⟨[], oo, 1^n⟩` | `⟨1^{n+1}, zz, []⟩` | `n + 2` | 4 |
| `markStation` | `oneEntry n = ⟨[], zz, 1^n ++ [none]⟩` | `⟨1^n ++ [zz], zz, []⟩` | `n + 3` | 5 |
| `mulStation c₁` | `⟨1^n ++ [zz], zz, []⟩` | `⟨B^n ++ [zz], zz, 1^{c₁n} ++ [zz]⟩` | `mulSteps c₁ n` | `c₁ + 13` |
| `addStation c₀ c₁` | `⟨B^n ++ [zz], zz, 1^{c₁n} ++ [zz]⟩` | `⟨B^n ++ [zz], zz, 1^{c₀+c₁n} ++ [zz]⟩` | `2(c₁n) + 3c₀ + 5` | `c₀ + 7` |
| **`hStation c₀ c₁`** | `⟨1^n ++ [zz], zz, []⟩` | `⟨B^n ++ [zz], zz, 1^{c₀+c₁n} ++ [zz]⟩` | `hSteps c₀ c₁ n` | `KH c₀ c₁` |

记号：`oo = some true`（`1`）、`zz = some false`（`Z`）、`B = none`（空白）。
**`B = none` 就是空白格** —— 所以左端那串 `B^n` 在 `PaddedTape` 口径下等价于空白填充，`add` 段完全不用搬移。

`hTM c₀ c₁ = (mulTM c₁).seq (addTM c₀)`，`hStation c₀ c₁ := (mulStation c₁).comp (addStation c₀ c₁)`。

## 2. 步数口径

* `mul`：每回合 `2(m+1) + 2P + 3c₁ + 9`（`m` 待吞数、`P` 已积 `1` 数），`mulRounds` 累加：
  `mulRounds c₁ 0 _ = 0`，`mulRounds c₁ (m+1) P = (2(m+1)+2P+3c₁+9) + mulRounds c₁ m (P+c₁)`。
  `mulSteps c₁ n = 2 + mulRounds c₁ n 0 + 4`（prologue 2 + 收手 4）。
  ⇒ **`Θ(n²·c₁)`**（每回合约 `2m + 2c₁(m) + 3c₁`，`m` 从 `n` 递减到 1）。
* `add`：`2p + 3c₀ + 5`（右行到右墙 `p+2` + 冲压 `2c₀` + 回程 `c₀+p+3`）。
* `hSteps c₀ c₁ n = mulSteps c₁ n + 1 + (2(c₁n) + 3c₀ + 5)`（`+1` 是 `seq` 交接步）。

## 3. `KH`（状态数）

```lean
def KH (c0 c1 : ℕ) : ℕ := (c1 + 13) + (c0 + 7)      -- = c₀ + c₁ + 20
```

`mulTM c₁` 状态类型 `MQ c₁ = Fin (c₁+1) ⊕ Fin 12`（冲压计数器 + 12 个控制相位），
`addTM c₀` 状态类型 `MA c₀ = Fin (c₀+1) ⊕ Fin 6`（计数器 + 6 个相位：`0` 起手 / `1` 右行 / `2` 左行 / `5` 落 `M` / `3` 接受 / `4` 拒绝）。
`seq` 取直和 ⇒ `KH = (c₁+13) + (c₀+7)`。

## 4. 安全性（`safe`）怎么过的

全部走 `safe_of_not_halted_pred`：只需「倒数第二步没停机」。四个 Station 都证明了
「`p n - 1` 步时状态 = 接受前的那一格」：

* `mul`：`p n - 1` 时状态 `mc 3`（`mul_run_detect` / 收手三步的终点）；
* `add`：`p n - 1` 时状态 `ac 5`（`add_pred`，回程最后一步之前）。

## 5. 本轮干了什么（32 个 error → 0）

接手的 WIP 里 `mul_emit` 那段（`c1'` 改名没改全、`mulTM c1' + 1`、`Nat.zero_le_refl` 都不成立、
`mul_detect3` 声明了两次）已整体重拆成三个可复用件：

* `mul_wall`：`mc 5` 右行到右墙（`P+2` 步）；
* `mul_push`（原有，未动）：计数器冲压 `2k` 步；
* `mul_back`：冲压完回 `M`（`c₁+P+2` 步）——再拼回 `mul_emit (2P+3c₁+4)`。

收手段合并成 `mul_run_detect`（`n = 0` / `n+1` 两支的配置现在统一，`n = 0` 分支原来误写成 `[none]`，实际是 `[zz]`）；
`mul_run_final_zero/succ` 合并成 `mul_run_final`；`mulStation` 重写（`exit` 用 `rfl` 级 `PaddedTape`，`safe` 用状态 `mc 3`）。

## 6. 还缺什么（诚实清单）

1. **`Out` 形态还不是前段约定**：`hStation` 的出口是 `⟨B^n ++ [zz], zz, 1^k ++ [zz]⟩`
   （头在中墙 `Z`，左侧 `B^n` 是空白填充）。前段 `polyEntry k = oneEntry k = ⟨[], zz, 1^k ++ [none]⟩`
   要求头在最左墙 `Z`、且中墙不存在。要把两者接上还差一个**归一段**：
   写空中墙 `Z`、把 `B^n` 留在左边当空白、头移到左墙（**不需要搬移**，因为 `B = none`），
   这正是 `PaddedTape` 允许的自由度，但还没证。
2. **`hTM_run` 只有 ∃ 形态**：现在是 `∃ L a R, run (hSteps) … = ⟨accept,L,a,R⟩ ∧ PaddedTape …`
   （= `hStation.exit`）。精确格局等式要走 `seq_run_append`（`PvsNP/SeqTM.lean:173`），
   接线时 `ofTap/mapState` 的规范性没打通，本轮先留 ∃ 形态（不是 sorry，是定义上等价的陈述）。
3. **上游没接**：`opn ▸ mark ▸ hTM` 的整链（`1^n` 从 `init` 起）不在本文件；
   `opnStation`/`markStation` 已绿，`comp` 两次即可，但还没写。
4. **步数上界只给了精确值，没给 Big-O 引理**：`mulSteps` 是精确递归式，
   `Θ(n²c₁)` 是手算（`Σ_{m≤n} (2m + 2c₁(n-m) + 3c₁)`），没写成 `IsBigO` 定理。
5. 按规矩**没跑** `lake build` / `tools/gate.sh`，只跑了
   `lake env lean PvsNP/SliceFamilyH.lean`（EXIT=0，0 error；只剩 `unusedSimpArgs` 一类 lint warning）。
