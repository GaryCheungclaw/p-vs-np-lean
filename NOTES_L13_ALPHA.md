# L13 · 缺口 A 收尾：字母表桥 `Fin m → Option Bool`

文件：`PvsNP/AlphaBridge.lean`（461 行）
判据：`export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/AlphaBridge.lean` → **EXIT=0**，`#print axioms` 里**没有 `sorryAx`**（只有 `propext` / `Classical.choice` / `Quot.sound`）。

## 1. 编码 / 解码

| 东西 | 形状 | 状态 |
|---|---|---|
| `embAB : Fin m → Option Bool` | `0 ↦ none`、`1 ↦ some false`、`≥2 ↦ some true` | ✅ |
| `decAB : Option Bool → Option (Fin m)` | 部分解码：像外落 `none` | ✅ |
| `decAB_embAB (hm : m ≤ 3)` | `decAB (embAB g) = some g` | ✅ 引擎 |
| `embAB_injective (hm : m ≤ 3)` | 单射 | ✅ |
| `embAB_three_surjective` / `embAB_three_bijective` | `m = 3` 时满 / 双 | ✅ 与 `Instantiate.optBoolFin3` 同款换名 |

`m ≤ 3` 不是装饰：`Option Bool` 只有 3 个符号，鸽笼决定了单射**当且仅当** `m ≤ 3`。

## 2. OTM 换字母表（`PvsNP` 根命名空间）

`OCfg.mapSym` / `OTM.mapSym`（`δ` 先 `invFun e` 解回旧符号再跑，写回再编码；`ask/yes/no` 不动；`wr` 吃的是查询位，不走编码）。
交换图全套：

* `OTMProof.mapSym_halted_iff` / `mapSym_ask` / `mapSym_answer` / `mapSym_plain`
* `OTMProof.mapSym_ostep`（单步）
* `OTMProof.mapSym_orun`（逐时刻；对 `t` 归纳）
* `OTMProof.mapSym_oinit`（初格局）
* `OTMProof.mapSym_accept_iff`（接受与否不变）
* `ODecidesInTime.mapSym`：**同步数界、同多项式**搬过去

⚠️ 名字坑（上一棒 20 个 error 里有 3 个是它）：`SymMap.lean` 里已有 `PvsNP.mapSym_halted_iff`（TM 版，参数 `(e) (M) (c)`）、`PvsNP.mapSym_run`（`(e) (he) (M)`）。
在 `namespace OTMProof` 里写不带前缀的名字会**解析到自己或到 TM 版**，参数序对不上。书写时 TM 版一律写全名 `PvsNP.mapSym_halted_iff`；OTM 版内部的递归改成对 `t` 归纳，不用方程编译器自引用。

## 3. 四条主线（全部成立）

| 目标 | 现在的样子 |
|---|---|
| `embAB_otm` | `M.mapSym (embAB (m := m)) : OTM (Fin k) (Option Bool)`，状态集/转移/查询缓冲原样 |
| `embAB_run` | `(embAB_otm M).orun A t (OCfg.mapSym embAB c) = OCfg.mapSym embAB (M.orun A t c)`（`hm : m ≤ 3`） |
| `embAB_run_init` / `embAB_accept_iff` / `embAB_accept_iff_init` | 初格局版本、接受与否不变（任意配置 + 初格局两种形状） |
| `embAB_decides` | `ODecidesInTime M A L T ⇒ ODecidesInTime (embAB_otm M) A L T` |
| `embAB_mem_oracleP` | `∃ k' m' M' p', ODecidesInTime M' A L (fun n => p'.eval n)`，取 `m' = 3`，`M' = (embAB_otm M).mapSym (optBoolToFin (le_refl 3))` —— 也就是 `Option Bool → Fin 3` 再套一层 `Instantiate` 的现成 transport。**字母表不是障碍**。 |

## 4. 接 `loopTM` 的三条落地条件（第 4 节）

`EnumLoop.loopTM` 固定 `Option Bool`，空白 `none`、输入字母 `some false` / `some true`：

* `M.toTM.blank.val = 0` ⟹ `(embAB_tm M).blank = none`
* `M.toTM.inp false = ⟨1, _⟩` ⟹ `(embAB_tm M).inp false = some false`
* `M.toTM.inp true = ⟨2, _⟩` ⟹ `(embAB_tm M).inp true = some true`

合起来：`embAB_loop_ready`。

## 5. 退化分支

* **`m = 1`**：像只有 `{none}`（`embAB_fin_one_range`）。于是
  `embAB_init_fin_one`：`(embAB_tm M).init x = ⟨start, [], none, replicate (x.length - 1) none⟩`
  —— 带子内容与 `x` 无关，只剩长度。
  推论 `embAB_init_fin_one_eq`（**只要 `x.length = y.length`，不需要别的假设**）：
  同长两个输入，初格局**一模一样**。所以「内层机在候选 `bs` 上跑」这类谓词
  （`Rejects` / `InnerAcceptPrefix`）在 `m = 1` 下退化成与 `bs` 内容无关，枚举永远分不出见证。
  → `m = 1` 的桥「成立但没用」：它把语言压成只依赖长度。
* **`m = 2`**：像 `{none, some false}`，`decAB (some true) = none`（`decAB_true_none_of_le_two`）。
  `loopTM` 自增第一轮就会写 `some true`，解码落空 → `invFun` 补全分支，等价性当场断。
* **`m ≥ 4`**：单射不存在（鸽笼），没有忠实桥。
* **结论**：能真接 `loopTM` 的只有 **`m = 3`** + 第 4 节三条约定（`embAB_three_bijective` + `embAB_loop_ready`）。

## 6. 已知残留（不影响判据）

9 条 warning，全是 lint 噪音：
* 4 条 `unusedSectionVars`（`OCfg.mapSym_buf/state`、`OTMProof.mapSym_ask/answer` 用不到 `[DecidableEq Q]`/`[Nonempty Γ]`；
  用 `omit ... in` 清掉会把 `mapSym_ask/answer` 的语句变弱（实测报“cannot omit referenced section variable”），故保留）
* 2 条 unused simp args（`embAB_init_fin_one` 的 cons 分支：`map_const_none_list` 与 `List.replicate_succ` 二选一即可，留着无害）
* 1 条 mathlib 本地改动提示

## 7. 修 error 的过程（交接用）

20 → 0，四类：
1. 名字遮蔽 3 处（见 §2 的坑）：`mapSym_halted_iff` / `mapSym_orun` 自引用。
2. `ℕ[X]` 记号：`open Polynomial` 在 `Relativization.lean` 里是文件级的，不传染；本文件 `section Instantiate` 里补了 `open Polynomial`。
3. `embAB_run_init` / `embAB_accept_iff_init`：`embAB_otm M` 要先用 `show`/`rw [show ... from OTMProof.mapSym_oinit ...]` 展开成 `M.mapSym embAB` 才能匹配重写模式；`accept_iff_init` 直接 `rw [embAB_run_init]` 再 `Iff.rfl`。
4. 退化节：`map_const_none_list` 语句里 `none` 的类型推不出来（要写 `(none : Option Bool)`）；`embAB_init_fin_one` 的 nil 分支不是 `rfl`（`TM.init` 走 `match`，且右边 `replicate (0-1)` 要 `simp`）。
