# L122 · 走 A 路总装（引擎帧整条是 `f6` 的像）：**判词 = 不可行**

日期：2026-11-30 · 交付：`PvsNP/UniversalStep6RouteA.lean`（**182 行**，`EXIT=0`）
`import PvsNP.UniversalStep6Final / UniversalEngineConfined / UniversalIsolate`；**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalStep6RouteA.lean` → `EXIT=0`（仅 unused-variable / unused-simpArg 弃用类 warning，与本仓他卡同款）。
`#print axioms`：本文件 6 条主定理只依赖 `[propext, Classical.choice, Quot.sound]`。零 sorry / 零假定理。

---

## §0 出口判词

| 问题 | 答 |
|---|---|
| A 路可行吗？ | ❌ **不可行**（机检）。不是「窗口摆得不好」，是**字母表不相容** |
| 卡在哪儿？ | `engineFrame_image` 的输入形是 `cfgSym f6 c` ⇒ **整条带子**必须是 `f6` 的像；`layIso6` 必含裸 `mkA`，`f6` 的像**永不含 `mkA`**（`f6_ne_mkA`）⇒ 引理**在任何布局带上都实例化不了**。挪锚、挪窗口都没用：锚本身不在像里 |
| L115 的广义帧 `EngineFrame`（帧全任意）能用吗？ | ❌ **它是假的**（机检 `engineFrame_l115_false`）。引擎末步「读回写回 + stay」写的是 `f6 (dec6 g)`，右尾必少一格；`EngineFrame` 声称右尾原样 ⇒ 与已证的 `engineFrame_image` 长度矛盾 |
| `stay` 分支拼成了吗？ | ❌ **没拼**。卡点不在 `stay`（`stepByEntry_stay_head` 已证 `stay` 时入口块不动），在**它前面那段（引擎）**：进不了带（§1）+ 末步必吃块右侧第一格（§2） |
| 正确的下一步 | 按 `EngineFrameGen`（§3，右尾首格 `g ↦ f6 (dec6 g)`）证引擎段，然后**一步 `wAnchor`**（L115 §7，已证）补锚；或改布局留一格牺牲空白（L101 §2 方案 (b)） |

---

## §1 A 路第一刀：布局永远不是 `f6` 像带（机检）

* `layIso6_mem_mkA`：`mkA ∈ layIso6 w d e L R`。
* `layIso6_no_f6_image_tape`：`∀ t, layIso6 … ≠ t.map f6`。
* `layIso6_no_f6_image`：`¬ ∃ c, layIso6 … = tapeOf (cfgSym f6 c)`。
* `image_run_no_mkA`（结构性结论）：**任何** `mapTM f6 dec6 M` 的 `run` 在 `f6` 像上跑完仍是 `f6` 像
  （`mkA ∉ tapeOf (run …)`）⇒ 这类段机**既不产锚也不吃锚**。

> 这就是 L68 §2 那句「段机基底字母表必须自带锚」的帧版：`copySpan6n`、`deltaEngine6` 都是
> `mapTM f6` 抬升，因此**结构上**焊不进含锚布局。A 路要成立，只有两条出路：
> (i) 段机改成裸 `Sym6`（自带锚）——那就是 route B + `EngineFrameGen`；
> (ii) 布局改成「整条带子都在 `f6` 像里」——等于**放弃 `mkA/mkB` 锚**，`decLay6` 与四条移位机全部重做（千行级），不可取。

---

## §2 A 路第二刀：L115 `EngineFrame` 是假的（机检）

反证只用**已证**事实，不新算 `run`：

1. `EngineFrame` 在 `L = []`、`rest = f6 none :: []` 处给出落点右尾 = `f6 none :: []`。
2. `engineFrame_image`（L120 §5，已证）在 `L0 = rest0 = []` 处**起点是同一配置**，落点右尾 = `[].map f6 = []`。
3. 同一 `run` 的两个结果必须相等 ⇒ `[] = f6 none :: []`。长度矛盾（`List.cons_ne_nil`）。

⇒ L115 §7 的 `wAnchor` 不是「手术式优化」，是**必需件**。（L115 把它当「可选修复」记账，这里修正。）

---

## §3 正确的目标形 `EngineFrameGen`

```
∀ L (g : Sym6) (rest : List Sym6),
  run (7w+3) ⟨go1 0, L, f6 (some true), (bits e).tail.map f6 ++ g :: rest⟩
    = ⟨haltAccept, ((bits e').map f6).reverse ++ L, f6 (dec6 g), rest⟩
```

* 左帧 `L` 整段任意 `Sym6`（引擎只右移 + 窗口内回扫，**不碰**左帧 —— 这条待证，是 route B 的核心）；
* 右尾首格 `g` 被改写成 `f6 (dec6 g)`：`g` 是像 ⇒ 不变（`dec6_f6`）；`g` 是裸锚 ⇒ 抹成 `f6 none`（`mkA_ne_f6none`）；
* `engineFrameGen_consistent`（机检）：`g = f6 none`、左帧取像时**精确退化**成 `engineFrame_image`。

**布局事实（机检）** `layIso6_second_block_then_mkA`：
`layIso6 = P ++ ent6b w e ++ mkA :: (R.map f6 ++ mkB :: (L.map f6 ++ [mkB]))`
—— 目标块右侧**紧邻就是 `mkA`**，正是引擎末步要写 `f6 none` 的那一格。⇒ 必须先解决这一格。

---

## §4 还差哪段（诚实清单）

| # | 段 | 状态 |
|---|---|---|
| S1 引擎（裸 `Sym6` 帧） | `EngineFrameGen`（§3） | ❌ 未证。估：`mapTM_step_frame` 改一版（「本步之后左长 ≥ 帧长」）+ 四相位位置归纳，约 200–300 行（即 L120 §6 的 1–3 条） |
| S2 补锚 / 留白 | `wAnchor`（L115 §7 已证 1 步）**或** 布局 (b) | ⚠️ `wAnchor` 已有机检砖，缺「引擎落点在正确位置」= S1 |
| S3 `stay` 收尾 | `stepByEntry_stay_head`（L115 §3，已证） | ✅ 只等 S1/S2 |
| S4–S8 | 同 L101 §2 表（`right`/`left` 移位与 `sym` 字段 S5/S7 缺口） | ⚠️ 与卡无关，未变 |
| S9 摆头 | 不需要 | ✅ |

**结论一句话**：A 路的字面版（用 `engineFrame_image` 绕过禁闭）**证否**；能走的是
「`EngineFrameGen` + 一步 `wAnchor`」，其代价就是 L120 §6 那 1–3 条 —— **没有免费的午饭**，
但 L115 `EngineFrame` 这个「免费版目标」必须从账上去掉。

判据：零 sorry / 零假定理；不改任何已存在 `.lean`；不跑 `lake build`。
