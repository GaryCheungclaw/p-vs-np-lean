# L246 · 6 条「真·陈旧声称」定位 + 最小 diff 提案

基线：`2eb121e`（L244，`gate.sh --fast` 全绿）。`tools/check_docs.py` 的 `KNOWN_STALE` 里还剩这批名字，本文逐条定性并给出**最小 diff**。
本文**只出方案，不改任何 `.lean`**。涉及文件：`PvsNP/IterStitch.lean`（md5 `cf51e91c545aa14b1439d4f7e7d438c1`）。

## 结论总表

| # | 名字 | 唯一出现处 | 分类 | 真伪判定 |
|---|---|---|---|---|
| 1 | `mulU_out_cfS` | IterStitch.lean:11（模块头 bullet） | ① 标签名不副实 | **笔误类**：声称的「mulU 出口 = cfS 口径」实质已由 `cfH_eq_cfS`（§1）+ `mulU_tailStitch_run`（§2）两条真定理覆盖，只是没起这个名字 |
| 2 | `iterStep_tail_gap` | IterStitch.lean:116（docstring 首句，挂在 `iterStep_tail_count` 上） | ③ 设计说明被当定理名 | **名不副实 + 内容是缺口**：`iterStep_tail_gap` 这条定理不存在；下方真 decl 是 `iterStep_tail_count`（步数账）。docstring 描述的缺口是真的 |
| 3 | `MulU.mulU_run_tail` | IterStitch.lean:120（同段 bullet） | ③ 真没做 | **真缺口**。`MulU.lean` 只有 `mulU_run`（:1096），无 `_tail` |
| 4 | `RoundMove.roundMove_run_tail` | IterStitch.lean:121 | ③ 真没做 | **真缺口**。`RoundMove.lean` 只有 `roundMove_run`（:304），无 `_tail` |
| 5 | `AddU.addU_run_tail` | IterStitch.lean:122 | ③ 真没做 | **真缺口**。`AddU.lean` 只有 `addU_run`（:248），无 `_tail` |
| 6 | `TmplReemit.tmplReemit_run_tail` | IterStitch.lean:123 | ③ 真没做 | **真缺口**。`TmplReemit.lean` 只有 `tmplReemit_run`（:53），无 `_tail` |

校验方式：`grep -rn "<name>" PvsNP/*.lean` → 6 个名字**全部只命中 IterStitch.lean 的注释**（第 11、116、120–123 行），无一处是 decl 名；四台机文件里只有非 `_tail` 版主定理。

---

## 逐条最小 diff 提案

### ① `mulU_out_cfS`（IterStitch.lean:11）

它想说的「`mulU_run` 出口逐字 = `tailShift` 入口口径 `cfS 9 block T`」**已经是定理**：`cfH_eq_cfS`（:37）给出 `cfH q L r = TailShift.cfS q L r`，`mulU_tailStitch_run`（:46）把这个口径接进 tailShift。所以只需把**标签换成真名**，不改任何证明。

**最小 diff（第 11 行，单行）**
```diff
-* **`mulU_out_cfS`**：`mulU_run` 的出口逐字就是 `tailShift` 的入口口径 `cfS 9 block T`
+* **`cfH_eq_cfS` + `mulU_tailStitch_run`**：`mulU_run` 的出口逐字就是 `tailShift` 的入口口径 `cfS 9 block T`
```
（第 12 行 `（把两台机的接口钉死…）` 不动。）
→ 改完可从 `KNOWN_STALE` 删掉 `"mulU_out_cfS"`。

### ② `iterStep_tail_gap`（IterStitch.lean:116）

这一条是 docstring 写在 `iterStep_tail_count`（:127）上方，首句自称定理名 `iterStep_tail_gap`，但真正的 decl 是「步数账恒等式」。语义上 docstring 讲的是「缺口」（缺四条尾巴闭式），方向和第 126 行「本文件不含它们」一致，是诚实的；问题只在于**首句把缺口说明写成了定理口吻/定理名**。

**最小 diff（第 116 行）**
```diff
-/-- **`iterStep_tail_gap`**（文档定理，可核算术）：`T ≠ []` 时 `hIter` 的第一步就是
+/-- **缺口说明（非定理名；本文件不含此定理）**：`T ≠ []` 时 `hIter` 的第一步就是
```
→ 改完可从 `KNOWN_STALE` 删掉 `"iterStep_tail_gap"`（该行已含 HONEST 词「不含」也可放行，但显式标明更稳）。

### ③–⑥ 四台机的 `_run_tail`（IterStitch.lean:120–123）

`MulU/RoundMove/AddU/TmplReemit` 各自只有主定理（出口把 `hz` 之后整段截掉），**没有**「`T` 逐字保留」的尾巴版。第 126 行已诚实声明「本文件不含它们」。这类**不能靠改注释消掉**——只有补出四条定理才算闭环。

**最小 diff（文档侧，四行各加诚实前缀）**
```diff
-* `MulU.mulU_run_tail`   : 入口 ...
+* 【待建·缺口】`MulU.mulU_run_tail`   : 入口 ...
-* `RoundMove.roundMove_run_tail`（两处，步数 `c` 与 `n`）；
+* 【待建·缺口】`RoundMove.roundMove_run_tail`（两处，步数 `c` 与 `n`）；
-* `AddU.addU_run_tail`；
+* 【待建·缺口】`AddU.addU_run_tail`；
-* `TmplReemit.tmplReemit_run_tail`。
+* 【待建·缺口】`TmplReemit.tmplReemit_run_tail`。
```
→ 每行自带 HONEST 词「待建」，`check_docs.py` 直接放行；四条可从 `KNOWN_STALE` 一并删。

---

## 值不值得补（真缺口成本估计）

前置事实：`mulU_run`（MulU:1096）、`roundMove_run`（:304）、`addU_run`（:248）、`tmplReemit_run`（TmplReemit:53）都已分好段、小例 `_0_0…_2_2` 齐备。尾巴版 = 把闭式里的「右带截断」换成「右带 = 原 `T` 逐字保留」。

| 缺口 | 难度 | 估卡 | 说明 |
|---|---|---|---|
| `MulU.mulU_run_tail` | 中 | 3–5 | 复刻 `mulU_run` 分段账，右带改成 `hw^{a*n} ++ hz :: T`；出口 `cfS 9 (hz^{a+n+1}++L) (hw^{a*n}++hz::T)` |
| `RoundMove.roundMove_run_tail` | 中 | 2–3 | 两处（步数 `c`、`n`）；`emit_run`（:238）已在，主要是尾带搬运 |
| `AddU.addU_run_tail` | 低–中 | 2 | 现有 `addU_run` 右带「正好截在 `hz` 后」，改成保留 `T` |
| `TmplReemit.tmplReemit_run_tail` | 低 | 1–2 | 本质是 `roundMove_run` 的组合（:58 已调用），补尾带即可 |
| 四条齐后收 `T≠[]` 的 `hIter` | 中 | +2 | 第 125 行「`runFK_run` 归纳照抄即可」——机制现成 |
| **合计** | | **~10–14 卡** | 是「真能力增量」（`polyEvalNoIter_run` 从只覆盖 `T=[]` 扩到全 `T`），不是文档债 |

**建议**：文档侧（①②③–⑥ 的 diff）**现在就能做**，1 次提交、零风险，能让 `KNOWN_STALE` 一次删掉 6 个名字；补四条尾巴闭式是独立的研究卡（10–14 卡），单独排期，别混进文档清理。

---

## 一句话总结

6 条里 **2 条属「笔误/标签错」**（`mulU_out_cfS` 实质已被 `cfH_eq_cfS`+`mulU_tailStitch_run` 覆盖；`iterStep_tail_gap` 是把缺口说明写成了定理名），**4 条是真缺口**（`MulU/RoundMove/AddU/TmplReemit` 四台机都缺「`T` 逐字保留」的尾巴闭式，约 10–14 卡，值得补但应单独立卡）。
