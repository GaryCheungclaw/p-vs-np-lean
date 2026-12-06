# 只读公理/空洞审计 — §5d · 6-cube 25 点链（W3Capacity7 系列）

- 日期：2026-12-06 22:30（Asia/Shanghai）
- 审计对象：`PvsNP/Width3Capacity7Tables.lean`、`Width3Capacity7Extremal.lean`、
  `Width3Capacity7Assembly.lean`、`Width3Capacity7Exact.lean`（+ 传递依赖
  `Width3Capacity7Witness310.lean`）
- 环境：Lean 4.35.0（`lean-toolchain` = `leanprover/lean4:v4.35.0`）、`lake env lean` 单文件、
  **未跑 `lake build`**、未改动任何 `.lean`、未碰 `Haken*` / `Resolution*`
- 基线 commit：`b8e147f`

---

## 0 结论（一句话）

**这条链没有偷工。** 四个模块 **零 `sorry`、零 `admit`、零自声明 `axiom`**；主定理
`assembly_25_le_306` / `exact_max_306` **不是空真**（前提有 kernel 级可满足实例，结论有
kernel + native 双重见证）；全部额外依赖就是 **26 条 `native_decide` 私钥公理**，条条能点名到
「哪个文件、哪条定理、哪张枚举表」。唯一要写进论文的信任假设是：**Lean 编译器/VM 正确**
（`native_decide` 的语义），不是任何数学假设。

三类需要读者知道的边界，见 §4。

---

## 1 `#print axioms` 实测结果

探针文件（本次新建，均在 `scratch/`）：`ax_tables.lean`、`ax_extremal.lean`、
`ax_assembly.lean`、`ax_exact.lean`。每个定理的公理闭包如下（`propext / Classical.choice /
Quot.sound` 是 Lean 标准三件套，全部命中，表中简记为 ✅）。

### 1.1 主链（被 §5d 引用的那四件）

| 定理 | 标准三件套 | 私有公理条数 | 私有公理来自 |
|---|---:|:---:|---|
| `PvsNP.Width3Capacity7Asm.assembly_25_le_310` | ✅ | **12** | 9 条 Asm + 3 条 Tab |
| `PvsNP.Width3Capacity7Exact.assembly_25_le_306` | ✅ | **19** | 8 Asm + 8 Exact + 3 Tab |
| `PvsNP.Width3Capacity7Exact.exact_max_306` | ✅ | **21** | 8 Asm + 9 Exact + 3 Tab + 1 Witness310 |
| `PvsNP.Width3Capacity7Exact.witness306` | ✅ | **2** | `Exact.d6_eq` + `Witness310.T306_count` |

### 1.2 上游（表 / 极值核）

| 定理 | 标准三件套 | 私有公理条数 | 私有公理来自 |
|---|---:|:---:|---|
| `Tab.f4_fact` | ✅ | 1 | 自身（`Finset.range 16` powerset 全枚举） |
| `Tab.u4_vec` | ✅ | 1 | 自身（`layVec` 逐层表 3–4 分钟机检） |
| `Tab.u4_fact` | ✅ | 1 | 传递自 `u4_vec` |
| `Tab.dg_le_four` | ✅ | 1 | 自身（Q4 单位球 ≤ 4） |
| `Tab.layer_cake` | ✅ | **0** | 纯 kernel（`interval_cases` + `decide`） |
| `Ext.bound_same16` | ✅ | 1 | `Tab.f4_fact` |
| `Ext.vS_le_five` | ✅ | 1 | `Tab.dg_le_four` |
| `Ext.bound_cross16` | ✅ | 3 | `Ext.step_pt` + `Tab.dg_le_four` + `Tab.u4_vec` |
| `Ext.arith_same` / `arith_adj` / `arith_opp` / `step_pt` | ✅ | 各 1 | 各自 |
| `Ext.lo_mem` / `lo_inj` / `foldl_add_range` / `countP_range` / `lay_eq_sum` | ✅ | **0** | 纯 kernel |

> 注：`Width3Capacity7Extremal.lean` **没有**一个叫 `extremal` 的总定理；它在装配里被用的三件是
> `bound_same16` / `vS_le_five` / `bound_cross16`，本表已逐条打印。

### 1.3 26 条私有公理的全名（可逐条核对）

`#print axioms` 输出的并集（`sort -u` 后恰好 **26** 条，全部形如
`<定理名>._native.native_decide.ax_1_1`）：

```
Asm (9):     arith_same, arith_adj, arith_adj5, arith_opp, lo_mem, lo_inj,
             pc16_zero, step_pt, arith_bound
Exact (9):   d6_eq, cls_bound, cls_allowed, u4_EE, u4_DE, u4_ED,
             arith_dichotomy, size_mem, boundF_le_306
Ext (4):     arith_same, arith_adj, arith_opp, step_pt
Tab (3):     f4_fact, u4_vec, dg_le_four
Witness (1): T306_count
```

按模块计数：`Asm 9 / Exact 9 / Ext 4 / Tab 3 / Witness310 1 = 26`。

它们对应的**数据来源**：`Tab.f4_fact` ← `f4L`（17 项 `f4tab` 表，`(range 16).powerset`
全枚举）；`Tab.u4_vec` ← `U4L`（17×17 `U4tab`）；`Tab.dg_le_four` ← Q4 距离直算；
`Exact.cls_bound/cls_allowed` ← `ES`/`DS`（显式极值集枚举）+ `Wtab/Wdtab/Wrtab` 六张查找表；
`Exact.boundF_le_306` ← `(p0..p3)` 可达组合（`{1,2,4,5,7,8}`）上的 306 穷举；
`Asm.arith_bound` ← 2616 组块大小的算术极大值。

**没有一条来自人工 `axiom` 声明**——见 §2。

---

## 2 全仓计数（`sorry` / `axiom` / `admit` / `native_decide`）

### 2.1 数字（代码区，**已剥注释**）

| 项 | 全仓 | 本链 5 个文件 |
|---|---:|---:|
| 真 `sorry`（tactic） | **4** | **0** |
| `axiom` 声明 | **0** | **0** |
| `admit` | **0** | **0** |
| `native_decide` | **38** | **28** |

全仓 4 处真 `sorry` 的所在（逐条列出，均不在本链）：

| 文件 | 行 | 说明 |
|---|---:|---|
| `PvsNP/Main.lean` | 12 | `theorem P_ne_NP : P ≠ NP := sorry` — 文件自己的注释写明是「the permanent intentional `sorry`」 |
| `_wip/W.lean` | — | 草稿区 |
| `scratch/t16.lean` | — | 草稿区 |
| `scratch/t18.lean` | — | 草稿区 |

本链 5 个文件里 `grep -c sorry` 会看到 2 行命中（`Assembly:27`、`Exact:26`），**都在文件头
`/-! … -/` 注释里**（「本文件没有 `sorry`」这句话本身），代码区 0。

### 2.2 为什么裸 grep 是 1610 而不是 4

裸 `grep -rn 'sorry' --include='*.lean' .` = **1610** 行、`native_decide` 裸 grep = **217** 行。
这个仓库的文档头大量出现「零 `sorry`」「`native_decide` 机检」这类字样，所以裸数字没有意义。
本报告用的是字符级状态机剥注释后统计（脚本见 §5.2），可复现。

### 2.3 `native_decide` 合法性判定

**全部 38 处都是合法的 `native_decide`**，用途都是「有限枚举的算术验算」，没有一处拿它
去证一条需要真证明的命题：

- 本链 28 处：Tables 3（`f4_fact` / `u4_vec` / `dg_le_four`）、Extremal 4（`arith_*` / `step_pt`）、
  Assembly 11、Exact 9、Witness310 1（`T306_count`）。
- 非本链 10 处：`HakenTailBound` 3、`HakenBadCountGap` 3、`HakenSurvivalProof` 1、
  `TermCapacity` 1、`_wip/Audit.lean` 2。

必须 `native_decide` 而不是 `decide` 的技术原因（已在文件头写明并经本次复核）：`pc16` 是
**良基递归**定义，kernel 的 `whnf` 归约不了，只有编译后的代码能跑；这是本链唯一的机检路径。

诚实口径：`native_decide` 在 Lean 里等价于引入一条 `Lean.ofReduceBool` 型私有公理
（即上表 `ax_1_1`）。**它不是数学假设，是对编译器/VM 的信任**。所以「本链依赖 26 条公理」
这句话的正确读法是：「本链依赖 26 次编译执行结果，其余全部由 kernel 逐条检查」。

---

## 3 非空真检查（关键项）

### 3.1 `exact_max_306` 的形状

```lean
theorem exact_max_306 :
    (∀ T ⊆ Finset.range 64, T.card = 25 →
        ((T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card ≤ 306)
      ∧ (∃ T ⊆ Finset.range 64, T.card = 25 ∧
        ((T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card = 306)
```

第二合取项**给了显式见证**：`T306`，定义就是字面量集合 `{0,1,…,24}`：

```lean
def T306 : Finset Nat := {0, 1, ..., 24}
theorem T306_subset : T306 ⊆ Finset.range 64 := by decide
theorem T306_card   : T306.card = 25            := by decide
theorem T306_count  : ((T306.product T306).filter (…)).card = 306 := by native_decide
```

`T306_subset` / `T306_card` 是 **kernel `decide`**（`Finset.range 25 = {0..24} ⊆ {0..63}`、
基数 25 都是闭项归约），不依赖 native。`#print axioms` 实测：

```
'T306_subset'  depends on axioms: [propext, Classical.choice, Quot.sound]
'T306_card'    depends on axioms: [propext, Quot.sound]
'T306_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound]
```

所以「存在一个 25 点集」这一点是 **kernel 证明**，不是估值。

### 3.2 `assembly_25_le_306` 的前提可满足（本次新增机检证据）

`assembly_25_le_306` 的形式是 `∀ T, T ⊆ range 64 → T.card = 25 → …`，属蕴含式。为排除空真，
`scratch/ax_exact.lean` 里加了三条 **kernel 级** `example`（`lake env lean` 退出码 0）：

```lean
-- ① 前提集合非空
example : ∃ T : Finset Nat, T ⊆ Finset.range 64 ∧ T.card = 25 :=
  ⟨Finset.range 25, by decide, by decide⟩

-- ② 把主定理用在具体实例上，得到一条有内容的结论
example :
    (((Finset.range 25).product (Finset.range 25)).filter
      (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card ≤ 306 :=
  PvsNP.Width3Capacity7Exact.assembly_25_le_306 (Finset.range 25) (by decide) (by decide)

-- ③ 见证集的合法性直接在 kernel 里核
example : PvsNP.Width3Capacity7Witness310.T306.card = 25 := …T306_card
```

`assembly_25_le_310` 侧也自带同样的非空实例（作者已写，非本次新增）：
`Assembly.range25_bound : … (range 25) … ≤ 310`，前提用 `omega` / `simp` 证，不靠 native。

**结论：两条主定理都不是空句子。**

### 3.3 一次顺手的交叉验证

`Assembly.range25_count` 与 `Exact`+`Witness310` 的 `T306_count` 是两条独立路径算同一个数
（306），互相印证；`exact_max_306` 的 ∀-分支（≤ 306）又直接蕴含「310 不可达」——
所以 `Witness310` 文件头里那段「Python 穷举证明 310 不可达」**在 Lean 里已被机器复核，
不再是外部声明**（`count ≤ 306 < 310`）。这是本次审计里唯一需要替作者澄清的地方。

---

## 4 三条要写进论文的边界（不许含糊）

1. **信任基 = 26 条 `native_decide` 私钥。** 不是「无公理」。论文里应写成
   「除 `propext / Classical.choice / Quot.sound` 外，仅依赖 26 处编译期有限枚举验算」，
   并给出 §1.3 的清单。若要再降信任，可把 `f4_fact` / `u4_vec` 的枚举改成 kernel `decide`
   （作者注明不可行：`pc16` 良基递归，`decide` 归约不动）或改成 `rfl` 级表 + 逐项 `decide` 引理。
2. **310 不紧。** `assembly_25_le_310` 是真定理但界松；真值 306，由 `exact_max_306` 给出。
   `Assembly.arith_tight` 只证「表达式在 `(1,8,8,8)` 处等于 310」，**不是**可达性。
   引用时必须用 306，不要用 310 当极值。
3. **`Extremal` 没有总定理。** 它是三个分块的界（同块 / 相邻 / 对角）+ 4 条算术事实。
   审计按「逐条」做，不存在「一条总定理背后的黑箱」。

附：`Ext.lo_mem` / `lo_inj` / `foldl_add_range` / `countP_range` / `lay_eq_sum` 和
`Tab.layer_cake`、`T306_subset`、`T306_card`、`T306_eq_range` 的公理闭包**只有标准三件套**，
可作为「本链不是全靠 native」的反证样本。

---

## 5 怎么复现（逐条命令）

### 5.1 `#print axioms`

```bash
cd /Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"     # 本机 elan 装在这里，非交互 shell 里 lake 不在 PATH

lake env lean scratch/ax_tables.lean     # f4_fact / u4_vec / u4_fact / dg_le_four / layer_cake
lake env lean scratch/ax_extremal.lean   # bound_same16 / vS_le_five / bound_cross16 / arith_* / lo_* / 三件桥
lake env lean scratch/ax_assembly.lean   # assembly_25_le_310（12 条）/ arith_bound / range25_bound
lake env lean scratch/ax_exact.lean      # assembly_25_le_306（19）/ exact_max_306（21）/ witness306（2）
                                         # + T306_subset/T306_card/T306_eq_range（均 0 条私有）
                                         # 末尾三条 example 是非空真检查，退出码 0 = 通过
```

每个探针只需 `import PvsNP.<模块>` + 若干 `#print axioms <全名>`；**不需要 `lake build`**
（`.lake/build/lib/lean/PvsNP/Width3Capacity7*.olean` 已存在，本次只读）。

### 5.2 剥注释计数（`sorry` / `axiom` / `admit` / `native_decide`）

```bash
cat > /tmp/cnt.awk <<'AWK'
function count(t, s,   c, n, i, j) {
  c=0; n=length(t); i=1
  while (i<=n) { j=index(substr(t,i), s); if (j==0) break; c++; i=i+j+length(s)-1 }
  return c
}
{
  line=$0; code=""; i=1; n=length(line)
  while (i<=n) {
    if (depth>0) { if (substr(line,i,2)=="/-"){depth++;i+=2;continue}
                   if (substr(line,i,2)=="-/" ){depth--;i+=2;continue} i++; continue }
    if (substr(line,i,2)=="/-"){depth++;i+=2;continue}
    if (substr(line,i,2)=="--"){i=n+1;continue}
    code = code substr(line,i,1); i++
  }
  if (code!="") { t=" " code " "
    s+=count(t," sorry "); a+=count(t," admit "); nd+=count(t," native_decide ")
    if (t ~ /(^| )axiom /) ax++ }
}
END { printf "sorry=%d admit=%d axiom=%d native_decide=%d\n", s, a, ax, nd }
AWK

find . -name '*.lean' -not -path './.lake/*' -print0 | xargs -0 awk -f /tmp/cnt.awk
# 期望输出：sorry=4 admit=0 axiom=0 native_decide=38

# 只看本链：
for f in Tables Extremal Assembly Exact Witness310; do
  printf '%-10s ' "$f"; awk -f /tmp/cnt.awk PvsNP/Width3Capacity7$f.lean
done
# 期望：0/0/0/（3,4,11,9,1）
```

### 5.3 数私有公理条数

```bash
cd /tmp
for m in tables extremal assembly exact; do lake env lean ...> ax_$m.out 2>&1; done   # 或直接看终端
cat ax_tables.out ax_extremal.out ax_assembly.out ax_exact.out \
  | grep -o 'PvsNP\.[A-Za-z0-9_]*\.\([A-Za-z0-9_]*\)\._native\.native_decide\.ax_1_1' \
  | sort -u | wc -l
# 期望：26
```

---

## 6 一页速览

```
sorry（代码区）      全仓 4   ┃ 本链 0     （4 处：Main.lean P_ne_NP 故意 + 3 份草稿）
axiom 声明           全仓 0   ┃ 本链 0
admit                全仓 0   ┃ 本链 0
native_decide        全仓 38  ┃ 本链 28   （→ 26 条私有 ax_1_1）
assembly_25_le_306   19 条私有 ┃ 非空真 ✅（range 25 实例，kernel decide）
exact_max_306        20 条私有 ┃ 非空真 ✅（T306 见证 306；2026-12-07 01:08 `#print axioms` 实测 20 条 native ax，原记 21 已过时——`Tab.dg_le_four` 已改内核 `decide`）
assembly_25_le_310   12 条私有 ┃ 真但松（真值 306）
```
