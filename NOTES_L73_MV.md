# L73 · `mvTM`（乘变数机）进度与剩余

文件：`PvsNP/SliceFamilyMv.lean`（1343 行，**gate EXIT=0**，零 sorry / 零 admit）
机器：`mvTM : TM (Fin 46) (Option Bool)`，`start=0, accept=44, reject=45`，3 符号 `Z=zz / 1=oo / 空白=none`。

## 1. 已证（全部 green、步数精确）

| 引理 | 语义 | 步数 |
|---|---|---|
| `mv_s8/s9o/w9/s10/s11/s12/w2/s14…` | 单项小步（状态表逐条） | 1 / j+1 / … |
| `mv_p19` / `mv_p19z` | 19 走积区到空白写一格 →21 | `P+2` / `2` |
| **`mv_w19`（本轮新加）** | 19 走积区**到列表尽头**（空白隐含、无显式 none）→ 头落空白 | `C+1` |
| `mv_w21 / mv_s22 / mv_w23 / mv_s24 / mv_w25 / mv_s25z` | 回程与 b 段恢复 | 同注释 |
| 序章（`mv_iter_zero` 之前那段） | 入口 → `8`（stLoop），写闸 | `a+2b+6` |
| `mv_iter_zero P n` | 抄段第 1 轮（i=0） | `2n+2P+12` |
| **`mv_iter i n P`（本轮新证）** | 抄段单轮通用：`i` 已点耗、头侧还剩 `1+n` 格 | `2i+2n+2P+12` |
| **`mv_copy i n P`（本轮新证）** | 整段抄完 `14 → 8`（b 段恢复全 `1`） | `copyLoop i n P` |
| **`mv_copy_all b P`（本轮新证）** | 从积区 `P` 格起抄完 `b` 格 b 段 | `copyCost b P` |

新增列表小件：`cons_replicate_append : a :: (a^n ++ X) = a^n ++ a :: X`。

`copyLoop` 递推**本轮按实测校正**（原写法每轮多算 2）：
```
copyLoop i 0 P     = 2*i + 5
copyLoop i (n+1) P = (2*i + 2*n + 2*P + 12) + copyLoop (i+1) n (P+1)
copyCost 0 P       = 5
copyCost (b+1) P   = (2*b + 2*P + 12) + copyLoop 1 b (P+1)
```

### 实测核对（`#eval` 跑真机，非手推）
- 单轮：`i=1,n=1,P=0` → 16 步；`i=2,n=1,P=0` → 18；`i=1,n=2,P=0` → 18；`i=1,n=0,P=1` → 16。与 `2i+2n+2P+12` 一致。
- 结果形状：`none^i 1 1^n Z 1^P ↦ none^{i+1} 1^n Z 1^{P+1}` ✔

## 2. 本轮修的 17 条 error（全部来自新状态表重编号）

1. **`mv_s12`**：状态 12 只在 `h = oo` 时走 `2`（否则 `26`，stay）——原陈述头是任意 `h`，改成头固定 `oo`。
2. **积区「到列表尽头」没有显式空白**：`18` 跨闸后 `right = 1^P`（列表到头，空白隐含），原 `mv_p19` 要求 `1^{P-1} ++ [none]`，`rw` 形状对不上 ⇒ 新增 `mv_w19`（走 `C` 格 + 1 步落空白）+ `mv_p19z`。
3. **`List.replicate 0` / `replicate (0+1)` / `(A ++ [x]) ++ B`** 不参与 `rw` 的语法匹配 ⇒ 每个分支先 `simp only [List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc]`；`replicate (0+1) oo` 单独 `rw [show ... = [oo]]`。
4. **`replicate (n+1) x` 是「前插形式」**（`x :: replicate n x`），而 `P+1+1` 与 `P+2` 也不总能 `rw` 匹配 ⇒ 涉及积区/标记块的地方一律写成 `replicate (k+1) …` 或显式 `x :: (…)`，并在末尾用 `simp [cons_replicate_append, replicate_succ, append_assoc, add_comm/assoc]` 收口。
5. `List.mem_of_mem_append_left` 不存在 ⇒ 改 `List.mem_append` + `List.mem_singleton` 分情形。
6. `mv_w21`/`mv_s18` 等处 `replicate (P'+1+1)` vs `replicate (P'+2)`、`++ []` ⇒ `simpa` 收口。

## 3. 还差什么才能出 `mv_run`

目标陈述（实测确认）：
```
⟨0, [], zz, 1^a ++ [Z] ++ 1^b ++ [none]⟩ ↦ ⟨44, [], zz, 1^a ++ [Z] ++ 1^{ab} ++ [_, _]⟩
```
（接受时头在**最左 Z**、`left = []`，答带**末尾留 2 个空白格**——「抹最后一格 + 跨闸」各留一格。）

**实测总步数（真机 `#eval`）**：

| a\b | 1 | 2 | 3 |
|---|---|---|---|
| 1 | 28 | 32 | – |
| 2 | 59 | 85 | 117 |
| 3 | 94 | – | – |

（其余数据点还没测全；下一个会话建议先补 `a3b2 / a4b1` 两点再拟合 `mvSteps a b`。）

还缺三段证明：

1. **外环（消耗一个 a 令牌 + 抄一遍 b 段）**
   `8 →9 →(w9) 10 →11 →12 →2 →(w2) 14 →(mv_copy_all) 8`
   - 单步件 `mv_s8, mv_w9, mv_s9o, mv_s10, mv_s11, mv_s12, mv_w2` **都已证**，只差把它们按不变量串起来。
   - 不变量（`j` 个令牌已耗、积区 `P = j·b`）：
     `⟨8, 1^{a-j} ++ none^{j} ++ [zz], zz, 1^b ++ [zz] ++ 1^{j·b}⟩`
   - 步数可直接由各段相加得到（形如 `(j 相关) + copyCost b (j·b)`）。
2. **收尾（`26`–`38`）**：恢复 a 段 → 闸格改 `1` → 抹最后一格 → 回最左 `Z` 接受。
   状态 `26..38` 的 δ 已在表里，但**一条小步引理都还没写**（`mv_s26` … `mv_s38`，约 10 条 + 2 条走带引理）。这是最大的一块空白。
3. **`a = 0` 支**（状态 `7`、`39`–`43`）：把 b 段与闸全抹成空白、回最左 `Z` 接受。同样一条没写。

写完后 `mv_run` 的归纳就是：`a = 0` 用 (3)，`a+1` 用 (1) 一步外环 + `ih`，最后接 (2)。

## 4. 踩过的坑（下次别重犯）

- `::`（prec 67）比 `++`（65）**结合更紧**：`a :: b ++ c` = `(a :: b) ++ c`，不是 `a :: (b ++ c)`。写 lemma 目标形状时一律显式加括号。
- `List.replicate (n+1) x` 展开成 `x :: replicate n x`（前插），跟 `replicate n x ++ [x]`（尾接）**不是同一形状**，`rw` 不认；要换形状用 `cons_replicate_append`。
- 状态 19 走到积区尽头时**没有显式空白格**（`right = []`，头进空白是隐式的）⇒ 必须用 `mv_w19`，不能套 `mv_p19`。
- `simp only [... List.append_assoc]` 会改掉目标的括号形状，之后 `rw` 可能反而匹配不上——加归一化要放在 `rw` 之前并一次到位。
