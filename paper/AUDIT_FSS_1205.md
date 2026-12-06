# FSS / AR1 复核报告（2026-12-05 夜）

**审计对象**：今晚另一条线提交的两份文件
- `PvsNP/FssAssembly.lean` — commit `4e28793`（后续修补 `d1f09b6`），当前 240 行
- `PvsNP/CircuitDnfBridge.lean` — commit `5e3876b`（后续 `849d6e4`…`5fde3e2`），当前 320 行

**审计时仓库**：`HEAD = d6695ee`；文件 sha256
`22af2f1c…b533df4`（FssAssembly）、`0a04f43b…e67f91c8`（CircuitDnfBridge）。
**原则**：只读源码；不改 `.lean`、不改 `verify_all.sh`；本报告是唯一写入。

---

## 一、逐文件编译（`timeout 300 lake env lean`）

| 文件 | EXIT | 实际耗时 | 峰值 RSS | 警告 |
|---|---|---|---|---|
| `PvsNP/FssAssembly.lean` | **0** | 9.56 s | 2.96 GB | 无 |
| `PvsNP/CircuitDnfBridge.lean` | **0** | 39.83 s | 3.93 GB | `push_neg` 弃用 ×2（260/275 行） |

- 两文件均**零 error**；`grep sorry/admit/axiom` 只命中注释，**无实际 sorry**。
- 首次 120 s 尝试在本机高负载下超时（EXIT=143、输出 0 字节）；放宽到 300 s 后均通过，
  属冷缓存/机器争用，不是文件错误。AR1 的 39.8 s 主要来自 `import Mathlib`。
- ⚠️ 两者**都不在** `verify_all.sh` 的 63 条清单里（2026-12-05 当时计数；现为 152 条，两者已补入，见清单 FSS / AR1 段）。本报告为当时审计记录。

## 二、五个主定理的签名与判定

| 定理 | 实际签名（要点） | 判定 |
|---|---|---|
| `fss_step` | `0≤p≤1 → #(badTerms d t) * (1-p)^t < 1 → ∃ρ, wideCount d t ρ=0 ∧ freeVars ρ ≤ k` | 正确，但第二个合取项**恒真**（见 §3.1） |
| `kill_all_wide_of_small` | 同上，去掉 `freeVars` 结论 | 正确、非空（n=8 实例即见证） |
| `iterated_kill` | `wideCount d t ρ=0 → ∀rs, wideCount d t (foldComp ρ rs)=0` | 正确，但只是「已杀光不会复活」的持久性，不是迭代下降 |
| `toDNF_correct` | `toDNF C = some d → ∀x, dnfEval x d = circuitEval C x` | 正确，除 `toDNF` 成功外**无额外前提** |
| `circuit_parity_implies_wide` | `toDNF C=some d → 0<n → (∀x, circuitEval C x = parityN n x) → ∃t∈d, n ≤ t.length` | 正确、非空；`0<n` 是必要前提 |

## 三、FSS：正确性没问题，但「组装」有一处空转

### 3.1 `fss_step` 的 (b) 是恒真装饰

`restricted_vars_le (ρ) : freeVars ρ ≤ k` **对任意** `ρ` 成立、不需要任何假设。
所以 `fss_step` 的第二个结论 `freeVars ρ ≤ k` 不依赖 `h`、也不依赖「限制了一步」；
`fss_step` 的逻辑内容 = `kill_all_wide_of_small` + 一句恒真话。

具体数（n=4）：取 `d=[]`、`t=3`、`p=1/2`，假设 `0·(1/2)^3 < 1` 成立；
「什么都不钉」的 `ρ = fun _ => none` 就有 `wideCount []=0` 且 `freeVars=4≤4`。
即：一步「限制」可以一个变量都不钉，仍然满足 `fss_step` 的全部结论。
→ 定理没有证明「变量数**相对上一步**不增/下降」，只证明了「≤ 总变量数 n」。

真正有内容的版本应是 `freeVars (compose σ ρ) ≤ freeVars ρ`。文件里没有这条；
我在 `/tmp` 草稿里 8 行证通（`Finset.card_le_card` + 分情况），说明不是难证，只是漏写了。

### 3.2 数值实例逐项复核（全部真）

- `fourWide4.length = 4`，`(badTerms fourWide4 3).length = 4`，四条宽度 `[4,4,4,4]`。
- 可算上界 `4·(1/2)^3 = 1/2 < 1`；真实期望 `4·(1/2)^4 = 1/4`（`exact_expected_four` 机检）。
- `killRho4` 确实钉死坐标 0、4、6（均 `some false`）；`wideCount fourWide4 3 killRho4 = 0`；
  `freeVars killRho4 = 5 = 8-3`（`freeVars_killRho4` 机检）。
- n=4 独立小例（我另写草稿）：两条宽 3 项、`t=2`、`p=1/2`，上界 `2·(1/2)^2=1/2`，
  实际 `2·(1/2)^3=1/4`；钉死公共坐标 1 即 `wideCount=0`，`freeVars=3`。
- 结论：§3.5 的数没有造假，`1/2` 与 `1/4` 都对得上。

### 3.3 隐藏的「可用性」前提

`kill_all_wide_of_small` 的假设是「宽项**个数** × `(1-p)^t < 1`」。`p=1/2,t=3` 时
等价于宽项数 ≤ 7；实例只有 4 条。文件**没有**从电路/DNF 规模推出这个数，
也没有选择 `t ≈ log(#terms)` 的机制。所以它是一条正确的**逐实例条件引理**，
不是 switching lemma，也不能直接用于大 DNF。头注「串成一条能用的组合引理」偏乐观；
文件内部倒是诚实写了「条件化的 switching lemma 本体不在本文件」。

### 3.4 `iterated_kill` 的真实内容

前提是「`ρ` 已经把宽项杀光」；结论是「再复合任意限制串仍然杀光」。
证明靠 `compose` 只会多钉坐标、`aliveCount` 过滤长度单调，成立且非空
（`kill_four_explicit` 提供前提）。但它**不**模拟「对受限后的 DNF 再跑一次 fss_step」，
也不给终止性/变量预算；它是持久性引理，不是 FSS 的迭代步骤。
另注：`strictAliveB` 的口径是「支撑集有任何坐标被钉就死」，与极性无关；
所以「宽项全灭」指没有**未被碰过**的宽项，这是 FSS 的标准口径，不是语义假化，但值得在论文里说清。

## 四、AR1：桥本身是实的

### 4.1 `toDNF_correct`（无 WellFormed 的声称）成立

`circuitEval` 用 `getD … false`，`convGateT` 对越界引用用 `getD a []` / `getD a [[]]`
（false / true 的否），两侧默认值对齐，所以确实不需要 `WellFormed`。具体检查：
- `xorCircuit`：四个输入上 `circuitEval` 与 `dnfEval xorDNF` 逐点相等，真值表 `(false,true,true,false)`。
- 自引用/越界电路 `[and 0 0, not 5]`：`toDNF = some …`，两组输入 `circuitEval = dnfEval = true`。

### 4.2 `circuit_parity_implies_wide` 是标准翻转论证

取 `x0` 使 `parityN n x0 = true`，从 `d` 中取被满足的项 `t`；若 `t.length<n`，
则存在 `j<n` 不在 `termVars t`，翻转 `j` 后 `t` 仍真、`parity` 变假，矛盾。
证明正确；`0<n` 不可省（`n=0` 时 parity 恒假，`d=[]` 无项，结论为假）。
非空实例：`xorDNF` 两项宽度 `[2,2]`，`n=2`，结论成立。

**唯一的表述弱点**：定理只对 `d = toDNF C` 的像陈述，不是「任意 DNF 计算 parity ⇒ 有宽项」。
但证明只用到 `∀x, dnfEval x d = parityN n x`（经 `toDNF_correct` 转来），
所以对任意 `d` 的通用版本是**顺手可得**的；这是接口呈现问题，不是数学空洞。
同理，定理用的是新 `circuitEval`；若要接仓库原 `Circuit.eval`，需再套
`circuitEval_compat`（输入取 `fun i => xs.getD i false`），本定理没有打包这一步。

## 五、结论

1. **编译**：`FssAssembly.lean` 绿、`CircuitDnfBridge.lean` 绿（仅弃用警告）。
2. **空真性**：五个主定理**都不是空真**（均有具体见证）；但 `fss_step` 的第二合取
   `freeVars ≤ k` 是恒真项，导致 `fss_step` 相对 `kill_all_wide_of_small` 没有新增信息。
3. **实际强度**：FSS 部分是「存在杀光 + 杀光持久」的正确条件引理，不是完整 FSS 迭代；
   AR1 的电路↔DNF 桥与 parity 宽度下界是实的，n=2 实例可机检。
4. **建议（未改源码）**：给 `FssAssembly` 补 `freeVars (compose σ ρ) ≤ freeVars ρ` 并把 `fss_step` 的 (b) 改成相对形式；若要声称「可用」，补由规模选 `t` 的引理或标注仅限小 DNF；把两份文件纳入 CI；AR1 可收窄 `import Mathlib`。

## 六、复现命令

```bash
cd /Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
timeout 300 lake env lean PvsNP/FssAssembly.lean        # EXIT 0, 9.6s
timeout 300 lake env lean PvsNP/CircuitDnfBridge.lean   # EXIT 0, 39.8s
grep -n "FssAssembly\|CircuitDnfBridge" verify_all.sh   # 无命中
```

数值复核草稿（未入库）：`/tmp/check_fss_ar1.lean`、`/tmp/check_ar1_more.lean`，`lake env lean` 均 EXIT=0。
