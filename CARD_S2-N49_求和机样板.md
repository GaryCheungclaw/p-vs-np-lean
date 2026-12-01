# CARD_S2-N49 —— 求和机样板：`p=3, m=1, nbits=2` 的 16 种输入

日期：2026-12-01 12:48
性质：**样板卡**。跑得通再谈全量；**200 行以内，超了就停手回报**。

前置：
- `PvsNP/AlgOracleCompute.lean`（`be5459f`）：`cubeSum` / `cubeSum_eq_eval` / `algOracleBit_eq_cubeSum`
- `PvsNP/AlgOracleBit.lean`（`204fef2`）：`encQuery` / `decQuery`
- `grep -rn "DecidesInTime\|def .*decides" PvsNP/*.lean | head -20`（看仓库怎么表达「机器判定语言」）

---

## 0. 样板要验的**不是算术**，是接线

全量求和机要自建域算术（加/乘/取模），那是 2,600 行以上的活。
**样板只验一件事**：从「输入位串」到「回答那一位」这条路，在 Lean 里能不能端到端接通。

所以样板允许**退化**：`p = 3`、`m = 1`、`nbits = 2`，输入只有 `m·nbits + nbits = 4` 位，
一共 **16 种输入**。这 16 种情况的答案可以用真值表算死。
**这不是作弊，这是刻意把算术挖掉、只留下管道。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgOraclePilot.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. **硬上限 200 行。写到 200 行还没通，立刻停手回报卡在哪**，不许硬堆。
4. `git add` 只加新文件。**别整文件回读，只看错误行。**

## 2. 要交的三块

### §1 算死那 16 个答案（纯函数层，必须有）

```lean
/-- 样板参数：`p = 3`、`m = 1`、`nbits = 2`。 -/
def pilotOracle (f : (Fin 1 → Bool) → Bool) (w : List Bool) : Bool :=
  algOracleBit 3 2 1 f w

/-- 16 种输入各自的答案，写成显式表（或按 `decQuery` 分情况），并证明
    `pilotOracle f w` 与表一致。 -/
theorem pilotOracle_eq_table (f) (w : List Bool) (hw : w.length = 4) :
    pilotOracle f w = …  -- 按 w 的 4 位分量分情况
```

**注意**：`f` 是参数（4 个布尔函数 `Fin 1 → Bool`），所以表要按 `f false / f true` 再分一次。
如果按 `f` 分情况让陈述太丑，**允许把 `f` 固定成两个具体函数各证一次**，并在汇报里点名。

### §2 判定语言的机器（**这才是样板的重点**）

先看仓库怎么表达「机器判定语言」（`DecidesInTime` / `accept` 状态 / `oinit`），
然后造一台**只看输入 4 位就能给出答案**的机器：

```lean
/-- 样板机器：读 4 位输入，落到 accept 或非 accept。 -/
def pilotTM (f : (Fin 1 → Bool) → Bool) : TM (Fin k) (Fin m) := …

theorem pilotTM_decides :
    DecidesInTime (pilotTM f) {w | pilotOracle f w = true} (fun _ => …)
```

**机器怎么造，允许走最笨的路**：16 个输入对应 16 条路径，状态数按需给。
如果仓库里有现成的「有限查表机」模板（grep `Answer` / `lookup` / `table`），**优先复用**。

### §3 交接给全量的清单（**必交，文字即可**）

用 Lean 注释写清四件事：
1. 样板里哪些部分**直接用上了真定理**（`cubeSum_eq_eval` 之类），哪些是**写死的**
2. 全量要替掉的具体位置（一行一行列出来）
3. 全量真正要新建什么（域算术的哪几种操作、乘法还是加法先做）
4. **按样板实测，全量的行数估计要修正成多少**

## 3. 做不到怎么办

- §2 如果 `TM` 的转移表构造在 200 行内做不出来，**只交 §1 + §3**，
  并在 §3 里写清「卡在转移表」的具体原因（是状态数爆炸，还是 `TM` 的转移是函数式不好写）
- **不许为了凑 §2 加假设**（比如 `h : pilotTM_decides` 这种）

## 4. 汇报

行数（**超没超 200**）+ commit + 定理名/行号 + `#print axioms` 全量 +
**§2 交没交 + 如果没交，卡在哪一句** + token
