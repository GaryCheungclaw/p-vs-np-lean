# CARD_S2-N82 —— 把「Asked 是白送的」变成定理，然后造一个不白送的谓词

日期：2026-12-01 16:36
前置：
- `AUDIT3_新定理账.md` §A：`machineStatement_not_sharp*` 的 `Asked` 项**有通用包装**（`a3_generic_pack`，审计在 `/tmp` 里跑过、没进仓库）
- `PvsNP/AlgSharp.lean`：`AlgebrizingSharp` / `machineStatement`
- `PvsNP/AlgAW.lean`：`AlgebrizingOnAlgAsked` / `machineStatement_algebrizingOnAlgAsked`
- `PvsNP/AlgAskedVsSoft.lean`：`asked_strictly_weaker_than_algebrizing`

---

## 0. 问题

今天两条「分离」定理的 `Asked` 一侧是**免费**的：任意 `¬Sharp` 的例子都能自动配上 `Asked`。
所以那两条的信息量 = 「`¬Sharp` 有例子」。**这不是缺陷，是陈述没写对。**

## 1. 交付

新建 `PvsNP/AlgAskedFree.lean`：

### §1 把「白送」定理化

```lean
/-- **`Asked` 是免费的**：任何不满足 `Sharp` 的谓词，都能配上某台机器满足 `Asked`。 -/
theorem asked_is_free {S : OracleStatement} (h : ¬ AlgebrizingSharp S) :
    ∃ (Q Γ : Type) (_ : DecidableEq Q) (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ),
      AlgebrizingOnAlgAsked M t c S ∧ ¬ AlgebrizingSharp S
```

（形状按上游实际参数调；**证明体应该是「取任意机器 + 上游的无条件 Asked」**，
如果它比这更复杂，说明审计的 `a3_generic_pack` 判断有误，**要在汇报里点名**。）

### §2 造一个**不**白送的谓词

```lean
/-- 强化版：不仅要求 `Asked`，还要求**机器真的会被喂到非平凡输入**。 -/
def AskedNonvac (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ) (S : OracleStatement) : Prop :=
  AlgebrizingOnAlgAsked M t c S ∧
  ∃ (p nbits m : ℕ) (_ : Fact p.Prime) (f : (Fin m → Bool) → Bool),
    0 < nbits ∧ …（这里放你觉得能挡住「免费包装」的条件）…

/-- **不白送**：存在 `S`，`¬Sharp` 且**任何**机器都满足不了 `AskedNonvac`-支持的那一版。 -/
theorem asked_nonvac_not_free : …
```

**这里我不规定死**——「怎么挡」才是本卡的智力活。
可选方向：要求 `S (alg f)` 为真、要求机器在某组具体参数下接受、要求 `S` 在 `alg` 上非平凡。

**关键要求**：`AskedNonvac` 必须**不是**「`Asked` 加一个恒真的合取项」。
证明方式：给一个 `S` 使 `Asked` 成立但 `AskedNonvac` 不成立（**必须有这条**）。

## 2. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/AlgAskedFree.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgAskedFree.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 300 行。别整文件回读，只看错误行

## 3. 不许

1. 不许把 §2 写成「`Asked ∧ True`」
2. 不许只交 §1（那等于把审计的话抄一遍）——**§2 至少要有「存在差异」那一条定理**

## 4. 汇报

行数 + commit + §1 做没做 + §2 做没做 + 定理名/行号/陈述 + `#print axioms` +
**「不白送」是怎么挡的（一句话）** + 卡点 + token
