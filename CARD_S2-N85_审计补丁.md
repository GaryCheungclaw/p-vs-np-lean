# CARD_S2-N85 —— 按第五轮审计补三条（都是审计已机检过的）

日期：2026-12-01 16:44
前置：`AUDIT5_新三份.md` §A / §B / §C

审计已经把这三条**在 `/tmp` 里机检过**，本卡是把它们落进仓库，外加配套。

---

## 1. 三条（按顺序）

### ① `TapeLayout` 补半边（§A）

```lean
/-- 反方向：`parse` 只对 `layout` 的像返回 `some`。 -/
theorem parse_some_layout {w : List Sym} {cfg : SimCfg}
    (h : TapeLayout.parse w = some cfg) : w = TapeLayout.layout cfg

theorem layout_injective : Function.Injective TapeLayout.layout
```

（审计在 `/tmp` 里跑通过，公理只有 `propext`。）

### ② `tapeFwd` 的解码定理（§A 结尾的结构脱节）

§1 的反序 codec 有解码，§2 的正序 `tapeFwd` **没有**。补上：

```lean
/-- `tapeFwd` 的输出能被解回原配置。 -/
def parseFwd (w : List Sym) : Option SimCfg
theorem parseFwd_tapeFwd (cfg : SimCfg) : TapeLayout.parseFwd (TapeLayout.tapeFwd cfg) = some cfg
```

### ③ `AskedNonvac` 的非退化反例（§C）

现在两条「不白送」定理的 `S` 全是极值族 `topEqStatement`。
补一条用**正经机器命题**的：

```lean
/-- 非退化：`machineStatement` 族里也有 `Asked` 成立而 `AskedNonvac` 不成立的例子。 -/
theorem asked_not_imply_askedNonvac_machine :
    ∃ (Q Γ : Type) (_ : DecidableEq Q) (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ),
      AlgebrizingOnAlgAsked M t c (machineStatement M t c) ∧
      ¬ AskedNonvac M t c (machineStatement M t c)
```

（审计说 `wMachine @ t = 0` 机检过：`Asked` 白送成立、`AskedNonvac` 恒假。）

## 2. 顺手把装饰品标出来（不改定理，只改注释）

- `TapeLayout.step_local` 的 `∃ k ≤ 6`：`k` 不约束 `w'`，是装饰。**在定理注释里明写**「`k` 一项不承重，真内容是 2 格相邻交换」
- `Wiring.lean` 的 ex1 用了 `certPeak 0 1`（零多项式，`≡ 77`），是退化实例。**改成非零 `q`**
  （这条你可以直接改 `Wiring.lean`，**只改那一个 `example`，别碰别的**）

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 新建 `PvsNP/Audit5Fixes.lean`（装 ①②③ 的前两条）——**但 ① `parse_some_layout` 必须放进 `TapeLayout.lean` 里**
   （它和 `parse` 定义同文件更自然）。**除 `TapeLayout.lean` 的追加和 `Wiring.lean` 的一个 example，别改其他文件。**
3. gate：两个文件都要 `lake env lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. 预算 ≤ 250 行。别整文件回读，只看错误行

## 4. 汇报

行数 + commit + ① ② ③ 各做没做 + 定理名/行号/陈述 + `#print axioms` +
**`step_local` 注释改了没** + `Wiring` ex1 换成了什么 `q` + token
