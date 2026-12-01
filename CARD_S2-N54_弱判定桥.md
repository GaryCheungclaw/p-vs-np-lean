# CARD_S2-N54 —— 把桥的 `hdec` 换成弱版：只要真值表对，停机不用管

日期：2026-12-01 13:15
前置：
- `projects/frontier/p-vs-np-lean/AUDIT_假设账.md` §B-1 / §B-2（**先读这两段，里面有审计实测通过的弱化形状**）
- `PvsNP/BridgeClosed.lean`（`0b1387f`）：`polyTimeBridge_closed` / `polyTimeBridge_closed_exists` / `no_natural_property_dag_closed`

---

## 0. 这件事为什么值得做

审计（`S2-N51`）实测发现：桥真正吃的东西比 `DecidesInTime` 少一大截。
把 `hdec` 换成「只对真值表输入、在 `p.eval(2^n)` 步这一处成立」的弱形状，
**仍然能够编译通过**（审计已经用 `/tmp` 探针验过）。

这不是修饰，是**收紧头条结论的假设**：说明那道塌缩只需要机器把真值表算对，
不需要它是个判定器、不需要它停机。

**只新建 `PvsNP/BridgeWeak.lean`。**（**不许改 `BridgeClosed.lean`**，旧定理留着）

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BridgeWeak.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 350 行。**别整文件回读，只看错误行。**

## 2. 要交的三块

### §1 弱 `hdec` 的定义（照抄审计实测过的形状）

先看 `AUDIT_假设账.md` §B-1 里那条探针的**准确陈述**，原样搬过来：

```lean
/-- 弱版判定：只要求对「长度 `2^n` 的真值表输入」，在 `p.eval (2^n)` 步这一处，
    隶属关系和机器行为一致。不要求停机，不要求其他输入。 -/
def WeakDecidesInTime … : Prop := …
```

（名字自定，形状以审计文档为准。**如果审计文档里的形状抄不全，先回报，别自己发明。**）

### §2 弱版桥

```lean
theorem polyTimeBridge_closed_weak (C : Property) (L : Language) (k m : ℕ)
    (M : TM (Fin k) (Fin m)) (p : ℕ[X])
    (hdec : WeakDecidesInTime M L (fun n => p.eval n))
    (hC : ∀ n (f : PvsNP.Natural.BoolFn n), truthTable f ∈ L ↔ f ∈ C n)
    (K : ℕ) (hK : …) : PolyTimeBridge C K
```

**做法**：审计已经证明「弱版能喂进 `closedDag_eval`」。所以 §2 大概率是把
`polyTimeBridge_closed` 的证明体抄过来、在 `hdec` 的消费点换成弱版引理。
**如果换不过去，把失败那一行抄回来，别硬改。**

### §3 弱版头条（**这才是目的**）

```lean
/-- 塌缩只需要「机器算对真值表」，不需要它是个判定器。 -/
theorem no_natural_property_dag_closed_weak (C : Property) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1) (F : BoolSeq) (hF : F ∈ PPoly) : False
```

⚠️ 这条和 `NaturalNoPatch.no_natural_property_dag_closed_ge1` **陈述一样**。
所以 §3 的真正价值在**证明路径**：如果能把 `hNat`（`NaturalAgainstPPoly`）
里的「`L ∈ P`、有判定机器」换成弱版条件，那才叫收紧。

**判断标准**：
- 如果 `NaturalAgainstPPoly` 的定义让 `L ∈ P` 无法弱化 → §3 就只做「证明内部走弱版桥」，
  并在汇报里明说「陈述没变，变的是内部所需条件，且该条件由 `L ∈ P` 自动满足」
- 如果你发现能真的改陈述（比如加一个 `NaturalAgainstPPolyWeak`）→ 那就做，并给两条的关系定理

**两种都算成功。不许为了好看去改 `hNat` 的定义语义。**

## 3. 做不到怎么办

- §1 抄不全 → 回报，别发明
- §2 换不过去 → 抄回失败行
- §3 若只能做「内部路径」版，如实说

## 4. 明确不做

1. 不改任何已存在文件
2. 不碰自然证明的安全假设形状（审计提醒过 `hsec` 的 `c` 弱化是**等价陷阱**，别动）
3. 不碰代数化

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§1 的弱形状抄一遍** + **§3 是「陈述没变」还是「陈述真变了」** + token
