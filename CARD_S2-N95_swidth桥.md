# CARD_S2-N95 —— `swidth` 与 `MachineCode.m` 的桥（补 N92 剩的那一步）

日期：2026-12-01 20:52
前置：
- `PvsNP/PeakVsAlphabet.lean`（`dd60ca7`）：`peak_exponent_must_depend` /
  `exponent_lower_bound_of_one`（`D ≥ swidth − 1`）已绿
- `PvsNP/SymEncoding.lean`（`17c761b`）：`symBits` / `bitsToTape_tapeToBits` / `cells_blowup`
- `PvsNP/UniversalSpaceSim.lean`：`MachineCode`（字段 `k` 状态数、`m` 字母表大小）

---

## 0. 缺的那一步

`PeakVsAlphabet` 里 `swidth` 是**当参数传进来的自由 ℕ**，`swidthOf : MachineCode → ℕ` 也是参数。
仓库里**没有一条**把 `swidth` 和 `MachineCode.m` 钉在一起的桥：

> 编码 `m` 个符号，块长至少要 `⌈log₂ m⌉`。

没有这条，`peak_exponent_must_depend_machine` 的假设 `hunb : ∀ r, ∃ M, r ≤ swidthOf M`
就是白拿的——虽然对自由字段 `m` 显然成立，但**没机检**。

## 1. 交付（新建 `PvsNP/SwidthBridge.lean`）

### §1 信息论下界

```lean
/-- `m` 个符号塞进 `swidth` 位，必须 `m ≤ 2^swidth`。 -/
theorem card_le_two_pow_of_injective {m swidth : ℕ}
    (f : Fin m → Fin (2^swidth)) : m ≤ 2^swidth

/-- 反过来：`swidth` 至少要 `⌈log₂ m⌉`。 -/
theorem log2_le_of_card_le {m swidth : ℕ} (h : m ≤ 2^swidth) : Nat.log2 m ≤ swidth
```

（`Nat.log2` 在 Mathlib 里有 `Nat.log2_le_iff` 一类引理，能引就引。）

### §2 与 `MachineCode` 挂钩

```lean
/-- 合法编码：块长取 `Nat.log2 c.m + 1` 就够（多留一位给 0/1 边界）。 -/
def swidthOf (c : MachineCode) : ℕ := Nat.log2 c.m + 1

theorem symBits_injective (c : MachineCode) :
    Function.Injective (fun a : Fin c.m => SymEncoding.symBits (swidthOf c) a.val)

theorem swidthOf_spec (c : MachineCode) : c.m ≤ 2 ^ swidthOf c
```

### §3 把 N92 的假设兑现

```lean
/-- `swidthOf` 无界 ⇒ N92 的 `hunb` 前提成立（`m` 是自由字段）。 -/
theorem swidthOf_unbounded : ∀ r : ℕ, ∃ c : MachineCode, r ≤ swidthOf c
```

**这条能证就把 `peak_exponent_must_depend_machine` 的假设从「白拿」变成「已兑现」。**

## 2. 做不出来怎么办

若 `MachineCode` 的 `m` 字段被别的地方钉死（比如构造器限制），
**交卡点**：`m` 到底是不是自由的、能不能取任意大、受什么约束。**这决定 N92 结论的强度。**

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/SwidthBridge.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/SwidthBridge.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. 预算 ≤ 200 行。别整文件回读，只看错误行
7. **时间纪律**：先写 §1 就编译；单次 lean 超 3 分钟换小引理；交半成品 + 卡点算成功

## 4. 汇报

行数 + commit + §1 §2 §3 各做没做 + 定理名/行号/陈述 + `#print axioms` +
**`MachineCode.m` 到底是不是自由的** + 卡点 + token
