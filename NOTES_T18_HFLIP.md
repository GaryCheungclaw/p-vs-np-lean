# T18 · `hflip` 落地：符号翻转免费，只剩「内层机 = 证书判定器」

文件：`PvsNP/HFlipReal.lean`（新，零 sorry/admit，不改任何已存在 .lean）
验证：`lake env lean PvsNP/HFlipReal.lean` → **EXIT=0**

## 0. 判断（一句话）

`hflip` 是**结构性假设**，不是可由现有机器证明的命题；但它的「符号翻转」那一半
**可以证死**，证完后剩下的只是一台新机器的规格：`FlipAccept`。

三条依据：

1. **`B` 是自由参数**。`hflip` 量化在任意 `B : TM Qb (Option Bool)` 上，
   对任意 `B` 显然假（取恒接受机）⇒ 不可能是定理，只能是「`B` 长这样」。
2. **`OtmAccept` 带 oracle**。展开是 `(enumDecider j).M.orun upspaceOracle …`，
   而 `upspaceOracle`（`SpaceSim.lean:182`）是 `∃ i x, w = tagEncode i x ∧ acceptsInSpace …`
   的 `noncomputable` 定义。复现它需要「解 tag → 挑 `spaceDeciderOf i` → 同指数跑」那台机器
   （`AskVsOracle` 记的缺口 `SubAnswerSpec (boundedOracle D) D` 未证），
   而 `OracleAsk.query_space_unbounded` 证明**单一固定预算答不全所有 tag**。
3. **翻转本身免费**：`TM.step` 确定 + 停机态驻点（`TM.step_of_halted`），
   加上 `InnerOK` 已给的「逐候选 ≤b 步干净停机」与 `accept ≠ reject`
   ⇒「跑到 reject」⟺「跑不到 accept」。

## 1. 交付清单

| 件 | 内容 | 公理 |
|---|---|---|
| `homeAt_acc_ne_rej` | `accept ≠ reject` ⇒ `homeAt accept s ≠ homeAt reject s` | 无 |
| `not_both` | 同一候选不能既到 accept 又到 reject | `[propext]` |
| `reach_reject_iff_not_reach_accept` | `InnerOK` ⇒ reject 到达 ⟺ 不到达 accept | `[propext]` |
| `HFlip` / `FlipAccept` | 两条假设的数据化形式（reject 侧 / accept 侧） | 定义 |
| `hflip_of_flipAccept` | accept 侧 ⇒ 原 `hflip` | `[propext, choice, Quot.sound]` |
| `flipAccept_of_hflip` | 原 `hflip` ⇒ accept 侧 | 同上 |
| `hflip_iff_flipAccept` | `InnerOK` 下两者**逐字等价** | 同上 |
| `hsem_of_device_flipAccept` | `DeviceLayer` + accept 侧 ⇒ `HSem`（接 `hsem_of_device`） | 同上 |
| `ResidualObligation` | 剩余义务的机器打包形式（`∃ Q B bb, InnerOK ∧ FlipAccept`） | 定义 |

要点：`hflip ⇔ FlipAccept`（`InnerOK` 下）。所以 `hsem` 的语义前提里**没有**「符号翻转」
这一项，它已被证掉；语义层唯一前提改写为

```
FlipAccept B j : ∀ m s, |s| = m → (B 跑到 homeAt accept s) ↔ ¬ OtmAccept j s
```

读法：`B` 是一台**全的、决定 `OtmAccept j` 之补**的判定器。

## 2. 剩余（唯一）

`FlipAccept` 需要一台新机器：在 `homeAt B.start s` 上
(1) 把 `s` 解成 oracle 查询 tag（无 tag 答 false）；
(2) 按 tag 选 `spaceDeciderOf i`，在同指数 `d_i` 下跑 `acceptsInSpace`；
(3) 答案取反后走到 accept/reject。

它**不能**由「单一固定预算子机」给出（`query_space_unbounded`）。
`DeviceLayer` 的 `bb` 只给停机上界，不给语义；两条假设彼此独立。

## 3. 复现

```
lake env lean PvsNP/HFlipReal.lean   # EXIT=0，警告只有 mathlib 本地改动提示
```
