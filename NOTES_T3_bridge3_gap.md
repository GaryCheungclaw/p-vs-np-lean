# NOTES_T3_bridge3_gap — `bridge3` 还差什么 + **`markX` 设计的一处错误**

日期：2026-11-26 11:0x · 基于 commit `8eb6bf5`（`GapBridge.lean` 38045 字节，零 sorry，gate `--fast` 绿）

> 目的：把「命中 → 三段抄进格区」剩余的两件缺件写死，并**修正 `NOTES_T3_gapB2.md` §5.1 里 `markX` 的状态 0/1 语义**——
> 那个设计只对**第二次**抄写成立，第三次会标错 `z`。下面是逐字的账。

## 1. 已验证的事实（`ps_run`，commit `c46d5e2`）

```lean
-- 逐字（P = 格区宽，k = 段内 o 的个数 - 1，|A| = 材料长）
theorem ps_run (P k : ℕ) (A L R : List ΓL) (hA : OZW A) (hP : k + 3 ≤ P) :
    pullSeg.run ((k + 1) * (2 * P + 2 * A.length + 8) + (2 * P + 2 * A.length + 7))
        ⟨0, L, x, List.replicate P w ++ A ++ t :: (List.replicate (k + 1) o ++ z :: R)⟩
      = ⟨8, s :: (List.replicate (k + 1) o ++ L), x,
          List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
            (List.replicate (k + 1) o ++ z :: R)⟩
```

* 出口剩余空格 = `P - (k+1) - 1` = **`P - k - 2`**。文件头（`GapBridge.lean` 第 ~33 行）写的
  `w^(P-k-3)` **是错的**（每次循环吃 1 个 `w`，共 `k+1` 轮，收尾 `6→7` 再吃 1 个 ⇒ `k+2` 个）。建议改文档。
* `#print axioms ps_run / ps_rounds / ps_fin` → `[propext, Quot.sound]`；`ps_run_readback`/`decSlotL_slot` → `[propext]`。

## 2. 三段连抄的**带子账**（这是 `markX` 必须成立的形状）

设第 1 段的段体是 `seg₁ = o^(k₁+1)`，其后跟 `z₁`；第 2 段 `seg₂`，其后 `z₂`；依此类推。
`ps_run` 的入口/出口合起来说明：**抄写不改动源段与 `z`，只把标记 `t` 还原成 `z`**。

令第 i 次抄写的入口为 `w^{P_i} ++ A_i ++ t :: (segᵢ ++ z :: R_i)`，出口则是

```
w^{P_i'} ++ A_i ++ z :: (segᵢ ++ z :: R_i)          （P_i' = P_i - (kᵢ+1) - 1）
```

于是下一次抄写要的 `A_{i+1}` 只能是

```
A_{i+1} = A_i ++ z :: segᵢ      （这样 t 就正好落在 segᵢ₊₁ 之前）
```

**关键点：`A_{i+1}` 里从此含 `z`。** 这直接打死了「往右扫，见**第一个** `z` 进 1；跳过 `o`，
见**第二个** `z` 改写成 `t`」那个设计：

| 第几次 | 出口右文（从 `x` 往右读） | 「第一个 z」是什么 | 该标的 z |
|---|---|---|---|
| 第 2 次 | `A₁, z₁, seg₁, z₂, seg₂` | `z₁`（`A₁` 无 z，✅ 偶然对） | `z₂` ✅ |
| 第 3 次 | `A₁, z₁, seg₁, z₂, seg₂, z₃, seg₃` | `z₁`（在 `A₂` 里！） | **`z₃`** ❌ 会标成 `z₂` |

第 3 次会把**已经抄过的第 2 段**的标记 `z₂` 改成 `t`，于是 `pullSeg` 会把 `seg₂` 再抄一遍，
格区里出现重复段——**结论就不成立了**。`NOTES_T3_gapB2.md` §5.1 需要加一个计数参数。

## 3. 修正后的缺件：`markN (i : ℕ)` —— ✅ 已落地（`PvsNP/GapBridgeN.lean`）

**语义**：从 `x` 往右扫，跳过 `i` 个「`z` + 其后的 `o`-串」组，把**第 `i+1` 个 `z`** 改写成 `t`，
然后左扫回 `x` 停。

状态设计（照 `SkipK.skipZ` 的老路：状态用 `ℕ`，进 `TM.seq` 时再包 `Fin`）：

```
q = 0..i        ：计数相。g = o → 留在 q（右移）；g = z → 若 q < i 则 q+1 右移，否则（q = i）写 t 转 2；
                  其余（w/s 等格区材料）→ 留在 q 右移
q = 2（回程）    ：g ≠ x → 右移（写回原样）；g = x → accept
```

* 入口：`⟨0, L, x, w^Q ++ A_i ++ z :: (segᵢ ++ z :: R_i)⟩`，前提 `NoZ A_i` 这条**只在 i = 0 时需要**；
  `i ≥ 1` 时要换成「`A_i` 的前 `i` 个 `z` 必须正好是已抄段的终止符」——即 `A_i` 里 `z` 的**结构**是
  `z, seg, z, seg, …`。写成引理就是
  `markN_ok (i) : NoZ A → markN i` 作用在 `A ++ z, seg, …`（`i` 组）上，结论逐字：
  ```
  entry  ⟨0, L, x, w^Q ++ A ++ (z :: seg)∗i ++ z :: (S)⟩
  exit   ⟨acc, L, x, w^Q ++ A ++ (z :: seg)∗i ++ t :: S⟩
  ```
  这样 `i = 0,1,2` 三次调用共用一条引理，步数 `2*(Q + |A| + Σ|seg| + i) + 1` 量级。
* **另一条更省事的替代（推荐）**：不要在 `A` 里累积 `z`。让 `ps_run` 的调用方把「已抄内容」定义成
  `A_{i+1} = A_i ++ z :: segᵢ` 的同时，**把 `z` 也当成格区材料的一部分记进 `A`**，而 `markN` 只扫
  `w`/`o`/`s`（不认 `z`），在**第一个 `z`** 处停下、把它当 `t`：这要求 `A` 里绝无 `z`。
  两者取一即可，但**必须显式写下来**，否则第 3 次必错。

## 4. `bridge3` 的合成：还缺 `ps_safe`

`TM.seq` 的搬运引理 `TM.seq_run_append`（`PvsNP/SeqTM.lean`）要两组「沿途不停机」假设
（`h1 : ∀ j < k, …`、`h2 : ∀ j < n, …`），所以：

```
bridge3 := TM.seq (TM.seq pullSeg (markN 0)) (TM.seq pullSeg (markN 1)) ▸ pullSeg
```

要落地必须先补 **`ps_safe`**：`pullSeg` 的 10 个状态里 9 号是拒绝态，需要按窗口给出
「`ps_go` / `ps_skip` / `ps_back` / `ps_write×2` / `ps_sweep` / `ps6` / `ps7` 之间不进 9」，
即每个窗口的 `run i` 中间态状态 ≠ 9。窗口与 `GapBridge` 里已有的单步引理一一对应
（`ps0_pass/ps0_t/ps1_*/ps2_*/ps3+4/ps5_*/ps6/ps7`），逐窗口把 `δ` 的 9 分支排除即可。
估量：`ps_safe` ≈ 150 行（6 个窗口 × 25 行），`markN` ≈ 120 行，`bridge3` 装配 ≈ 80 行。

**在此之前能给的「准总定理」**（不含 `seq`，只做配置交接，已被 `ps_run` 覆盖）：

```
C₁ = ⟨0, L, x, w^{P₁} ++ A₁ ++ t :: (o^{k₁+1} ++ z :: R₁)⟩
⟶ ps_run ⟶  C₂ = ⟨8, s :: o^{k₁+1} ++ L, x, w^{P₁-k₁-2} ++ A₁ ++ z :: (o^{k₁+1} ++ z :: R₁)⟩
⟶ markN 0 ⟶ C₃ = ⟨acc, …, w^{P₁-k₁-2} ++ A₁ ++ z :: (o^{k₁+1} ++ t :: R₁)⟩   （A₂ = A₁ ++ z :: o^{k₁+1}）
⟶ ps_run ⟶  … ⟶ C₆（三段齐：格区左文 = s :: seg₃ ++ s :: seg₂ ++ s :: seg₁ ++ L）
```

出口格区逐字（三段抄完、`L` 最左）：
`left = s :: (o^{k₃+1} ++ (s :: (o^{k₂+1} ++ (s :: (o^{k₁+1} ++ L)))))`，头在 `x`，状态 8。

## 5. 质检（本次实测）

* `lake build PvsNP.GapBridge` → 绿（olean 1167976 B, 10:59）
* `bash tools/gate.sh --fast` → `30 条定理，公理全在白名单内` / `OK: 149 files, no false claims` / 全部通过
* `#print axioms ps_run → [propext, Quot.sound]`（原始输出见报告）


---

## 6. 补记（同日 11:2x）：`markN` 已实现并被机器验证

`PvsNP/GapBridgeN.lean`（新文件，独立命名空间 `PvsNP.GapBridgeN`，**不碰** `GapBridge.lean`）：

| 名字 | 逐字 |
|---|---|
| `markN (i : ℕ) : TM ℕ ΓL` | 状态 `0..i` 计数相 / `i+1` 左扫回程 / `i+2` 接受 / `i+3` 拒绝 |
| `markN_run0` | `run (2*|M|+5) ⟨0,L,x, M ++ z :: b :: S⟩ = ⟨2,L,x, M ++ t :: b :: S⟩` |
| `markN_run1` | `run (2*(|M|+|r|+2)+5) ⟨0,L,x, M ++ z::o'::(r ++ z :: b :: S)⟩ = ⟨3,L,x, M ++ z::o'::(r ++ t :: b :: S)⟩` |
| `markN_run2` | `run (2*(|M|+|r₁|+|r₂|+4)+5) ⟨0,L,x, M ++ z::o₁::(r₁ ++ z::o₂::(r₂ ++ z :: b :: S))⟩ = ⟨4,L,x, M ++ z::o₁::(r₁ ++ z::o₂::(r₂ ++ t :: b :: S))⟩` |

前提：`NoZ M`、`NoX M`、每段 `NoZ`/`NoX` 且非空（`o' ≠ z`）、`b ≠ x`。
`#print axioms markN_run0/1/2` → `[propext, Classical.choice, Quot.sound]`，零 sorry。

**还剩**：`ps_safe`（`pullSeg` 沿途不停机，≈150 行）+ `bridge3 = seq(seq(pullSeg,markN 0), …)` 装配（≈80 行）。
顺序建议：`pullSeg`(P) → `markN_run0` → `pullSeg`(P-k₀-2) → `markN_run1` → `pullSeg` → `markN_run2` → `pullSeg`。
