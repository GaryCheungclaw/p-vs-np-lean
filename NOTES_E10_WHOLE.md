# E10 · bridge 整趟（B 案）：能接的一环 + 接不上的那一环（精确断点）

新文件：`PvsNP/BridgeWhole.lean`（200 行，0 error，零 sorry / admit）。
`#print axioms`：`six_seg_left_preserved`、`sixExit_meets_bwcIn`、`navR_out_ne_sixIn`、
`hdrLeft_ne_bwcSlot` 全部 `[propext, Classical.choice, Quot.sound]`。
**没改任何已存在的 `.lean`**（`BridgeFull` / `BridgeDet` / `CopyNoHalt` / `CopyFinish` /
`WriteBack` 都没碰）。

编译：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BridgeWhole.lean` → 0 error。

## 0. 一句话结论

「`readHdr ▸ 六段 ▸ writeBackClean`」**不是**一条能串的链，**断点在第 1 个接缝**（不是第 3 个）：

| 接缝 | 结果 | 依据 |
|---|---|---|
| `readHdr（navR）▸ 六段（brP1）` | ❌ **接不上** | `navR_out_ne_sixIn`（长度/符号位置，见 §1） |
| `六段 ▸ writeBackClean` | ✅ 能接，**前提是写回槽在入口左文里预留** | `sixExit_meets_bwcIn` + `six_seg_left_preserved`（§2） |
| `readHdr ▸ 六段 ▸ writeBackClean` | ❌ 双重死 | 第二个断点：`hdrLeft_ne_bwcSlot`（§3） |

所以 B 案要靠**从左往右**接：`六段 ▸ writeBackClean` 这一对是成立的，`readHdr` 必须放到别处
（不是六段前面）。

## 1. 断点 1：`readHdr` 出口 ≠ 六段入口（逐字对不上）

`readHdr_run`（`BridgeDet`）出口右文：

```
(if h then (encHeadW W v).tail else (encCellW W v).tail) ++ encCellsW W t
```

长 `W-1 + W|t|`，**第 `W-1` 位是格子区首符号**（`o` / `x` / `z`，永不是 `s`——
`encCellW_ne_s'` / `encCellsW_ne_s'`）。

`brInRight`（六段入口右文）：

```
((encCellW W mb).tail ++ [s]) ++ (o :: ((encCellW W mb).tail ++ cells ++ tSeg kb ++ J ++ y :: R6s))
```

**第 `W-1` 位必须是 `s`**（`(encCellW W mb).tail` 长正好 `W-1`；`StepBridge.encCellW_tail_length`）。

⇒ `navR_out_ne_sixIn`（无前提，除了 `hmb`）：
`(encCellW W v).tail ++ encCellsW W t ≠ brInRight W mb kb a A J y R6s`。

`decide` 小例（W=4）：六段入口第 3 位 = `s`，`readHdr` 出口第 3 位 = `o`。

**为什么结构上必然**：`readHdr` 的终点是「格子区第一格」，而六段的起点是 `oneStepOut` 的带形
（含状态槽 tail + 锚 `s` + 另一份槽 tail）。这两者在物理带子上差一整段（`2(W-1)+2` 个符号），
不是垫片算术能补的：`readHdr` 已经把状态槽**推到了左文**，六段要它**还在右文**。

**最小补法**（不硬凑，还没做）：加一台「重铺」小机 `reemit`：头停在格子区第一格时，
把「`(encCellW W mb).tail ++ [s] ++ o :: (encCellW W mb).tail`」重新写回右文（`2W+1` 步、无计数器），
再接六段。等价地：让 `readHdr` 的出口改成「停在锚 `s` 左边一格」而把 state slot 留在原地
（要改 `navR` 的停点 —— 那是新机，不是改老机）。

## 2. 接缝 3 能接：`六段 ▸ writeBackClean`（B 案的正确用法）

两个逐字事实：

1. `six_seg_left_preserved`：`brP1_run` 的出口左文**原样是 `s :: L`**（左文不进不出）。
   ⇒ 把写回槽放进**六段的入口左文**：`L := w^(W-1) ++ x :: s :: L₀`，
   跑完六段后进口左文正好是 `writeBackClean` 要的 `s :: (w^(W-1) ++ x :: s :: L₀)`。
2. `sixExit_meets_bwcIn`：六段出口右文以 `(encCellW W mb).tail` 打头，而
   `(encCellW W mb).tail = o^mb ++ z :: w^(W-mb-2)`（`encCellW_tail_eq`）
   —— 正好是 `writeBackClean` 的入口右文形 `o^k ++ z :: R`，取 `k := mb`、`R := w^(W-mb-2) ++ 余下`。

⇒ 拼法：`sixWrite := (brP1 …).seq writeBackClean`（定义已在文件里），入口左文 `s :: (w^(W-1) ++ x :: s :: L₀)`、
`k = mb`、前提 `hm : mb + 2 ≤ W - 1`（= `bridge_run` 里已有的 `hm`）。

**⚠ 语义提醒（建模决定，不是证明问题）**：`writeBackClean` 落干净格后会把源段抹成 `z^(mb+3)`，
而六段出口的「源段」是**镜像格 + 后面的格子区**，所以这一步会**吃掉**镜像格。
要不要这么布局（写回槽放哪儿、源块是不是该在带子末端）是下一棒的建模问题；
本棒只把**带形接缝**钉死：左文成立、右文成立，缺的只是「右段停机账」那一条。

**剩下的一格（诚实交接）**：`sixWrite_run` 的整趟 `run` 等式本棒**没写**，卡的是
`writeBackClean` 自身的不停机账（`∀ i < writeBackSteps + 1 + (W+2), state ≠ accept/reject`）：
`writeBack_noHalt` 只管 `i < writeBackSteps`，之后要说明 `writeBackClean` 已进 `Sum.inr cleanUp.*`
且 `cleanUp` 在 `W+2` 步里不停（`CopyFinish.copyClean_noHalt` 是现成的，只差一次
「`seq` 之后状态 = `Sum.inr`」的阶段搬运，约 40~60 行）。本棒 25 分钟窗口内没塞进去，不编。

## 3. 断点 2：`readHdr` 会把写回槽毁掉（顺带证明）

就算硬把 `readHdr` 放在六段前面，第三段也接不上：`readHdr` 出口左文是

```
s :: (encCellW W q).tail.reverse ++ o :: s :: L
```

而 `(encCellW W q).tail.reverse = w^(W-q-2) ++ z :: o^q`（`encCellW_tail_reverse`）
⇒ 位置 `W-q-2`（`< W-1`）上是 **`z`**；`writeBackClean` 的入口左文 `s :: w^(W-1) ++ x :: s :: L₀`
在 `W-1` 之前**全是 `w`**。⇒ `hdrLeft_ne_bwcSlot`（对任何 `L`、`L₀` 不等）。

## 4. 文件里的名字

| 名字 | 内容 |
|---|---|
| `bridgeWhole` | `navR.seq (bridgeTM …)`（机形定义；**接不上**，见 §1） |
| `bridgeWhole_start / _accept` | 入口/出口状态展开 |
| `encCellW_tail_eq` | `(encCellW W v).tail = o^v ++ z :: w^(W-v-2)` |
| `sixWrite` | `(brP1 …).seq writeBackClean`（能接那一对） |
| `sixExit_meets_bwcIn` | 接缝 3 右文逐字对账（`k := mb`） |
| `six_seg_left_preserved` | 六段出口左文逐字是 `s :: L`（槽活到最后） |
| `getD_ne_s` / `getD_cons_append` / `getD_rep_append` / `getD_rep_append_lt` | 断点 1/2 的 `getD` 工具 |
| `sixIn_getD_s` | 六段入口第 `W-1` 位 = `s` |
| `navR_out_ne_sixIn` | **断点 1**：`readHdr ▸ 六段` 接不上 |
| `encCellW_tail_reverse` | `(encCellW W q).tail.reverse = w^(W-q-2) ++ z :: o^q` |
| `hdrLeft_ne_bwcSlot` | **断点 2**：`readHdr` 出口左文 ≠ 写回槽形 |

## 5. 坑（省下一棒时间）

1. `Qbr` 有两个：`StepBridge.Qbr`（闭的 `Type`，无参）和 `BridgeFull.Qbr (W kn nA)`。
   `open … (Qbr)` 只能开一个，开错就报「Function expected at Qbr」。
2. `brP1.start` **不是** `Sum.inl 0`：`brP1` 的状态空间本身就是 `Qbr`（`Fin (W+1+2) ⊕ …`），
   所以入口写 `Sum.inl (0 : Fin (W+1+2))`，多套一层 `Sum.inl` 会在 `Cfg.mk` 处炸。
3. `getD_app_self`（`X ++ Y).getD (|X|+n)`：**索引必须是 `|X| + n` 的字面形**。
   直接 `rw [show i = |X| + 0 …]` 会把 `replicate` 的**参数**也改掉（rw 是全项重写）——
   改用两个专门小引理 `getD_rep_append` / `getD_rep_append_lt`（按 `n` 归纳，无索引算术）。
4. `List.reverse_cons` 之后 `[z] ++` 的 `singleton_append` 常不触发；`rw [...]; simp` 一般能收。
5. `seq_round` 的右段要**整段不停机**（`hN : ∀ i < s, …`），`writeBack_noHalt` 只管
   `writeBackSteps`；要拼整趟得自己搬「`seq` 之后状态 = `Sum.inr`」这条（§2 末尾）。

## 6. 下一棒（按性价比排）

1. **`writeBackClean_noHalt`**（§2 末尾那 40~60 行）→ 立刻得到 `sixWrite_run` 整趟等式，
   步数 `bridgeSteps W nA kn + 1 + (writeBackSteps W mb + 1 + (W+2))`。
2. **`reemit`**（§1 最小补法）→ 补完断点 1，整条 `readHdr ▸ 六段 ▸ 写回` 才通。
3. 建模：写回源块到底该放带子末端还是紧贴格子区（决定 §2 的「吃掉镜像格」要不要保留）。
