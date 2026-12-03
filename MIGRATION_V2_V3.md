# MIGRATION_V2_V3 · V2 → V3 逐机迁移审计

> 只读审计（未写 `.lean`、未 build、未 commit 代码）。依据：源码定义 + `git log`。
> V3 布局 = `TapeV3`（`d86ecc3` 编码/解码、`15cf2b2` 列表层移位）。

## 0. 一句话结论

全库**没有任何一台机器建在 V3 上**（`grep -l V3Sym *.lean` → 只有 `TapeV3.lean`；`TapeV3` 无人 `import`）。
现有机器分两簇：**V2Sym 簇**（`ShiftV2TM` / `RewindTM` / `ReadHeadTM` / `ReadStateTM`）与 **LSym 簇**（`CmpBlkTM` / `ReadBlockTM` / `WriteBlkTM` / `WriteStateTM`）。

## 1. 逐机器迁移判断

| # | 机器 | 建在哪套符号 | 依赖的 V2/LSym 特性（源码依据） | 迁 V3 要改什么 | 量 |
|---|---|---|---|---|---|
| 1 | `ShiftV2TM.shiftLTM/shiftRTM` | `V2Sym`（`Γ:=Option V2Sym`） | **头值骑在 `hd` 载荷上**：`δL .scan` 见 `some (.hd h)` ⇒ 写 `some (.d h)`；`.swapL` 见 `some (.d x)` ⇒ 写 `some (.hd x)`（δL/δR，L68-L103） | 必须重写 TM：V3 `hd` 无载荷，挪头 = 整格 (k+1 枚) 与 `hd` 换位；**规格已备**：`TapeV3.shiftLeftV3/shiftRightV3` + `shiftLeftV3_encode` / `shiftRightV3_encode` / `..._encode_length`（等宽、总长不变） | 中-大 |
| 2 | `RewindTM.rewindTM` | `V2Sym` | 只认一枚记号：`δ .go`: `some .start ⇒ (.done,…)`，其余左移回写，`none ⇒ .bad`（δ，L60-L67） | 只改符号映射：`Γ:=Option V3Sym`、`V2Sym.start → V3Sym.start`；证明里 `hs : s ≠ V2Sym.start` 同形替换；V3 编码同样以 `.start` 打头（`encodeV3`）⇒ 语义不变 | 小 |
| 3 | `ReadHeadTM.readHeadTM` | `V2Sym` | 依赖 `hd n` 载荷，但 `Q=Fin(2^k+2)` **差一槽**装不下，只能"扫到 hd"、值留带上（文件头 §载荷真类型 / §为什么值不上状态） | 必须重写（**规格反而变强**）：V3 头格是完整 `cell k c.head` 块（`encodeV3`），值可读进状态 | 中 |
| 4 | `ReadStateTM.readStateTM` | `V2Sym` | 三重依赖：①`st b` 与 `d n` **符号可分**，才能"扫描段/读块段共用一个状态族"（文件头 §状态 + δ 的 `_ => 右移` 兜底支）；②`endSt` 作终止符；③块须**高位在前**（文件头 §与卡的出入 1，Q 放不下位索引） | 必须改 δ：V3 无 data/st 区分、状态格是 `b…b sep`。两条路：**(a)** 拆「定位机 + 纯读块机」，Q 仍 `Fin(2^k+2)`（左走 Horner，终止符 `sep`/`endCfg`，形同 `ReadBlockTM`）；**(b)** 单机加相位 ⇒ Q 变 `Fin(2^k+3)`（该文件头已注明此代价） | 中-大 |
| 5 | `WriteStateTM2.writeStateTM` | — | **不存在**：全库无 `WriteStateTM2` | 无需迁移；对应的 LSym 版见 #9 | — |
| 6 | `CmpBlkTM.cmpBlkTM` | `LSym`（`Γ=Option LSym`） | 逐格比 `stateBlock k n`，终止符 `markS`/`markH`，坏符号 reject（`readBlockδ` 同款结构，`cδ` L65） | **不用重写**：接 V3 只需映射层（`LSym.st x ↔ V3Sym.b x`，`markS/markH ↔ sep/hd/endCfg`）；注意 V3 丢 data/st 区分 ⇒ "坏符号"分支失效（只弱化拒绝力，不动正向规格） | 小 |
| 7 | `ReadBlockTM.readBlockTM` | `LSym` | 块末起**左走** Horner，终止符 `markS`/`markH`，`data _`/`st n≥2` reject（`readBlockδ` L155-L166） | **不用重写**：同上映射；V3 版本可直接当 #4 的 (a) 方案蓝本 | 小 |
| 8 | `WriteBlkTM.writeBlkTM` | `LSym` | 逐格覆盖 `stateBlock`（`wbBlk = (stateBlock k n).map some`），撞空白 reject | **不用重写**：映射同上；`cells` 长度不变语义在 V3 同样成立 | 小 |
| 9 | `WriteStateTM.writeSt` | `LSym` | 扫 `markS` → 逐格写目标串，短区回滚/长区 reject（`writeSt` L75、L108-L141） | **不用重写**：映射同上 | 小 |

## 2. 结论 + 重写顺序

- **必重写 3 台**（算 shiftL/shiftR 两机则 4 台）：`shiftLTM`/`shiftRTM`、`readHeadTM`、`readStateTM`。
- **只改符号映射 1 台**：`rewindTM`。
- **不用动 4 台**：`cmpBlkTM`、`readBlockTM`、`writeBlkTM`、`writeSt`（+ 不存在的 `WriteStateTM2`）。

顺序（按依赖，前一步是后一步的件）：

1. `rewindTM`（最便宜；V3 上的"定位机"，#4 的 (a) 方案要用它）。
2. `shiftLTM/shiftRTM` 重写 —— 盯住 `TapeV3.shiftLeftV3_encode` 当正确性靶子；同时把 `PhaseDemo`（L6f 的 shift→rewind 串接）重做。
3. `readHeadTM` 重写 —— 先决策「块内位序」：现布局 `hd` 在格左、位序低位在前（`bits k n = n/2^i%2`），从左进格先读到 b₀ ⇒ 要么"跑到 `sep` 再左走倒读"，要么把块内位序改高位在前。
4. `readStateTM` 重写 —— 与 3 共用同一个位序决策；建议走 (a) 拆分方案，Q 不必变大（V2 文件头已把 Q 的槽数约束写死）。
5. LSym 四台：**不排期**；只有整机串接需要时才做符号映射层（见 §3 风险④）。

## 3. V3 缺口（按严重度）

🔴 **① 头格可读性：已解决（与 V2 正相反）。** `hd` 是**无载荷位置标记**，头值在紧随其后的**完整 k 位格**里：`encodeV3 k c = .start :: (cells k c.left.reverse ++ (.hd :: (cell k c.head ++ …)))`，解码侧 `decodeV3` 用 `readBits k [] r1` 把它读成 `c.head`。
🔴 **所以：`hd` 之后的头格 = k 位块，不是单格裸数 ⇒ 「V3 也没解决头符号可读性」这句话不成立；V3 解决了。**（残余代价：块内低位在前 + `hd` 在格左 ⇒ 需倒读或改位序，但那是工程选择，不是不可读。）

② `wfV3_iff_exists` **缺**：`CARD_L6l §2.1.4` 要求，代码里只有 `wfV3_iff_isSome` / `wfV3_encode`（`TapeV3` L321/L324），没有 `∃ c, l = encodeV3 k c` 方向。V2 有对应件（`TapeV2.wfV2_iff_exists` L303 / `decodeV2_eq_some_encodeV2` L260）。

③ 而且按现定义它**大概不成立**（待核，本卡不跑 build）：`V3Sym.b (x:ℕ)` 不收窄，`readBits` 见 `.b x` 直接收（`cur ++ [x]`），只在 `sep` 处查 `cur.length = k`；`bitsVal` 走 `Code.codeVal`（`symVal (.data b) = b`）。于是 k=1 的带子里放 `.b 2` 会被 `decodeV3` 接受（head=2），而 `encodeV3` 只产 `.b 0/.b 1` ⇒ 良形而不可编码。修法：`readBits` 加 `x ≤ 1` 守卫，或字母表改 `b : Bool`。

④ **V3 丢了 `data` / `st` 的符号区分**（`V3Sym` 只有 `b x`；`LSym` 有 `data n` / `st n`）。后果：a) LSym 簇无法用 1:1 符号改名移植到 V3 带（同一枚 `b` 无法判定是数据位还是状态位，只能靠位置/相位）；b) `readStateTM` 的"扫描段与读块段共状态族"技巧失效（见 #4）。要么接受位置驱动的转录机，要么给 V3 加一枚 `sb`（状态位）符号。

⑤ 工程缺口：V3 只有**纯函数**层（`encodeV3`/`decodeV3`/`shift*V3`），`TapeV3` 无 import 者、无 `SeqTM.WF` 机、无 `tapeΓ` 工具；V2 那套 `tapeΓ / mkCfg / emb` 小工具（`ShiftV2TM` L124-L131）在 V3 侧尚未复制。

## 4. 判据自查

每条结论均指向具体定义：`TapeV2.V2Sym`/`encodeV2`、`TapeV3.V3Sym`/`encodeV3`/`decodeV3`/`bits`/`readBits`/`WFV3`、`ShiftV2TM.δL/δR`、`RewindTM.δ`、`ReadHeadTM`（文件头 + `Q`）、`ReadStateTM.readStateδ`、`CmpBlkTM.cδ`、`ReadBlockTM.readBlockδ`、`WriteBlkTM.wbBlk`、`WriteStateTM.writeSt`、`Code.codeVal/symVal`。不确定项只标了「待核」（§3③）。
