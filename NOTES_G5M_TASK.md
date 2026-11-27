# G5M：配置搬运机 `holdCfg`（把一段编码原样复制到右邻空白区）

## 目标（一件机器，一条主规格）

带子（左→右）：

```
A  hs :: src  hs :: hz^∞          -- src 是任意符号串（配置区编码，如 encCfgH q vs）
```

跑完后：

```
A  hs :: src  hs :: src  hz^∞     -- 右边多出一份逐字副本；原段一格不动
```

判据只看**逐字相等**，不看语义。这样它跟 ΓL 的 `copyRun` / `CfgCodec` 解耦，谁都不用改。

## 机器设计（建议 5–6 态，两光标法）

符号沿用 ΓL 那套思路（在 ΓH 上重写）：`hz` 空白、`ho` 数据、`hs` 墙；
新增两个光标记号用 ΓH 里空着的 **2** 和 **4**（先 `def ctxA : ΓH := 2`、`def ctxB : ΓH := 4`）。

1. 状态 0：左扫到第一个 `hs`，右移一格进入 1（此时站在源串首格或第二个 `hs` 上）。
2. 状态 1（找源光标）：右扫；遇到**未标记**的 `ho` 就涂 `ctxA` 并进入 2（这一格记着「已抄」）；
   遇到第二个 `hs` 说明源串抄完 → 进 4（收尾）。
3. 状态 2（去目的地）：右扫到 `hs`、跨过去，再右扫跳过已抄副本，停在第一个非 `ho` 以外的空白，
   写一个 `ho`（对应刚才那个 `ho`），回到 3。
4. 状态 3（回源）：左扫穿过 `hs` 回到源区，跳过 `ctxA`，回到 1。
5. 源串里的 `hz` / `x` 等非 `ho` 符号怎么处理：**先只支持 src 里只有 `ho` 和 `hs` 两种符号**，
   其余符号用「复制记号表」处理（每个原符号在副本里也原样写回）。若太绕，就退一步：
   **src 里只允许 `ho`**，任务卡照此收口，剩下的由上层「逐块调用」解决。

## 交付

1. `def holdCfg : TM (Fin 6) ΓH`，转移表 + 每条转移的单步引理（命名 `h0_*`/`h1_*`/…）。
2. `holdCfg_block`：单个 `ho` 的搬运（源涂 `ctxA`、目的地写一个 `ho`，步数常数）。
3. 主规格 `holdCfg_spec (A src rest : List ΓH)`（`src` 只含 `ho`）：
   步数写成 `|src| * K + C` 的闭式，终态 = `A ++ hs :: src ++ hs :: src ++ rest`，
   停机态、读头位置写清楚。
4. 两条 `decide` 小实例（`src = [ho]`、`src = [ho,ho]`）。
5. `PvsNP.lean` 加 import，`Audit.lean` 加 `#print axioms`。

## 硬规矩

- 零 `sorry` / 零 `admit`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
- 只跑 `lake build PvsNP.HoldCfgTM`；编译输出只看前 3 条 error。
- 新文件 ≤ 320 行，超了停手报告。
- 除 `PvsNP.lean` / `Audit.lean` 追加外不改任何既有文件。
- 开工先 `grep -n "holdCfg" PvsNP/*.lean`；有就停手报告，别重做。
- **回复不是交付**：15 分钟内第一个 commit，之后每 20 分钟一次。
- 设计稿背景见 `NOTES_STEPMACHINE_DESIGN.md`（第二节「选 B 搬配置」），但**以本卡为准**。

## 报告（≤8 行）

commit / build 最后两行 / 主规格原文 / `#print axioms` / 卡点。
