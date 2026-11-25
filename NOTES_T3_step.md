# T3 规格：在编码上跑一步（2026-11-25 19:5x）

## 目标

一台**固定**机器 `stepTM`（类型 `TM (Fin K) (Fin M)`，不依赖输入），输入是
`CfgCodec.encCfgOf c` 的那段编码 + 表段 + 工作区，跑完之后解码出来是 `stepData d c`
对应的下一台配置。

形式化目标（一句话）：

```
decCfgOf (run_step) (run stepTM t (initTape c)) = some (下一台配置的值表示)
```

只要这条成立，T7 的循环和 T9 的装配就都只是「接起来」。

## 带子布局（沿用 T1 的 A 段 + B 段 + 工作区）

```
[0] A 段(机器元数据 k,m,d,start,accept,reject,blank,inp)  [0]
[0] B 段(表：3km 个一元段)                                 [0]
[0] 配置段: <状态段 encU q> s <格子...>                     [0]
[0] 工作区(计数器就是候选 y / 临时格)
```

配置文件由 `CfgCodec` 给出：

* `encCfgOf c`：状态段 + `s` + 格子串（头格用 `x` 收尾）
* `decCfgOf n`：读回 `(状态, 左格, 头格, 右格)` 的**值**表示（`Fin` 的界由调用方保证）

## 五段式（每段单独可证）

1. **`phaseFind`：定位头格**
   从配置段开头右扫，数格子（每格只有两种收尾：`z` 普通、`x` 头部）。见到 `x` 就停。
   交：`(左格数, 头格值)`；不变式：表段与状态段没被动过。
2. **`phaseLookup`：查表**
   把 `(状态号, 头格值)` 编成 `encU q` / `encU g`，用 T2 的 `lookupTM` 在表段上线性扫，
   取回三元组 `(q', g', dir)`。**这是唯一需要 T2 主定理 `lookup_scan` 的地方。**
3. **`phaseWrite`：写格**
   回到头格，把 `o^(g+1)` 的计数改成 `g'` 的计数（先抹成 `z` 再写新串；抹和写都是「标记 + 走」）。
4. **`phaseMove`：挪头标**
   按 `dir` 把 `x` 往左/右挪一格（`stay` 不动）。边界情况：挪出配置段就用 `z` 补一格新空白。
5. **`phaseState`：写新状态段**
   回到最左，把状态段的计数改成 `q'`。

最后回到「配置段开头」，即编码形状复原——这样 T7 可以重复调用，不用清场。

## 步数预算

每段都是 `O(配置长度 + 表长)` 线性；一步的总代价 `O(n)`，
`configCount k m S` 步的乘积仍在 `SpaceAccount` 的多项式账里（用 `space_account_pspace`）。

## 交给谁做

这一段工作量最大（5 个 phase × 每个 3-6 条 `run` 引理）。建议开**独立会话**做，
不要和 T7 混在一起；每完成一个 phase 就 commit 一次。

## 现成可用的东西（别重写）

| 需要 | 现成 |
|---|---|
| 读状态段 | `CfgCodec.decState` / `decU_encU`（`LookupTM`） |
| 读格子 | `CfgCodec.decCell` / `decCell_encCell` / `decCell_encHead` |
| 拆 left/head/right | `CfgCodec.findHead` / `findHead_mkCells` |
| 整配置往返 | `CfgCodec.decCfgOf_encCfgOf` |
| 查表 | `LookupTM` 的 `lookupTM` + 21 条单步引理（主定理待修完） |
| 计数器 | `CountFix.countTM` / `CountRun.run_inc` |
| 顺序复合 | `Seq.TM.seq` / `seq_run_accept` |
| 空间账 | `SpaceAccount.space_account_pspace` |
| 搬字母表 | `Interp.mapTM` / `padTM` / `Retract` |
