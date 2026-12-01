# CARD_S2-N64 —— 自动生成头条清单（机器导出，不手打）

日期：2026-12-01 13:40
性质：工程卡。**不改任何 `.lean`**，只加一个脚本 + 一份生成物。

---

## 0. 为什么

今天一天出了十几条头条定理，`NATURAL.md` / `ALGEBRAIZATION.md` 里的数字全是**手打**的。
手打的东西会跟代码脱节，而且最容易出的错是「引用了一条已经改了签名的定理」。

要一份**从代码自动生成**的清单：定理名、所在文件:行、准确陈述、`#print axioms` 结果。
以后每次改完重跑一次，对不上就会看到。

## 1. 硬规则

1. **不改任何 `.lean`，不碰 `.lake/packages/`**
2. 不跑 `lake build`（**另有一个全库构建在跑，别碰**）；`lake env lean` 只许单文件
3. 产出两个文件：
   - `tools/gen_headlines.sh`（或 `.py`，自己选，但必须能一次跑完）
   - `HEADLINES.md`（生成物，**表头写明「本文件由脚本生成，勿手改」**）
4. 预算：脚本 ≤ 150 行

## 2. 要抓的定理（**用脚本抓，不许手工列死**）

从这些文件里抓（每个文件抓全部 `theorem` / `def` 里被 `#print axioms` 覆盖的）：

```
BridgeWeak.lean  NaturalNoPatch.lean  BarrierFinal.lean  BarrierInf.lean
BarrierMenu.lean  BarrierBoth.lean（若存在）  Regression.lean 的清单
AlgSharp.lean  AlgSharpCounter.lean  AlgAW.lean  AlgAskedVsSoft.lean  AlgClean.lean
```

**抓取方式建议**：
1. 生成一个临时 `.lean` 文件（放 `/tmp`），里面 `import` 这些模块 + 一堆 `#print axioms <name>`
2. 跑 `lake env lean /tmp/xxx.lean`
3. 解析输出（形如 `'PvsNP.xxx' depends on axioms: [propext, ...]`）
4. 再 `grep -n` 回原文件拿行号和陈述第一行

⚠️ `#print axioms` 只对**已经定义过的名字**有效，所以名字得先抓出来：
`grep -oE "^theorem [A-Za-z0-9_']+" 文件` 提名字，注意 `namespace` 前缀要补对。
**补不对的（名字解析失败）必须单独列一节「未能解析」，不许悄悄丢。**

## 3. `HEADLINES.md` 的形状

```markdown
# HEADLINES —— 由 tools/gen_headlines.sh 生成，勿手改
生成时间：<时间>　｜　抓取文件：<n> 个　｜　成功：<n> 条　｜　未解析：<n> 条

| 定理 | 文件:行 | 公理 | 超出许可公理？ |
|---|---|---|---|
| `...` | `BarrierInf.lean:71` | `propext, Classical.choice, Quot.sound` | 否 |
```

末尾三节：
1. **超出许可公理的**（应为空；非空就是事故）
2. **未能解析的名字**（如实列）
3. **脚本用法**（一行）

## 4. 验收

1. 脚本跑一次，`HEADLINES.md` 生成成功
2. 「超出许可公理」那一节**必须为空**，否则**停手回报**（这是真问题，不是脚本问题）
3. 至少抓到 25 条

## 5. 汇报

脚本行数 + 抓到几条 + 未解析几条 + 「超出许可公理」是否为空 + token
