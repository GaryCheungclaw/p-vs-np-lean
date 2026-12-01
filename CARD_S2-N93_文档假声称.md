# CARD_S2-N93 —— 修 27 处文档假声称（`tools/gate.sh` 第 3 关一直是红的）

日期：2026-12-01 19:40
前置：`bash tools/gate.sh` 第 3 关 `tools/check_docs.py` 列出 27 条「文档点名了但仓库里没有这个名字」

---

## 1. 事实

- 构建绿（3988 jobs）、公理审计绿（1320 条全白名单）
- **只有第 3 关红，而且这是历史欠账**：`check_docs.py` 扫全部 `PvsNP/*.lean`，跟 lakefile 的 globs 无关

## 2. 做什么（**只改注释，一行代码都不许动**）

跑 `python3 tools/check_docs.py` 拿到 27 条清单，逐条处理。三条路，按优先级：

1. **名字写错了** → 改成真实存在的声明名（先 `grep -n` 确认存在再改）
2. **是审计/笔记里的简称**（如 `a3_generic_pack`、`hybrid_exists`）→ 改写成「审计报告里叫 X 的那条」或直接删掉名字、保留句子
3. **确实该存在但没写的** → **不许补写**，改成「计划中的 X」，并在汇报里列出来

## 3. 硬规则

1. **只改 `/-! ... -/` 和 `/-- ... -/` 里的文字**。任何以 `theorem` / `def` / `lemma` / `instance` / `import` 开头的行，**一个字符都不许动**
2. 不许动 `tools/check_docs.py`（不许放宽检查）
3. 改完必须：`python3 tools/check_docs.py` → exit 0；`bash tools/gate.sh --fast` → 全通过
4. **不许 `lake build`**（构建已绿，没必要重跑）
5. 别整文件回读，只读要改的那几行
6. 预算 ≤ 80 行改动

## 4. 汇报

改了几个文件几条 + 三类各几条（名字写错 / 简称 / 计划中）+ `check_docs.py` 与 `gate.sh --fast` 的退出码 + 列出「计划中的 X」有哪些 + token
