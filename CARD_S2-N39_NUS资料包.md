# CARD_S2-N39 —— NUS（新加坡国立）申请资料包（**不写 Lean**）

日期：2026-12-01 12:22
性质：资料整理卡。**不许新建 `.lean`**，唯一交付物是一份 markdown。

---

## 0. 背景

Gary 是中国籍、**香港 + 澳洲双身份**，AISG（广州）IB Class of 2027，**IB 预测 39**（六科 37 + bonus 2）。
他要申 NUS，AY2027/2028 通道 **2026-12-16 开、2027-02-17 关**。

已核实（不要重复查）：
- 时间：16 Dec 2026 – 17 Feb 2027；May 2027 IB 考生 **7 月第三周前**出结果
- 工程类先修：**HL Math AA 及格**；Computer Engineering 还要 HL Physics（没有就补桥接课）
- 申请费 S$20
- IB 成绩单要学校 IB coordinator 授权发给 NUS，**机构代码 000690**

## 1. 交付物

写 `~/.openclaw/workspace-main/projects/nus-2027/NUS申请资料包.md`（目录自己建）。

### §1 专业清单（**核心**）

列出 NUS 他要考虑的 6–8 个专业，每个给：

| 专业 | 先修（照抄官网原文） | 他是否满足 | 备注 |
|---|---|---|---|

至少覆盖：Engineering（大类）、Computer Engineering、Business Administration、
Business AI and Analytics、Data Science and Economics、Computer Science、
Information Security、Science（若单列）。

判断「是否满足」用他的实际科目：**Math AA HL（预测 7）、Physics HL（6）、Chemistry SL、Chinese A LL SL、English B HL、BM SL**。

### §2 学费与资助（**必须带官方出处链接**）

1. 国际生（Foreigner）学费：工程/理科/商科各自一年多少 S$
2. **MOE Tuition Grant**：国际生能不能拿、绑几年、拿了之后学费多少
3. 有没有 NUS 的奖学金/助学金适合国际 IB 学生（列名字 + 一句话条件）
4. 生活费官方估计（住宿 + 生活）

**每个数字后面必须跟一个 URL**，不许写「约」「大概」而不给来源。

### §3 申请材料清单

逐项写：要什么、谁出、什么时候要、要不要英文公证。特别标出**只有 Gary 能办的**（比如 IB 授权）。

### §4 时间线（从今天到 2027 年 8 月）

按周排，标出：
- 12/16 开窗
- 学校 IB coordinator 授权（建议提前做）
- 推荐信/学校材料
- 2/17 截止
- 7 月出结果
- offer 接受（JAP）窗口

### §5 风险与坑

1. 英语要求：他 English B HL，够不够？（查 NUS 对 IB English 的具体要求）
2. MTL（母语）要求对他这种中国籍考生适用吗？
3. 有没有「必须提交 IB 预测成绩」这种硬要求
4. 有没有面试/测试（工程类）

## 2. 硬规则

1. **不许编数字**。查不到就写「查不到，需电话/邮件确认」，并给出该问的邮箱/电话
2. NUS 官网挡爬虫（Incapsula），`web_fetch` 可能失败。可用 `curl` 带正常 UA，或直接读 PDF：
   `https://www.nus.edu.sg/oam/docs/default-source/...`（PDF 一般能下）
3. 交付物 ≤ 200 行，中文，大白话，表格优先于长段落
4. token 控制在 40 万以内

## 3. 汇报

文件路径 + §1 的结论（哪几个他能冲、哪几个先修不满足）+ §2 学费的三个关键数字 + token
