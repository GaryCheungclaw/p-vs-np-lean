#!/usr/bin/env python3
# 给台账追加：新增 .lean 清单（按首次提交日）+ 证否清单
import subprocess, os, re

REPO = "/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean"
LEDGER = "/tmp/pnp3/STEP2_LEDGER_FULL.md"
os.chdir(REPO)
sh = lambda *a: subprocess.run(a, capture_output=True, text=True).stdout

files = [x for x in sh("git","log","--since=2026-11-30","--diff-filter=A","--name-only",
                       "--pretty=format:","--","PvsNP").splitlines() if x.endswith(".lean")]
files = sorted(set(files))
by_day = {}
for f in files:
    out = sh("git","log","--diff-filter=A","--date=short","--pretty=format:%ad","--",f).strip().splitlines()
    d = out[-1] if out else "?"
    by_day.setdefault(d, []).append(f)

L = []
A = L.append
A("")
A("=" * 70)
A("第四部分 · 新增 .lean 文件清单（%d 个，按首次提交日）" % len(files))
A("=" * 70)
for d in sorted(by_day):
    A("")
    A(f"【{d}】 {len(by_day[d])} 个")
    for f in sorted(by_day[d]):
        A(f"  · {f}")
A("")
A("=" * 70)
A("第五部分 · 证否清单（这一步最值钱的部分）")
A("=" * 70)
A("""
| 命题 | 定理名 | 反例 / 原因 |
|---|---|---|
| 任意 payload 都能逐步模拟 | payloadStepGap_false | 状态合并让不同配置撞车 |
| 每台机都有 LapTMData | not_forall_lapTMData | flipDec：接受/拒绝翻转，字段只谈自身停机 ⇒ 全称假 |
| StepData 全称 | not_forall_stepData | 超时算拒绝 ⇒ 永不停机的机器破坏全称 |
| 短描述可枚举 | enumeration_obstruction | κ ≥ n 时 2^κ ≥ 2^n > 2^n/(n+2)^s |
| NEXP ⊆ C ⇒ C-SAT 快算法 | 被证否 | 取 C = P/poly 会给一般 CircuitSAT 的 sub-2^n 算法（开问题） |
| 旧 Williams 引擎 | williams_acc0_hFits_unsat | hFits 在 n=1 不可满足 ⇒ 那条定理空真 |
| Cell 2 2 能等长桥到 CAlpha | no_bridge_cell22 | 6 > 4 个符号 |
| 核 ≤ k−1（花瓣引理弱形式） | 已证否 | 五点集全部二元子集、k=3 即反例；正确形式核 ≤ k(k−1) |

## 地基修过的三处

1. `PPoly` 口径错：`NaturalProofs.PPoly` 用公式树 ⇒ 实际是 NC¹。已补 `PPolyDag` + `PPoly ⊆ PPolyDag`，反向明确标注不可得。
2. `DagSemantics.lean` 引用不存在的定义（`DagBridge.stepBlock` / `chainFrom`）且缺两条 import：该文件从未编译过却被 5 个文件 import。已补，两边绿。教训：子线自报 EXIT=0 不可信。
3. 四个空真接口（PayloadStepGap / LapTMData / StepData / 旧 Williams 引擎）全部登记为错误样本。

## 口径对照

| 我们的定义 | 教科书 | 差距 |
|---|---|---|
| 弱空间类（输入算空间、超时算拒绝、单带） | PSPACE | 单带模拟多带多项式平方；超时算拒绝放大类 |
| OracleNP（切片类） | NP^A（对偶验证器） | 更窄，分离结论不能直接搬 |
| PPoly（公式树） | P/poly | 是 NC¹；真 P/poly 用 PPolyDag |
| MonotoneSep（假设） | monotone P ≠ NP | 定理真（Razborov 1985），我们的 k 阶测度未完成 |
""")

with open(LEDGER, "a", encoding="utf-8") as fh:
    fh.write("\n".join(L))
print("appended", os.path.getsize(LEDGER), "bytes")
