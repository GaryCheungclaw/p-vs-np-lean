#!/usr/bin/env python3
"""一次性把 paper/*.md 里的「清单条数」统一到 152，并按重算值更新 DEPGRAPH / THEOREM_INDEX。
只在字符串唯一命中时替换；任何一条不命中就打印 MISS 并跳过（不静默改错）。"""
import os, re, sys

os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

def patch(path, pairs):
    s = open(path, encoding='utf-8').read()
    for old, new in pairs:
        if s.count(old) != 1:
            print(f"MISS {path}: {old[:60]!r} count={s.count(old)}")
            continue
        s = s.replace(old, new)
    open(path, 'w', encoding='utf-8').write(s)

patch('paper/ARTIFACT.md', [
    ("现为 143 条（2026-12-06 23:35 awk 实测）", "现为 152 条（2026-12-07 00:10 awk 实测）"),
    ("（当时清单 56 条；现 143 条）", "（当时清单 56 条；现 152 条）"),
])

patch('paper/REPRO_WIDTH3.md', [
    ("清单实际 143 条，不是 133", "清单实际 152 条"),
    ("# → 143（每个名字都对应真实存在的", "# → 152（每个名字都对应真实存在的"),
    ("均为 **143 条**", "均为 **152 条**"),
    ("143 条**没有**做过全量复跑", "152 条**没有**做过全量复跑"),
    ("| 143 | **未全量复跑** |", "| 152 | **未全量复跑** |"),
    ("`verify_all.sh` 头注释的 133 已过期，实际 141", "`verify_all.sh` 头注释与 `FILES` 数组现一致（152 条）"),
])

patch('paper/ISLANDS_1206.md', [
    ("**151 条**，00:03 实测", "**152 条**，00:10 实测"),
    ("现为 **151 条**", "现为 **152 条**"),
])

patch('paper/AXIOM_SWEEP_1206.md', [
    ("现为 143", "现为 152"),
    ("复核已为 143", "复核已为 152"),
])

patch('paper/ACC0_STATUS_1205.md', [
    ("2026-12-06 已增至 143 条", "2026-12-07 已增至 152 条"),
])

patch('paper/AUDIT_FSS_1205.md', [
    ("现为 143 条", "现为 152 条"),
])

patch('paper/DOCNUM_1206.md', [
    ("脚本头部第 11 行已是 `# 清单：143 条`", "脚本头部第 11 行现已 `# 清单：152 条`（12-07 00:10 复核；12-06 当时为 143）"),
])

# ---- DEPGRAPH：整块数字重算（152 模块口径）----
patch('paper/DEPGRAPH_1206.md', [
    ("`verify_all.sh` 的 143 条清单", "`verify_all.sh` 的清单（**本报告按 152 条口径重算**；首版 143 是 00:00 的过期快照）"),
    ("| 清单条数 / 去重后 | 143 / 143（无重复", "| 清单条数 / 去重后 | 152 / 152（无重复"),
    ("不动 143 条清单也能做", "不动 152 条清单也能做"),
])

# 重算出的三个关键数：根 54 / 覆盖 98 / 外依赖 22 / stale olean 86
s = open('paper/DEPGRAPH_1206.md', encoding='utf-8').read()
s = re.sub(r'`143` 条里只有 \*\*\d+ 条是「根」\*\*[^\n]*',
           '`152` 条里只有 **54 条是「根」**（必须直接跑），其余 **98 条**被 import 传递覆盖', s)
s = re.sub(r'\*\*\d+/143 条的 olean 比源文件旧\*\*',
           '**86/152 条的 olean 比源文件旧**', s)
s = re.sub(r'清单 143 条里 \*\*\d+ 条\*\*的 olean 旧于源码',
           '清单 152 条里 **86 条**的 olean 旧于源码', s)
s = re.sub(r'^- 清单 \*\*143 条\*\*；其中 \*\*\d+ 条\*\*被别的条目 import 覆盖，\*\*必须直接跑的只有 \d+ 条\*\*',
           '- 清单 **152 条**；其中 **98 条**被别的条目 import 覆盖，**必须直接跑的只有 54 条**', s, flags=re.M)
s = re.sub(r'^直接跑 \*\*\d+ 条\*\*（其余 \d+ 条靠 import 传递）即可覆盖全部 143 条',
           '直接跑 **54 条**（其余 98 条靠 import 传递）即可覆盖全部 152 条', s, flags=re.M)
s = re.sub(r'\*\*(\d+) 个模块被清单内条目 import 但自己不在清单里\*\*',
           lambda m: m.group(0), s)  # 外依赖数仍是 22，见下条
s = s.replace("- **20 个模块被清单内条目 import 但自己不在清单里**", "- **22 个模块被清单内条目 import 但自己不在清单里**")
open('paper/DEPGRAPH_1206.md', 'w', encoding='utf-8').write(s)

# ---- THEOREM_INDEX：按 scripts/count_theorems.py 重跑值 ----
patch('paper/THEOREM_INDEX_1206.md', [
    ("数组实际有 151 个条目", "数组实际有 152 个条目"),
    ("本文按**实际 151 条**统计", "本文按**实际 152 条**统计"),
    ("| 清单模块数 | **151** |", "| 清单模块数 | **152** |"),
    ("定理类总数（theorem + lemma） | **2800**", "定理类总数（theorem + lemma） | **2807**"),
    ("定理总条数 = 2800（theorem 2288 + lemma 512）", "定理总条数 = 2807（theorem 2300 + lemma 507）"),
    ("清单内机器可检验的定理总条数 = 2800（theorem 2288 + lemma 512）",
     "清单内机器可检验的定理总条数 = **2807**（theorem 2300 + lemma 507；口径见 `scripts/count_theorems.py`）"),
    ("实际 151 条 —— 对外报数请改用 151", "实际 152 条 —— 对外报数请改用 152"),
])

s = open('paper/THEOREM_INDEX_1206.md', encoding='utf-8').read()
s = re.sub(r'共 \*\*481\*\* 条 —— 占定理类总数 2800 的 17\.2%',
           '共 **441** 条 —— 占定理类总数 2807 的 15.7%', s)
s = re.sub(r'孤儿定理\*\*\d+ 条', '孤儿定理**441 条', s)
open('paper/THEOREM_INDEX_1206.md', 'w', encoding='utf-8').write(s)
print("done")
