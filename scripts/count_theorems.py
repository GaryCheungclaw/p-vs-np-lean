#!/usr/bin/env python3
"""count_theorems.py —— 可重跑的定理计数（唯一权威口径）

用途：数清 `verify_all.sh` 清单里的模块一共机检了多少条 theorem / lemma / def。

口径（与 paper/THEOREM_INDEX_1206.md 一致，2026-12-07 重写）：
  * 只统计清单内模块（解析 `FILES=(...)`，跳过注释行）
  * 先剥掉块注释 `/- ... -/`（含 docstring），再剥行注释 `--`
  * 声明必须出现在行首（允许前置 `@[...]`、`private/protected/noncomputable`）
  * `theorem` + `lemma` 合称「定理类」；`def` / `abbrev` 单列

孤儿定理：定义名在整个 `PvsNP/` 里只出现 1 次（即只在定义处）。

用法：
    python3 scripts/count_theorems.py            # 打印摘要
    python3 scripts/count_theorems.py --json     # 机读
"""
import re, os, sys, json, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)

DECL = re.compile(
    r'^[ \t]*(?:@\[[^\]]*\][ \t]*)*'
    r'(?:private[ \t]+|protected[ \t]+|noncomputable[ \t]+|partial[ \t]+|unsafe[ \t]+)*'
    r'(theorem|lemma|def|abbrev)[ \t]+([A-Za-z0-9_\u4e00-\u9fff\'!?]+)'
)
BLOCK = re.compile(r'/-.*?-/', re.S)
TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*")


def strip_comments(src: str) -> str:
    src = BLOCK.sub(' ', src)                 # 块注释 / docstring
    out = []
    for line in src.splitlines():
        i = line.find('--')
        out.append(line[:i] if i >= 0 else line)
    return '\n'.join(out)


def modules():
    txt = open('verify_all.sh', encoding='utf-8').read()
    block = re.search(r'^FILES=\((.*?)^\)', txt, re.S | re.M).group(1)
    return [l.strip() for l in block.splitlines()
            if l.strip() and not l.strip().startswith('#')
            and re.fullmatch(r'[A-Za-z0-9_]+', l.strip())]


def main():
    mods = modules()
    per, names = {}, []
    th = le = df = 0
    for m in mods:
        p = f'PvsNP/{m}.lean'
        if not os.path.exists(p):
            continue
        t = l = d = 0
        for line in strip_comments(open(p, encoding='utf-8', errors='ignore').read()).splitlines():
            mm = DECL.match(line)
            if not mm:
                continue
            k, nm = mm.group(1), mm.group(2)
            if k in ('theorem', 'lemma'):
                names.append((m, nm))
                t += k == 'theorem'
                l += k == 'lemma'
            else:
                d += 1
        per[m] = [t, l, d]
        th += t; le += l; df += d

    freq = collections.Counter()
    for root, _, files in os.walk('PvsNP'):
        for f in files:
            if f.endswith('.lean'):
                freq.update(TOKEN.findall(open(os.path.join(root, f), encoding='utf-8', errors='ignore').read()))
    orphans = [(m, n) for m, n in names if freq[n] <= 1]

    top = sorted(per.items(), key=lambda kv: -(kv[1][0] + kv[1][1]))[:10]
    out = {
        'modules': len(mods),
        'theorem': th, 'lemma': le, 'defs': df,
        'theorems_total': th + le,
        'orphans': len(orphans),
        'orphan_pct': round(len(orphans) / max(1, th + le) * 100, 1),
        'top_modules': [[m, t, l, d] for m, (t, l, d) in top],
    }
    if '--json' in sys.argv:
        print(json.dumps(out, ensure_ascii=False, indent=2))
    else:
        print(f"清单模块 {out['modules']} 个｜theorem {th} + lemma {le} = **{out['theorems_total']}** 条定理｜def/abbrev {df}")
        print(f"孤儿定理 {out['orphans']} 条（{out['orphan_pct']}%）")
        print("定理最多的 10 个模块：")
        for m, t, l, d in out['top_modules']:
            print(f"  {m}: theorem {t} / lemma {l} / def {d}")


if __name__ == '__main__':
    main()
