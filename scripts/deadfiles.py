#!/usr/bin/env python3
"""deadfiles.py —— 死文件清点（只读；输出 markdown 到 stdout）

分类：
  清单内   —— 在 verify_all.sh 的 FILES 里
  被依赖   —— 不在清单，但被某个 .lean `import PvsNP.<name>`
  孤儿     —— 既不在清单，也没人 import
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)

txt = open('verify_all.sh', encoding='utf-8').read()
block = re.search(r'^FILES=\((.*?)^\)', txt, re.S | re.M).group(1)
listed = {l.strip() for l in block.splitlines()
          if l.strip() and not l.strip().startswith('#')
          and re.fullmatch(r'[A-Za-z0-9_]+', l.strip())}

files = [f[:-5] for f in os.listdir('PvsNP') if f.endswith('.lean')]
files = sorted(files)

importers = {}
for f in files:
    src = open(f'PvsNP/{f}.lean', encoding='utf-8', errors='ignore').read()
    for m in re.findall(r'^import\s+PvsNP\.([A-Za-z0-9_.]+)', src, re.M):
        importers.setdefault(m.split('.')[0], set()).add(f)

dep = {f: sorted(importers[f]) for f in files if f in importers and f not in listed}
orph = [f for f in files if f not in listed and f not in importers]

def size(f):
    return os.path.getsize(f'PvsNP/{f}.lean')

def head(f):
    for line in open(f'PvsNP/{f}.lean', encoding='utf-8', errors='ignore'):
        s = line.strip()
        if s.startswith('/-') or s.startswith('--') or not s:
            continue
        if s.startswith('import'):
            continue
        return s[:60]
    return ''

def lastcommit(f):
    try:
        out = subprocess.run(['git', 'log', '-1', '--format=%ad', '--date=short', '--', f'PvsNP/{f}.lean'],
                             capture_output=True, text=True, timeout=20).stdout.strip()
        return out or '未提交'
    except Exception:
        return '?'

orph_sorted = sorted(orph, key=size, reverse=True)
total_bytes = sum(size(f) for f in orph)

print(f"总 .lean 文件 {len(files)}")
print(f"清单内 {len(listed & set(files))}")
print(f"被依赖（不在清单） {len(dep)}")
print(f"孤儿 {len(orph)}，共 {total_bytes/1e6:.1f} MB")
print()
print("| 文件 | 字节 | 头部 | 最后改动 |")
print("|---|---|---|---|")
for f in orph_sorted[:40]:
    print(f"| `{f}` | {size(f)} | {head(f).replace('|','\\|')} | {lastcommit(f)} |")
print()
print("被依赖但不在清单（前 20，按被依赖数）：")
for f, v in sorted(dep.items(), key=lambda kv: -len(kv[1]))[:20]:
    print(f"  {f}: 被 {len(v)} 个 import（{', '.join(v[:3])}）")
