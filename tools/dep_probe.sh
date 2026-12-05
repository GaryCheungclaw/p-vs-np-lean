#!/bin/bash
# tools/dep_probe.sh — 远程跑 PvsNP/DepProbe.lean：常量级依赖闭包 + 禁写清单扫描
set -u
lake build PvsNP.DepProbe || { echo "BUILD FAILED"; exit 1; }
lake env lean PvsNP/DepProbe.lean 2>&1 | sed 's/^info: PvsNP\/DepProbe.lean:[0-9]*:[0-9]*: //' | tail -40
