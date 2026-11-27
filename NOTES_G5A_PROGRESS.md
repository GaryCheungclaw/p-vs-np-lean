# G5a 进度（2026-11-27 12:1x）

## 做到哪
- ✅ **第 1 块完成并绿**：`PvsNP/ParseSeg.lean`
  - `segTM`（2 状态：`scan`/`done`，字母表复用 `Lookup.ΓL` = Fin 7）
  - `scan_run_list` / `scan_z_run`：走带主引理（走完整段一元，左带长 `x`，停在 `z`）
  - `segTM_spec`：`run (n+2)` 后带子 = `x^(n+1) z`，停机、读头在 `z`
  - `decX` + `segTM_decX` + `segTM_decU`（工作格减哨兵 = `Lookup.decU (encU n ++ rest)`）
  - Bool 层收口：`segTM_init` / `segTM_spec_on_input` / `segTM_decodes`（计数 = `parseUnary`）
  - 公理检查：只有 `propext` / `Classical.choice` / `Quot.sound`，零 sorry
- ⏸ **第 2 块未开工**：`ParseQueryTM.lean`（两个 segTM 串联）。

## 下一步（第 2 块现成路线）
1. 三状态机 `PQ = scan1 | scan2 | done`：
   `δ scan1 o = (scan1,x,right)`；`δ scan1 g(≠o) = (scan2,g,right)`；
   `δ scan2 o = (scan2,x,right)`；`δ scan2 g(≠o) = (done,g,stay)`。
2. 把 `scan_run_list` 泛化到两状态（`hq : q = .scan1 ∨ q = .scan2`）即可直接复用。
3. 规格：`run (i+S+4) ⟨.scan1, [], o, replicate i o ++ z :: replicate S o ++ z :: rest⟩
   = ⟨.done, replicate (S+1) x ++ z :: replicate (i+1) x, z, rest⟩`，
   再接 `decX` 两次（各减哨兵）对上 `parseQuery (unaryBits (i+1) ++ unaryBits (S+1) ++ w)`。

## 卡点
- 无原则性卡点。工具调用已用满（约束 15 轮），按规矩停手。
