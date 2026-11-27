# G5d 进度（HeadTM3，12 段头部，2026-11-27）

分支 `g5d_261127`，起点 `6d2bc9f`。新文件 `PvsNP/HeadTM3.lean`（~1441 行）。

## 做法

`HeadTM3.lean` = `HeadTM2.lean` 的**机械复制**（`HeadTM2`→`HeadTM3`、`headTM2`→`headTM3`），
然后只动三处：

1. `accept := reject := 18`（老的停机态 `11` 变成「扫 `d`」状态）；
2. δ 增加 `11..17` 七支：`q` 上 `o ↦ hj` 右移、撞非 `o` 写回本符号右移转 `q+1`，`17 → 18` 停；
3. 原 5 段主定理改名 `headTM3_read5` / `headTM3_decodes5`（12 段版重新定义 `headTM3_spec`）。

**状态 0..10 的 δ 一个字节没改**，所以 `HeadTM2` 的 900 行运行级引理（`walk_*`、`eat_run`、
`loop_iter`、`final_*`、`headTM3_read3`、`headTM3_read5`）逐字搬迁、全部照旧编译。
唯一跟着改的是 `step_run` 的停机假设：`st ≠ 11` → `st ≠ 18`。

## 交付

* `scanD/scanSt/scanAc/scanRj/scanBl/scanF/scanT`：七段各一次 `scanGen`（状态 11..17，
  标记 `hj = 6`——`ΓH = Fin 10` 里唯一没用过的值），每段 `j+2` 步。
* `headSteps12` + `headTM3_spec`：12 段输入 → 停机左带（右→左）
  `hz hj^(t+1) hz hj^(f+1) … hz hj^(d+1) hz hk2^(m+1) hz hk1^(k+1) hm^(n+1) hz hw^(n+1) hs y^(S+1)`，
  读头在 `R` 首格。证明 = `headTM3_read5` + 7 次 `(rep_succ_append → cfH_cons → scanX → rep_cons_append)`。
* `rev_left3`：左→右带子（12 段全平铺）。
* `decJ` / `decJ_rep`（`decK` 同款，标记 `hj`）、`decHead3`（`decHead2` ∘ 7 次 `decJ`）、
  `decHead3_spec`、`headTM3_decodes`：读回 `[S, n+1, k, m, d, start, accept, reject, blank, inpF, inpT]`。
* `map_inpB_unary` + `headTM3_input_headPrefix`：
  `map inpB (Tape.headPrefix s z S) = rep S ho ++ [hz] ++ rep z.length ho ++ [hz] ++ map inpB z ++ …`
  （12 段全在 `headPrefix` 里，表段之前那段）。

## 踩的坑（本轮新增，值得记）

1. **大嵌套项一定要用脚本生成**。手写 12 层 `rep ++ hz :: (…)` 括号必错（我错了 5 处，
   报错是「unexpected token ':='」在中段）。改成 Python 构造器算 `(` 的个数，一次过。
2. **`cfH q L <长列表>` 必须给列表加括号**：`cfH 0 [] List.replicate …` 会被读成
   `(cfH 0 [] List.replicate) …`（应用比 `++` 紧）。
3. `plus()` 这种拼和的辅助函数，**单项也要加括号**：否则 `f+1+1 + t+1+1` 变左结合
   `((f+1+1)+t)+1+1`，`run_add` 的 `?a + ?b` 就匹配不到（报 "Did not find an occurrence"）。
4. **`CodeBits.unary n = rep n true ++ [false]`** ⇒ 映射到带上是 `rep n ho ++ [hz]`，
   **没有 `+1`**。`headTM3_spec` 里的块长参数是「位层数值 + 1」，两者差 1，别混。
   也正因为如此，位层字段为 `0` 的段（`unary 0 = [false]` = 零个 `o`）现在的机器读不了
   ——`scanGen` 要求读头一开始就压在 `o` 上。这是**已知限制**（真实 TM 的 `start/accept`
   可能取 0），若要吃 0 长度段，得给每段再加一个「一上来就是 `z`」的转移/引理。
5. `decHead3` 的 `.bind (fun …` 每层一个 `(`，加元组那个 `(`，共 9 个 `)`——别多数也别少数。

## 状态

零 `sorry` / 零 `admit`；`#print axioms` 全部落在 `[propext, Quot.sound, Classical.choice]`
（`headTM3_spec` 只要 `[propext, Quot.sound]`）。
