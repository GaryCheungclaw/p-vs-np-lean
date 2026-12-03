# CARD L3e · 帧布局的具体构造：`φ : Cfg → StackCfg`

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：先 `git log --oneline -3`（应在 `fb8d60c` 附近）
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件
- 新文件：`PvsNP/FrameLayout.lean`

## 1. 前情（已机检）

`PvsNP/SpaceBoundedTM.lean`（405 行，HEAD `fb8d60c`）已交：
- `SpaceBounded M time space`（两个函数：`steps_le` + `cells_le`）
- `StackCfg.space` / `.height`、`space_le_of_frames`
- `FrameMachine`（w 每步新写格数、h 栈高上限）
- `frames_cells_le`（`≤ 初值 + w·t`）、`frames_stack_mono`、`frames_width`、`frames_space_le`（常数空间 `≤ h·w+1`）
- 桥：`runInSpace_spec`、`runInSpace_spec_space`、`spaceBounded_const_of_frame`
- 见证机：`idleFrameMachine`、`rewriteFrameMachine`

## 2. 任务（本段只做具体布局，250–450 行）

### 2.1 输入图编码（先做，能单独机检）
```lean
def encGraph (adj : ℕ → List ℕ) (u v n : ℕ) : List Bool   -- 你自己定格式，但要自描述、可解码
theorem encGraph_inj : …
theorem encGraph_length_le : (encGraph …).length ≤ C * (n * (log₂ n + 1) + 1)
```
常数 `C` 明确写出来。

### 2.2 帧布局
定义 `φ : Cfg → StackCfg`（`Cfg` 用 `NondetTM.lean` 的真结构，字段名先 grep 确认）：
- 一帧 = 「递归深度号 + 当前 `(k,u,v)` + 已判定的中间结果」，宽度 ≤ w（w 写死常数）
- 栈 = 深度 0 到当前深度
交付：
- `frame_width_ok`：每帧宽 ≤ w
- `frame_height_le`：栈高 ≤ 深度 + 1
- `layout_space_le`：`(φ c).space ≤ h·w + 1`（直接把 `space_le_of_frames` 用上）

### 2.3 不做
- 🔴 不做交换律 `φ(M.step c) = F.step(φ c)`（下一段）
- 🔴 不碰 `SavitchLiftMachineOpen`
- 🔴 不用 axiom / opaque 补洞

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning；零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 10 分钟 commit；只 add 自己的新文件

## 5. 报告（≤ 25 行）
commit、行数、`encGraph` 长度界、w/h 的实际数字、定理名、EXIT、公理表、交换律还差什么。
