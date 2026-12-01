/-
# S2-N116 · 非确定性图灵机的**语法层**（Savitch 抬升的前置）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 诚实登记（先读这一段）

本文件**只有语法层**，具体是：

1. 非确定性机 `NTM` 的结构、单步后继集 `NStep`、走 `t` 步的后继集 `NRun`、
   接受谓词 `NAccepts`（存在长度 ≤ `t` 的路径到接受态）。
2. 确定性机当非确定机用（`det_as_ntm`），并机检它和 `TM.run` / `TM.acceptsAt`
   逐字一致（不是「大致对」，是 `↔`）。
3. 把「格局图」接上 S2-N111 的图论核心：`cfgAdj` 是**参数化**的邻接函数
   （`enc : Cfg → ℕ`、`dec : ℕ → Option Cfg` 都是参数），证明
   `NAccepts ↔ 存在一条到接受格局的定长游走`。
4. 在「所有边终点 `< n`」的有限性前提下，把第三步收紧成 `DblBdd`（S2-N111 的
   有限搜索版），得到「存在某步接受 ⟺ `log₂ n + 1` 层有限二分成立」。

**没有**的东西（别拿它吹）：

- **没有 Savitch 的空间模拟**：本文件不含「递归枚举中点」的机器实现，
  也不含 `O(log² n)` 空间账；那部分仍然只有 S2-N111 的图论版
  （`doublingSpace` / `doublingSpace_log_sq`）。
- **没有哥德尔编码**：`enc` / `dec` 是参数，本文件**不构造**「格局 ↔ ℕ」的编码，
  也不证明它是双射。`hdec : ∀ c, dec (enc c) = some c` 是**前提**。
- **没有时间界**：`NAccepts` 里的 `t` 是路径长度上界；第三步的 `DblBdd` 版本
  **丢掉了时间上界**（`DblBdd` 只记录「可达」，不记录「几步可达」），
  所以它是「∃ t, 接受」的版本，不是「`t` 步内接受」的版本。这一点在 §4 写明。
- 因此**不能**据此声称 `NP ⊆ PSPACE`，也不能声称 Savitch 定理的机器版。

## 1. 结论清单

| 定理 | 内容 |
|---|---|
| `naccepts_zero` | `t = 0` 时接受 ⟺ 起始格局本身是接受态 |
| `det_as_ntm_step` | 确定性机当 NTM：单步后继恰为 `[step c]` |
| `det_as_ntm_nrun` | 走 `t` 步后继恰为单元素表 `[run t c]`（路径唯一） |
| `det_as_ntm_accepts` | `NAccepts ↔ TM.acceptsAt`（同一个 `t`，不是 `≤ t`） |
| `naccepts_iff_reachable` | 接受 ⟺ 存在长度 `≤ t` 的游走到某个接受格局 |
| `naccepts_iff_reachable_exists` | 「存在某步接受」⟺ 图上可达某个接受格局 |
| `naccepts_bounded_by_states` | 有限图版：⟺ `DblBdd n (log₂ n + 1)` 成立（**无时间界**） |
| `naccepts_bdd_forward` | 单向前推：`t` 步内接受 ⇒ `DblBdd` 成立（保留 `t` 只作为前提） |

## 2. 形状自检（§5 逐条 `example` 钉住）

- `t = 0`：只能到起点；`accept = start` 时立刻接受。
- 死路：`stepN` 给空表且当前不是接受态 ⇒ `NStep = []`，之后永远 `[]`。
- 确定性机：路径唯一，`NRun t c` 是单元素表。
- 有限版：`n = 0` 时 `hbound` 逼图无边，定理退化。

-/
import PvsNP.TuringMachine
import PvsNP.SavitchCore
import Mathlib.Tactic

namespace PvsNP

/-! ## §1 语法：非确定性机、单步后继、走 `t` 步、接受 -/

/-- 非确定性单带机。`stepN q a` 是 `(状态, 符号)` 的全部可能后继；
空表 = 死路。没有 `reject` 态：不接受就是不接受（存在性语义）。 -/
structure NTM (Q Γ : Type) where
  start : Q
  accept : Q
  blank : Γ
  inp : Bool → Γ
  stepN : Q → Γ → List (Q × Γ × Dir)

namespace NTM

variable {Q Γ : Type} [DecidableEq Q] (M : NTM Q Γ)

/-- 与 `TM.move` 同构的带头移动（超出手写区域补 `blank`）。 -/
def move (s : Q) (l : List Γ) (a : Γ) (r : List Γ) : Dir → Cfg Q Γ
  | .stay => ⟨s, l, a, r⟩
  | .left => match l with
    | [] => ⟨s, [], M.blank, a :: r⟩
    | b :: l' => ⟨s, l', b, a :: r⟩
  | .right => match r with
    | [] => ⟨s, a :: l, M.blank, []⟩
    | b :: r' => ⟨s, a :: l, b, r'⟩

/-- 单步后继集。接受态是**吸收**的（后继为自身），这样「≤ `t` 步」与
「恰好 `t` 步」在已接受之后一致；非接受态且 `stepN` 为空表时后继为空（死路）。 -/
def NStep (c : Cfg Q Γ) : List (Cfg Q Γ) :=
  if c.state = M.accept then [c]
  else (M.stepN c.state c.head).map
    (fun p => M.move p.1 c.left p.2.1 c.right p.2.2)

/-- 走 `t` 步后的格局集合：`NRun 0 c = [c]`，每步把所有后继摊平。 -/
def NRun : ℕ → Cfg Q Γ → List (Cfg Q Γ)
  | 0, c => [c]
  | t + 1, c => (NRun t c).flatMap M.NStep

/-- 初始格局（与 `TM.init` 同构）。 -/
def init (x : List Bool) : Cfg Q Γ :=
  match x with
  | [] => ⟨M.start, [], M.blank, []⟩
  | b :: bs => ⟨M.start, [], M.inp b, bs.map M.inp⟩

/-- `M` 在 `t` 步内接受 `x`：存在 `s ≤ t` 和一条 `s` 步路径到达接受态。 -/
def NAccepts (x : List Bool) (t : ℕ) : Prop :=
  ∃ s : ℕ, s ≤ t ∧ ∃ c : Cfg Q Γ, c ∈ M.NRun s (M.init x) ∧ c.state = M.accept

/-- 接受态的单步后继是自身。 -/
theorem nstep_accept {c : Cfg Q Γ} (h : c.state = M.accept) : M.NStep c = [c] := by
  simp [NStep, h]

/-- 非接受态的单步后继就是 `stepN` 逐条移动。 -/
theorem nstep_not_accept {c : Cfg Q Γ} (h : c.state ≠ M.accept) :
    M.NStep c = (M.stepN c.state c.head).map
      (fun p => M.move p.1 c.left p.2.1 c.right p.2.2) := by
  simp [NStep, h]

/-- `t = 0` 的边界：接受 ⟺ 起始格局本身是接受态。 -/
theorem naccepts_zero (x : List Bool) :
    M.NAccepts x 0 ↔ (M.init x).state = M.accept := by
  constructor
  · rintro ⟨s, hs, c, hc, hacc⟩
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0
    have hc0 : c = M.init x := by simpa [NRun] using hc
    subst hc0
    exact hacc
  · intro h
    exact ⟨0, le_rfl, M.init x, by simp [NRun], h⟩

/-- 死路：单步后继为空，则从此之后每一步都为空。 -/
theorem nrun_eq_nil_of_nstep_nil {c : Cfg Q Γ} (h : M.NStep c = []) :
    ∀ t : ℕ, M.NRun (t + 1) c = [] := by
  intro t
  induction t with
  | zero => simpa [NRun] using h
  | succ t ih =>
    rw [show M.NRun (t + 1 + 1) c = (M.NRun (t + 1) c).flatMap M.NStep from rfl, ih]
    rfl

/-- `NRun` 的加法分解：先走 `t` 步、再走 `s` 步。 -/
theorem nrun_add (t s : ℕ) (c : Cfg Q Γ) :
    M.NRun (t + s) c = (M.NRun t c).flatMap (fun d => M.NRun s d) := by
  induction s with
  | zero => simp [NRun]
  | succ s ih =>
    rw [show M.NRun (t + (s + 1)) c = (M.NRun (t + s) c).flatMap M.NStep from rfl, ih,
      List.flatMap_assoc]
    rfl

/-- **移位引理**：先走一步、再走 `t` 步 = 走 `t + 1` 步。 -/
theorem nrun_succ_eq (t : ℕ) (c : Cfg Q Γ) :
    M.NRun (t + 1) c = (M.NStep c).flatMap (fun d => M.NRun t d) := by
  have h := nrun_add M 1 t c
  rw [Nat.add_comm 1 t] at h
  rw [h]
  simp [NRun]

end NTM

/-! ## §2 确定性机当非确定机用（唯一路径） -/

/-- 把确定性机 `TM` 读成 `NTM`：`δ` 给出唯一后继；两个停机态给自环（`stay`），
与 `TM.step` 的「停机态固定点」一致。 -/
def det_as_ntm {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) : NTM Q Γ where
  start := M.start
  accept := M.accept
  blank := M.blank
  inp := M.inp
  stepN s a := if s = M.accept ∨ s = M.reject then [(s, a, Dir.stay)] else [M.δ s a]

namespace NTM

variable {Q Γ : Type} [DecidableEq Q]

/-- `det_as_ntm` 的初始格局与 `TM.init` 逐字相同。 -/
theorem det_as_ntm_init (M : TM Q Γ) (x : List Bool) :
    (det_as_ntm M).init x = M.init x := by
  cases x <;> rfl

/-- 确定性机当 NTM 时，单步后继恰有一个元素，且就是 `TM.step`。 -/
theorem det_as_ntm_step (M : TM Q Γ) (c : Cfg Q Γ) :
    (det_as_ntm M).NStep c = [M.step c] := by
  rcases c with ⟨s, l, a, r⟩
  by_cases ha : s = M.accept
  · have hstep : M.step ⟨s, l, a, r⟩ = ⟨s, l, a, r⟩ :=
      TM.step_of_halted M (Or.inl ha)
    rw [hstep]
    simp [NTM.NStep, det_as_ntm, ha]
  · by_cases hr : s = M.reject
    · have hstep : M.step ⟨s, l, a, r⟩ = ⟨s, l, a, r⟩ :=
        TM.step_of_halted M (Or.inr hr)
      rw [hstep]
      simp [NTM.NStep, det_as_ntm, NTM.move, hr]
    · have hhalt : ¬ M.halted ⟨s, l, a, r⟩ := by
        intro hh
        rcases hh with hh | hh
        · exact ha hh
        · exact hr hh
      have hstep : M.step ⟨s, l, a, r⟩ =
          M.move (M.δ s a).1 l (M.δ s a).2.1 r (M.δ s a).2.2 := by
        simp [TM.step, hhalt]
      rw [hstep]
      simp [NTM.NStep, det_as_ntm, NTM.move, TM.move, ha, hr]
      rfl

/-- `TM.run` 的逐步展开：`run (t+1) c = step (run t c)`。 -/
theorem tm_run_succ (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    M.run (t + 1) c = M.step (M.run t c) := by
  rw [TM.run_add M t 1 c]
  rfl

/-- 确定性机当 NTM：走 `t` 步的后继集是单元素表（**路径唯一**）。 -/
theorem det_as_ntm_nrun (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (det_as_ntm M).NRun t c = [M.run t c] := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [NTM.NRun, ih, List.flatMap_singleton, det_as_ntm_step]
    rw [tm_run_succ M t c]

/-- **确定性对齐**：`det_as_ntm` 的 `NAccepts` 与 `TM.acceptsAt` 在同一个 `t` 上等价。
（不是 `≤ t` 的弱版：因为 `TM.run` 在停机后恒定，早接受 ⇔ 第 `t` 步仍接受。） -/
theorem det_as_ntm_accepts (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    (det_as_ntm M).NAccepts x t ↔ M.acceptsAt x t := by
  constructor
  · rintro ⟨s, hs, c, hc, hacc⟩
    rw [det_as_ntm_init, det_as_ntm_nrun] at hc
    have hc' : c = M.run s (M.init x) := by simpa using hc
    subst hc'
    have hhalt : M.haltsWithin x s := Or.inl hacc
    have hstable : M.run t (M.init x) = M.run s (M.init x) := TM.run_stable M hhalt hs
    show (M.run t (M.init x)).state = M.accept
    rw [hstable]
    exact hacc
  · intro h
    exact ⟨t, le_rfl, M.run t (M.init x), by
      rw [det_as_ntm_init, det_as_ntm_nrun]; simp, h⟩

end NTM

/-! ## §3 格局图编码（接 S2-N111，`enc` / `dec` 是参数） -/

namespace NTM

variable {Q Γ : Type} [DecidableEq Q] (M : NTM Q Γ)

/-- 格局图的邻接函数：顶点 `v` 的后继是 `dec v` 的全部单步后继的编码。
`dec v = none` 视为孤立点。 -/
def cfgAdj (enc : Cfg Q Γ → ℕ) (dec : ℕ → Option (Cfg Q Γ)) (v : ℕ) : List ℕ :=
  match dec v with
  | none => []
  | some c => (M.NStep c).map enc

/-- 「顶点 `v` 是一个接受格局的编码」：解码出来是接受态。 -/
def AcceptVertex (dec : ℕ → Option (Cfg Q Γ)) (v : ℕ) : Prop :=
  ∃ c : Cfg Q Γ, dec v = some c ∧ c.state = M.accept

variable {enc : Cfg Q Γ → ℕ} {dec : ℕ → Option (Cfg Q Γ)}

omit [DecidableEq Q] in
/-- `hdec` 使 `enc` 单射（`dec` 在 `enc` 的像上取回原格局）。 -/
theorem enc_injective (hdec : ∀ c, dec (enc c) = some c) : Function.Injective enc := by
  intro c c' h
  have h1 : dec (enc c') = some c := by rw [← h]; exact hdec c
  have h2 : dec (enc c') = some c' := hdec c'
  rw [h2] at h1
  exact (Option.some.inj h1).symm

/-- 解码回原格局时，邻接表就是「单步后继的编码表」。 -/
theorem mem_cfgAdj {c : Cfg Q Γ} {v : ℕ} (hdec : ∀ c, dec (enc c) = some c) :
    v ∈ cfgAdj M enc dec (enc c) ↔ ∃ c' ∈ M.NStep c, enc c' = v := by
  simp [cfgAdj, hdec c, List.mem_map]

/-- 真后继的编码确实在邻接表里。 -/
theorem nstep_mem_adj (hdec : ∀ c, dec (enc c) = some c) {c c' : Cfg Q Γ}
    (h : c' ∈ M.NStep c) : enc c' ∈ cfgAdj M enc dec (enc c) :=
  (mem_cfgAdj M hdec).2 ⟨c', h, rfl⟩

/-- 游走末尾再接一条边。 -/
theorem walkLen_snoc {u w v : ℕ} {L : ℕ} (adj : ℕ → List ℕ)
    (h : WalkLen adj u w L) (he : v ∈ adj w) : WalkLen adj u v (L + 1) := by
  obtain ⟨rest, hlen, hwalk⟩ := h
  refine ⟨rest ++ [v], by simp [hlen], ?_⟩
  exact (walkTo_append adj u rest [v] v).2 ⟨w, hwalk, ⟨he, rfl⟩⟩

/-- **`NRun` ⇒ 游走**：`t` 步后继集里的格局，编码后从起点走 `t` 步可达。 -/
theorem nrun_walkLen (hdec : ∀ c, dec (enc c) = some c) :
    ∀ (t : ℕ) (c₀ c : Cfg Q Γ), c ∈ M.NRun t c₀ →
      WalkLen (cfgAdj M enc dec) (enc c₀) (enc c) t := by
  intro t
  induction t with
  | zero =>
    intro c₀ c hc
    have hc0 : c = c₀ := by simpa [NRun] using hc
    subst hc0
    exact ⟨[], rfl, rfl⟩
  | succ t ih =>
    intro c₀ c hc
    rw [show M.NRun (t + 1) c₀ = (M.NRun t c₀).flatMap M.NStep from rfl] at hc
    obtain ⟨d, hd, hcd⟩ := List.mem_flatMap.1 hc
    exact walkLen_snoc (cfgAdj M enc dec) (ih c₀ d hd) (nstep_mem_adj M hdec hcd)

/-- **游走 ⇒ `NRun`**：图上一条从 `enc c₀` 出发的游走，终点必是某个
`t` 步后继集里的格局的编码。 -/
theorem walkTo_image (hdec : ∀ c, dec (enc c) = some c) :
    ∀ (rest : List ℕ) (c₀ : Cfg Q Γ) (v : ℕ),
      WalkTo (cfgAdj M enc dec) (enc c₀) rest v →
        ∃ c : Cfg Q Γ, v = enc c ∧ c ∈ M.NRun rest.length c₀ := by
  intro rest
  induction rest with
  | nil =>
    intro c₀ v h
    have hv : v = enc c₀ := h
    subst hv
    exact ⟨c₀, rfl, by simp [NRun]⟩
  | cons b rest ih =>
    intro c₀ v h
    obtain ⟨hb, hrest⟩ := h
    obtain ⟨c₁, hc₁, hbc₁⟩ := (mem_cfgAdj M hdec).1 hb
    have hrest' : WalkTo (cfgAdj M enc dec) (enc c₁) rest v := by
      rw [hbc₁]; exact hrest
    obtain ⟨c, hv, hc⟩ := ih c₁ v hrest'
    refine ⟨c, hv, ?_⟩
    rw [List.length_cons, nrun_succ_eq M rest.length c₀]
    exact List.mem_flatMap.2 ⟨c₁, hc₁, hc⟩

/-- 由定长游走得到「走下界步数后落在后继集里」。 -/
theorem nrun_of_walkLen (hdec : ∀ c, dec (enc c) = some c) {L v : ℕ}
    (c₀ : Cfg Q Γ) (h : WalkLen (cfgAdj M enc dec) (enc c₀) v L) :
    ∃ c : Cfg Q Γ, v = enc c ∧ c ∈ M.NRun L c₀ := by
  obtain ⟨rest, hlen, hwalk⟩ := h
  obtain ⟨c, hv, hc⟩ := walkTo_image M hdec rest c₀ v hwalk
  exact ⟨c, hv, by simpa [hlen] using hc⟩

/-- **主定理（图编码版）**：`NAccepts` ⟺ 存在长度 `≤ t` 的游走到某个
接受格局的编码。`enc` / `dec` 是参数；`hdec` 是唯一前提。 -/
theorem naccepts_iff_reachable (hdec : ∀ c, dec (enc c) = some c)
    (x : List Bool) (t : ℕ) :
    M.NAccepts x t ↔
      ∃ L : ℕ, L ≤ t ∧ ∃ c : Cfg Q Γ, c.state = M.accept ∧
        WalkLen (cfgAdj M enc dec) (enc (M.init x)) (enc c) L := by
  constructor
  · rintro ⟨s, hs, c, hc, hacc⟩
    exact ⟨s, hs, c, hacc, nrun_walkLen M hdec s (M.init x) c hc⟩
  · rintro ⟨L, hL, c, hacc, hw⟩
    obtain ⟨c', hv, hc'⟩ := nrun_of_walkLen M hdec (M.init x) hw
    have hcc' : c = c' := enc_injective hdec hv
    rw [hcc'] at hacc
    exact ⟨L, hL, c', hc', hacc⟩

/-- **无时间上界的版本**：「存在某一步接受」⟺ 图上可达某个接受格局。 -/
theorem naccepts_iff_reachable_exists (hdec : ∀ c, dec (enc c) = some c)
    (x : List Bool) :
    (∃ t : ℕ, M.NAccepts x t) ↔
      ∃ v : ℕ, Reachable (cfgAdj M enc dec) (enc (M.init x)) v ∧
        AcceptVertex M dec v := by
  constructor
  · rintro ⟨t, hacc⟩
    obtain ⟨L, _, c, hacc', hw⟩ := (naccepts_iff_reachable M hdec x t).1 hacc
    exact ⟨enc c, ⟨L, hw⟩, c, hdec c, hacc'⟩
  · rintro ⟨v, ⟨L, hw⟩, c, hvc, hacc⟩
    obtain ⟨c', hv, hc'⟩ := nrun_of_walkLen M hdec (M.init x) hw
    have hc_eq : c' = c := by
      have h1 : dec v = some c' := by rw [hv]; exact hdec c'
      rw [hvc] at h1
      exact (Option.some.inj h1).symm
    rw [hc_eq] at hc'
    exact ⟨L, L, le_rfl, c, hc', hacc⟩

/-! ## §4 有限性前提（接 S2-N111 的 `DblBdd`） -/

/-- 有限版 `DblBdd` 的终点仍在 `{0, …, n-1}` 里（起点在界内时）。 -/
theorem dblBdd_endpoint_lt (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) :
    ∀ (k : ℕ) {u v : ℕ}, u < n → DblBdd adj n k u v → v < n := by
  intro k
  induction k with
  | zero =>
    intro u v hu h
    rcases h with h | h
    · rw [← h]; exact hu
    · exact hbound u v h
  | succ k ih =>
    intro u v hu h
    obtain ⟨w, hw, h1, h2⟩ := h
    exact ih (u := w) hw h2

/-- **主定理（有限图版）**：「存在某步接受」⟺ `log₂ n + 1` 层有限二分成立，
且终点是接受格局。

⚠️ **这里是降级版**：`DblBdd` 只记录「可达」，不记录「几步可达」，所以
**时间上界 `t` 被丢掉了**。要拿到「`t` 步内」的版本需要 `DblBdd` 的带时间变体
（本文件未做，见 §5 的单向前推 `naccepts_bdd_forward`）。 -/
theorem naccepts_bounded_by_states (hdec : ∀ c, dec (enc c) = some c)
    {n : ℕ} (hbound : ∀ a b, b ∈ cfgAdj M enc dec a → b < n)
    (x : List Bool) (hu : enc (M.init x) < n) :
    (∃ t : ℕ, M.NAccepts x t) ↔
      ∃ v : ℕ, v < n ∧
        DblBdd (cfgAdj M enc dec) n (Nat.log2 n + 1) (enc (M.init x)) v ∧
        AcceptVertex M dec v := by
  rw [naccepts_iff_reachable_exists M hdec x]
  constructor
  · rintro ⟨v, hreach, hacc⟩
    have hdbl : DblBdd (cfgAdj M enc dec) n (Nat.log2 n + 1) (enc (M.init x)) v :=
      (reachable_iff_doubling_bdd (cfgAdj M enc dec) hbound hu).1 hreach
    exact ⟨v, dblBdd_endpoint_lt (cfgAdj M enc dec) hbound (Nat.log2 n + 1) hu hdbl, hdbl, hacc⟩
  · rintro ⟨v, _, hdbl, hacc⟩
    exact ⟨v, (reachable_iff_doubling_bdd (cfgAdj M enc dec) hbound hu).2 hdbl, hacc⟩

/-- **单向前推（保留 `t`）**：`t` 步内接受 ⇒ `log₂ n + 1` 层有限二分成立。
反向不成立（时间上界会丢），所以只写成 `→`，不伪造 `↔`。 -/
theorem naccepts_bdd_forward (hdec : ∀ c, dec (enc c) = some c)
    {n : ℕ} (hbound : ∀ a b, b ∈ cfgAdj M enc dec a → b < n)
    (x : List Bool) (hu : enc (M.init x) < n) {t : ℕ} (hacc : M.NAccepts x t) :
    ∃ v : ℕ, v < n ∧
      DblBdd (cfgAdj M enc dec) n (Nat.log2 n + 1) (enc (M.init x)) v ∧
      AcceptVertex M dec v := by
  obtain ⟨L, _, c, hacc', hw⟩ := (naccepts_iff_reachable M hdec x t).1 hacc
  have hreach : Reachable (cfgAdj M enc dec) (enc (M.init x)) (enc c) := ⟨L, hw⟩
  have hdbl : DblBdd (cfgAdj M enc dec) n (Nat.log2 n + 1) (enc (M.init x)) (enc c) :=
    (reachable_iff_doubling_bdd (cfgAdj M enc dec) hbound hu).1 hreach
  exact ⟨enc c, dblBdd_endpoint_lt (cfgAdj M enc dec) hbound (Nat.log2 n + 1) hu hdbl,
    hdbl, c, hdec c, hacc'⟩

end NTM

/-! ## §5 边界自检（逐条 `example` 钉住） -/

namespace NTM

variable {Q Γ : Type} [DecidableEq Q]

-- 1) `t = 0`：只能到起点。
example (M : NTM Q Γ) (x : List Bool) :
    M.NAccepts x 0 ↔ (M.init x).state = M.accept := naccepts_zero M x

-- 2) 死路：`stepN` 空表且非接受态 ⇒ 一步之后集合为空，永远接受不了。
def deadNTM : NTM Bool Bool where
  start := false
  accept := true
  blank := false
  inp := id
  stepN := fun _ _ => []

example : deadNTM.NStep (deadNTM.init []) = [] := by
  simp [NTM.NStep, deadNTM, NTM.init]

example : deadNTM.NRun 1 (deadNTM.init []) = [] := by
  simp [NTM.NRun, NTM.NStep, deadNTM, NTM.init]

example : ¬ deadNTM.NAccepts [] 5 := by
  rintro ⟨s, hs, c, hc, hacc⟩
  match s with
  | 0 =>
    have hc0 : c = deadNTM.init [] := by simpa [NTM.NRun] using hc
    subst hc0
    simp [deadNTM, NTM.init] at hacc
  | k + 1 =>
    have hnil : deadNTM.NRun (k + 1) (deadNTM.init []) = [] := by
      simpa using nrun_eq_nil_of_nstep_nil deadNTM
        (c := deadNTM.init []) (by simp [NTM.NStep, deadNTM, NTM.init]) k
    rw [hnil] at hc
    simp at hc

-- 3) `accept = start`：`t = 0` 就接受。
def accStartNTM : NTM Bool Bool where
  start := true
  accept := true
  blank := false
  inp := id
  stepN := fun _ _ => []

example : accStartNTM.NAccepts [] 0 := by
  refine ⟨0, le_rfl, accStartNTM.init [], ?_, rfl⟩
  simp [NTM.NRun]

-- 4) 确定性机当 NTM：路径唯一，且 `NAccepts ↔ TM.acceptsAt`（同一个 `t`）。
example (M : TM Q Γ) (c : Cfg Q Γ) :
    (det_as_ntm M).NRun 7 c = [M.run 7 c] := det_as_ntm_nrun M 7 c

example (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    (det_as_ntm M).NAccepts x t ↔ M.acceptsAt x t := det_as_ntm_accepts M x t

end NTM

/-! ## §6 公理自证 -/

#print axioms NTM.naccepts_zero
#print axioms NTM.det_as_ntm_step
#print axioms NTM.det_as_ntm_nrun
#print axioms NTM.det_as_ntm_accepts
#print axioms NTM.naccepts_iff_reachable
#print axioms NTM.naccepts_iff_reachable_exists
#print axioms NTM.naccepts_bounded_by_states
#print axioms NTM.naccepts_bdd_forward

end PvsNP
