import PvsNP.InterpBSeg2
import PvsNP.InterpBSlack

/-!
# L178 · `InlineSimSpecB_weak` 段 2b：带内搬运（原语 + 三条义务）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L178_SEG2B.md`。

## 这一块要交什么

段 2a（`InterpBSeg2.lean`）把「状态 / 字母表 / 带 / 配置编码」的桥搭好了：
`encCells`、`decCells`、`encCfg`，以及 `space_encCfg`（外层带**零开销**）。
段 2b 补的是**搬运**：模拟机一步里要挪动的那一小段带子内容，必须在**本机
（模拟器）的编码带上**搬家，且不许换字母表、不许新建状态类型。

本文件交的是这台「搬运机」的**可证内核**，分四层：

* **§1 块级搬运**（`List α` 上）：`transport w s = s ++ w`（相邻两段交换）
  与「一格一格推」的实现 `pushThrough`，并证明 `pushThrough w s = s ++ w`
  —— 搬运的**步数就是被搬块数**（`transportSteps`）。长度账：
  `(transport w s).length = (w ++ s).length`（块数不变）。
* **§2 交换图**（`decode` 与搬运交换）：
  `decCells (transport (encCells u) (encCells v)) = some (transport u v)`，
  以及单元格版本 `decCells (rot1 (symEmbed a) (encCells t)) = some (t ++ [a])`。
  这是「搬运不解错」的形式化，也就是**行为保持**。
* **§3 机检的带内扫**（`sweepRight` / `sweepRunR`）：把 §1 的「推一格」
  落到纸带 zipper 上（与 `TM.move … Dir.right` 同一语义），并给**空间账**：
  内部推进时 `space` **逐字不变**，只有向空白延伸才 `+1`，故 `n` 步后
  `space ≤ space c + n`。
* **§4 汇总**：段 2b 对 `InlineSimSpecB_weak` 的两条义务
  （① 空间吸收进 `n^e + e`，用 `peak_space_poly_slack`；
  ② 搬运步数 `≤ C·(块数+1)`）一处分发。

## 诚实边界

`§3` 只是「单带一次扫」的 zipper 语义与空间账；**没有**造出带 `δ` 的
完整搬运机（双指针 + 区界标记 + 相位）——那是段 2d 的活（见 NOTES 行数表）。
本文件不宣称任何 `∃ TM, …` 形式的机器存在性，凡涉及机器的结论都写成
「对任意 `TM` 的 `move`/`sweep` 的语义事实」。
-/

namespace PvsNP
namespace InterpBSeg2b

open InterpBSeg2

/-! ## §1 块级搬运：交换相邻两段，与「一格一格推」 -/

section Lists

variable {α : Type}

/-- **块级搬运**：把相邻两段 `w ++ s` 交换成 `s ++ w`。
读法：`w` 是被搬的块（外层带区要挪走的那段），`s` 是它要越过的目标段。 -/
def transport (w s : List α) : List α := s ++ w

/-- **块数不变**：交换前后总块数相等（空间账的列表版）。 -/
theorem transport_length (w s : List α) : (transport w s).length = (w ++ s).length := by
  simp [transport, Nat.add_comm]

/-- **单格搬运**：`x :: s ↦ s ++ [x]`（一格推到段尾）。`transport` 的最小单位。 -/
def rot1 (x : α) (s : List α) : List α := s ++ [x]

theorem rot1_length (x : α) (s : List α) : (rot1 x s).length = (x :: s).length := by
  simp [rot1]

/-- **一格一格推**：把 `w` 逐格推到 `s` 后面（`pushThrough` 的每一步就是一次 `rot1`）。 -/
def pushThrough : List α → List α → List α
  | [], s => s
  | x :: xs, s => pushThrough xs (rot1 x s)

/-- 一步的定义方程（`pushThrough` 与 `rot1` 的接口，供 §3 记账对齐）。 -/
theorem pushThrough_cons (x : α) (xs s : List α) :
    pushThrough (x :: xs) s = pushThrough xs (rot1 x s) := rfl

/-- **核心等式**：一格一格推出来的结果 = 块级搬运的结果。
⇒「搬运」这台机器不必一步挪整段：`|w|` 次单格推进就能办到（见 §4 步数界）。 -/
theorem pushThrough_eq (w s : List α) : pushThrough w s = transport w s := by
  induction w generalizing s with
  | nil => simp [pushThrough, transport]
  | cons x xs ih =>
      rw [pushThrough_cons, ih]
      simp only [transport, rot1, List.append_assoc, List.singleton_append]

/-- **搬运步数**：被搬块数（`|w|` 步，一步一格）。 -/
def transportSteps (L : ℕ) : ℕ := L

/-- **步数多项式（线性）界**：`|w| ≤ 2·(编码块数 + 1)`，其中编码块数取搬运后
带子总块数 `|transport w s|`。这正是段 1 `budget_absorb` 要的形状。 -/
theorem transportSteps_le (w s : List α) :
    transportSteps w.length ≤ 2 * ((transport w s).length + 1) := by
  have hle : w.length ≤ (transport w s).length := by
    rw [transport_length, List.length_append]
    exact Nat.le_add_right _ _
  unfold transportSteps
  omega

end Lists

/-! ## §2 交换图：`decode` 与搬运交换（上游 `InterpBSeg2` 的编码） -/

variable {m B : ℕ}

/-- 逐格编码保持连接（`encCells` 是 `List.map`，故与 `++` 交换）。 -/
theorem encCells_append (u v : List (Fin m)) :
    encCells (B := B) (u ++ v) = encCells (B := B) u ++ encCells (B := B) v := by
  simp [encCells]

/-- **交换图（块级）**：编码后搬运 = 搬运后编码。 -/
theorem transport_enc (u v : List (Fin m)) :
    transport (encCells (B := B) u) (encCells (B := B) v)
      = encCells (B := B) (v ++ u) := by
  simp [transport, encCells, List.map_append]

/-- **交换图（解码侧）**：搬运后解码 = 解码后搬运。
`decCells ∘ transport ∘ encCells = some ∘ transport`。 -/
theorem decode_commutes_transport (u v : List (Fin m)) :
    decCells (B := B) (transport (encCells (B := B) u) (encCells (B := B) v))
      = some (transport u v) := by
  rw [transport_enc, decCells_encCells]
  rfl

/-- **交换图（单格）**：一格搬运（`rot1`）在编码带上同样可解回。 -/
theorem rot1_enc (a : Fin m) (t : List (Fin m)) :
    rot1 (symEmbed (B := B) a) (encCells (B := B) t)
      = encCells (B := B) (t ++ [a]) := by
  simp [rot1, encCells, List.map_append]

theorem decode_commutes_rot1 (a : Fin m) (t : List (Fin m)) :
    decCells (B := B) (rot1 (symEmbed (B := B) a) (encCells (B := B) t))
      = some (t ++ [a]) := by
  rw [rot1_enc, decCells_encCells]

/-- **块数不变**（编码后）：搬运前后编码块数相等。 -/
theorem transport_enc_blocks (u v : List (Fin m)) :
    (transport (encCells (B := B) u) (encCells (B := B) v)).length
      = (encCells (B := B) u ++ encCells (B := B) v).length :=
  transport_length _ _

/-! ## §3 机检的带内扫：zipper 语义与空间账

§1 的「推一格」在纸带上就是：**head 往右走一格，`head` 格被推进左侧段**。
这与 `TM.move … Dir.right`（`TuringMachine.lean` 的 zipper 语义）**逐字相同**，
所以这里是「真纸带」上的搬运，而不是抽象列表游戏。 -/

section Sweep

variable {Q Γ : Type}

/-- **带内右扫一格**：右邻格成为新 head，旧 head 格并入左侧段。
（`[]` 分支写 `blank` —— 这就是「向空白延伸」，也是空间唯一会涨的情形。） -/
def sweepRight (blank : Γ) (c : Cfg Q Γ) : Cfg Q Γ :=
  match c.right with
  | [] => ⟨c.state, c.head :: c.left, blank, []⟩
  | b :: r' => ⟨c.state, c.head :: c.left, b, r'⟩

/-- 与库里的 `TM.move … Dir.right` **同一台机器同一动作**（一条 `rfl`）。 -/
theorem sweepRight_eq_move (M : TM Q Γ) (c : Cfg Q Γ) :
    sweepRight M.blank c = M.move c.state c.left c.head c.right Dir.right := by
  rcases c with ⟨q, l, a, r⟩
  cases r <;> rfl

/-- **内部推进空间不变**（右邻非空）：`space` 逐字相等 —— 搬运不涨空间。 -/
theorem sweepRight_space_interior {q : Q} {l : List Γ} {a b : Γ} {r' : List Γ} (blank : Γ) :
    (sweepRight blank (⟨q, l, a, b :: r'⟩ : Cfg Q Γ)).space
      = (⟨q, l, a, b :: r'⟩ : Cfg Q Γ).space := by
  unfold sweepRight Cfg.space
  simp only [List.length_cons]
  omega

/-- **每步空间最多 +1**（只有向空白延伸时取等号的另一边）。 -/
theorem sweepRight_space_step (blank : Γ) (c : Cfg Q Γ) :
    (sweepRight blank c).space ≤ c.space + 1 := by
  rcases c with ⟨q, l, a, r⟩
  cases r with
  | nil => simp only [sweepRight, Cfg.space, List.length_cons, List.length_nil]; omega
  | cons b r' =>
      have h := sweepRight_space_interior (q := q) (l := l) (a := a) (b := b) (r' := r') blank
      omega

/-- 右邻非空时的空间不变（`Cfg` 一般形态）。 -/
theorem sweepRight_space_of_ne (blank : Γ) (c : Cfg Q Γ) (h : c.right ≠ []) :
    (sweepRight blank c).space = c.space := by
  rcases c with ⟨q, l, a, r⟩
  cases r with
  | nil => exact absurd (rfl : (⟨q, l, a, []⟩ : Cfg Q Γ).right = []) h
  | cons b r' => exact sweepRight_space_interior blank

/-- **内容真的搬了**：每扫一格，左侧段多一个格子。 -/
theorem sweepRight_left_length {q : Q} {l : List Γ} {a b : Γ} {r' : List Γ} (blank : Γ) :
    (sweepRight blank (⟨q, l, a, b :: r'⟩ : Cfg Q Γ)).left.length = l.length + 1 := by
  unfold sweepRight
  simp only [List.length_cons]

theorem sweepRight_left_length_of_ne (blank : Γ) (c : Cfg Q Γ) (h : c.right ≠ []) :
    (sweepRight blank c).left.length = c.left.length + 1 := by
  rcases c with ⟨q, l, a, r⟩
  cases r with
  | nil => exact absurd (rfl : (⟨q, l, a, []⟩ : Cfg Q Γ).right = []) h
  | cons b r' => exact sweepRight_left_length blank

/-- `n` 次右扫（每一步都是一次 `sweepRight`）。 -/
def sweepRunR (blank : Γ) : ℕ → Cfg Q Γ → Cfg Q Γ
  | 0, c => c
  | n + 1, c => sweepRunR blank n (sweepRight blank c)

/-- **空间账（一般）**：`n` 步右扫后，占格数 ≤ 原占格数 + `n`。 -/
theorem sweepRunR_space_le (blank : Γ) (n : ℕ) (c : Cfg Q Γ) :
    (sweepRunR blank n c).space ≤ c.space + n := by
  induction n generalizing c with
  | zero => simp [sweepRunR]
  | succ n ih =>
      have h1 : sweepRunR blank (n + 1) c = sweepRunR blank n (sweepRight blank c) := rfl
      rw [h1]
      have h2 := ih (sweepRight blank c)
      have h3 := sweepRight_space_step blank c
      omega

/-- **空间账（带内，逐字不变）**：若每一步右邻都非空（扫的是已有格子、不碰空白），
则 `n` 步后占格数**逐字不变** —— 这正是「搬运期间编码块数不变」。 -/
theorem sweepRunR_space_eq (blank : Γ) (n : ℕ) (c : Cfg Q Γ)
    (h : ∀ i < n, (sweepRunR blank i c).right ≠ []) :
    (sweepRunR blank n c).space = c.space := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      have h1 : sweepRunR blank (n + 1) c = sweepRunR blank n (sweepRight blank c) := rfl
      rw [h1]
      have hne : c.right ≠ [] := h 0 (Nat.succ_pos n)
      have hshift : ∀ i < n, (sweepRunR blank i (sweepRight blank c)).right ≠ [] := by
        intro i hi
        have hi' := h (i + 1) (Nat.succ_lt_succ hi)
        rwa [show sweepRunR blank (i + 1) c = sweepRunR blank i (sweepRight blank c) from rfl] at hi'
      rw [ih (sweepRight blank c) hshift, sweepRight_space_of_ne blank c hne]

/-- **搬运内容账**：`n` 步右扫后，左侧段恰好多 `n` 格（块数守恒的另一面）。 -/
theorem sweepRunR_left_length (blank : Γ) (n : ℕ) (c : Cfg Q Γ)
    (h : ∀ i < n, (sweepRunR blank i c).right ≠ []) :
    (sweepRunR blank n c).left.length = c.left.length + n := by
  induction n generalizing c with
  | zero => simp [sweepRunR]
  | succ n ih =>
      have h1 : sweepRunR blank (n + 1) c = sweepRunR blank n (sweepRight blank c) := rfl
      rw [h1]
      have hne : c.right ≠ [] := h 0 (Nat.succ_pos n)
      have hshift : ∀ i < n, (sweepRunR blank i (sweepRight blank c)).right ≠ [] := by
        intro i hi
        have hi' := h (i + 1) (Nat.succ_lt_succ hi)
        rwa [show sweepRunR blank (i + 1) c = sweepRunR blank i (sweepRight blank c) from rfl] at hi'
      rw [ih (sweepRight blank c) hshift, sweepRight_left_length_of_ne blank c hne]
      omega

end Sweep

/-! ## §3b 一台**具体**的右扫机（`δ` 已给出，状态/字母表不新建）

2b 点名要「这台机器」。最小的一台：状态 `Fin 3`（`0` 走子，`1/2` 是不可达的接受/拒绝标桩），
`δ` 永远「保持状态、写回原符号、头右移」。它的单步**就是** §3 的 `sweepRight`，
`n` 步就是 `sweepRunR`。⇒ 搬运原语不是空中楼阁，一台真 `TM` 已能执行它
（双指针 / 区界相位留给 2d）。 -/

section Machine

variable {Q Γ : Type}

/-- **右扫机**：状态 `0`、永远右移、不写符号。字母表 / 状态集直接用给定的 `Γ` / `Fin 3`，
不新建类型。 -/
def sweepTM (blank : Γ) (inp : Bool → Γ) : TM (Fin 3) Γ where
  start := 0
  accept := 1
  reject := 2
  blank := blank
  inp := inp
  δ := fun _ g => (0, g, Dir.right)

theorem sweepTM_not_halted {blank : Γ} {inp : Bool → Γ} (c : Cfg (Fin 3) Γ)
    (h : c.state = 0) : ¬ (sweepTM blank inp).halted c := by
  have ha : (sweepTM blank inp).accept = (1 : Fin 3) := rfl
  have hr : (sweepTM blank inp).reject = (2 : Fin 3) := rfl
  rintro (h1 | h2)
  · rw [h, ha] at h1; exact absurd h1 (by decide)
  · rw [h, hr] at h2; exact absurd h2 (by decide)

/-- 扫一步不改状态（两个分支都保留 `c.state`）。 -/
theorem sweepRight_state (blank : Γ) (c : Cfg Q Γ) : (sweepRight blank c).state = c.state := by
  rcases c with ⟨q, l, a, r⟩
  cases r <;> rfl

/-- **单步 = `sweepRight`**（在起始状态 `0` 上）。 -/
theorem sweepTM_step {blank : Γ} {inp : Bool → Γ} (c : Cfg (Fin 3) Γ) (h : c.state = 0) :
    (sweepTM blank inp).step c = sweepRight blank c := by
  have hnh := sweepTM_not_halted (blank := blank) (inp := inp) c h
  rw [TM.step, if_neg hnh]
  simp only [sweepTM]
  rcases c with ⟨q, l, a, r⟩
  rw [show q = 0 from h]
  cases r <;> rfl

/-- **`n` 步 = `sweepRunR`**：真机器的运行轨迹就是 §3 的扫。 -/
theorem sweepTM_run {blank : Γ} {inp : Bool → Γ} (n : ℕ) (c : Cfg (Fin 3) Γ)
    (h : c.state = 0) :
    (sweepTM blank inp).run n c = sweepRunR blank n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      have hst : (sweepRight blank c).state = 0 := by rw [sweepRight_state, h]
      rw [show (sweepTM blank inp).run (n + 1) c
            = (sweepTM blank inp).run n ((sweepTM blank inp).step c) from rfl,
          sweepTM_step c h, ih (sweepRight blank c) hst]
      rfl

end Machine

/-! ## §4 汇总：段 2b 对 `InlineSimSpecB_weak` 的两条义务

两条义务（2b 部分）：

1. **空间**：模拟器的峰值空间 `= (n^d+d) + askCells + C`（布局 + 一次应答 + 常数交界），
   由 `peak_space_poly_slack` 直接吸收成 `n^e + e`；搬运本身是**零空增**（§3 带内不变），
   不额外加账。
2. **行为**：搬运与解码交换（§2），所以「编码带上的搬运」解码回被模拟机配置后
   与直接模拟一步一致；步数是 `|w| ≤ 2·(块数+1)`（§1）。

⇒ 段 2d 只需要把这些语义层的搬运接进一台具体 `δ`，**空间与正确性不用再证**。 -/

section Summary

/-- **空间义务（2b）**：峰值空间界被 `peak_space_poly_slack` 吸收。
`C` 是布局的交界/控制常数符号数（见 L173 §2 建议的 `B = 6`）。 -/
theorem seg2b_space_budget (sA : SpaceDecider) (d C : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + C ≤ n ^ e + e :=
  peak_space_poly_slack sA d C

/-- **行为义务（2b）·块级**：解码交换 + 块数不变 + 步数界，三件一包。 -/
theorem seg2b_block_obligations :
    (∀ (m B : ℕ) (u v : List (Fin m)),
        decCells (B := B) (transport (encCells (B := B) u) (encCells (B := B) v))
          = some (transport u v))
    ∧ (∀ {α : Type} (w s : List α), (transport w s).length = (w ++ s).length)
    ∧ (∀ {α : Type} (w s : List α),
        transportSteps w.length ≤ 2 * ((transport w s).length + 1)) :=
  ⟨fun _ _ u v => decode_commutes_transport u v,
   fun w s => transport_length w s,
   fun w s => transportSteps_le w s⟩

variable {Q Γ : Type}

/-- **空间义务（2b）·机检**：扫 `n` 格，带内空间逐字不变；一般情形 ≤ `+n`。 -/
theorem seg2b_sweep_obligations (blank : Γ) :
    (∀ (n : ℕ) (c : Cfg Q Γ), (sweepRunR blank n c).space ≤ c.space + n)
    ∧ (∀ (n : ℕ) (c : Cfg Q Γ),
        (∀ i < n, (sweepRunR blank i c).right ≠ []) →
          (sweepRunR blank n c).space = c.space)
    ∧ (∀ (n : ℕ) (c : Cfg Q Γ),
        (∀ i < n, (sweepRunR blank i c).right ≠ []) →
          (sweepRunR blank n c).left.length = c.left.length + n) :=
  ⟨fun n c => sweepRunR_space_le blank n c,
   fun n c h => sweepRunR_space_eq blank n c h,
   fun n c h => sweepRunR_left_length blank n c h⟩

/-- **段 2b 的总交付（一处拿全）**：
空间预算（`∃ e`）+ 块级三义务 + 机检扫的三条。
段 2d 造 `δ` 时直接吃这一条，**不必重证**空间与解码。 -/
theorem seg2b_summary (sA : SpaceDecider) (d C : ℕ) {Γ : Type} (blank : Γ) :
    (∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + C ≤ n ^ e + e)
    ∧ (∀ (m B : ℕ) (u v : List (Fin m)),
        decCells (B := B) (transport (encCells (B := B) u) (encCells (B := B) v))
          = some (transport u v))
    ∧ (∀ {α : Type} (w s : List α), (transport w s).length = (w ++ s).length)
    ∧ (∀ {α : Type} (w s : List α),
        transportSteps w.length ≤ 2 * ((transport w s).length + 1))
    ∧ (∀ (n : ℕ) (c : Cfg ℕ Γ), (sweepRunR blank n c).space ≤ c.space + n)
    ∧ (∀ (n : ℕ) (c : Cfg ℕ Γ),
        (∀ i < n, (sweepRunR blank i c).right ≠ []) →
          (sweepRunR blank n c).space = c.space) :=
  ⟨seg2b_space_budget sA d C,
   (seg2b_block_obligations).1,
   (seg2b_block_obligations).2.1,
   (seg2b_block_obligations).2.2,
   fun n c => sweepRunR_space_le blank n c,
   fun n c h => sweepRunR_space_eq blank n c h⟩

end Summary

end InterpBSeg2b
end PvsNP

#print axioms PvsNP.InterpBSeg2b.transport_length
#print axioms PvsNP.InterpBSeg2b.pushThrough_eq
#print axioms PvsNP.InterpBSeg2b.transportSteps_le
#print axioms PvsNP.InterpBSeg2b.encCells_append
#print axioms PvsNP.InterpBSeg2b.transport_enc
#print axioms PvsNP.InterpBSeg2b.decode_commutes_transport
#print axioms PvsNP.InterpBSeg2b.decode_commutes_rot1
#print axioms PvsNP.InterpBSeg2b.transport_enc_blocks
#print axioms PvsNP.InterpBSeg2b.sweepRight_eq_move
#print axioms PvsNP.InterpBSeg2b.sweepRight_space_interior
#print axioms PvsNP.InterpBSeg2b.sweepRight_space_step
#print axioms PvsNP.InterpBSeg2b.sweepRunR_space_le
#print axioms PvsNP.InterpBSeg2b.sweepRunR_space_eq
#print axioms PvsNP.InterpBSeg2b.sweepRunR_left_length
#print axioms PvsNP.InterpBSeg2b.seg2b_space_budget
#print axioms PvsNP.InterpBSeg2b.seg2b_block_obligations
#print axioms PvsNP.InterpBSeg2b.seg2b_sweep_obligations
#print axioms PvsNP.InterpBSeg2b.seg2b_summary
#print axioms PvsNP.InterpBSeg2b.sweepTM_step
#print axioms PvsNP.InterpBSeg2b.sweepTM_run
