import PvsNP.SimStepExact

/-!
# L5s · 布局 v2：就地标记头（挪头 = 同格改写，不搬带子）

交接卡：`CARD_L5s_布局v2.md`。依赖 `SimStepExact`（`XCfg` = `left / head / right / st`，
符号为 `ℕ` 编号）。本文件只做**静态布局 + 挪头语义**，不造机器、不引公理。

## 与卡的差异（必须写清）

1. **状态符号**：卡 §2.1 的符号表只有 `d / hd / start / endCfg / endSt`，
   但 §2.2 要求在 `endCfg` 与 `endSt` 之间写「状态区」——没有载荷符号就写不出状态。
   故本文件加一枚 `st (n : ℕ)` 记 `XCfg.st`，其余按卡。
2. **左带方向**：卡 §1 说「左带反序存放」，§2.2 又写「左带(近→远，即原 left 直接顺序)」，
   自相矛盾。**取 §1**：左带**反序**存放（远→近），记 `c.left.reverse.map d`。
   理由：只有反序时，「`hd x` 与左邻 `d y` 同格互换」才正好是**头左移一格**
   （`y` 是近侧那一格）。若按原序，互换语义会变成「跳到最远格」，不是挪头。

## 布局（卡 §2.2，左带反序）

`start · (c.left.reverse).map d · hd head · (c.right).map d · endCfg · st 状态 · endSt`

关键：**`hd` 自身就是位置**。挪头 = 把相邻两格
`[d x, hd y]`（左移）或 `[hd x, d y]`（右移）就地换个写法，
**长度不变、其它格逐字不动**，不需要搬整段左带。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace TapeV2

open PvsNP.SimStepExact

set_option autoImplicit false

/-! ## 1. 带子字母表 -/

/-- 单带字母表（v2）：头标记自带载荷，头上永远只有一格。

* `d n`  ：普通数据格（符号编号 `n`）；
* `hd n` ：**读头所在格**，`n` 是该格符号——位置与载荷合一；
* `start`：左端桩；`endCfg`：配置区结束；`endSt`：状态区结束；
* `st n` ：状态区（`XCfg.st`），夹在 `endCfg` 与 `endSt` 之间。 -/
inductive V2Sym : Type
  | d (n : ℕ)
  | hd (n : ℕ)
  | start
  | endCfg
  | endSt
  | st (n : ℕ)
  deriving DecidableEq, Repr

/-! ## 2. 载荷与记号分离（解码无歧义的前提） -/

theorem d_ne_hd (n m : ℕ) : (V2Sym.d n : V2Sym) ≠ .hd m := by intro h; cases h
theorem d_ne_start (n : ℕ) : (V2Sym.d n : V2Sym) ≠ .start := by intro h; cases h
theorem d_ne_endCfg (n : ℕ) : (V2Sym.d n : V2Sym) ≠ .endCfg := by intro h; cases h
theorem d_ne_endSt (n : ℕ) : (V2Sym.d n : V2Sym) ≠ .endSt := by intro h; cases h
theorem d_ne_st (n m : ℕ) : (V2Sym.d n : V2Sym) ≠ .st m := by intro h; cases h
theorem hd_ne_start (n : ℕ) : (V2Sym.hd n : V2Sym) ≠ .start := by intro h; cases h
theorem hd_ne_endCfg (n : ℕ) : (V2Sym.hd n : V2Sym) ≠ .endCfg := by intro h; cases h
theorem hd_ne_endSt (n : ℕ) : (V2Sym.hd n : V2Sym) ≠ .endSt := by intro h; cases h
theorem hd_ne_st (n m : ℕ) : (V2Sym.hd n : V2Sym) ≠ .st m := by intro h; cases h
theorem st_ne_endCfg (n : ℕ) : (V2Sym.st n : V2Sym) ≠ .endCfg := by intro h; cases h
theorem st_ne_endSt (n : ℕ) : (V2Sym.st n : V2Sym) ≠ .endSt := by intro h; cases h

/-! ## 3. 编码 -/

/-- 配置 → 一条带子。左带**反序**（远→近）存放，使「最后一格」正好是头左邻。 -/
def encodeV2 (c : XCfg) : List V2Sym :=
  .start :: (c.left.reverse.map .d ++
    (.hd c.head :: (c.right.map .d ++ [.endCfg, .st c.st, .endSt])))

@[simp] theorem encodeV2_def (c : XCfg) :
    encodeV2 c = .start :: (c.left.reverse.map .d ++
      (.hd c.head :: (c.right.map .d ++ [.endCfg, .st c.st, .endSt]))) := rfl

/-! ## 4. 解码（结构递归；`scanL` 攒到的数据段最后整体反序还原 `left`） -/

/-- 右段扫描：攒 `d`，必须以 `[endCfg, st s, endSt]` 收尾。 -/
def scanR (L : List ℕ) (h : ℕ) (acc : List ℕ) : List V2Sym → Option XCfg
  | .d n :: rest => scanR L h (acc ++ [n]) rest
  | [.endCfg, .st s, .endSt] => some ⟨L, h, acc, s⟩
  | _ => none

/-- 左段扫描：攒满到达 `hd` 前的所有数据，`hd` 后交给 `scanR`。
`acc` 是字符串顺序（远→近），故交给配置时取 `acc.reverse`。 -/
def scanL (acc : List ℕ) : List V2Sym → Option XCfg
  | .d n :: rest => scanL (acc ++ [n]) rest
  | .hd h :: rest => scanR acc.reverse h [] rest
  | _ => none

/-- 解码：只认 `start` 开头。 -/
def decodeV2 : List V2Sym → Option XCfg
  | .start :: rest => scanL [] rest
  | _ => none

/-! ## 5. 扫描段的规格（数据段原样吃回） -/

theorem scanL_map_d (acc : List ℕ) (L : List ℕ) (rest : List V2Sym) :
    scanL acc (L.map V2Sym.d ++ rest) = scanL (acc ++ L) rest := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.cons_append]
    rw [show scanL acc (V2Sym.d a :: (L.map V2Sym.d ++ rest))
        = scanL (acc ++ [a]) (L.map V2Sym.d ++ rest) from rfl]
    rw [ih]
    simp

theorem scanR_map_d (L : List ℕ) (h : ℕ) (acc : List ℕ) (R : List ℕ) (rest : List V2Sym) :
    scanR L h acc (R.map V2Sym.d ++ rest) = scanR L h (acc ++ R) rest := by
  induction R generalizing acc with
  | nil => simp
  | cons a R ih =>
    simp only [List.map_cons, List.cons_append]
    rw [show scanR L h acc (V2Sym.d a :: (R.map V2Sym.d ++ rest))
        = scanR L h (acc ++ [a]) (R.map V2Sym.d ++ rest) from rfl]
    rw [ih]
    simp

/-! ## 6. 往返互逆 -/

theorem decodeV2_encodeV2_core (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) :
    decodeV2 (.start :: (L.reverse.map V2Sym.d ++
      (.hd h :: (R.map V2Sym.d ++ [.endCfg, .st s, .endSt])))) = some ⟨L, h, R, s⟩ := by
  show scanL [] (L.reverse.map V2Sym.d ++
      (.hd h :: (R.map V2Sym.d ++ [.endCfg, .st s, .endSt]))) = some ⟨L, h, R, s⟩
  rw [scanL_map_d]
  simp only [List.nil_append]
  show scanR (L.reverse).reverse h [] (R.map V2Sym.d ++ [.endCfg, .st s, .endSt])
      = some ⟨L, h, R, s⟩
  rw [List.reverse_reverse, scanR_map_d]
  rfl

theorem decodeV2_encodeV2 (c : XCfg) : decodeV2 (encodeV2 c) = some c := by
  obtain ⟨L, h, R, s⟩ := c
  exact decodeV2_encodeV2_core L h R s

theorem encodeV2_injective : Function.Injective encodeV2 := by
  intro a b hab
  have h := congrArg decodeV2 hab
  rw [decodeV2_encodeV2, decodeV2_encodeV2] at h
  exact Option.some.inj h

/-! ## 7. 长度公式（固定 5 枚记号：start / hd / endCfg / st / endSt） -/

theorem encodeV2_length (c : XCfg) :
    (encodeV2 c).length = c.left.length + c.right.length + 5 := by
  obtain ⟨L, h, R, s⟩ := c
  simp only [encodeV2, List.length_cons, List.length_append, List.length_map,
    List.length_reverse, List.length_nil]
  omega

theorem encodeV2_nil_nil_length (h s : ℕ) :
    (encodeV2 ⟨[], h, [], s⟩).length = 5 := by
  rw [encodeV2_length]; simp

/-! ## 8. 良形判定与值域刻画（照 `LayoutInv.lean` 的路子） -/

/-- 带子良形：`decodeV2` 成功。 -/
def WFV2 (l : List V2Sym) : Prop := (decodeV2 l).isSome = true

instance instDecidableWFV2 (l : List V2Sym) : Decidable (WFV2 l) := by
  unfold WFV2; infer_instance

theorem wfV2_iff_isSome (l : List V2Sym) : WFV2 l ↔ (decodeV2 l).isSome = true :=
  Iff.rfl

/-- `scanR` 成功 ⟹ 输入恰是「右带数据段 ++ `[endCfg, st _ , endSt]`」。 -/
theorem scanR_spec : ∀ (rest : List V2Sym) (L : List ℕ) (h : ℕ) (acc : List ℕ) (c : XCfg),
    scanR L h acc rest = some c →
      c.left = L ∧ c.head = h ∧
        ∃ mid, c.right = acc ++ mid ∧
          rest = mid.map V2Sym.d ++ [.endCfg, .st c.st, .endSt] := by
  intro rest
  induction rest with
  | nil =>
    intro L h acc c hc
    rw [show scanR L h acc ([] : List V2Sym) = none from rfl] at hc
    simp at hc
  | cons x xs ih =>
    intro L h acc c hc
    cases x with
    | d n =>
      rw [show scanR L h acc (V2Sym.d n :: xs) = scanR L h (acc ++ [n]) xs from rfl] at hc
      obtain ⟨hl, hh, mid, hr, hrest⟩ := ih L h (acc ++ [n]) c hc
      refine ⟨hl, hh, n :: mid, ?_, ?_⟩
      · rw [hr]; simp
      · rw [hrest]; simp
    | endCfg =>
      cases xs with
      | nil => simp [scanR] at hc
      | cons y ys =>
        cases y with
        | st s =>
          cases ys with
          | nil => simp [scanR] at hc
          | cons z zs =>
            cases z with
            | endSt =>
              cases zs with
              | nil =>
                rw [show scanR L h acc [.endCfg, .st s, .endSt] = some ⟨L, h, acc, s⟩
                  from rfl] at hc
                cases hc
                exact ⟨rfl, rfl, [], by simp, by simp⟩
              | cons w ws => simp [scanR] at hc
            | d m => simp [scanR] at hc
            | hd m => simp [scanR] at hc
            | start => simp [scanR] at hc
            | endCfg => simp [scanR] at hc
            | st m => simp [scanR] at hc
        | d m => simp [scanR] at hc
        | hd m => simp [scanR] at hc
        | start => simp [scanR] at hc
        | endCfg => simp [scanR] at hc
        | endSt => simp [scanR] at hc
    | hd n => simp [scanR] at hc
    | start => simp [scanR] at hc
    | endSt => simp [scanR] at hc
    | st n => simp [scanR] at hc

/-- `scanL` 成功 ⟹ 左带恰是「已攒段 ++ 吃到的数据段」的反序，
剩余输入是 `hd · 右带 · endCfg · st · endSt` 的精确形状。 -/
theorem scanL_spec : ∀ (rest : List V2Sym) (acc : List ℕ) (c : XCfg),
    scanL acc rest = some c →
      ∃ mid, c.left = (acc ++ mid).reverse ∧
        rest = mid.map V2Sym.d ++
          (.hd c.head :: (c.right.map V2Sym.d ++ [.endCfg, .st c.st, .endSt])) := by
  intro rest
  induction rest with
  | nil =>
    intro acc c hc
    rw [show scanL acc ([] : List V2Sym) = none from rfl] at hc
    simp at hc
  | cons x xs ih =>
    intro acc c hc
    cases x with
    | d n =>
      rw [show scanL acc (V2Sym.d n :: xs) = scanL (acc ++ [n]) xs from rfl] at hc
      obtain ⟨mid, hleft, hrest⟩ := ih (acc ++ [n]) c hc
      refine ⟨n :: mid, ?_, ?_⟩
      · rw [hleft]; simp
      · rw [hrest]; simp
    | hd h =>
      rw [show scanL acc (V2Sym.hd h :: xs) = scanR acc.reverse h [] xs from rfl] at hc
      obtain ⟨hl, hh, mid, hr, hrest⟩ := scanR_spec xs acc.reverse h [] c hc
      refine ⟨[], ?_, ?_⟩
      · rw [hl]; simp
      · rw [hrest, hh, hr]; simp
    | start => simp [scanL] at hc
    | endCfg => simp [scanL] at hc
    | endSt => simp [scanL] at hc
    | st n => simp [scanL] at hc

/-- `decodeV2` 成功的输入必是某个配置的编码（值域 = 像）。 -/
theorem decodeV2_eq_some_encodeV2 {l : List V2Sym} {c : XCfg}
    (h : decodeV2 l = some c) : l = encodeV2 c := by
  cases l with
  | nil =>
    rw [show decodeV2 ([] : List V2Sym) = none from rfl] at h
    simp at h
  | cons x xs =>
    cases x with
    | start =>
      rw [show decodeV2 (.start :: xs) = scanL [] xs from rfl] at h
      obtain ⟨mid, hleft, hrest⟩ := scanL_spec xs [] c h
      simp only [List.nil_append] at hleft
      rw [hrest]
      simp only [encodeV2]
      rw [hleft]
      simp [List.reverse_reverse]
    | d n =>
      rw [show decodeV2 (.d n :: xs) = none from rfl] at h
      simp at h
    | hd n =>
      rw [show decodeV2 (.hd n :: xs) = none from rfl] at h
      simp at h
    | endCfg =>
      rw [show decodeV2 (.endCfg :: xs) = none from rfl] at h
      simp at h
    | endSt =>
      rw [show decodeV2 (.endSt :: xs) = none from rfl] at h
      simp at h
    | st n =>
      rw [show decodeV2 (.st n :: xs) = none from rfl] at h
      simp at h

theorem wfV2_encode (c : XCfg) : WFV2 (encodeV2 c) := by
  unfold WFV2
  rw [decodeV2_encodeV2]
  rfl

theorem decodeV2_none_iff (l : List V2Sym) : decodeV2 l = none ↔ ¬ WFV2 l := by
  cases h : decodeV2 l with
  | none => simp [WFV2, h]
  | some c => simp [WFV2, h]

/-- 良形 ⟺ 恰是某个配置的编码（值域刻画合成形式）。 -/
theorem wfV2_iff_exists (l : List V2Sym) : WFV2 l ↔ ∃ c, l = encodeV2 c := by
  constructor
  · intro hwf
    unfold WFV2 at hwf
    cases h : decodeV2 l with
    | none => rw [h] at hwf; simp at hwf
    | some c => exact ⟨c, decodeV2_eq_some_encodeV2 h⟩
  · rintro ⟨c, rfl⟩
    exact wfV2_encode c

/-- 缺 `start` 开头：直接拒绝。 -/
theorem decodeV2_nil : decodeV2 ([] : List V2Sym) = none := rfl

theorem decodeV2_data (n : ℕ) (rest : List V2Sym) :
    decodeV2 (.d n :: rest) = none := rfl

/-! ## 9. 挪头 = 同格改写（核心）

`shiftLGo` / `shiftRGo` 是**一格延迟的流式改写**（有限状态，只看当前格）：

* `shiftLGo`：攒 `d`；攒到 `hd h` 时，把「上一格 `d y`、本格 `hd h`」
  原地写成「`hd y`、`d h`」——即头左移一格；
* `shiftRGo`：攒 `d`；见 `hd x` 后记住它，下一格若是 `d y`，
  就把「`hd x`、`d y`」写成「`d x`、`hd y`」——即头右移一格。

两条都是两格互换，**长度不变、其余格逐字不动**。
`withPrev` 只是把「延迟一格」的那枚待发符号补回去。 -/

/-- 把延迟格（若有）补到输出尾部。 -/
def withPrev (acc : List V2Sym) : Option ℕ → List V2Sym
  | none => acc
  | some p => acc ++ [.d p]

/-- 头左移：一格延迟，遇到 `hd` 就把上一格与它互换。 -/
def shiftLGo (acc : List V2Sym) (prev : Option ℕ) : List V2Sym → Option (List V2Sym)
  | [] => none
  | .d y :: rest =>
      match prev with
      | none => shiftLGo acc (some y) rest
      | some p => shiftLGo (acc ++ [.d p]) (some y) rest
  | .hd h :: rest =>
      match prev with
      | none => none
      | some p => some (acc ++ [.hd p, .d h] ++ rest)
  | _ => none

/-- 头右移：一格延迟，见到 `hd x` 后等下一格 `d y` 再互换。 -/
def shiftRGo (acc : List V2Sym) (pend : Option ℕ) : List V2Sym → Option (List V2Sym)
  | [] => none
  | .d z :: rest =>
      match pend with
      | none => shiftRGo (acc ++ [.d z]) none rest
      | some x => some (acc ++ [.d x, .hd z] ++ rest)
  | .hd x :: rest =>
      match pend with
      | none => shiftRGo acc (some x) rest
      | some _ => none
  | _ => none

/-- 整条带子的头左移（失败 = 左带为空，头已在最左）。 -/
def shiftLeftCells : List V2Sym → Option (List V2Sym)
  | .start :: rest => shiftLGo [.start] none rest
  | _ => none

/-- 整条带子的头右移（失败 = 右带为空）。 -/
def shiftRightCells : List V2Sym → Option (List V2Sym)
  | .start :: rest => shiftRGo [.start] none rest
  | _ => none

/-! ### 9.1 挪头语义的规格引理 -/

/-- `shiftLGo` 在「数据串 ++ `d y` ++ `hd h` ++ 尾」上的精确结果：
输出里**只有** `(d y, hd h)` 这两格变成了 `(hd y, d h)`，其余逐字不动。 -/
theorem shiftLGo_spec (acc : List V2Sym) (prev : Option ℕ)
    (A : List ℕ) (y h : ℕ) (rest : List V2Sym) :
    shiftLGo acc prev (A.map V2Sym.d ++ (.d y :: .hd h :: rest))
      = some (withPrev acc prev ++ A.map V2Sym.d ++ [.hd y, .d h] ++ rest) := by
  revert acc prev
  induction A with
  | nil =>
    intro acc prev
    cases prev with
    | none => simp [shiftLGo, withPrev]
    | some p => simp [shiftLGo, withPrev]
  | cons a A ih =>
    intro acc prev
    cases prev with
    | none =>
      have hstep : shiftLGo acc none
          (V2Sym.d a :: (A.map V2Sym.d ++ (.d y :: .hd h :: rest)))
          = shiftLGo acc (some a) (A.map V2Sym.d ++ (.d y :: .hd h :: rest)) := by
        simp [shiftLGo]
      simp only [List.map_cons, List.cons_append]
      rw [hstep, ih acc (some a)]
      simp [withPrev]
    | some p =>
      have hstep : shiftLGo acc (some p)
          (V2Sym.d a :: (A.map V2Sym.d ++ (.d y :: .hd h :: rest)))
          = shiftLGo (acc ++ [.d p]) (some a)
              (A.map V2Sym.d ++ (.d y :: .hd h :: rest)) := by
        simp [shiftLGo]
      simp only [List.map_cons, List.cons_append]
      rw [hstep]
      calc shiftLGo (acc ++ [.d p]) (some a)
              (A.map V2Sym.d ++ (.d y :: .hd h :: rest))
          = some (withPrev (acc ++ [.d p]) (some a) ++ A.map V2Sym.d ++
              [.hd y, .d h] ++ rest) := ih (acc ++ [.d p]) (some a)
        _ = some (withPrev acc (some p) ++ V2Sym.d a :: A.map V2Sym.d ++
              [.hd y, .d h] ++ rest) := by
            simp [withPrev, List.append_assoc]

/-- `shiftRGo` 在「数据串 ++ `hd x` ++ `d y` ++ 尾」上的精确结果：
输出里**只有** `(hd x, d y)` 这两格变成了 `(d x, hd y)`，其余逐字不动。 -/
theorem shiftRGo_spec (acc : List V2Sym) (A : List ℕ) (x y : ℕ) (rest : List V2Sym) :
    shiftRGo acc none (A.map V2Sym.d ++ (.hd x :: .d y :: rest))
      = some (acc ++ A.map V2Sym.d ++ [.d x, .hd y] ++ rest) := by
  revert acc
  induction A with
  | nil =>
    intro acc
    simp [shiftRGo]
  | cons a A ih =>
    intro acc
    have hstep : shiftRGo acc none
        (V2Sym.d a :: (A.map V2Sym.d ++ (.hd x :: .d y :: rest)))
        = shiftRGo (acc ++ [.d a]) none (A.map V2Sym.d ++ (.hd x :: .d y :: rest)) := by
      simp [shiftRGo]
    simp only [List.map_cons, List.cons_append]
    rw [hstep]
    calc shiftRGo (acc ++ [.d a]) none (A.map V2Sym.d ++ (.hd x :: .d y :: rest))
        = some ((acc ++ [.d a]) ++ A.map V2Sym.d ++ [.d x, .hd y] ++ rest) :=
          ih (acc ++ [.d a])
      _ = some (acc ++ V2Sym.d a :: A.map V2Sym.d ++ [.d x, .hd y] ++ rest) := by
          simp [List.append_assoc]

/-! ### 9.2 具体定理：编码上的两格互换 -/

theorem shiftLeft_cells (A : List ℕ) (x h : ℕ) (R : List ℕ) (s : ℕ) :
    shiftLeftCells (encodeV2 ⟨x :: A, h, R, s⟩) = some (encodeV2 ⟨A, x, h :: R, s⟩) := by
  show shiftLGo [V2Sym.start] none
      ((x :: A).reverse.map V2Sym.d ++
        (.hd h :: (R.map V2Sym.d ++ [.endCfg, .st s, .endSt])))
      = some (encodeV2 ⟨A, x, h :: R, s⟩)
  rw [List.reverse_cons]
  simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
    List.append_assoc]
  rw [shiftLGo_spec]
  simp [withPrev, encodeV2, List.append_assoc]

theorem shiftRight_cells (L : List ℕ) (h y : ℕ) (R : List ℕ) (s : ℕ) :
    shiftRightCells (encodeV2 ⟨L, h, y :: R, s⟩) = some (encodeV2 ⟨h :: L, y, R, s⟩) := by
  show shiftRGo [V2Sym.start] none
      (L.reverse.map V2Sym.d ++
        (.hd h :: (.d y :: (R.map V2Sym.d ++ [.endCfg, .st s, .endSt]))))
      = some (encodeV2 ⟨h :: L, y, R, s⟩)
  rw [shiftRGo_spec]
  simp [encodeV2, List.append_assoc]

/-! ### 9.3 挪头的配置语义（解出来的正好是左移/右移一格后的配置） -/

/-- 头左移一格的配置语义；左带为空时无定义。 -/
def shiftLeftCfg : XCfg → Option XCfg
  | ⟨[], _, _, _⟩ => none
  | ⟨x :: L, h, R, s⟩ => some ⟨L, x, h :: R, s⟩

/-- 头右移一格的配置语义；右带为空时无定义。 -/
def shiftRightCfg : XCfg → Option XCfg
  | ⟨_, _, [], _⟩ => none
  | ⟨L, h, y :: R, s⟩ => some ⟨h :: L, y, R, s⟩

/-- 右带为空时，`shiftRGo` 扫描到头后无格可换：整条改写失败。 -/
theorem shiftRGo_stop (acc : List V2Sym) (A : List ℕ) (x s : ℕ) :
    shiftRGo acc none (A.map V2Sym.d ++ [.hd x, .endCfg, .st s, .endSt]) = none := by
  revert acc
  induction A with
  | nil =>
    intro acc
    simp [shiftRGo]
  | cons a A ih =>
    intro acc
    have hstep : shiftRGo acc none
        (V2Sym.d a :: (A.map V2Sym.d ++ [.hd x, .endCfg, .st s, .endSt]))
        = shiftRGo (acc ++ [.d a]) none
            (A.map V2Sym.d ++ [.hd x, .endCfg, .st s, .endSt]) := by
      simp [shiftRGo]
    simp only [List.map_cons, List.cons_append] at hstep ⊢
    rw [hstep]
    exact ih (acc ++ [.d a])

theorem shiftLeft_cells_decode (l : List V2Sym) (c : XCfg) (hl : decodeV2 l = some c) :
    shiftLeftCells l = (shiftLeftCfg c).map encodeV2 := by
  have hl' := decodeV2_eq_some_encodeV2 hl
  subst hl'
  cases c with
  | mk L hd R s =>
    cases L with
    | nil => simp [shiftLeftCells, shiftLGo, shiftLeftCfg, encodeV2]
    | cons x L' =>
      rw [shiftLeft_cells L' x hd R s]
      simp [shiftLeftCfg]

theorem shiftRight_cells_decode (l : List V2Sym) (c : XCfg) (hl : decodeV2 l = some c) :
    shiftRightCells l = (shiftRightCfg c).map encodeV2 := by
  have hl' := decodeV2_eq_some_encodeV2 hl
  subst hl'
  cases c with
  | mk L hd R s =>
    cases R with
    | nil =>
      show shiftRGo [V2Sym.start] none
        (L.reverse.map V2Sym.d ++ [.hd hd, .endCfg, .st s, .endSt]) = none
      exact shiftRGo_stop [V2Sym.start] L.reverse hd s
    | cons y R' =>
      rw [shiftRight_cells L hd y R' s]
      simp [shiftRightCfg]

/-! ### 9.4 长度不变（挪头只是两格互换） -/

theorem shiftLeft_cells_length (A : List ℕ) (x h : ℕ) (R : List ℕ) (s : ℕ) :
    (encodeV2 ⟨A, x, h :: R, s⟩).length = (encodeV2 ⟨x :: A, h, R, s⟩).length := by
  have h1 := encodeV2_length ⟨A, x, h :: R, s⟩
  have h2 := encodeV2_length ⟨x :: A, h, R, s⟩
  simp only [List.length_cons] at h1 h2
  omega

theorem shiftRight_cells_length (L : List ℕ) (h y : ℕ) (R : List ℕ) (s : ℕ) :
    (encodeV2 ⟨h :: L, y, R, s⟩).length = (encodeV2 ⟨L, h, y :: R, s⟩).length := by
  have h1 := encodeV2_length ⟨h :: L, y, R, s⟩
  have h2 := encodeV2_length ⟨L, h, y :: R, s⟩
  simp only [List.length_cons] at h1 h2
  omega

/-- 左移的合成陈述：改写成功、解码出的正是头左移一格的配置、且长度不变。 -/
theorem shiftLeft_cells_semantics (A : List ℕ) (x h : ℕ) (R : List ℕ) (s : ℕ) :
    ∃ l', shiftLeftCells (encodeV2 ⟨x :: A, h, R, s⟩) = some l' ∧
      decodeV2 l' = some ⟨A, x, h :: R, s⟩ ∧
      l'.length = (encodeV2 ⟨x :: A, h, R, s⟩).length :=
  ⟨_, shiftLeft_cells A x h R s, decodeV2_encodeV2 _,
    shiftLeft_cells_length A x h R s⟩

/-- 右移的合成陈述。 -/
theorem shiftRight_cells_semantics (L : List ℕ) (h y : ℕ) (R : List ℕ) (s : ℕ) :
    ∃ l', shiftRightCells (encodeV2 ⟨L, h, y :: R, s⟩) = some l' ∧
      decodeV2 l' = some ⟨h :: L, y, R, s⟩ ∧
      l'.length = (encodeV2 ⟨L, h, y :: R, s⟩).length :=
  ⟨_, shiftRight_cells L h y R s, decodeV2_encodeV2 _,
    shiftRight_cells_length L h y R s⟩

/-! ## 10. 边界小测 -/

/-- 空带（左右皆空）编码长 5。 -/
example (h s : ℕ) : (encodeV2 ⟨[], h, [], s⟩).length = 5 :=
  encodeV2_nil_nil_length h s

/-- 左带为空：头左移失败（已在最左）。 -/
example (h : ℕ) (R : List ℕ) (s : ℕ) :
    shiftLeftCells (encodeV2 ⟨[], h, R, s⟩) = none := by
  simp [encodeV2, shiftLeftCells, shiftLGo]

/-- 右带为空：头右移失败。 -/
example (L : List ℕ) (h : ℕ) (s : ℕ) :
    shiftRightCells (encodeV2 ⟨L, h, [], s⟩) = none := by
  show shiftRGo [V2Sym.start] none
    (L.reverse.map V2Sym.d ++ [.hd h, .endCfg, .st s, .endSt]) = none
  exact shiftRGo_stop [V2Sym.start] L.reverse h s

/-- 左移一格再右移一格，回到原配置（往返自洽）。 -/
example (A : List ℕ) (x h : ℕ) (R : List ℕ) (s : ℕ) :
    shiftRightCells (encodeV2 ⟨A, x, h :: R, s⟩)
      = some (encodeV2 ⟨x :: A, h, R, s⟩) := by
  simpa using shiftRight_cells A x h R s

end TapeV2
end PvsNP
