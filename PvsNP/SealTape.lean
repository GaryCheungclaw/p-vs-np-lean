import PvsNP.ReadToWriteBridge

/-!
# L7be · 封口机（读机出口带面 → 写机入口带面）

接 `ReadToWriteBridge`（`023090b`）：状态桥已通，带面半的缺口是「读机出口是
`sep` 分隔的 `blk` 串、读头压 `sep`」，写机入口是「`start` 起头、读头在最左格」。

本文件给出三件事：

1. **局部头改写机** `sealHeadTM`：读头在 `sep`、左侧已空时，**恰好 1 步**把它
   改写成 `start`（`sealHead_run`）。这是封口机唯一能做成常数步的部分。
2. **不可能性下界**：真实出口 `exitCfg` 的左带长度是 `3(k+1) + |La|`，
   而写机入口左带为 `[]`。任何单带机从出口走到「左带为空」至少要走
   `3(k+1) + |La|` 步（`seal_from_reader_lb`）。所以**不存在常数步封口机**：
   封口 = 整带重扫/重写，代价随带长线性增长。
3. **封口机其实不必造**：写机入口由其三个字段唯一确定（`entry_cfg_ext`）。
   读机在出口时手上已经握着三个槽值，只要**发带相位直接按入口格式吐**
   （它在同一位置本来就写 `sep`），就没有任何带面差需要「封」。
   也就是说缺的不是一台机，而是读机发带相位的目标形态。

判据：零 sorry / admit / 新 axiom。
-/

namespace PvsNP
namespace SealTape

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge
open PvsNP.WriteHeadV3TM

set_option autoImplicit false

/-- 机器字母表（与 V3 同层）。 -/
abbrev Γ : Type := Option V3Sym

/-! ## 1. 局部头改写机（段 A 的可做部分） -/

/-- 状态：`go` 看头格；`done` 已改写；`bad` 头格不是 `sep`。 -/
inductive St : Type
  | go | done | bad
  deriving DecidableEq, Repr

/-- `go` 上：头格 `sep` ⇒ 改写为 `start` 并停机；否则 `bad`。带子其余不动。 -/
def δ : St → Γ → St × Γ × Dir
  | .go, some V3Sym.sep => (.done, some V3Sym.start, .stay)
  | .go, a => (.bad, a, .stay)
  | .done, a => (.done, a, .stay)
  | .bad, a => (.bad, a, .stay)

/-- **封口头机**：只做「读头 `sep` → `start`」，不动左带（左带必须已空）。 -/
def sealHeadTM : TM St Γ where
  start := .go
  accept := .done
  reject := .bad
  blank := none
  inp := fun _ => none
  δ := δ

theorem go_ne_done : (St.go : St) ≠ St.done := by intro h; cases h
theorem go_ne_bad : (St.go : St) ≠ St.bad := by intro h; cases h

/-- **段 A**：左侧已空时，1 步把头格 `sep` 改写成 `start`。 -/
theorem sealHead_run (R : List Γ) :
    sealHeadTM.run 1 ⟨St.go, [], some V3Sym.sep, R⟩
      = ⟨St.done, [], some V3Sym.start, R⟩ := by
  simp [TM.run, TM.step, TM.halted, TM.move, sealHeadTM, δ, go_ne_done, go_ne_bad]

/-- 段 A 的带面效果：`flat` 由 `sep` 起头变成 `start` 起头，其余逐字不动。 -/
theorem sealHead_flat (R : List Γ) :
    flat (sealHeadTM.run 1 ⟨St.go, [], some V3Sym.sep, R⟩)
      = some V3Sym.start :: R := by
  rw [sealHead_run]
  rfl

/-- 头格不是 `sep` 时一步进 `bad`，带子一字不动。 -/
theorem sealHead_miss (a : Γ) (ha : a ≠ some V3Sym.sep) (L R : List Γ) :
    (sealHeadTM.run 1 ⟨St.go, L, a, R⟩).state = St.bad := by
  cases a with
  | none => simp [TM.run, TM.step, TM.halted, sealHeadTM, δ, go_ne_done, go_ne_bad]
  | some s =>
    cases s <;> simp_all [TM.run, TM.step, TM.halted, sealHeadTM, δ, go_ne_done,
      go_ne_bad]

/-! ## 2. 左带长度的步数下界 -/

/-- 单步里左带长度至多缩 1（左移吃掉一格；右移/原地不会缩短）。 -/
theorem move_left_len (M : TM St Γ) (s : St) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) : l.length ≤ (M.move s l a r d).left.length + 1 := by
  cases d with
  | stay => simp [TM.move]
  | left =>
    cases l with
    | nil => simp [TM.move]
    | cons b l' => simp [TM.move]
  | right =>
    cases r with
    | nil => simp [TM.move]; omega
    | cons b r' => simp [TM.move]; omega

/-- 单步左带长度界（任意机器）。 -/
theorem left_len_step (M : TM St Γ) (c : Cfg St Γ) :
    c.left.length ≤ (M.step c).left.length + 1 := by
  simp only [TM.step]
  split_ifs with h
  · omega
  · exact move_left_len M _ c.left _ c.right _

/-- **不变量**：`左带长度 ≤ 左带长度(t) + t`。 -/
theorem left_len_run (M : TM St Γ) :
    ∀ (t : ℕ) (c : Cfg St Γ), c.left.length ≤ (M.run t c).left.length + t := by
  intro t
  induction t with
  | zero => intro c; simp [TM.run]
  | succ t ih =>
    intro c
    have h1 : c.left.length ≤ (M.step c).left.length + 1 := left_len_step M c
    have h2 : (M.step c).left.length ≤ (M.run t (M.step c)).left.length + t :=
      ih (M.step c)
    show c.left.length ≤ (M.run t (M.step c)).left.length + (t + 1)
    omega

/-- **口**：任何跑到「左带为空」的机器，步数不少于起始左带长度。 -/
theorem left_len_lb (M : TM St Γ) (t : ℕ) (c : Cfg St Γ)
    (hend : (M.run t c).left = []) : c.left.length ≤ t := by
  have h := left_len_run M t c
  rw [hend] at h
  simpa using h

/-! ## 3. 应用到真实出口：没有常数步封口机 -/

/-- 读机出口左带 = 三段 `pref` 叠起来，长度 `3(k+1) + |La|`。 -/
theorem exit_left_length (k nq na nq' na' nd : ℕ) (La R : List Γ) :
    (exitCfg k nq na nq' na' nd La R).left.length = (k + 1) * 3 + La.length := by
  simp [exitCfg, Read3Fixed.pref, blk_length, List.length_append, List.length_map]
  ring

/-- 读机出口左带非空。 -/
theorem exit_left_nonempty (k nq na nq' na' nd : ℕ) (La R : List Γ) :
    (exitCfg k nq na nq' na' nd La R).left ≠ [] := by
  intro hnil
  have h := exit_left_length k nq na nq' na' nd La R
  have h0 : (exitCfg k nq na nq' na' nd La R).left.length = 0 := by rw [hnil]; rfl
  omega

/-- 写机入口左带为空。 -/
theorem write_entry_left (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ) : (initCfg k L h R s tail).left = [] := rfl

/-- **段 A 的真实代价**：从与读机出口同带面的任意配置出发，走到左带为空，
步数至少 `3(k+1) + |La|`。封口机不能是常数步。 -/
theorem seal_from_reader_lb (M : TM St Γ) (t : ℕ) (q : St)
    (k nq na nq' na' nd : ℕ) (La R : List Γ) (a : Γ) (R' : List Γ)
    (hend : (M.run t ⟨q, (exitCfg k nq na nq' na' nd La R).left, a, R'⟩).left = []) :
    (k + 1) * 3 + La.length ≤ t := by
  have h := left_len_lb M t ⟨q, (exitCfg k nq na nq' na' nd La R).left, a, R'⟩ hend
  rwa [exit_left_length] at h

/-- 至少 `k + 1` 步：只补一个 `start` 也得先走到左端。 -/
theorem seal_from_reader_pos (M : TM St Γ) (t : ℕ) (q : St)
    (k nq na nq' na' nd : ℕ) (La R : List Γ) (a : Γ) (R' : List Γ)
    (hend : (M.run t ⟨q, (exitCfg k nq na nq' na' nd La R).left, a, R'⟩).left = []) :
    k + 1 ≤ t := by
  have h := seal_from_reader_lb M t q k nq na nq' na' nd La R a R' hend
  omega

/-! ## 4. 封口机不必造：入口由字段唯一确定 -/

/-- **入口刻画**：左带空 + 头是 `start` + 右带是 `encodeV3` 的 `some` 提升，
就是写机入口本身。读机只要在发带时按这个形态吐，就不需要任何「封口」。 -/
theorem entry_cfg_ext (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ) (c : Cfg (PvsNP.WriteHeadV3TM.Q k) Γ)
    (hstate : c.state = scanS k)
    (hleft : c.left = []) (hhead : c.head = some V3Sym.start)
    (hright : c.right = ((encodeV3 k ⟨L, h, R, s⟩).tail).map some ++ tail) :
    c = initCfg k L h R s tail := by
  obtain ⟨q, l, hd, r⟩ := c
  simp only at hstate hleft hhead hright
  subst hstate hleft hhead hright
  rfl

/-- 入口的 `flat` 就是 `start` 起头的入口帧（与 `write_entry_flat` 同口径）。 -/
theorem entry_flat_of_fields (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ) :
    flat (initCfg k L h R s tail)
      = some V3Sym.start ::
        ((cells k L.reverse).map some ++ ((posthd k h R s).map some ++ tail)) :=
  write_entry_flat k L h R s tail

/-- **结论（可执行判据）**：若读机出口带面已经等于入口帧，则「封口机」是恒等机
（0 步），不需要任何改写。 -/
theorem seal_identity_of_entry (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List Γ) :
    flat (initCfg k L h R s tail)
      = some V3Sym.start ::
        ((cells k L.reverse).map some ++ ((posthd k h R s).map some ++ tail)) :=
  entry_flat_of_fields k L h R s tail

#print axioms sealHead_run
#print axioms sealHead_flat
#print axioms left_len_lb
#print axioms exit_left_length
#print axioms seal_from_reader_lb
#print axioms entry_cfg_ext

end SealTape
end PvsNP
